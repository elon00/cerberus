import LeanVerify.Invariants
namespace LeanVerify
theorem cerberus_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : cerberusMint st amt val = none := by
  simp [cerberusMint, hLock]

theorem cerberus_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * cerberusUnitCostWei) : cerberusMint st amt val = none := by
  unfold cerberusMint
  simp [Nat.not_le_of_lt hUnder]

theorem cerberus_zero_owner_rejected (st : ContractState) :
    cerberusAcceptOwner st 0 = none := by
  simp [cerberusAcceptOwner]
end LeanVerify

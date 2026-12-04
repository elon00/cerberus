import LeanVerify.Correctness
namespace LeanVerify
def cerberusInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (cerberusMint cerberusInit 2 (2 * cerberusUnitCostWei)).isSome = true := by decide
example : cerberusMint { cerberusInit with locked := 2 } 1 cerberusUnitCostWei = none := by decide
example : cerberusAcceptOwner cerberusInit 0 = none := by decide
end LeanVerify

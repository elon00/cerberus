import LeanVerify.Transitions
namespace LeanVerify
def cerberusSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= cerberusMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify

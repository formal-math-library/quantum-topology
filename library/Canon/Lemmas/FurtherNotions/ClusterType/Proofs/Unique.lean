/-
The type of a cluster algebra of finite type is unique.
-/
import Canon.Cluster.ClusterType
import Canon.Lemmas.Cluster.ExchangeType
import Canon.Lemmas.Cluster.LogCanonicalSeeds
import Canon.StandardForms.ClusterType.Proofs.Classification

/-!
# Uniqueness of the cluster type

The seeds of a cluster algebra have exchange matrices of one exchange type, and the Cartan
counterparts of finite type among them are equal up to renumbering.  So a cluster algebra of finite
type has one Cartan–Killing type.

## Main results

* `FurtherNotions.sameCartanKillingType_of_hasFiniteClusterType`
-/

open Cluster Cluster.SkewSymmetrizableSeed StandardForms.ClusterType

namespace FurtherNotions

variable {F : Type*} [Field F] {m : ℕ} {ex : Finset (Fin m)}

/-- The principal parts of the matrices of the seeds reached from a seed have one exchange type. -/
theorem sameExchangeType_of_labelledReachable {S T : (Fin m → F) × Matrix (Fin m) ex ℤ}
    (h : LabelledReachable S T) : SameExchangeType (principalPart S.2) (principalPart T.2) := by
  induction h with
  | refl => exact .refl _
  | tail _ h ih =>
    obtain ⟨k, rfl⟩ := h
    refine ih.trans ⟨.refl _, .single ⟨k, ?_⟩⟩
    exact principalPart_mutationAt _ k

/-- The principal parts of the matrices reached from a skew-symmetrizable one are
skew-symmetrizable. -/
theorem isSkewSymmetrizable_of_labelledReachable {S T : (Fin m → F) × Matrix (Fin m) ex ℤ}
    (h : LabelledReachable S T) (hS : (principalPart S.2).IsSkewSymmetrizable) :
    (principalPart T.2).IsSkewSymmetrizable := by
  induction h with
  | refl => exact hS
  | tail _ h ih =>
    obtain ⟨k, rfl⟩ := h
    exact (principalPart_mutationAt _ k).symm ▸ isSkewSymmetrizable_matrixMutation ih k

/-- **The type of a cluster algebra of finite type is unique**, up to renumbering. -/
theorem sameCartanKillingType_of_hasFiniteClusterType {J J' : Type*} [Finite J] [DecidableEq J]
    [Finite J'] [DecidableEq J'] {S : (Fin m → F) × Matrix (Fin m) ex ℤ} {A : Matrix J J ℤ}
    {A' : Matrix J' J' ℤ} (h : HasFiniteClusterType S A) (h' : HasFiniteClusterType S A') :
    A.SameCartanKillingType A' := by
  obtain ⟨-, hB, hA, -, T, hT, hTA⟩ := h
  obtain ⟨-, -, hA', -, T', hT', hTA'⟩ := h'
  have := Fintype.ofFinite J
  have := Fintype.ofFinite J'
  exact sameCartanKillingType_trans (sameCartanKillingType_symm hTA) (sameCartanKillingType_trans
    (sameCartanKillingType_of_sameExchangeType (isSkewSymmetrizable_of_labelledReachable hT hB)
      ((sameExchangeType_of_labelledReachable hT).symm.trans
        (sameExchangeType_of_labelledReachable hT'))
      (isFiniteTypeCartan_of_sameCartanKillingType hA (sameCartanKillingType_symm hTA))
      (isFiniteTypeCartan_of_sameCartanKillingType hA' (sameCartanKillingType_symm hTA'))) hTA')

end FurtherNotions

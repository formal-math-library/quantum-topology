/-
The balancing element of a ribbon element of a Drinfeld double, split into a group-like linear
form and a group-like element of the Hopf algebra.
-/
import Canon.Hopf.DistinguishedGroupLike
import Canon.Hopf.Ribbon
import Canon.Lemmas.Hopf.DoubleDistinguished
import Canon.Lemmas.Hopf.Ribbon

/-!
# Balancing elements of the Drinfeld double

Let `H` be a finite-dimensional Hopf algebra over a field and `v` a ribbon element of its
Drinfeld double `D(H)`, for the canonical R-matrix. The balancing element `G = u v⁻¹` is
group-like, so it is `β b` for exactly one pair of a group-like linear form `β` and a group-like
element `b` of `H`.

## Main results

* `Hopf.DrinfeldDouble.inl_mul_inr_inj_of_isGroupLikeElem`: the pair is unique.
* `Hopf.DrinfeldDouble.exists_balancingElement_eq_inl_mul_inr`: the pair exists.
-/

open TensorProduct Coalgebra

namespace Hopf

namespace DrinfeldDouble

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- A product `β b` of a group-like linear form and a group-like element of `H` determines both
factors. -/
theorem inl_mul_inr_inj_of_isGroupLikeElem {β β' : Dual k H} {b b' : H}
    (hβ : IsGroupLikeElem k β) (hb : IsGroupLikeElem k b) (hβ' : IsGroupLikeElem k β')
    (hb' : IsGroupLikeElem k b') (h : inl k H β * inr k H b = inl k H β' * inr k H b') :
    β = β' ∧ b = b' := by
  have h1 := congrArg (projLeft k H) h
  have h2 := congrArg (projRight k H) h
  rw [projLeft_inl_mul_inr, projLeft_inl_mul_inr, hb.counit_eq_one, hb'.counit_eq_one, one_smul,
    one_smul] at h1
  rw [projRight_inl_mul_inr, projRight_inl_mul_inr, Dual.apply_one_of_isGroupLikeElem hβ,
    Dual.apply_one_of_isGroupLikeElem hβ', one_smul, one_smul] at h2
  exact ⟨h1, h2⟩

variable {v : DrinfeldDouble k H}

/-- The balancing element of a ribbon element of the double is the product of a group-like linear
form and a group-like element of `H`. -/
theorem exists_balancingElement_eq_inl_mul_inr (hv : IsRibbonElement k (rMatrix k H) v) :
    ∃ (β : Dual k H) (b : H), IsGroupLikeElem k β ∧ IsGroupLikeElem k b ∧
      balancingElement k (rMatrix k H) v = inl k H β * inr k H b := by
  have hG := hv.toIsUniversalRMatrix.isGroupLikeElem_balancingElement hv.isUnit_ribbon hv.comul_mul
  exact ⟨_, _, isGroupLikeElem_projLeft hG, isGroupLikeElem_projRight hG,
    (inl_projLeft_mul_inr_projRight hG).symm⟩

end DrinfeldDouble

end Hopf

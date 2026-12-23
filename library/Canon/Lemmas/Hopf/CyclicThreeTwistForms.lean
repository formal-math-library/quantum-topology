/-
The full twist forms of the group algebra of the group of order three.
-/
import Canon.Hopf.Clasp
import Canon.Lemmas.Hopf.Adjoint
import Canon.Lemmas.Hopf.CyclicThreeFactorizable

/-!
# Full twist forms of the group algebra of the group of order three

Let `ζ` be a root of `X² + X + 1` in a field `k` in which `3` is invertible.  The group algebra of
`ℤ/3` with the R-matrix `R = ⅓ ∑ ζ^(-a b) g^a ⊗ g^b` is a ribbon Hopf algebra with ribbon element
the Drinfeld element `u` (`Hopf.CyclicThree.isRibbonElement_drinfeldElement_rMatrix_gen`), and
its full twist forms are the linear forms `T₊`, `T₋` with the values `1`, `ζ²`, `ζ²` and
`1`, `ζ`, `ζ` at `1`, `g`, `g²` (`Hopf.CyclicThree.isFullTwistForms_rMatrix_gen_iff`).
-/

open TensorProduct HopfAlgebra

namespace Hopf

namespace CyclicThree

variable {k : Type*} [Field k] [Invertible (3 : k)]

/-- The Drinfeld element of the R-matrix of the group algebra of `ℤ/3` is a ribbon element. -/
theorem isRibbonElement_drinfeldElement_rMatrix_gen {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    IsRibbonElement k (rMatrix k ζ (gen k)) (drinfeldElement k (rMatrix k ζ (gen k))) :=
  (isUniversalRMatrix_rMatrix hζ (isGroupLikeElem_gen k)
    (gen_pow_three k)).isRibbonElement_drinfeldElement (fun _ => mul_comm _ _)
    (antipode_drinfeldElement_rMatrix ζ (isGroupLikeElem_gen k) (gen_pow_three k))

/-- In the group algebra of `ℤ/3` with the R-matrix of a primitive cube root of unity `ζ` and the
ribbon element `v = u`, two linear forms are full twist forms exactly when `T₊` takes the values
`1`, `ζ²`, `ζ²` and `T₋` the values `1`, `ζ`, `ζ` at `1`, `g`, `g²`. -/
theorem isFullTwistForms_rMatrix_gen_iff {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0)
    (Tp Tm : MonoidAlgebra k (Multiplicative (ZMod 3)) →ₗ[k] k) :
    IsFullTwistForms k (rMatrix k ζ (gen k)) (drinfeldElement k (rMatrix k ζ (gen k))) Tp Tm ↔
      (Tp 1 = 1 ∧ Tp (gen k) = ζ ^ 2 ∧ Tp (gen k ^ 2) = ζ ^ 2) ∧
        Tm 1 = 1 ∧ Tm (gen k) = ζ ∧ Tm (gen k ^ 2) = ζ := by
  have hc : claspElement k (rMatrix k ζ (gen k)) = rMatrix k ζ (gen k) :=
    rTensor_antipode_comm_rMatrix_mul_rMatrix hζ (isGroupLikeElem_gen k) (gen_pow_three k)
  constructor
  · intro h
    have hp := h.apply_pos
    have hm := h.apply_neg
    rw [hc] at hp hm
    exact ⟨(lid_rTensor_rMatrix_gen_eq_drinfeldElement_iff hζ Tp).mp hp,
      (lid_rTensor_rMatrix_gen_eq_inverse_drinfeldElement_iff hζ Tm).mp hm⟩
  · rintro ⟨hp, hm⟩
    refine ⟨isRibbonElement_drinfeldElement_rMatrix_gen hζ, isAdInvariant_of_commutative Tp,
      isAdInvariant_of_commutative Tm, ?_, ?_⟩
    · rw [hc]
      exact (lid_rTensor_rMatrix_gen_eq_drinfeldElement_iff hζ Tp).mpr hp
    · rw [hc]
      exact (lid_rTensor_rMatrix_gen_eq_inverse_drinfeldElement_iff hζ Tm).mpr hm

end CyclicThree

end Hopf

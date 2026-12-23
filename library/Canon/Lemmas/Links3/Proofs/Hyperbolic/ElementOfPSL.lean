/-
Two homomorphisms from orientation-preserving isometries of hyperbolic 3-space to PSL(2, ℂ).
-/
import Canon.Lemmas.Hyperbolic.FibreLift
import Canon.Published3.Hyperbolic.IsometryGroup

/-!
# The element of `PSL(2, ℂ)` of an isometry

The homomorphism from a group of orientation-preserving isometries of hyperbolic 3-space to
`PSL(2, ℂ)` that is chosen isometry by isometry is the restriction of the inverse of the
isomorphism of `PSL(2, ℂ)` with all these isometries.

## Main results

* `Published3.Links.Hyperbolic.pslOfMem_eq_toPSL`: the two homomorphisms are equal.
-/

namespace Published3.Links.Hyperbolic

open _root_.Hyperbolic

/-- The two homomorphisms from a group of orientation-preserving isometries to `PSL(2, ℂ)`, by a
choice for every isometry and by the inverse of the isomorphism of `PSL(2, ℂ)` with the isometry
group, are equal.  The first is defined for the isometries that have a matrix, the second for those
that preserve the orientation; they are the same by `Published3.Hyperbolic.range_moebius`. -/
theorem pslOfMem_eq_toPSL {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hΓ : Γ ≤ orientationPreserving) :
    pslOfMem hΓ = Published3.Hyperbolic.toPSL (hΓ.trans Published3.Hyperbolic.range_moebius.le) := by
  have h (a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) :
      (Published3.Hyperbolic.isometryEquiv a : UpperHalfSpace ≃ᵢ UpperHalfSpace) =
        pslIsometry a := by
    obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective a
    rfl
  refine MonoidHom.ext fun g => pslIsometry_injective_of_moebius ?_
  rw [pslIsometry_pslOfMem, ← h]
  exact (congrArg Subtype.val
    (Published3.Hyperbolic.isometryEquiv.apply_symm_apply (Subgroup.inclusion
      (hΓ.trans Published3.Hyperbolic.range_moebius.le) g))).symm

end Published3.Links.Hyperbolic

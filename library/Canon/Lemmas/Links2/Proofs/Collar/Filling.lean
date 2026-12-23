import Canon.Lemmas.BordismPresentation.Signature.FourBound.Filling
import Canon.Published2.Collar.GluedManifold

/-!
# The closed manifold glued from two fillings

The proofs about bordism classes of closed 4-manifolds use fillings of a closed oriented 3-manifold
`Y`: compact 4-manifolds with boundary `Y`, given by their interiors and a collar of the boundary.
Two fillings `A` and `B` are glued to the closed manifold `A ∪ (-B)`.  It is the official glued
manifold.

## Main results

* `Published2.Links.Collar.isBoundaryCollar_endCollar`: the end of a filling is an official collar.
* `Published2.Links.Collar.exists_diffeomorph_gluedFillings`: the glued manifolds agree.
-/

open Set Function
open scoped Manifold ContDiff

namespace Published2.Links.Collar

open BordismPresentation.Signature (Filling)

variable {Y : BordismB.ClosedOrientedManifold 3} (A B : Filling Y)

/-- The end of a filling, with the height as the last coordinate. -/
def endCollar : Y.carrier × ℝ → A.carrier := A.endMap ∘ Prod.swap

/-- The part of the end collar above a height. -/
theorem image_endCollar (s : Set ℝ) :
    endCollar A '' {p | p.2 ∈ s} = A.endMap '' {p | p.1 ∈ s} := by
  rw [endCollar, image_comp, image_swap_eq_preimage_swap]
  rfl

/-- The end collar is a local diffeomorphism. -/
theorem isLocalDiffeomorph_endCollar :
    IsLocalDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ (endCollar A) := fun p =>
  IsLocalDiffeomorphAt.comp (𝓡 4) A.carrier
    ((Diffeomorph.prodComm (𝓡 3) 𝓘(ℝ, ℝ) Y.carrier ℝ ∞).isLocalDiffeomorph p)
    (A.isLocalDiffeomorph_endMap _)

/-- **The end of a filling** of `Y` is an official collar of the boundary.  The boundary is `Y` with
the opposite orientation, because the height is the last coordinate. -/
theorem isBoundaryCollar_endCollar :
    Published2.Collar.IsBoundaryCollar (-Y.orientation) A.orientation (endCollar A) := by
  have hs : Odd (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) * Module.finrank ℝ ℝ) := by
    rw [finrank_euclideanSpace_fin, Module.finrank_self]
    decide
  have h := Manifold.Orientation.neg_preserves_iff.2
    (Manifold.Orientation.reverses_prod_swap_of_odd Y.orientation Manifold.lineOrientation hs)
  rw [← Manifold.Orientation.neg_prod] at h
  exact ⟨⟨isLocalDiffeomorph_endCollar A, A.injective_endMap.comp Prod.swap_injective,
    fun p => (A.preserves_endMap _).comp (h p)
      (A.isLocalDiffeomorph_endMap.contMDiff.mdifferentiable (by simp) _)
      ((contMDiff_snd.prodMk contMDiff_fst).mdifferentiable (n := ∞) (by simp) _),
    (image_endCollar A (Ici 0)).symm ▸ A.isClosed_image_ge 0⟩,
    (image_endCollar A (Ioi 0)).symm ▸ A.isCompact_compl 0⟩

/-- The end of a filling with the opposite orientation. -/
theorem isBoundaryCollar_neg_endCollar :
    Published2.Collar.IsBoundaryCollar Y.orientation (-A.orientation) (endCollar A) := by
  have h := isBoundaryCollar_endCollar A
  refine ⟨⟨h.1.1, h.1.2.1, ?_, h.1.2.2.2⟩, h.2⟩
  have h' := h.1.2.2.1
  rw [Skein.thickenedOrientation, Manifold.Orientation.neg_prod,
    Manifold.Orientation.neg_preserves_iff] at h'
  exact h'

/-- The identity of `Y` reverses orientation from the boundary of one filling to that of the
other. -/
theorem reverses_refl :
    (-Y.orientation).Reverses Y.orientation (Diffeomorph.refl (𝓡 3) Y.carrier ∞) :=
  Manifold.Orientation.neg_reverses_iff.2 (Manifold.Orientation.Preserves.id _)

variable [Nonempty Y.carrier]

/-- The closed manifold that the proofs glue from two fillings is an official gluing. -/
theorem isOrientedGluing_double :
    Published2.Collar.IsOrientedGluing A.orientation (-B.orientation) (A.double B).orientation
      (endCollar A) (endCollar B) (Diffeomorph.refl (𝓡 3) Y.carrier ∞) (A.doubleGluing B).inl
      (A.doubleGluing B).inr where
  isEndCollar_left := (Published2.Collar.isCollarOfEnd_iff.1 (isBoundaryCollar_endCollar A).1).1
  isEndCollar_right := (Published2.Collar.isCollarOfEnd_iff.1 (isBoundaryCollar_endCollar B).1).1
  isLocalDiffeomorph_left :=
    Manifold.OpenGluing.isLocalDiffeomorphAt_inl (A.isSmooth_doubleGluing B)
  isLocalDiffeomorph_right :=
    Manifold.OpenGluing.isLocalDiffeomorphAt_inr (A.isSmooth_doubleGluing B)
  injective_left := (A.doubleGluing B).inl_injective
  injective_right := (A.doubleGluing B).inr_injective
  range_union_range :=
    (Sum.elim_range _ _).symm.trans (A.doubleGluing B).surjective_proj.range_eq
  apply_eq_apply_iff x y := by
    refine (A.doubleGluing B).inl_eq_inr_iff.trans ⟨?_, ?_⟩
    · rintro ⟨⟨⟨t, p⟩, rfl⟩, h⟩
      exact ⟨p, t, rfl, (A.flipMap_endMap B t p).symm.trans h⟩
    · rintro ⟨p, t, rfl, rfl⟩
      exact ⟨mem_range_self _, A.flipMap_endMap B t p⟩
  preserves_left := A.preserves_inl_double B
  preserves_right := A.preserves_inr_double B

/-- **The closed manifold glued from two fillings.**  The manifold `A ∪ (-B)` of the proofs is the
official glued manifold, up to an orientation-preserving diffeomorphism. -/
theorem exists_diffeomorph_gluedFillings :
    ∃ Φ : (Published2.Collar.gluedManifold (isBoundaryCollar_endCollar A)
        (isBoundaryCollar_neg_endCollar B) _ reverses_refl).carrier ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯
          (A.double B).carrier,
      (Published2.Collar.gluedManifold _ _ _ _).orientation.Preserves (A.double B).orientation
        Φ := by
  obtain ⟨i, j, h⟩ := (Published2.Collar.exists_isOrientedGluing (isBoundaryCollar_endCollar A)
    (isBoundaryCollar_neg_endCollar B) reverses_refl).choose_spec
  obtain ⟨Φ, hΦ, -⟩ := h.exists_diffeomorph (isOrientedGluing_double A B)
  exact ⟨Φ, hΦ⟩

end Published2.Links.Collar

/-
The punctual Hilbert scheme of a plane curve germ in coordinates.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.AdaptedCoord
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.NestedSum

/-!
# The punctual Hilbert scheme in coordinates

The proofs describe the ideals of colength `l` in the local ring `R` of a plane curve germ by the
coordinates of their images in a truncation `R/𝔪^N`, which are points of a Grassmannian.  The set of
these coordinates is homeomorphic to the official space of the pairs `(I, I)` seen in `R/𝔪^N`.  For
`N ≥ l` it is homeomorphic to the punctual Hilbert scheme of `l` points.

## Main results

* `Published2.Links.PlaneCurve.exists_homeomorph_idealPiece`: the comparison for every `N`.
* `Published2.Links.PlaneCurve.exists_homeomorph_nestedHilbertSpace`: the Hilbert scheme for
  `N ≥ l`.
-/

open Module Topology _root_.PlaneCurve SkeinStructure.Constructible

attribute [local instance] Module.Grassmannian.classicalTopology

namespace Published2.Links.PlaneCurve

variable {f : convergentSeries} {N D : ℕ} (B : Basis (Fin D) ℂ (Truncation f N)) (l : ℕ)

/-- The coordinates of the ideals of colength `l` in a truncation form a space homeomorphic to the
official space of pairs of equal ideals of colength `l`, seen in the same truncation: a pair goes to
the coordinates of its first ideal. -/
theorem exists_homeomorph_idealPiece : ∃ e : nestedHilbertImage f l 0 N ≃ₜ idealPiece B l,
    ∀ W, (e W : Fin D × Fin D × Bool → ℝ) = grassmannianCoord B W.1.1 := by
  have := finite_truncation f N
  have hdiag (W W' : Grassmannian ℂ (Truncation f N) l)
      (h : (W, W') ∈ nestedHilbertImage f l 0 N) : W' = W := by
    obtain ⟨p, hp, h, h'⟩ := h
    have ht : truncate f N p.2 ≤ truncate f N p.1 := Ideal.map_mono (Ideal.comap_mono hp.1)
    have hle : W'.toSubmodule ≤ W.toSubmodule := h'.symm.le.trans (ht.trans h.le)
    have h₁ := W.toSubmodule.finrank_quotient_add_finrank
    have h₂ := W'.toSubmodule.finrank_quotient_add_finrank
    have h₃ := Module.finrank_eq_of_rank_eq (Grassmannian.rank_quotient W)
    have h₄ := Module.finrank_eq_of_rank_eq (Grassmannian.rank_quotient W')
    exact Grassmannian.ext (Submodule.eq_of_le_of_finrank_eq hle (by omega))
  have he : IsEmbedding fun W : nestedHilbertImage f l 0 N => W.1.1 := by
    refine IsEmbedding.of_comp (g := fun V => (V, V)) (continuous_fst.comp continuous_subtype_val)
      (continuous_id.prodMk continuous_id) ?_
    convert IsEmbedding.subtypeVal using 1
    exact funext fun W => Prod.ext rfl (hdiag _ _ W.2).symm
  have hr : Set.range (grassmannianCoord B ∘ fun W : nestedHilbertImage f l 0 N => W.1.1) =
      idealPiece B l := by
    rw [Set.range_comp]
    refine congrArg _ (Set.ext fun W => ⟨?_, ?_⟩)
    · rintro ⟨⟨W, p, hp, h, h'⟩, rfl⟩
      exact ⟨p.1, ⟨le_rfl, Ideal.mul_le_right, hp.2.2.1, hp.2.2.1⟩, h⟩
    · rintro ⟨I, hI, h⟩
      exact ⟨⟨(W, W), (I, I), hI, h, h⟩, rfl⟩
  exact ⟨((isClosedEmbedding_grassmannianCoord B).isEmbedding.comp he).toHomeomorph.trans
    (Homeomorph.setCongr hr), fun _ => rfl⟩

/-- The coordinates of the first ideal embed the pairs of equal ideals seen in a truncation. -/
private theorem isEmbedding_coord :
    IsEmbedding fun W : nestedHilbertImage f l 0 N => grassmannianCoord B W.1.1 := by
  obtain ⟨e, he⟩ := exists_homeomorph_idealPiece B l
  simp only [← he]
  exact IsEmbedding.subtypeVal.comp e.isEmbedding

/-- The coordinates of the ideals of colength `l` in a truncation by the power `N ≥ l` of the
maximal ideal form a space homeomorphic to the punctual Hilbert scheme of `l` points: the point of
an ideal goes to the coordinates of that ideal. -/
theorem exists_homeomorph_nestedHilbertSpace (hN : l ≤ N) :
    ∃ e : nestedHilbertSpace f l 0 ≃ₜ idealPiece B l, ∀ P (I : Ideal (LocalRing f)),
      Module.rank ℂ (LocalRing f ⧸ I) = l → truncate f l I = P.1.1.toSubmodule →
        ∃ W : Grassmannian ℂ (Truncation f N) l,
          truncate f N I = W.toSubmodule ∧ (e P).1 = grassmannianCoord B W := by
  have := finite_truncation f N
  have := finite_truncation f l
  obtain ⟨e₁, he₁⟩ := exists_nestedPairsEquiv (f := f) (m := 0) hN
  obtain ⟨e₂, he₂⟩ := exists_nestedPairsEquiv (f := f) (m := 0) (le_refl l)
  have ht : IsInducing (e₂.symm.trans e₁) := by
    obtain ⟨π, hπ, hπx⟩ := exists_truncation_projection f hN
    let b := Module.finBasis ℂ (Truncation f l)
    obtain ⟨D', k, i, B', hB'⟩ := exists_adapted_basis π hπ b
    refine ((isEmbedding_coord B' l).isInducing.of_comp_iff).1 ?_
    have h : (fun W : nestedHilbertImage f l 0 N => grassmannianCoord B' W.1.1) ∘
        (e₂.symm.trans e₁) = extendCoord i ∘ fun W => grassmannianCoord b W.1.1 := by
      refine funext fun P => ?_
      obtain ⟨p, rfl⟩ := e₂.surjective P
      have hI : maximalIdeal f ^ l ≤ p.1.1 := pow_le_fst p.2 le_rfl
      have hp := isProjector_toMatrix_grassmannianCoord b (e₂ p).1.1
      rw [Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
      refine grassmannianCoord_eq_extendCoord b π B' hB' hp.1 hp.2.1 fun v => ?_
      obtain ⟨x, rfl⟩ := toTruncation_surjective f N v
      rw [← hp.2.2, (he₁ p).1, (he₂ p).1, hπx, toTruncation_mem_truncate_iff hI,
        toTruncation_mem_truncate_iff ((Ideal.pow_le_pow_right hN).trans hI)]
    rw [h]
    exact ((Function.LeftInverse.isEmbedding (restrictCoord_extendCoord i)
      (continuous_restrictCoord i) (continuous_extendCoord i)).comp (isEmbedding_coord b l)).isInducing
  obtain ⟨e, he⟩ := exists_homeomorph_idealPiece B l
  refine ⟨((e₂.symm.trans e₁).toHomeomorphOfIsInducing ht).trans e, fun P I hI hP => ?_⟩
  let p : nestedPairs f l 0 := ⟨(I, I), le_rfl, Ideal.mul_le_right, hI, hI⟩
  obtain rfl : e₂ p = P := (isEmbedding_coord (Module.finBasis ℂ (Truncation f l)) l).injective
    (congrArg _ (Grassmannian.ext ((he₂ p).1.trans hP)))
  refine ⟨(e₁ p).1.1, (he₁ p).1.symm, (he _).trans ?_⟩
  exact congrArg (fun q => grassmannianCoord B (e₁ q).1.1) (e₂.symm_apply_apply p)

end Published2.Links.PlaneCurve

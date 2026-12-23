/-
Positive cubes reparametrised by affine maps.
-/
import Canon.Lemmas.HandleCalculus.LineField.Transition
import Canon.Lemmas.Topology.PiecewiseLinear.CubeEmbedding
import Canon.Lemmas.Topology.PiecewiseLinear.DiscKind

/-!
# Positive cubes and affine maps

An affine map that takes the cube into itself keeps positive cubes if its determinant is positive,
and only then.  In `ℝⁿ` the affine maps of positive determinant are the affine cubes that are
positive for the standard orientation.

## Main results

* `HandleCalculus.LineField.isPositiveCube_comp_affine_iff`: the reparametrisations.
* `HandleCalculus.LineField.isPositiveCube_affine_iff`: the affine cubes in `ℝⁿ`.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Topology

namespace HandleCalculus.LineField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] {n : ℕ}
  {W : SimplicialComplex ℝ E} {ω : W.Orientation n} {g : (Fin n → ℝ) → E}
  {L : (Fin n → ℝ) →ᵃ[ℝ] Fin n → ℝ}

/-- **An affine map of positive determinant of the cube into itself keeps positive cubes.** -/
theorem isPositiveCube_comp_affine (hg : ω.IsPositiveCube g)
    (hL : MapsTo L (Icc (-1) 1) (Icc (-1) 1)) (hdet : 0 < LinearMap.det L.linear) :
    ω.IsPositiveCube (g ∘ L) := by
  obtain ⟨hPL, hW, hsgn⟩ := hg
  have hinj : InjOn L (Icc (-1 : Fin n → ℝ) 1) := fun x _ y _ e =>
    (L.linear_injective_iff.1 (LinearMap.equivOfDetNeZero _ hdet.ne').injective) e
  refine ⟨Geometry.SimplicialComplex.IsPLEmbeddingOn.comp hPL
      (isPLEmbeddingOn_affine (isCompactPolyhedron_Icc _ _) L hinj) hL, ?_,
    fun p c hp haff hc => ?_⟩
  · obtain ⟨S, hS, hsub⟩ := hW
    exact ⟨S, hS, (image_comp g L _).trans_subset ((image_mono hL.image_subset).trans hsub)⟩
  · have h := hsgn (fun i => L (p i)) c (fun i => hL (hp i)) (fun w hw => ?_) hc
    · rw [standardVolume_affineMap, mul_assoc] at h
      exact nonneg_of_mul_nonneg_right h hdet
    · have e : L (∑ i, w i • p i) = ∑ i, w i • L (p i) := by
        rw [← Finset.affineCombination_eq_linear_combination _ _ _ hw.2,
          Finset.map_affineCombination _ _ _ hw.2,
          Finset.affineCombination_eq_linear_combination _ _ _ hw.2]
        rfl
      rw [← e]
      exact haff w hw

/-- **A positive cube stays positive** after an affine map of the cube into itself if and only if
the determinant of the map is positive. -/
theorem isPositiveCube_comp_affine_iff (hg : ω.IsPositiveCube g)
    (hL : MapsTo L (Icc (-1) 1) (Icc (-1) 1)) :
    ω.IsPositiveCube (g ∘ L) ↔ 0 < LinearMap.det L.linear :=
  ⟨fun h => det_pos_of_isPositiveCube h hg isOpen_interior ⟨0, zero_mem_interior_cube n⟩
    interior_subset fun _ hq => ⟨hL (interior_subset hq), rfl⟩, isPositiveCube_comp_affine hg hL⟩

/-- **In `ℝⁿ` positive means positive determinant**: an affine map of the cube into a finite complex
in `ℝⁿ` is a positive cube for the standard orientation if and only if its determinant is
positive. -/
theorem isPositiveCube_affine_iff {K : SimplicialComplex ℝ (Fin n → ℝ)} (hK : K.faces.Finite)
    (h : L '' Icc (-1) 1 ⊆ K.space) :
    (euclideanOrientation K).IsPositiveCube L ↔ 0 < LinearMap.det L.linear := by
  refine ⟨fun hL => ?_, fun hdet => isPositiveCube_of_rowsDet hK (isPLEmbeddingOn_affine
    (isCompactPolyhedron_Icc _ _) L fun x _ y _ e => (L.linear_injective_iff.1
      (LinearMap.equivOfDetNeZero _ hdet.ne').injective) e) h hdet.le (standardVolume_affineMap L)⟩
  have hi := injective_linear_of_injOn isOpen_interior ⟨0, zero_mem_interior_cube n⟩
    (hL.1.1.mono interior_subset)
  have h0 := (LinearEquiv.ofInjectiveEndo L.linear hi).isUnit_det'.ne_zero
  exact lt_of_le_of_ne (not_lt.1 fun hneg => not_isPositiveCube_of_rowsDet hneg
    (standardVolume_affineMap L) hL) (Ne.symm h0)

end HandleCalculus.LineField

end

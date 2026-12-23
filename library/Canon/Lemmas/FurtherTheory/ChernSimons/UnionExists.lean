/-
The disjoint union of two bordered fields.
-/
import Canon.ChernSimons.Classical.DisjointUnion
import Canon.Lemmas.ChernSimons.SurfaceModel
import Canon.Lemmas.FurtherTheory.ChernSimons.BundleSum
import Canon.Lemmas.Manifold.OrientedBoundarySumMap

/-!
# Existence of disjoint unions of bordered fields

The surfaces of two bordered fields may have different models. Both have a structure modelled on
the half plane for which the identity is a diffeomorphism, and so their disjoint union is a surface
with boundary, over which the two bundles with their connections and sections make up a bordered
field.

## Main result

* `FurtherTheory.BorderedField.exists_disjointUnion`
-/

open Set Function ChernSimons
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.BorderedField

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

/-- Every two bordered fields have a disjoint union. -/
theorem exists_disjointUnion (W₁ W₂ : BorderedField I G) :
    ∃ W, Nonempty (DisjointUnion W₁ W₂ W) := by
  obtain ⟨cs₁, hm₁, o₁, i₁, i₁', hp₁, hp₁', hj₁, hb₁, -⟩ :=
    W₁.isBoundary.exists_halfSpaceModel W₁.contMDiff_incl
  obtain ⟨cs₂, hm₂, o₂, i₂, i₂', hp₂, hp₂', hj₂, hb₂, -⟩ :=
    W₂.isBoundary.exists_halfSpaceModel W₂.contMDiff_incl
  let _ := cs₁
  let _ := cs₂
  have := hm₁
  have := hm₂
  obtain ⟨ct₁, hn₁, k₁, k₁'⟩ := exists_chartedSpace_total (J := 𝓡∂ 2) W₁.isSmooth i₁' i₁
  obtain ⟨ct₂, hn₂, k₂, k₂'⟩ := exists_chartedSpace_total (J := 𝓡∂ 2) W₂.isSmooth i₂' i₂
  let _ := ct₁
  let _ := ct₂
  have := hn₁
  have := hn₂
  obtain ⟨hS, Θ, hΘ, hl, hr⟩ := exists_sumConnection W₁.isSmooth W₂.isSmooth i₁' i₁ i₂' i₂
    k₁ k₁' k₂ k₂' W₁.isConnection W₂.isConnection
  obtain ⟨b₁, b₂⟩ := isLocalDiffeomorph_inl_inr_of_id i₁' i₁ i₂' i₂
  let W : BorderedField I G :=
    { EY := EuclideanSpace ℝ (Fin 2)
      HY := EuclideanHalfSpace 2
      IY := 𝓡∂ 2
      carrier := W₁.carrier ⊕ W₂.carrier
      finrank_eq := finrank_euclideanSpace_fin
      orientation := o₁.sum o₂
      circles := W₁.circles.sum W₂.circles
      incl := Sum.map W₁.incl W₂.incl
      contMDiff_incl := hj₁.sumMap hj₂
      isBoundary := hb₁.sumMap hb₂
      EQ := EuclideanSpace ℝ (Fin 2) × E
      HQ := ModelProd (EuclideanHalfSpace 2) H
      IQ := (𝓡∂ 2).prod I
      bundle := sumBundle W₁.bundle W₂.bundle
      isSmooth := hS
      connection := Θ
      isConnection := hΘ
      boundarySection := Sum.map W₁.boundarySection W₂.boundarySection
      contMDiff_boundarySection := (k₁.comp W₁.contMDiff_boundarySection).sumMap
        (k₂.comp W₂.contMDiff_boundarySection)
      proj_boundarySection := by
        rintro (x | x)
        exacts [congrArg Sum.inl (W₁.proj_boundarySection x),
          congrArg Sum.inr (W₂.proj_boundarySection x)] }
  refine ⟨W, ⟨
    { leftPart := clopenImage b₁
      rightPart := clopenImage b₂
      isCompl := isCompl_clopenImage _ _ isCompl_range_inl_range_inr
      left := diffeomorphClopenImage _ Sum.inl_injective
      right := diffeomorphClopenImage _ Sum.inr_injective
      preserves_left := ?_
      preserves_right := ?_
      mapLeft := Sum.inl
      mapRight := Sum.inr
      mapLeft_mem := hl
      mapRight_mem := hr
      proj_mapLeft := fun _ => rfl
      proj_mapRight := fun _ => rfl
      image_boundarySection := ?_ }⟩⟩
  · exact fun x => Manifold.Orientation.PreservesAt.comp (g := Sum.inl) (f := id)
      (Manifold.Orientation.preserves_inl o₁ o₂ x) (hp₁' x)
      (ContMDiff.inl.mdifferentiable (n := ∞) (by simp) x) (i₁'.mdifferentiable (by simp) x)
  · exact fun x => Manifold.Orientation.PreservesAt.comp (g := Sum.inr) (f := id)
      (Manifold.Orientation.preserves_inr o₁ o₂ x) (hp₂' x)
      (ContMDiff.inr.mdifferentiable (n := ∞) (by simp) x) (i₂'.mdifferentiable (by simp) x)
  · rw [← range_comp, ← range_comp, ← Sum.elim_range]
    rfl

end FurtherTheory.BorderedField

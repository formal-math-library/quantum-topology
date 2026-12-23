/-
The image of an atlas of star charts under a map that embeds a neighbourhood of the surface.
-/
import Canon.Lemmas.Clasper.AtlasSqueeze

/-!
# The image of an atlas of star charts

An atlas of star charts of a decomposed surface is carried to an atlas of the image by every map
that embeds an open neighbourhood of the surface smoothly, with its orientation, in the interior of
another 3-manifold.  This holds without change when the map is of no use away from the surface.

## Main result

* `Published2.GraphClasper.exists_isAtlas_image`: the image of the surface has an atlas.
-/

open Clasper Set
open scoped Manifold ContDiff

namespace Published2.GraphClasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' 1 M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'} {γ : Set M} {γ' : Set M'}
  {nl nd nn ne : ℕ} {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M}
  {node : Fin nn → Set M} {edge : Fin ne → Set M}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- An atlas whose charts take their values in an open set `U` is carried to an atlas by a map that
embeds `U` smoothly, with its orientation, in the interior, and takes the points of `γ` in `U`, and
no others, to points of `γ'`. -/
theorem isAtlas_comp (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) {U : Set M}
    (hU : IsOpen U) (hχ : ∀ c, ∀ p ∈ chartDomain c, χ c p ∈ U) {φ : M → M'}
    (hφ : ContMDiffOn I I' ∞ φ U) (hinj : InjOn φ U)
    (hor : ∀ x ∈ U, φ x ∈ I'.interior M' ∧ o.PreservesAt o' φ x ∧ (φ x ∈ γ' ↔ x ∈ γ)) :
    IsAtlas o' γ' (fun l => φ '' leaf l) (fun d => φ '' diskLeaf d) (fun v => φ '' node v)
      (fun e => φ '' edge e) ends twist (fun c => φ ∘ χ c) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨fun c => hφ.comp (h1 c) (hχ c), fun c p hp => ⟨(hor _ (hχ c p hp)).1, ?_⟩, fun l => ?_,
    fun d => ?_, fun v => ?_, fun x => ?_, fun c c' p p' hp hp' =>
      (hinj.eq_iff (hχ c p hp) (hχ c' p' hp')).trans (h7 c c' p p' hp hp'),
    fun l p hp => (hor _ (hχ (.inl l) p hp)).2.2.not.2 (h8 l p hp),
    fun v p hp => (hor _ (hχ (.inr (.inr v)) p hp)).2.2.not.2 (h9 v p hp), fun d => ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (hor _ (hχ c p hp)).2.1 (h2 c p hp).2
      ((hφ.contMDiffAt (hU.mem_nhds (hχ c p hp))).mdifferentiableAt (by simp))
      (((h1 c).contMDiffAt ((isOpen_chartDomain c).mem_nhds hp)).mdifferentiableAt (by simp))
  · change φ '' leaf l = _
    rw [h3 l, image_image]
    rfl
  · change φ '' diskLeaf d = _
    rw [h4 d, image_image]
    rfl
  · change φ '' node v = _
    rw [h5 v, image_image]
    rfl
  · change φ '' edge (ends x).1 = _
    rw [h6 x, image_image]
    rfl
  · obtain ⟨F, hF1, hF2⟩ := h10 d
    exact ⟨F, hF1, fun p hp => (hor _ (hχ (.inr (.inl d)) p hp)).2.2.trans (hF2 p hp)⟩

/-- **The image of an atlas.**  A map that embeds an open neighbourhood of the surface smoothly,
with its orientation, in the interior of a 3-manifold, and takes there the points of `γ`, and no
others, to points of `γ'`, carries the surface to one that has an atlas with the same incidences and
twists. -/
theorem exists_isAtlas_image (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) {φ : M → M'}
    (hφ : ∃ U : Set M, IsOpen U ∧
      (⋃ l, leaf l) ∪ (⋃ d, diskLeaf d) ∪ (⋃ v, node v) ∪ (⋃ e, edge e) ⊆ U ∧
      ContMDiffOn I I' ∞ φ U ∧ InjOn φ U ∧
      ∀ x ∈ U, φ x ∈ I'.interior M' ∧ o.PreservesAt o' φ x ∧ (φ x ∈ γ' ↔ x ∈ γ)) :
    ∃ χ' : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M',
      IsAtlas o' γ' (fun l => φ '' leaf l) (fun d => φ '' diskLeaf d) (fun v => φ '' node v)
        (fun e => φ '' edge e) ends twist χ' := by
  obtain ⟨U, hU, hsub, hs, hinj, hor⟩ := hφ
  obtain ⟨χ', h', hχ'⟩ := h.exists_isAtlas_subset hU hsub
  exact ⟨_, isAtlas_comp h' hU (fun c p hp => (hχ' c (mem_image_of_mem _ hp)).1) hs hinj hor⟩

end Published2.GraphClasper

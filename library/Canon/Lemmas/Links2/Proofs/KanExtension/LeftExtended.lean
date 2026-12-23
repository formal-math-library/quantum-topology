/-
Left extended families on a collage and the official pointwise left Kan extensions.
-/
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.PointwiseUnit
import Canon.Lemmas.IntegralTransform.BaseChange.Colimits

/-!
# Left extended families and pointwise left Kan extensions

The proofs describe a pointwise left Kan extension along `f : C ⟶ D` by one map from the collage of
`f`, a simplicial set which contains `C` and `D` and an arrow from `c` to `f c` for each `c`; a
family of such maps is left extended when the cones on the slices `C ×_D D_{/d}` go to colimit
cocones.  The official notion, `InfinityFoundations.IsPointwiseLeftKanExtension`, is a condition on
a transformation `F ⟶ G ∘ f`.

## Main statements

* `Published2.Links.KanExtension.isLeftExtended_iff`: a family is left extended exactly when the
  transformation given by each of its maps is a pointwise left Kan extension.
-/

open CategoryTheory MonoidalCategory Limits Simplicial SSet
open CartesianMonoidalCategory (fst snd)
open InfinityCat InfinityCat.KanExtensions InfinityFoundations
open SSet.mapCollage (IsSource inclSource inclBase toBase)

universe u

namespace Published2.Links.KanExtension

variable {C D E Y : SSet.{u}} [Quasicategory E]

omit [Quasicategory E] in
/-- The faces of a prism opposite to the vertices `2` and `0` meet over the vertex `1`. -/
theorem ι₁_δ_two (K : SSet.{u}) :
    ι₁ ≫ K ◁ stdSimplex.δ (2 : Fin 3) = ι₀ ≫ K ◁ stdSimplex.δ 0 := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, ι₀_snd_assoc,
    ι₁_snd_assoc, const_comp]
  exact congrArg SSet.const (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)

omit [Quasicategory E] in
/-- The faces of a prism opposite to the vertices `1` and `0` meet over the vertex `2`. -/
theorem ι₁_δ_one (K : SSet.{u}) :
    ι₁ ≫ K ◁ stdSimplex.δ (1 : Fin 3) = ι₁ ≫ K ◁ stdSimplex.δ 0 := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, ι₁_snd_assoc, const_comp]
  exact congrArg SSet.const (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)

/-- Two composites of the same transformations are colimit cocones together. -/
theorem isColimitCocone_δ_one_congr {K : SSet.{u}} {σ σ' : K ⊗ Δ[2] ⟶ E}
    (h₂ : K ◁ stdSimplex.δ 2 ≫ σ = K ◁ stdSimplex.δ 2 ≫ σ')
    (h₀ : K ◁ stdSimplex.δ 0 ≫ σ = K ◁ stdSimplex.δ 0 ≫ σ') {x : E _⦋0⦌}
    (hx : IsColimitCocone (K ◁ stdSimplex.δ 1 ≫ σ) x) :
    IsColimitCocone (K ◁ stdSimplex.δ 1 ≫ σ') x := by
  have hx₁ : ι₁ ≫ K ◁ stdSimplex.δ 1 ≫ σ = SSet.const x := hx.1
  have b₀ : ι₀ ≫ K ◁ stdSimplex.δ 0 ≫ σ = ι₁ ≫ K ◁ stdSimplex.δ 2 ≫ σ := by
    rw [reassoc_of% ι₁_δ_two]
  have b₁ : ι₁ ≫ K ◁ stdSimplex.δ 0 ≫ σ = SSet.const x := by rw [← hx₁, reassoc_of% ι₁_δ_one]
  have c₀ : ι₀ ≫ K ◁ stdSimplex.δ 1 ≫ σ' = ι₀ ≫ K ◁ stdSimplex.δ 2 ≫ σ := by rw [ι₀_δ_one, h₂]
  have c₁ : ι₁ ≫ K ◁ stdSimplex.δ 1 ≫ σ' = SSet.const x := by
    rw [reassoc_of% ι₁_δ_one, ← h₀, b₁]
  have e := (MapEdge.cls_comp_cls_iff _ _ _ rfl rfl b₀ b₁ (ι₀_δ_one σ) hx₁).2 ⟨σ, rfl, rfl, rfl⟩
  have e' := (MapEdge.cls_comp_cls_iff _ _ _ rfl rfl b₀ b₁ c₀ c₁).2 ⟨σ', h₂.symm, h₀.symm, rfl⟩
  refine hx.of_cls_comp_constCls_eq (ι₀_δ_one σ) hx₁ c₀ c₁ (Edge.id x) (isInvertibleEdge_id _) ?_
  rw [constCls_id, Category.comp_id]
  exact e.symm.trans e'

/-- The transformation given by a map from the collage and the cone of its values at `d` have a
composite which is a colimit cocone exactly when the map is extended at `d`. -/
theorem exists_composite_iff (f : C ⟶ D) (G : mapCollage f ⟶ E) (d : D _⦋0⦌) :
    ∃ σ : pullback f (Export.sliceOverVertexForget d) ⊗ Δ[2] ⟶ E,
      (_ ◁ stdSimplex.δ 2) ≫ σ =
          (pullback.fst f _ ▷ Δ[1]) ≫ inclSource f ▷ Δ[1] ≫ toBase f ≫ G ∧
        (_ ◁ stdSimplex.δ 0) ≫ σ =
            (pullback.snd f _ ▷ Δ[1]) ≫ sliceOverCone d ≫ inclBase f ≫ G ∧
          (IsColimitCocone ((_ ◁ stdSimplex.δ 1) ≫ σ) ((inclBase f ≫ G).app _ d) ↔
            IsExtendedAt (IsSource f) G ((inclBase f).app _ d)) := by
  have hP : IsPullback (pullback.fst f (Export.sliceOverVertexForget d))
      (pullback.snd f _ ≫ (Export.SliceOverVertexBridge.iso d).hom) f (overVertex.forget d) :=
    (IsPullback.of_hasPullback f (Export.sliceOverVertexForget d)).of_iso
      (Iso.refl _) (Iso.refl _) (Export.SliceOverVertexBridge.iso d) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp [sliceOverVertexForget_eq])
  let j := (baseChange.isPullback f (overVertex.forget d)).isoIsPullback _ _ hP
  have hj₁ : j.inv ≫ commaProj f d = pullback.fst f _ :=
    IsPullback.isoIsPullback_inv_fst _ _ (baseChange.isPullback f (overVertex.forget d)) hP
  have hj₂ : j.inv ≫ (SSet.baseChange.complex f (overVertex.forget d)).ι ≫ fst _ _ =
      pullback.snd f _ ≫ (Export.SliceOverVertexBridge.iso d).hom :=
    IsPullback.isoIsPullback_inv_snd _ _ (baseChange.isPullback f (overVertex.forget d)) hP
  refine ⟨j.inv ▷ Δ[2] ≫ unitPrism f d ≫ G, ?_, ?_, ?_⟩
  · rw [← Category.assoc, whisker_exchange, Category.assoc, reassoc_of% δ_two_unitPrism,
      ← comp_whiskerRight_assoc, hj₁]
  · rw [← Category.assoc, whisker_exchange, Category.assoc, reassoc_of% δ_zero_unitPrism,
      commaCone, sliceOverCone_eq]
    simp only [Category.assoc]
    rw [← comp_whiskerRight_assoc, hj₂, comp_whiskerRight_assoc]
  · rw [← Category.assoc, whisker_exchange, Category.assoc, reassoc_of% δ_one_unitPrism,
      isColimitCocone_iff_isColimitCylinder, ← comp_whiskerRight_assoc]
    refine ⟨fun h => ?_, Canon.RelativeExtension.isColimitCylinder_precomp_of_isIso _⟩
    have h' := Canon.RelativeExtension.isColimitCylinder_precomp_of_isIso
      (inv (j.inv ≫ mapCollage.toSlice f d)) h
    rwa [← comp_whiskerRight_assoc, IsIso.inv_hom_id, id_whiskerRight, Category.id_comp] at h'

/-- A family of maps from the collage of `f` is left extended exactly when, for each vertex of the
parameter, the transformation from its values on `C` to its values on `D` after `f` is a pointwise
left Kan extension. -/
theorem isLeftExtended_iff [Quasicategory D] (f : C ⟶ D) (G : mapCollage f ⊗ Y ⟶ E) :
    IsLeftExtended f G ↔ ∀ y : Y _⦋0⦌,
      IsPointwiseLeftKanExtension f (inclSource f ≫ fibreIncl y ≫ G)
        (inclBase f ≫ fibreIncl y ≫ G) (inclSource f ▷ Δ[1] ≫ toBase f ≫ fibreIncl y ≫ G) := by
  refine ⟨fun h y => isPointwiseLeftKanExtension_of_isExtendedAt f fun d => h d y,
    fun h d y => ?_⟩
  obtain ⟨σ, h₂, h₀, hσ⟩ := (h y).2.2 d
  obtain ⟨σ', h₂', h₀', hσ'⟩ := exists_composite_iff f (fibreIncl y ≫ G) d
  exact hσ'.1 (isColimitCocone_δ_one_congr (h₂.trans h₂'.symm) (h₀.trans h₀'.symm) hσ)

end Published2.Links.KanExtension

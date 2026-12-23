import Canon.InfinityCat.EquivalenceOver
import Canon.Lemmas.InfinityCat.EquivalencePullback
import Canon.Lemmas.InfinityCat.InverseOverBase
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.LanglandsSpectral.TORI.EquivalentOverCalculus

/-!
# Base changes of an isofibration along naturally equivalent maps

An invertible transformation between two maps into the base of an isofibration lifts to maps
between the two base changes over their common source, and these are equivalences over it.  With
it the Satake sources of two naturally equivalent maps of families are equivalent.

## Main results

* `LanglandsTheory.exists_isEquivalenceOver_pullback`: the equivalence over the common source.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits InfinityCat

namespace LanglandsTheory

variable {A K R : SSet.{u}} {r : A ⟶ K} {g₀ g₁ g₂ : R ⟶ K}

/-- A transformation lifted to a base change, with the map to the other base change at its end. -/
theorem exists_pullback_transport (hr : InfinityCat.IsIsofibration r) (v : R ⊗ Δ[1] ⟶ K)
    (v₀ : ι₀ ≫ v = g₀) (v₁ : ι₁ ≫ v = g₁) (hv : IsInvertibleTransformation v) :
    ∃ (e : pullback r g₀ ⟶ pullback r g₁) (H : (pullback r g₀ : SSet.{u}) ⊗ Δ[1] ⟶ A),
      e ≫ pullback.snd r g₁ = pullback.snd r g₀ ∧ ι₀ ≫ H = pullback.fst r g₀ ∧
        ι₁ ≫ H = e ≫ pullback.fst r g₁ ∧ H ≫ r = pullback.snd r g₀ ▷ Δ[1] ≫ v ∧
          IsInvertibleTransformation H := by
  obtain ⟨H, hH₀, hHr, hH⟩ := hr.exists_lift_transformation (pullback.fst r g₀)
    (pullback.snd r g₀ ▷ Δ[1] ≫ v)
    (by rw [ι₀_comp_assoc, v₀, pullback.condition]) (hv.restrict _)
  refine ⟨pullback.lift (ι₁ ≫ H) (pullback.snd r g₀) ?_, H, pullback.lift_snd _ _ _, hH₀,
    (pullback.lift_fst _ _ _).symm, hHr, hH⟩
  rw [Category.assoc, hHr, ι₁_comp_assoc, v₁]

/-- Transports along two transformations with constant composite compose to a map naturally
equivalent over the source to the identity. -/
theorem pullback_transport_comp [Quasicategory K] (hr : InfinityCat.IsIsofibration r)
    {v v' : R ⊗ Δ[1] ⟶ K} {σ : R ⊗ Δ[2] ⟶ K} (h₂ : R ◁ stdSimplex.δ 2 ≫ σ = v)
    (h₀ : R ◁ stdSimplex.δ 0 ≫ σ = v') (h₁ : R ◁ stdSimplex.δ 1 ≫ σ = fst R Δ[1] ≫ g₀)
    {e : pullback r g₀ ⟶ pullback r g₁} {H : (pullback r g₀ : SSet.{u}) ⊗ Δ[1] ⟶ A}
    {e' : pullback r g₁ ⟶ pullback r g₀} {H' : (pullback r g₁ : SSet.{u}) ⊗ Δ[1] ⟶ A}
    (he : e ≫ pullback.snd r g₁ = pullback.snd r g₀) (hH₀ : ι₀ ≫ H = pullback.fst r g₀)
    (hH₁ : ι₁ ≫ H = e ≫ pullback.fst r g₁) (hHr : H ≫ r = pullback.snd r g₀ ▷ Δ[1] ≫ v)
    (hH : IsInvertibleTransformation H)
    (he' : e' ≫ pullback.snd r g₀ = pullback.snd r g₁) (hH'₀ : ι₀ ≫ H' = pullback.fst r g₁)
    (hH'₁ : ι₁ ≫ H' = e' ≫ pullback.fst r g₀)
    (hH'r : H' ≫ r = pullback.snd r g₁ ▷ Δ[1] ≫ v') (hH' : IsInvertibleTransformation H') :
    AreNaturallyEquivalentOver (pullback.snd r g₀) (𝟙 _) (e ≫ e') := by
  have := hr.1
  have hri := hr.2.2.1
  let p := pullback.snd r g₀
  obtain ⟨c, c₀, c₁, cr, hc⟩ := exists_transformation_over_of_prism (r := r) H (e ▷ Δ[1] ≫ H')
    (by rw [ι₀_comp_assoc, hH'₀, hH₁]) (p ▷ Δ[2] ≫ σ)
    (by rw [whisker_exchange_assoc, h₂, hHr])
    (by rw [whisker_exchange_assoc, h₀, Category.assoc, hH'r, ← comp_whiskerRight_assoc, he])
    (t := p ≫ g₀) (by rw [whisker_exchange_assoc, h₁, whiskerRight_fst_assoc])
    hH (hH'.restrict e)
  let J : (pullback r g₀ : SSet.{u}) ⊗ Δ[1] ⟶ pullback r g₀ :=
    pullback.lift c (fst _ _ ≫ p) (by rw [cr, Category.assoc])
  have sq := IsPullback.of_hasPullback r g₀
  have hP : InnerFibration p := ⟨MorphismProperty.of_isPullback sq hri.mem⟩
  refine areNaturallyEquivalentOver_of_transformation J (pullback.hom_ext ?_ ?_)
    (pullback.hom_ext ?_ ?_) ?_ fun k => ?_
  · rw [Category.assoc, pullback.lift_fst, c₀, hH₀, Category.id_comp]
  · rw [Category.assoc, pullback.lift_snd, ι₀_fst_assoc, Category.id_comp]
  · rw [Category.assoc, pullback.lift_fst, c₁, ι₁_comp_assoc, hH'₁, Category.assoc]
  · rw [Category.assoc, pullback.lift_snd, ι₁_fst_assoc, Category.assoc, he', he]
  · rw [pullback.lift_snd, Category.id_comp]
  · refine isInvertibleEdge_of_isPullback sq _ (isInvertibleEdge_of_edge_eq ?_ (hc k))
      (s := p.app _ k) ?_
    · refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ _)
      rw [Category.assoc, pullback.lift_fst]
      rfl
    · change p.app _ (SSet.yonedaEquiv _) = _
      rw [← SSet.yonedaEquiv_comp, Category.assoc, pullback.lift_snd]
      exact component_fst_comp _ k

/-- **Base changes of an isofibration along naturally equivalent maps are equivalent** over their
common source, by a map whose first component is joined to the given one over the transformation
by a transformation with invertible components. -/
theorem exists_isEquivalenceOver_pullback [Quasicategory R] (hr : InfinityCat.IsIsofibration r) (v : R ⊗ Δ[1] ⟶ K)
    (v₀ : ι₀ ≫ v = g₀) (v₁ : ι₁ ≫ v = g₁) (hv : IsInvertibleTransformation v) :
    ∃ e : pullback r g₀ ⟶ pullback r g₁,
      IsEquivalenceOver (pullback.snd r g₀) (pullback.snd r g₁) e ∧
        ∃ H : (pullback r g₀ : SSet.{u}) ⊗ Δ[1] ⟶ A, ι₀ ≫ H = pullback.fst r g₀ ∧
          ι₁ ≫ H = e ≫ pullback.fst r g₁ ∧ H ≫ r = pullback.snd r g₀ ▷ Δ[1] ≫ v ∧
            IsInvertibleTransformation H := by
  have := hr.2.1
  have : InnerFibration (pullback.snd r g₁) :=
    ⟨MorphismProperty.of_isPullback (IsPullback.of_hasPullback r g₁) hr.2.2.1.mem⟩
  have := quasicategory_of_innerFibration (pullback.snd r g₁)
  obtain ⟨v', v'₀, v'₁, hl, hv'⟩ := MapEdge.exists_cls_comp_eq_id v v₀ v₁ hv
  obtain ⟨w, w₀, w₁, hw, -⟩ := MapEdge.exists_cls_comp_eq_id v' v'₀ v'₁ hv'
  have hvv' : MapEdge.cls v v₀ v₁ ≫ MapEdge.cls v' v'₀ v'₁ =
      MapEdge.cls (fst R Δ[1] ≫ g₀) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) := by
    rw [MapEdge.cls_fst]
    calc MapEdge.cls v v₀ v₁ ≫ MapEdge.cls v' v'₀ v'₁
        = (MapEdge.cls w w₀ w₁ ≫ MapEdge.cls v' v'₀ v'₁) ≫
            MapEdge.cls v v₀ v₁ ≫ MapEdge.cls v' v'₀ v'₁ := by rw [hw, Category.id_comp]
      _ = 𝟙 _ := by rw [Category.assoc, reassoc_of% hl, hw]
  have hv'v : MapEdge.cls v' v'₀ v'₁ ≫ MapEdge.cls v v₀ v₁ =
      MapEdge.cls (fst R Δ[1] ≫ g₁) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) := by
    rw [hl, MapEdge.cls_fst]
  obtain ⟨σ, s₂, s₀, s₁⟩ := (MapEdge.cls_comp_cls_iff v v' _ v₀ v₁ v'₀ v'₁ _ _).1 hvv'
  obtain ⟨τ, t₂, t₀, t₁⟩ := (MapEdge.cls_comp_cls_iff v' v _ v'₀ v'₁ v₀ v₁ _ _).1 hv'v
  obtain ⟨e, H, he, hH₀, hH₁, hHr, hH⟩ := exists_pullback_transport hr v v₀ v₁ hv
  obtain ⟨e', H', he', hH'₀, hH'₁, hH'r, hH'⟩ := exists_pullback_transport hr v' v'₀ v'₁ hv'
  have h₁ := pullback_transport_comp hr s₂ s₀ s₁ he hH₀ hH₁ hHr hH he' hH'₀ hH'₁ hH'r hH'
  have h₂ := pullback_transport_comp hr t₂ t₀ t₁ he' hH'₀ hH'₁ hH'r hH' he hH₀ hH₁ hHr hH
  exact ⟨e, ⟨he, e', he', h₁, LanglandsSpectral.areNaturallyEquivalentOver_symm h₂⟩,
    H, hH₀, hH₁, hHr, hH⟩

end LanglandsTheory

/-
Neat immersions and coherent framings along covers of flow categories.
-/
import Canon.Lemmas.StatementNotions.FlowCategory.Compact
import Canon.Lemmas.StatementNotions.KhovanovFlow.PermutohedronFaces
import Canon.Published3.Khovanov.FlowCover
import Canon.Published3.Khovanov.FlowImmersion
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Convex.PathConnected

/-!
# Pulling back along a cover

A cover of flow categories maps every permutohedron smoothly to one permutohedron.  So a neat
immersion of the flow category below gives one of the flow category above, and a coherent framing
gives a coherent framing.

* `Published3.IsFlowCover.isNeatImmersion`: the pull-back of a neat immersion.
* `Published3.IsFlowCover.isCoherentFraming`: the pull-back of a coherent framing.
-/

universe u v

open CategoryTheory StatementNotions StatementNotions.FlowCategory
open scoped ContDiff

namespace Published3.IsFlowCover

variable {m n : ℕ}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube m)) Burnside.FiniteSet.{u}}
  {G : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{v}}
  {𝓕 : FlowCategory F ⥤ FlowCategory G}

/-- A cover maps each permutohedron to a single permutohedron. -/
theorem exists_sheet (h : IsFlowCover 𝓕) {x y : FlowCategory F} (s : x.Sheet y) :
    ∃ s' : (𝓕.obj x).Sheet (𝓕.obj y), ∀ p : permutohedron (dropped x.vertex y.vertex),
      (𝓕.map (show x ⟶ y from (s, p))).1 = s' := by
  have hP : PreconnectedSpace (permutohedron (dropped x.vertex y.vertex)) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_permutohedron _).isPreconnected
  have hc : Continuous fun p : permutohedron (dropped x.vertex y.vertex) =>
      (𝓕.map (show x ⟶ y from (s, p))).1 :=
    continuous_fst.comp ((h.2 x y).1.continuous.comp (Continuous.prodMk_right s))
  exact ⟨_, fun p => PreconnectedSpace.constant hP hc
    (y := ⟨_, KhovanovFlow.faceCenter_mem (Finset.empty_subset _)⟩)⟩

/-- On each permutohedron a cover is a smooth map to a permutohedron, with isomorphisms of the
tangent spaces as its derivatives. -/
theorem exists_smooth (h : IsFlowCover 𝓕) {x y : FlowCategory F} (s : x.Sheet y) :
    ∃ (s' : (𝓕.obj x).Sheet (𝓕.obj y)) (U : Set (Fin m → ℝ)) (v : (Fin m → ℝ) → Fin n → ℝ),
      IsOpen U ∧ ContDiffOn ℝ ∞ v U ∧ ∀ p : permutohedron (dropped x.vertex y.vertex), p.1 ∈ U ∧
        (∃ hv : v p ∈ permutohedron (dropped (𝓕.obj x).vertex (𝓕.obj y).vertex),
          𝓕.map (show x ⟶ y from (s, p)) = (show 𝓕.obj x ⟶ 𝓕.obj y from (s', ⟨v p, hv⟩))) ∧
        Set.BijOn (fderiv ℝ v p) (vectorSpan ℝ (permutohedron (dropped x.vertex y.vertex)))
          (vectorSpan ℝ (permutohedron (dropped (𝓕.obj x).vertex (𝓕.obj y).vertex))) := by
  obtain ⟨s', hs'⟩ := h.exists_sheet s
  obtain ⟨U, v, hU, hv, hp⟩ := (h.2 x y).2.2 s
  refine ⟨s', U, v, hU, hv, fun p => ⟨(hp p).1, ?_, (hp p).2.2⟩⟩
  have e := (hp p).2.1
  exact ⟨e ▸ (𝓕.map (show x ⟶ y from (s, p))).2.2, Prod.ext (hs' p) (Subtype.ext e.symm)⟩

variable {N b : ℕ} {d : Fin N → ℕ} {ι : PointMap G d} {φ : FrameMap G d}

/-- A cover preserves the levels. -/
theorem level_obj (h : IsFlowCover 𝓕) (x : FlowCategory F) : (𝓕.obj x).level b = x.level b :=
  congrArg (b + ·) (h.1 x)

/-- **The pull-back of a neat immersion** along a cover is a neat immersion. -/
theorem isNeatImmersion (h : IsFlowCover 𝓕) (hι : IsNeatImmersion b ι) :
    IsNeatImmersion b fun _ _ f => ι (𝓕.map f) where
  mem_flowQuadrant x y f := by
    simpa only [h.level_obj] using hι.mem_flowQuadrant (𝓕.map f)
  map_comp _ _ _ f g := (congrArg _ (𝓕.map_comp f g)).trans (hι.map_comp _ _)
  eq_zero_iff x y f i hy hx := by
    refine (hι.eq_zero_iff (𝓕.map f) i (by rwa [h.level_obj]) (by rwa [h.level_obj])).trans ⟨?_, ?_⟩
    · rintro ⟨z', g, g', hz, e⟩
      obtain ⟨z, k, l, hw, e'⟩ := (h.2 x y).2.1 f g g' e
      exact ⟨z, k, l, (congrArg (b + ·) hw).trans hz, e'⟩
    · rintro ⟨z, g, g', hz, rfl⟩
      exact ⟨𝓕.obj z, 𝓕.map g, 𝓕.map g', (h.level_obj z).trans hz, (𝓕.map_comp g g').symm⟩
  exists_contDiffOn x y s := by
    obtain ⟨s', U, v, hU, hv, hp⟩ := h.exists_smooth s
    obtain ⟨U', v', hU', hv', hp'⟩ := hι.exists_contDiffOn s'
    refine ⟨U ∩ v ⁻¹' U', v' ∘ v, hv.continuousOn.isOpen_inter_preimage hU hU',
      hv'.comp (hv.mono Set.inter_subset_left) Set.inter_subset_right, fun p => ?_⟩
    obtain ⟨hpU, ⟨hvp, e⟩, hb⟩ := hp p
    obtain ⟨h1, h2, h3, h4⟩ := hp' ⟨v p, hvp⟩
    have hd : fderiv ℝ (v' ∘ v) p = (fderiv ℝ v' (v p)).comp (fderiv ℝ v p) :=
      fderiv_comp _ ((hv'.contDiffAt (hU'.mem_nhds h1)).differentiableAt (by simp))
        ((hv.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp))
    refine ⟨⟨hpU, h1⟩, h2.trans (congrArg (@ι _ _) e.symm), fun τ hτ h0 => ?_,
      fun i hy hx h0 => ?_⟩
    · rw [hd] at h0
      exact hb.injOn hτ (zero_mem _) ((h3 _ (hb.mapsTo hτ) h0).trans (map_zero _).symm)
    · obtain ⟨τ', hτ', e'⟩ := h4 i (by rwa [h.level_obj]) (by rwa [h.level_obj]) h0
      obtain ⟨τ, hτ, rfl⟩ := hb.surjOn hτ'
      exact ⟨τ, hτ, by rw [hd]; exact e'⟩

/-- **The pull-back of a coherent framing** along a cover is a coherent framing. -/
theorem isCoherentFraming (h : IsFlowCover 𝓕) (hφ : IsCoherentFraming b ι φ) :
    IsCoherentFraming b (fun _ _ f => ι (𝓕.map f)) fun _ _ f => φ (𝓕.map f) where
  isBetween x y f := by simpa only [h.level_obj] using hφ.isBetween (𝓕.map f)
  eq_zero x y f := by simpa only [h.level_obj] using hφ.eq_zero (𝓕.map f)
  map_comp _ _ _ f g := (congrArg _ (𝓕.map_comp f g)).trans (hφ.map_comp _ _)
  exists_contDiffOn x y s := by
    obtain ⟨s', U, v, hU, hv, hp⟩ := h.exists_smooth s
    obtain ⟨U', v', w', hU', hv', hw', hp'⟩ := hφ.exists_contDiffOn s'
    have hv0 := hv.mono (Set.inter_subset_left (t := v ⁻¹' U'))
    refine ⟨U ∩ v ⁻¹' U', v' ∘ v, fun k => w' k ∘ v, hv.continuousOn.isOpen_inter_preimage hU hU',
      hv'.comp hv0 Set.inter_subset_right, fun k => (hw' k).comp hv0 Set.inter_subset_right,
      fun p => ?_⟩
    obtain ⟨hpU, ⟨hvp, e⟩, hb⟩ := hp p
    obtain ⟨h1, h2, h3, h4⟩ := hp' ⟨v p, hvp⟩
    have hd : fderiv ℝ (v' ∘ v) p = (fderiv ℝ v' (v p)).comp (fderiv ℝ v p) :=
      fderiv_comp _ ((hv'.contDiffAt (hU'.mem_nhds h1)).differentiableAt (by simp))
        ((hv.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp))
    refine ⟨⟨hpU, h1⟩, h2.trans (congrArg (@ι _ _) e.symm), fun k =>
      (h3 k).trans (congrFun (congrArg (@φ _ _) e.symm) k), ?_⟩
    have hV : (vectorSpan ℝ (permutohedron (dropped x.vertex y.vertex))).map
        (fderiv ℝ (v' ∘ v) p).toLinearMap =
          (vectorSpan ℝ (permutohedron (dropped (𝓕.obj x).vertex (𝓕.obj y).vertex))).map
            (fderiv ℝ v' (v p)).toLinearMap := by
      rw [hd, ← show (vectorSpan ℝ (permutohedron (dropped x.vertex y.vertex))).map
        (fderiv ℝ v p).toLinearMap = _ from SetLike.coe_injective hb.image_eq]
      exact Submodule.map_comp _ _ _
    rw [hV]
    rwa [h.level_obj, h.level_obj] at h4

end Published3.IsFlowCover

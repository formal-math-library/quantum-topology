/-
Test points that no automorphism fixes.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.Atlas
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Stabilisation

/-!
# Test points that no automorphism fixes

Two holomorphic maps that are different near a point are different at all other points near it.  A
stable curve has finitely many automorphisms, so a general point of a component is fixed only by
those that are the identity on this component.

## Main results

* `GromovWitten.exists_generic_testPoint`.
-/

open Set Metric Filter Topology StableMappingClass.Moduli RiemannSurface
open scoped Manifold

noncomputable section

namespace GromovWitten

/-- Two holomorphic maps agree near a point, or they differ at all other points near it. -/
theorem eventuallyEq_or_eventually_ne {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {f g : X → Y}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) (x : X) :
    f =ᶠ[𝓝 x] g ∨ ∀ᶠ y in 𝓝[≠] x, f y ≠ g y := by
  by_cases h : f x = g x
  · set c := chartAt ℂ x
    set d := chartAt ℂ (f x)
    have hx : x ∈ c.source := mem_chart_source ℂ x
    have hc : ∀ᶠ y in 𝓝 x, y ∈ c.source := c.open_source.mem_nhds hx
    have hs : ∀ k : X → Y, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k → k x = f x → ∀ᶠ y in 𝓝 x, k y ∈ d.source :=
      fun k hk hkx => hk.continuous.continuousAt.eventually_mem
        (d.open_source.mem_nhds (hkx ▸ mem_chart_source ℂ (f x)))
    have han : ∀ k : X → Y, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k → k x = f x →
        AnalyticAt ℂ (d ∘ k ∘ c.symm) (c x) := fun k hk hkx => by
      refine Complex.analyticAt_iff_eventually_differentiableAt.2 ?_
      filter_upwards [c.open_target.mem_nhds (c.map_source hx),
        (c.tendsto_symm hx).eventually (hs k hk hkx)] with z hz hz'
      exact mdifferentiableAt_iff_differentiableAt.1
        (((mdifferentiableAt_atlas (chart_mem_atlas ℂ _) hz').comp (c.symm z) (hk _)).comp z
          (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ x) hz))
    refine ((han f hf rfl).eventually_eq_or_eventually_ne (han g hg h.symm)).imp (fun h' => ?_)
      fun h' => ?_
    · filter_upwards [hc, hs f hf rfl, hs g hg h.symm,
        (c.continuousAt hx).eventually h'] with y hy hfy hgy he
      simp only [Function.comp_apply, c.left_inv hy] at he
      exact d.injOn hfy hgy he
    · have ht : Tendsto c (𝓝[≠] x) (𝓝[≠] (c x)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((c.continuousAt hx).mono_left nhdsWithin_le_nhds) (by
            filter_upwards [nhdsWithin_le_nhds hc, self_mem_nhdsWithin] with y hy hne he
            exact hne (c.injOn hy hx he))
      filter_upwards [nhdsWithin_le_nhds hc, ht.eventually h'] with y hy hne he
      exact hne (by simp only [Function.comp_apply, c.left_inv hy, he])
  · exact .inr (nhdsWithin_le_nhds
      ((isClosed_eq hf.continuous hg.continuous).isOpen_compl.mem_nhds h))

variable {g n : ℕ}

/-- The curve at the centre of a model family is the given one, by an isomorphism which is the
identity at the test points. -/
theorem exists_iso_corePoint {C : StableNodalCurve g n} (F : CoverDiscs C)
    (hN : ∃ f P r, F.Normalises f P r) : ∃ e, IsNodalIso C (F.curveFamily hN 0) e ∧
      ∀ x ∈ F.testSet (3 / 2),
        e.toEquiv x = F.corePoint (F.familyParam 0) (F.norm_familyParam_lt 0) x := by
  obtain ⟨H, -, hH, -, hzero⟩ := F.exists_limitMap_testSet
  obtain ⟨e, hiso, he⟩ := F.exists_iso_curveFamily_zero hN
  exact ⟨e, hiso, fun x hx => by rw [← he H (congrFun hzero), hH _ _ x hx]⟩

/-- **Test points that no automorphism fixes.**  On the component of each marked point of the
stabilisation of a curve there is a test point, off any finite set, that is fixed only by the
automorphisms which are the identity near the marked point. -/
theorem exists_generic_testPoint {C' : StableNodalCurve g (n + 1)} (F : CoverDiscs C')
    (hN : ∃ f P r, F.Normalises f P r) (hg : 2 < 2 * g + n) {C : StableNodalCurve g n}
    {j : C.carrier → (F.curveFamily hN 0).carrier}
    (hj : IsStabilisationMap (F.curveFamily hN 0) C j) (i : Fin n) {Z : Set C.carrier}
    (hZ : Z.Finite) :
    ∃ x ∈ F.testSet (3 / 2), ∃ u : C.carrier, u ∉ Z ∧
      j u = F.corePoint (F.familyParam 0) (F.norm_familyParam_lt 0) x ∧
        ∀ γ, IsNodalIso C C γ → γ.toEquiv u = u → ∀ᶠ y in 𝓝 (C.mark i), γ.toEquiv y = y := by
  have := C.compactSpace
  have := ChartedSpace.locallyConnectedSpace ℂ C.carrier
  obtain ⟨e, -, he⟩ := exists_iso_corePoint F hN
  have hcl : IsClosed (range j) := (isCompact_range hj.2.1.continuous).isClosed
  -- a test point on the component of the marked point
  obtain ⟨x, hxT, hx⟩ := F.nonempty_testSet_inter (ρ := 3 / 2) (by norm_num)
    (e.toEquiv.symm (j (C.mark i)))
  obtain ⟨w, hw, hjw⟩ : e.toEquiv x ∈ j '' connectedComponent (C.mark i) := by
    rw [image_connectedComponent_eq hj.2.1 hcl, ← e.toEquiv.apply_symm_apply (j (C.mark i))]
    exact (biholHomeomorph e).continuous.image_connectedComponent_subset _ (mem_image_of_mem _ hx)
  have hT : ∀ᶠ u in 𝓝 w, e.toEquiv.symm (j u) ∈ F.testSet (3 / 2) := by
    refine ((biholHomeomorph e).symm.continuous.comp hj.2.1.continuous).continuousAt.eventually_mem
      ((F.isOpen_testSet (by norm_num)).mem_nhds ?_)
    change e.toEquiv.symm (j w) ∈ _
    rwa [hjw, Equiv.symm_apply_apply]
  have hfin : Finite (automorphisms C) := by
    obtain ⟨F, f, P, r, hF, hf0, hmany⟩ := exists_coverDiscs C
      (2 * Module.finrank ℂ (holomorphicOneForms C.carrier) + 1 + 2 * C.nodes)
    exact (hF.exists_isSliceData hf0 hg hmany).1
  -- an automorphism is the identity near `w`, or it fixes no other point near `w`
  have hall : ∀ᶠ u in 𝓝[≠] w, ∀ γ : automorphisms C, γ.1 u = u → γ.1 =ᶠ[𝓝 w] id := by
    refine eventually_all.2 ?_
    rintro ⟨_, φ, -, rfl⟩
    rcases eventuallyEq_or_eventually_ne φ.mdifferentiable_toFun mdifferentiable_id w with h | h
    · exact .of_forall fun _ _ => h
    · exact h.mono fun u hu hu' => (hu hu').elim
  have hZw : ∀ᶠ u in 𝓝[≠] w, u ∉ Z := by
    filter_upwards [nhdsWithin_le_nhds ((hZ.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
      (show w ∉ Z \ {w} from fun h => h.2 rfl)), self_mem_nhdsWithin] with u hu hne huZ
    exact hu ⟨huZ, hne⟩
  have hne : (𝓝[≠] w).NeBot := by
    have hw := mem_chart_source ℂ w
    refine (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (a := w) (s := {w}ᶜ)
      (chartAt ℂ w).symm (((chartAt ℂ w).tendsto_symm hw).mono_left
        (nhdsWithin_le_nhds (s := {chartAt ℂ w w}ᶜ))) ?_).neBot
    filter_upwards [nhdsWithin_le_nhds ((chartAt ℂ w).open_target.mem_nhds
      ((chartAt ℂ w).map_source hw)), self_mem_nhdsWithin] with z hz hne h
    exact hne ((chartAt ℂ w).right_inv hz ▸ congrArg _ h)
  obtain ⟨u, hu, huT, huZ⟩ := (hall.and ((hT.filter_mono nhdsWithin_le_nhds).and hZw)).exists
  refine ⟨_, huT, u, huZ, ?_, fun γ hγ hγu => ?_⟩
  · rw [← he _ huT, Equiv.apply_symm_apply]
  · have h := hu ⟨γ.toEquiv, γ, hγ, rfl⟩ hγu
    filter_upwards [(isOpen_connectedComponent (α := C.carrier)).mem_nhds
      (mem_connectedComponent (x := C.mark i))] with y hy
    refine apply_eq_of_eventuallyEq γ.mdifferentiable_toFun mdifferentiable_id h ?_
    rwa [← connectedComponent_eq hw]

end GromovWitten

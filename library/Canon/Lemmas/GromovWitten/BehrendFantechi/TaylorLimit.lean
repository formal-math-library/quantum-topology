/-
Expansions of converging differentials over converging stable maps.
-/
import Canon.Lemmas.GromovWitten.BehrendFantechi.FibreResidues
import Canon.Lemmas.GromovWitten.VirtualClass.ConvergingMaps
import Canon.Lemmas.GromovWitten.VirtualClass.FibreCurveVector

/-!
# Expansions over converging stable maps

Let the domains of stable maps converge in one space, marked by the fibres over three points.  When
differentials with values in the pull backs of `O(1)` converge, so do their coefficients in a
function on the space that is a coordinate of the domains.

## Main results

* `GromovWitten.FixedMaps.StableMap.tendsto_taylorResidue`
-/

open Filter Set Topology RiemannSurface StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace

noncomputable section

namespace GromovWitten.FixedMaps.StableMap

variable {g n d : ℕ} {f : StableMap g n d} {F : ℕ → StableMap g n d} {q : Fin 3 → OnePoint ℂ}
  {x : Fin (3 * d) → f.curve.carrier} {X : ∀ k, Fin (3 * d) → (F k).curve.carrier}
  {i : ∀ k, f.curve.carrier → (F k).curve.carrier} {E : Type*} [TopologicalSpace E]
  {j₀ : f.curve.carrier → E} {j : ∀ k, (F k).curve.carrier → E} {y : f.curve.carrier} {b : Bool}

/-- Near a smooth point with a frame the images of the points are smooth and have the frame. -/
theorem eventually_notMem_branches (hd : 0 < d) (h : f.NumbersFibres q x)
    (H : ∀ k, (F k).NumbersFibres q (X k)) (L : IsNearLimit h.curve (fun k => (H k).curve) i)
    (hy : y ∉ range (specialPoint h.curve)) (hb : f.toFun y ≠ framePole b) :
    ∀ᶠ p in atTop ×ˢ 𝓝 y, i p.1 p.2 ∉ branches (F p.1).curve.node ∧
      (F p.1).toFun (i p.1 p.2) ≠ framePole b := by
  have := f.curve.compactSpace
  have : SecondCountableTopology f.curve.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact ℂ f.curve.carrier
  have := ChartedSpace.locallyCompactSpace ℂ f.curve.carrier
  have h1 : Tendsto (fun p : ℕ × f.curve.carrier => (F p.1).toFun (i p.1 p.2)) (atTop ×ˢ 𝓝 y)
      (𝓝 (f.toFun y)) :=
    tendsto_prod_nhds_of_forall_tendsto (F := fun k v => (F k).toFun (i k v)) fun v hv =>
      h.isFibreMap.tendsto_apply (fun k => (H k).isFibreMap) h.injective_value hd L
        (range_specialPoint h.curve ▸ hy) fun V hV =>
          (hv.eventually hV).mono fun k hk => mem_image_of_mem _ hk
  obtain ⟨K, hK, hKy, hKc⟩ := local_compact_nhds
    ((finite_range (specialPoint h.curve)).isClosed.isOpen_compl.mem_nhds hy)
  refine Eventually.and ?_ (h1.eventually_ne hb)
  filter_upwards [((L.isCurveLimit.eventually_injOn K hKc
    (disjoint_left.2 fun v hv => hKy hv)).prod_mk hK)] with p ⟨hp, hpK⟩ hpb
  obtain ⟨k, hk⟩ | ⟨k, hk⟩ := hpb
  exacts [(hp.2 k).1 ⟨_, hpK, hk.symm⟩, (hp.2 k).2 ⟨_, hpK, hk.symm⟩]

/-- **Expansions of converging differentials converge** in a function on the space of the domains
that is a coordinate. -/
theorem tendsto_taylorResidue (hd : 0 < d) (h : f.NumbersFibres q x)
    (H : ∀ k, (F k).NumbersFibres q (X k)) (L : IsNearLimit h.curve (fun k => (H k).curve) i)
    (hj₀ : Continuous j₀) (hj : ∀ k, Continuous (j k))
    (hi : ∀ y ∉ range (specialPoint h.curve), TendsToInclusion atTop j₀ j i y)
    (hy : y ∉ range (specialPoint h.curve)) (hb : f.toFun y ≠ framePole b) {O : Set E}
    (hO : IsOpen O) (hyO : j₀ y ∈ O) {T : E → ℂ} (hT : ContinuousOn T O)
    (hT₀ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun v => T (j₀ v)) (j₀ ⁻¹' O))
    (hTj : ∀ k, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun v => T (j k v)) (j k ⁻¹' O))
    (hd' : deriv ((T ∘ j₀) ∘ (chartAt ℂ y).symm) (chartAt ℂ y y) ≠ 0)
    {θ : ∀ k, lineForms (F k).curve.node (F k).toFun 1}
    {θ₀ : lineForms f.curve.node f.toFun 1}
    (hθ : TendsToForm atTop i (range (specialPoint h.curve) ∪ f.toFun ⁻¹' {framePole b})
      (fun k => (θ k).1 b) (θ₀.1 b)) (m : ℕ) :
    Tendsto (fun k => taylorResidue b (T ∘ j k) m (i k y) (θ k)) atTop
      (𝓝 (taylorResidue b (T ∘ j₀) m y θ₀)) := by
  have hs := (finite_range (specialPoint h.curve)).isClosed.isOpen_compl.mem_nhds hy
  have hp := f.mdifferentiable.continuous.continuousAt.eventually_ne hb
  refine tendsto_residueAt hθ (mem_of_superset hs hi) (fun k => (θ k).2.1 b) (θ₀.2.1 b) ?_ ?_ ?_ hd'
    (hO.mem_nhds hyO) (.of_forall fun k v hv => (hTj k v hv).mdifferentiableAt
      ((hO.preimage (hj k)).mem_nhds hv)) ((hi y hy).tendsto.comp
        (tendsto_id.prodMk tendsto_const_nhds)) m
  · filter_upwards [hs, hp] with v h1 h2
    refine ⟨fun h3 => h3.elim (fun h4 => h1 ?_) h2, fun h3 => h3.elim h1 h2⟩
    obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := h4
    exacts [⟨.inl (k, false), rfl⟩, ⟨.inl (k, true), rfl⟩]
  · filter_upwards [eventually_notMem_branches hd h H L hy hb] with p hp
    exact fun h => h.elim hp.1 hp.2
  · filter_upwards [(hO.preimage hj₀).mem_nhds hyO] with v hv
    exact ⟨hT.continuousAt (hO.mem_nhds hv), (hT₀ v hv).mdifferentiableAt
      ((hO.preimage hj₀).mem_nhds hv)⟩

end GromovWitten.FixedMaps.StableMap

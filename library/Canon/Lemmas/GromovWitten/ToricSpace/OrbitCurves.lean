/-
Holomorphic curves in the toric threefold of a triangulation that contain orbits of the torus.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Lemmas.GromovWitten.ToricSpace.Action
import Canon.Lemmas.RiemannSurface.DegreeOne
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Holomorphic curves that contain orbits of the torus

The torus that fixes the volume form of the toric threefold of a triangulation acts on the chart of
a triangle as all triples of numbers of modulus one with the product one. If the image of a compact
Riemann surface in the threefold is invariant, then it lies in the axes of the charts: otherwise
there would be uncountably many open sets, pairwise disjoint, on which one coordinate is constant.

## Main results

* `GromovWitten.ToricTriangulation.exists_chartCharacter_eq`: the action on a chart.
* `GromovWitten.ToricTriangulation.eq_zero_or_eq_zero_of_smul_mem_range`: invariant curves.
-/

open Filter Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace RiemannSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]

/-- A holomorphic function that takes a value at points which accumulate at a point has this value
near the point. -/
theorem eventually_eq_of_frequently {W : Set Y} (hW : IsOpen W) {g : Y → ℂ}
    (hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g W) {a : Y} (ha : a ∈ W) {c : ℂ}
    (h : ∃ᶠ y in 𝓝[≠] a, g y = c) : ∀ᶠ y in 𝓝 a, g y = c := by
  set φ := chartAt ℂ a
  have has : a ∈ φ.source := mem_chart_source ℂ a
  have h1 : AnalyticAt ℂ (g ∘ φ.symm) (φ a) :=
    DegreeOne.analyticAt_comp_symm hW hg a (φ.map_source has) (by rwa [φ.left_inv has])
  have h2 (P : ℂ → Prop) {l : Filter Y} (hl : l ≤ 𝓝 a) (h : ∀ᶠ y in l, P ((g ∘ φ.symm) (φ y))) :
      ∀ᶠ y in l, P (g y) := by
    filter_upwards [h, hl (φ.open_source.mem_nhds has)] with y hy hys
    rwa [Function.comp_apply, φ.left_inv hys] at hy
  rcases h1.eventually_eq_or_eventually_ne (g := fun _ => c) analyticAt_const with h3 | h3
  · exact h2 (· = c) le_rfl ((φ.continuousAt has).eventually h3)
  · refine absurd h (not_frequently.2 (h2 (· ≠ c) nhdsWithin_le_nhds ?_))
    refine (tendsto_nhdsWithin_iff.2 ⟨(φ.continuousAt has).mono_left nhdsWithin_le_nhds,
      ?_⟩).eventually h3
    filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (φ.open_source.mem_nhds has)] with y hy hys h
    exact hy (φ.injOn hys has h)

end RiemannSurface

namespace GromovWitten.ToricTriangulation

variable {X : ToricTriangulation}

/-- The torus that fixes the volume form acts on the chart of a triangle by all triples with the
product one. -/
theorem exists_chartCharacter_eq (σ : Fin X.numTriangles) {c : Fin 3 → Circle} (hc : ∏ i, c i = 1) :
    ∃ s ∈ X.volumeTorus, ∀ i, chartCharacter σ i s = c i := by
  have h (m : ℤ × ℤ → ℤ) : ∏ p : X.Vertex, Function.extend (X.vertex σ) c 1 p.1 ^ m p.1 =
      ∏ j, c j ^ m (X.vertex σ j) := by
    refine (prod_triangle σ (fun p => Function.extend (X.vertex σ) c 1 p ^ m p)
      fun p hp => ?_).trans (by simp only [(X.vertex_injective σ).extend_apply])
    rw [Function.extend_apply' _ _ _ hp, Pi.one_apply, one_zpow]
  refine ⟨fun p => Function.extend (X.vertex σ) c 1 p.1, mem_volumeTorus.2 ?_,
    fun i => (h _).trans ?_⟩
  · simpa using (h fun _ => 1).trans (by simpa using hc)
  · simp [bary_vertex]

/-- If the torus maps the image of a compact Riemann surface into itself, then the image lies in the
axes of the charts. -/
theorem eq_zero_or_eq_zero_of_smul_mem_range {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [RiemannSurface Y] [CompactSpace Y] {f : Y → X.ComplexPoints}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) f)
    (h : ∀ s ∈ X.volumeTorus, ∀ y, s • f y ∈ range f) {y : Y} {σ : Fin X.numTriangles}
    {u : Fin 3 → ℂ} (hy : f y = X.chartMap σ u) {i j : Fin 3} (hij : i ≠ j) :
    u i = 0 ∨ u j = 0 := by
  by_contra! hu
  have hC : Uncountable Circle := Circle.argEquiv.uncountable_iff.2 <| not_countable_iff.1 fun h1 =>
    (Cardinal.Real.Ioc_countable_iff.1 h1.to_set).not_gt (neg_lt_self Real.pi_pos)
  obtain ⟨m, hmi, hmj⟩ := (by decide : ∀ i j : Fin 3, ∃ m, m ≠ i ∧ m ≠ j) i j
  set c : Circle → Circle → Fin 3 → Circle := fun a b =>
    Pi.mulSingle i a * Pi.mulSingle j b * Pi.mulSingle m (a * b)⁻¹ with hc
  have hc1 (a b : Circle) : ∏ l, c a b l = 1 := by simp [hc, Finset.prod_mul_distrib]
  set k : Circle → Circle → X.ComplexPoints := fun a b => X.chartMap σ fun l => c a b l * u l
  have hk (a b : Circle) : k a b ∈ range f := by
    obtain ⟨s, hs, h1⟩ := exists_chartCharacter_eq σ (hc1 a b)
    have h2 := h s hs y
    rw [hy, smul_chartMap] at h2
    simpa only [h1] using h2
  have hki (a b : Circle) : chart σ (k a b) i = a * u i := by simp [k, hc, hij, hmi.symm]
  have hkj (a b : Circle) : chart σ (k a b) j = b * u j := by simp [k, hc, hij.symm, hmj.symm]
  have hkσ (a b : Circle) : k a b ∈ X.piece (range (X.vertex σ)) := by
    rw [← range_chartMap]
    exact mem_range_self _
  have hf1 := hf.continuous
  have hW : IsOpen (f ⁻¹' X.piece (range (X.vertex σ))) := (isOpen_piece _).preimage hf1
  have hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun z => chart σ (f z) i)
      (f ⁻¹' X.piece (range (X.vertex σ))) := fun z hz =>
    (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).mdifferentiableAt).comp z
      ((mdifferentiableAt_chart hz).comp z (hf z))).mdifferentiableWithinAt
  set S : Circle → Set Y := fun a =>
    {z | f z ∈ X.piece (range (X.vertex σ)) ∧ chart σ (f z) i = a * u i}
  have hS (a : Circle) : (interior (S a)).Nonempty := by
    have h1 : IsCompact (f ⁻¹' range (k a)) := by
      refine (IsClosed.preimage hf1 (isCompact_range ?_).isClosed).isCompact
      refine (isOpenEmbedding_chartMap σ).continuous.comp (continuous_pi fun l => ?_)
      simp only [hc, Pi.mul_apply, Pi.mulSingle_apply]
      split_ifs <;> fun_prop
    have h2 : (f ⁻¹' range (k a)).Infinite := by
      refine .of_image f ?_
      rw [image_preimage_eq_of_subset (range_subset_iff.2 (hk a))]
      refine infinite_range_of_injective fun b b' hb => ?_
      have h3 := hkj a b
      rw [hb, hkj] at h3
      exact (Circle.ext (mul_right_cancel₀ hu.2 h3)).symm
    obtain ⟨z, ⟨b, hb⟩, hz⟩ := h2.exists_accPt_of_subset_isCompact h1 subset_rfl
    have hzσ : f z ∈ X.piece (range (X.vertex σ)) := hb ▸ hkσ a b
    refine ⟨z, mem_interior_iff_mem_nhds.2 ?_⟩
    filter_upwards [hW.mem_nhds hzσ, RiemannSurface.eventually_eq_of_frequently hW hg hzσ
      ((accPt_iff_frequently_nhdsNE.1 hz).mono fun w ⟨b, hb⟩ => hb ▸ hki a b)] with w h3 h4
    exact ⟨h3, h4⟩
  have : SecondCountableTopology Y := ChartedSpace.secondCountable_of_sigmaCompact ℂ Y
  refine not_countable_univ (PairwiseDisjoint.countable_of_nonempty_interior (s := S)
    (fun a _ b _ hab => ?_) fun a _ => hS a)
  exact disjoint_left.2 fun z ha hb =>
    hab (Circle.ext (mul_right_cancel₀ hu.1 (ha.2.symm.trans hb.2)))

end GromovWitten.ToricTriangulation

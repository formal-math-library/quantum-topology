/-
Holomorphic maps to the sphere as meromorphic functions.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.StableMap
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.DivisorDegree
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Infinitesimal

/-!
# The coordinate of a map to the sphere

A holomorphic map of a Riemann surface to the sphere is a meromorphic function, with poles where the
map is `∞`, unless it is constant.

## Main definitions

* `GromovWitten.FixedMaps.coordinate`: the coordinate `z` of the sphere.

## Main results

* `GromovWitten.FixedMaps.order_coordinate`, `GromovWitten.FixedMaps.order_coordinate_ne_zero_iff`:
  the poles and the zeros.
* `GromovWitten.FixedMaps.order_eq_top_of_sum_pos`: a function with more zeros than poles is zero.
-/

open Filter Function Set OnePoint StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold Topology

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

/-- The coordinate `z` of a point of the sphere, with the value `0` at `∞`. -/
def coordinate (q : OnePoint ℂ) : ℂ :=
  q.elim 0 id

@[simp]
theorem coordinate_coe (z : ℂ) : coordinate z = z :=
  rfl

@[simp]
theorem coordinate_infty : coordinate ∞ = 0 :=
  rfl

theorem coe_coordinate {q : OnePoint ℂ} (h : q ≠ ∞) : (coordinate q : OnePoint ℂ) = q := by
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h
  rfl

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
  {f : Y → OnePoint ℂ}

omit [RiemannSurface Y] in
/-- The coordinate of a holomorphic map to the sphere is holomorphic where it is not `∞`. -/
theorem mdifferentiableAt_coordinate {y : Y} (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y)
    (hy : f y ≠ ∞) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun x => coordinate (f x)) y := by
  have h : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) chartZero (f y) :=
    mdifferentiableAt_atlas chartZero_mem_atlas
      (by rw [chartZero_source]; exact OnePoint.ne_infty_iff_exists.1 hy)
  refine (h.comp y hf).congr_of_eventuallyEq ?_
  filter_upwards [hf.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hy)] with x hx
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hx
  simp only [comp_apply, ← hz, coordinate_coe, chartZero_coe]

/-- The coordinate of a holomorphic map to the sphere is meromorphic, with poles at `∞` where the
map is not constant. -/
theorem order_coordinate (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (y : Y) :
    RiemannSurface.MeromorphicAt (fun x => coordinate (f x)) y ∧ (f y = ∞ →
      RiemannSurface.order (fun x => coordinate (f x)) y ≠ ⊤ →
        RiemannSurface.order (fun x => coordinate (f x)) y < 0) := by
  by_cases hy : f y = ∞
  · set φ := chartAt ℂ y
    set H : Y → ℂ := fun x => chartInfty (f x)
    have hs : ∀ᶠ x in 𝓝 y, f x ∈ chartInfty.source :=
      (hf y).continuousAt.preimage_mem_nhds (chartInfty.open_source.mem_nhds (by
        rw [hy, chartInfty_source, mem_preimage, sphereInv_infty]; exact mem_range_self 0))
    have hH : AnalyticAt ℂ (H ∘ φ.symm) (φ y) := analyticAt_chart (mem_chart_source ℂ y) <|
      hs.mono fun x hx => (mdifferentiableAt_atlas chartInfty_mem_atlas hx).comp x (hf x)
    have h0 : (H ∘ φ.symm) (φ y) = 0 := by
      simp only [H, comp_apply, φ, (chartAt ℂ y).left_inv (mem_chart_source ℂ y), hy,
        chartInfty_apply, sphereInv_infty, chartZero_coe]
    have heq : (fun x => coordinate (f x)) ∘ φ.symm =ᶠ[𝓝 (φ y)] (H ∘ φ.symm)⁻¹ := by
      have hc := (chartAt ℂ y).continuousAt_symm (mem_chart_target ℂ y)
      rw [ContinuousAt, (chartAt ℂ y).left_inv (mem_chart_source ℂ y)] at hc
      filter_upwards [hc.eventually hs] with w hw
      simp only [comp_apply, Pi.inv_apply, H]
      generalize f ((chartAt ℂ y).symm w) = q at hw ⊢
      induction q using OnePoint.rec with
      | infty => simp [chartInfty_apply]
      | coe z =>
        rw [chartInfty_source, mem_preimage] at hw
        rw [coordinate_coe, chartInfty_apply, (chartZero_sphereInv hw).2, inv_inv]
    refine ⟨hH.meromorphicAt.inv.congr (heq.symm.filter_mono nhdsWithin_le_nhds), fun _ ht => ?_⟩
    have ho : RiemannSurface.order (fun x => coordinate (f x)) y =
        -meromorphicOrderAt (H ∘ φ.symm) (φ y) :=
      (meromorphicOrderAt_congr (heq.filter_mono nhdsWithin_le_nhds)).trans meromorphicOrderAt_inv
    rw [ho] at ht ⊢
    rw [hH.meromorphicOrderAt_eq] at ht ⊢
    have h1 := (analyticOrderAt_ne_zero.2 ⟨hH, h0⟩)
    generalize analyticOrderAt (H ∘ φ.symm) (φ y) = k at h1 ht ⊢
    cases k with
    | top => exact absurd rfl ht
    | coe k =>
      have hk : 0 < k := Nat.pos_of_ne_zero fun h => h1 (by simp [h])
      simp only [ENat.map_natCast]
      exact_mod_cast (by omega : -(k : ℤ) < 0)
  · exact ⟨(analyticAt_chart (mem_chart_source ℂ y) <| eventually_of_mem
      ((hf y).continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hy)) fun x hx =>
        mdifferentiableAt_coordinate (hf x) hx).meromorphicAt, fun h => absurd h hy⟩

/-- The coordinate vanishes exactly at the zeros and poles. -/
theorem order_coordinate_ne_zero_iff (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) {y : Y}
    (ht : RiemannSurface.order (fun x => coordinate (f x)) y ≠ ⊤) :
    RiemannSurface.order (fun x => coordinate (f x)) y ≠ 0 ↔ coordinate (f y) = 0 := by
  by_cases hy : f y = ∞
  · exact iff_of_true ((order_coordinate hf y).2 hy ht).ne (by rw [hy, coordinate_infty])
  · have ha : AnalyticAt ℂ ((fun x => coordinate (f x)) ∘ (chartAt ℂ y).symm) (chartAt ℂ y y) :=
      analyticAt_chart (mem_chart_source ℂ y) <| eventually_of_mem
        ((hf y).continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hy)) fun x hx =>
          mdifferentiableAt_coordinate (hf x) hx
    have h0 : ((fun x => coordinate (f x)) ∘ (chartAt ℂ y).symm) (chartAt ℂ y y) =
        coordinate (f y) := by
      simp only [comp_apply, (chartAt ℂ y).left_inv (mem_chart_source ℂ y)]
    rw [← h0, RiemannSurface.order, ha.meromorphicOrderAt_eq, ← not_iff_not, not_not, ← ne_eq,
      ← ha.analyticOrderAt_eq_zero]
    generalize analyticOrderAt ((fun x => coordinate (f x)) ∘ (chartAt ℂ y).symm)
      (chartAt ℂ y y) = k
    cases k with
    | top => simp
    | coe k => simp

/-- The coordinate of a map that is not constant is not constant near any point. -/
theorem order_coordinate_ne_top [PreconnectedSpace Y] (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hne : ∃ x y, f x ≠ f y) (y : Y) :
    RiemannSurface.order (fun x => coordinate (f x)) y ≠ ⊤ := fun hy => by
  have htop := (isClopen_setOf_order_eq_top fun x _ => (order_coordinate hf x).1).eq_univ ⟨y, hy⟩
  have hval : ∀ x, f x ∈ ({((0 : ℂ) : OnePoint ℂ), ∞} : Set (OnePoint ℂ)) := fun x => by
    have hx : RiemannSurface.order (fun x => coordinate (f x)) x = ⊤ := htop.ge (mem_univ x)
    have hc := (chartAt ℂ x).continuousAt_symm (mem_chart_target ℂ x)
    rw [ContinuousAt, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)] at hc
    refine (toFinite ({((0 : ℂ) : OnePoint ℂ), ∞} : Set (OnePoint ℂ))).isClosed.mem_of_tendsto
      (((hf x).continuousAt.tendsto.comp hc).mono_left
        (nhdsWithin_le_nhds (s := {chartAt ℂ x x}ᶜ))) ?_
    filter_upwards [meromorphicOrderAt_eq_top_iff.1 hx] with w hw
    simp only [comp_apply] at hw ⊢
    by_cases h : f ((chartAt ℂ x).symm w) = ∞
    · exact Or.inr h
    · rw [← coe_coordinate h, hw]
      exact Or.inl rfl
  obtain ⟨x, z, hxz⟩ := hne
  have hcl : IsClopen (f ⁻¹' {∞}) := by
    refine ⟨isClosed_singleton.preimage hf.continuous, ?_⟩
    rw [show f ⁻¹' {∞} = (f ⁻¹' {((0 : ℂ) : OnePoint ℂ)})ᶜ from ext fun x => ?_]
    · exact (isClosed_singleton.preimage hf.continuous).isOpen_compl
    · rcases hval x with h | h
      · simp [h]
      · simp [mem_singleton_iff.1 h]
  rcases isClopen_iff.1 hcl with h | h
  · have h0 : ∀ x, f x = ((0 : ℂ) : OnePoint ℂ) := fun x =>
      (hval x).resolve_right fun hx => (h.le (show x ∈ f ⁻¹' {∞} from hx)).elim
    exact hxz ((h0 x).trans (h0 z).symm)
  · exact hxz ((h.ge (mem_univ x)).trans (h.ge (mem_univ z)).symm)

/-- A meromorphic function with more zeros than poles is zero. -/
theorem order_eq_top_of_sum_pos [CompactSpace Y] [PreconnectedSpace Y] {g : Y → ℂ}
    (hg : RiemannSurface.MeromorphicOn g univ) {s : Finset Y} {m : Y → ℤ}
    (hm : ∀ x ∈ s, (m x : WithTop ℤ) ≤ RiemannSurface.order g x)
    (h0 : ∀ x ∉ s, 0 ≤ RiemannSurface.order g x) (hpos : 0 < ∑ x ∈ s, m x) (y : Y) :
    RiemannSurface.order g y = ⊤ := by
  classical
  by_contra hy
  have hne : ∀ x, RiemannSurface.order g x ≠ ⊤ := fun x hx =>
    hy (((isClopen_setOf_order_eq_top hg).eq_univ ⟨x, hx⟩).ge (mem_univ y))
  set t := (finite_setOf_order_ne_zero hg hne).toFinset ∪ s with ht
  have hsum := finsum_order_eq_zero hg hne
  rw [finsum_eq_sum_of_support_subset _ (s := t) fun x hx => ?_,
    ← Finset.sum_sdiff (Finset.subset_union_right : s ⊆ t)] at hsum
  · have h1 : ∑ x ∈ s, m x ≤ ∑ x ∈ s, (RiemannSurface.order g x).untop₀ :=
      Finset.sum_le_sum fun x hx => by
        have h := hm x hx
        rwa [← WithTop.coe_untop₀_of_ne_top (hne x), WithTop.coe_le_coe] at h
    have h2 : 0 ≤ ∑ x ∈ t \ s, (RiemannSurface.order g x).untop₀ :=
      Finset.sum_nonneg fun x hx => by
        have h := h0 x (Finset.mem_sdiff.1 hx).2
        rwa [← WithTop.coe_untop₀_of_ne_top (hne x), ← WithTop.coe_zero, WithTop.coe_le_coe] at h
    linarith
  · simp only [ht, Finset.coe_union, Finite.coe_toFinset, mem_union, mem_ofPred_eq]
    refine Or.inl fun h => hx ?_
    simp [h]

end GromovWitten.FixedMaps

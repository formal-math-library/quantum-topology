/-
The Szegő kernels of all flat bundles over a marked surface are continuous.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.DetVariation
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.ModuliFamily

/-!
# The Szegő kernels as functions of the flat bundle

Over a marked surface the Szegő kernel and its compositions are continuous functions of the flat
bundle and the points together, reducible bundles included.

## Main results

* `FurtherTheory.Faithful.continuousAt_of_eventually_nhdsNE`
* `FurtherTheory.Faithful.continuousAt_szegoKernel`
* `FurtherTheory.Faithful.continuousAt_szegoHiggs`
-/

open Complex FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge Filter Function Metric Set
open Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

/-- A family of functions that are holomorphic near a point is continuous in the parameter and the
point together if it is so at the points around it. -/
theorem continuousAt_of_eventually_nhdsNE {Y V : Type*} [TopologicalSpace Y] [NormedAddCommGroup V]
    [NormedSpace ℂ V] {F : Y → ℂ → V} {y₀ : Y} {x₀ : ℂ} {U : Set ℂ} (hU : U ∈ 𝓝 x₀)
    (hy₀ : DifferentiableOn ℂ (F y₀) U) (hd : ∀ᶠ y in 𝓝 y₀, DifferentiableOn ℂ (F y) U)
    (hc : ∀ᶠ x in 𝓝[≠] x₀, ContinuousAt (fun p : Y × ℂ => F p.1 p.2) (y₀, x)) :
    ContinuousAt (fun p : Y × ℂ => F p.1 p.2) (y₀, x₀) := by
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1
    (inter_mem hU (eventually_nhdsWithin_iff.1 hc))
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have h1 : ∀ᶠ y in 𝓝 y₀, ∀ x ∈ sphere x₀ r, ‖F y x - F y₀ x‖ < ε / 2 := by
    refine (isCompact_sphere x₀ r).eventually_forall_of_forall_eventually fun x hx => ?_
    have h2 := (hrU (sphere_subset_closedBall hx)).2 (ne_of_mem_sphere hx hr.ne')
    have h3 : ContinuousAt (fun p : Y × ℂ => F y₀ p.2) (y₀, x) :=
      ContinuousAt.comp (f := fun p : Y × ℂ => (y₀, p.2)) (x := (y₀, x)) h2 (by fun_prop)
    have h4 := (h2.sub h3).norm
    simpa using h4.eventually_lt_const (u := ε / 2) (by simpa using half_pos hε)
  have h2 : ∀ᶠ x in 𝓝 x₀, dist (F y₀ x) (F y₀ x₀) < ε / 2 :=
    Metric.tendsto_nhds.1 (hy₀.continuousOn.continuousAt hU) _ (half_pos hε)
  filter_upwards [(h1.and hd).prod_nhds (h2.and (ball_mem_nhds x₀ hr))] with p hp
  have hb : closure (ball x₀ r) ⊆ U := closure_ball_subset_closedBall.trans fun x hx => (hrU hx).1
  have h3 : ‖F p.1 p.2 - F y₀ p.2‖ ≤ ε / 2 := norm_le_of_forall_mem_frontier_norm_le
    (f := fun x => F p.1 x - F y₀ x) isBounded_ball
    ((hp.1.2.mono hb).sub (hy₀.mono hb)).diffContOnCl (fun x hx => (hp.1.1 x (by
      rwa [frontier_ball _ hr.ne'] at hx)).le) (subset_closure hp.2.2)
  calc dist (F p.1 p.2) (F y₀ x₀) ≤ dist (F p.1 p.2) (F y₀ p.2) + dist (F y₀ p.2) (F y₀ x₀) :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt (dist_eq_norm (F p.1 p.2) _ ▸ h3) hp.2.1
    _ = ε := add_halves ε

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {ρ : centralHolonomyVariety g _ (specialUnitaryCentre 2 0)} {z w x : ℂ}

/-- The family of all flat bundles over a marked surface. -/
theorem isSpinorFamily_entries (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    {r : (Fin g × Fin 2 → Fin 2 → Fin 2 → ℂ) →
      centralHolonomyVariety g _ (specialUnitaryCentre 2 0)} (hr : LeftInverse r entries)
    (ρ : centralHolonomyVariety g _ (specialUnitaryCentre 2 0)) :
    IsSpinorFamily (varietyEntries g 2 0) (entries ρ) (fun _ => markingHom h)
      fun e => surfaceHom (r e) where
  mem := mem_range_self ρ
  isProperCocompact := isProperCocompact_markingHom hg hh
  exists_matrix γ i k := ⟨fun _ => (markingHom h γ).1 i k, contDiffAt_const, fun _ _ => rfl⟩
  exists_rep γ i k := by
    obtain ⟨F, hF, h⟩ := exists_contDiff_surfaceHom γ i k
    refine ⟨F, hF.contDiffAt, ?_⟩
    rintro _ ⟨ρ, rfl⟩
    rw [hr ρ, h]

/-- The flat bundles without spinors form an open set. -/
theorem eventually_hasNoSpinor (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (h0 : HasNoSpinor (markingHom h) (surfaceHom ρ)) :
    ∀ᶠ ρ in 𝓝 ρ, HasNoSpinor (markingHom h) (surfaceHom ρ) := by
  obtain ⟨r, hr⟩ := @Injective.hasLeftInverse _ _ ⟨ρ⟩ _ (injective_entries (g := g) (n := 2)
    (d := 0))
  have h1 := (isSpinorFamily_entries hg hh hr ρ).eventually_hasNoSpinor (by rwa [hr ρ])
  have h2 := (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (continuous_entries.tendsto ρ) (.of_forall fun ρ => mem_range_self ρ)).eventually h1
  simpa only [hr _] using h2

/-- **The Szegő kernel is continuous** in the flat bundle and the points. -/
theorem continuousAt_szegoKernel (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (h0 : HasNoSpinor (markingHom h) (surfaceHom ρ)) (hz : z ∈ upperHalfPlaneSet)
    (hw : w ∈ upperHalfPlaneSet) (hn : ∀ γ, moebius (markingHom h γ) w ≠ z) :
    ContinuousAt (fun p : centralHolonomyVariety g _ (specialUnitaryCentre 2 0) × ℂ × ℂ =>
      szegoKernel (markingHom h) (surfaceHom p.1) p.2.1 p.2.2) (ρ, z, w) := by
  have hp := isProperCocompact_markingHom hg hh
  have hfree := eq_one_of_moebius_markingHom hg hh
  obtain ⟨r, hr⟩ := @Injective.hasLeftInverse _ _ ⟨ρ⟩ _ (injective_entries (g := g) (n := 2)
    (d := 0))
  have hF := isSpinorFamily_entries hg hh hr ρ
  have h0' : HasNoSpinor (markingHom h) (surfaceHom (r (entries ρ))) := by rwa [hr ρ]
  refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun k => ?_
  have h1 := (hF.isSmoothWithin_szegoKernel hfree h0' ((hF.eventually_hasNoSpinor h0').mono
    fun e he => he.isSzegoKernel hp hfree) hz hw hn i k).continuousWithinAt ⟨mem_range_self ρ,
      mem_univ _⟩
  have h2 := h1.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (((continuous_entries.comp continuous_fst).prodMk continuous_snd).tendsto (ρ, z, w))
    (.of_forall fun p => ⟨mem_range_self p.1, mem_univ _⟩))
  simpa only [ContinuousAt, comp_def, hr _] using h2

/-- **The compositions of the Szegő kernel are continuous** in the flat bundle and the point. -/
theorem continuousAt_szegoHiggs (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (h0 : HasNoSpinor (markingHom h) (surfaceHom ρ)) (hz : z ∈ upperHalfPlaneSet)
    (hw : w ∈ upperHalfPlaneSet) (hn : ∀ γ, moebius (markingHom h γ) w ≠ z)
    (hx : x ∈ upperHalfPlaneSet) :
    ContinuousAt (fun p : centralHolonomyVariety g _ (specialUnitaryCentre 2 0) × ℂ =>
      szegoHiggs (szegoKernel (markingHom h) (surfaceHom p.1)) z w p.2) (ρ, x) := by
  have hp := isProperCocompact_markingHom hg hh
  have hfree := eq_one_of_moebius_markingHom hg hh
  have hS := (eventually_hasNoSpinor hg hh h0).mono fun ρ h0 => h0.isSzegoKernel hp hfree
  have hd : ∀ᶠ ρ in 𝓝 ρ, DifferentiableOn ℂ
      (szegoHiggs (szegoKernel (markingHom h) (surfaceHom ρ)) z w) upperHalfPlaneSet :=
    hS.mono fun ρ hS x hx =>
      (hS.analyticAt_szegoHiggs hp hfree hz hw hn hx).differentiableAt.differentiableWithinAt
  refine continuousAt_of_eventually_nhdsNE
    (F := fun ρ => szegoHiggs (szegoKernel (markingHom h) (surfaceHom ρ)) z w)
    (isOpen_upperHalfPlaneSet.mem_nhds hx) hd.self_of_nhds hd ?_
  filter_upwards [eventually_moebius_ne hp hw hx, eventually_moebius_ne hp hz hx] with y hyw hyz
  have hy := hyw.1
  have hyw := forall_moebius_ne_comm hw hyw.2
  have h1 : ContinuousAt (fun p : centralHolonomyVariety g _ (specialUnitaryCentre 2 0) × ℂ =>
      szegoKernel (markingHom h) (surfaceHom p.1) p.2 w) (ρ, y) :=
    ContinuousAt.comp (f := fun p : _ × ℂ => (p.1, p.2, w)) (x := (ρ, y))
      (continuousAt_szegoKernel hg hh h0 hy hw hyw) (by fun_prop)
  have h2 : ContinuousAt (fun p : centralHolonomyVariety g _ (specialUnitaryCentre 2 0) × ℂ =>
      szegoKernel (markingHom h) (surfaceHom p.1) w z) (ρ, y) :=
    ContinuousAt.comp (f := fun p : _ × ℂ => (p.1, w, z)) (x := (ρ, y))
      (continuousAt_szegoKernel hg hh h0 hw hz (forall_moebius_ne_comm hz hn)) (by fun_prop)
  have h3 : ContinuousAt (fun p : centralHolonomyVariety g _ (specialUnitaryCentre 2 0) × ℂ =>
      szegoKernel (markingHom h) (surfaceHom p.1) z p.2) (ρ, y) :=
    ContinuousAt.comp (f := fun p : _ × ℂ => (p.1, z, p.2)) (x := (ρ, y))
      (continuousAt_szegoKernel hg hh h0 hz hy hyz.2) (by fun_prop)
  refine ((traceFreePart.continuous.continuousAt.comp ((h1.mul h2).mul h3))).congr ?_
  filter_upwards [hS.prod_nhds ((eventually_forall_moebius_ne_nhds hp hw hy hyw).and
    (eventually_forall_moebius_ne_nhds hp hz hy (forall_moebius_ne_comm hz hyz.2)))] with p hp'
  exact (hp'.1.szegoHiggs_eq hp hz hw hp'.2.1.1 hp'.2.1.2 hp'.2.2.2).symm

end FurtherTheory.Faithful

end

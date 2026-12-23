/-
The switches of the operators along the ends of a curve.
-/
import Canon.Lemmas.FloerApplications.Taubes.Surface.Ends

/-!
# Switches of a curve

Along the ends of a curve the normal operator is deformed to its complex linear part.  Far out the
switch of this deformation is a sum of functions on disjoint neighbourhoods of the punctures.  So it
is smooth, zero near the positive punctures and one near the negative ones.

## Main results

* `FarFloer.Taubes.EndLabels.eventually_switchFunction`: the switches are smooth, and constant near
  the punctures.
* `FarFloer.Taubes.EndLabels.switchFunction_spec`: the switches at the parameters zero and one.
-/

open Complex EmbeddedContact Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

section Cut

variable {M : Type*} {v : Parametrisation M} {p z : v.Domain} {s : ℤˣ} {φ : ℝ → ℝ} {T : ℝ}

open Classical in
variable (v φ p s T) in
/-- The function `φ` of the time at an end, counted outwards from `T`. -/
private def cut (z : v.Domain) : ℝ :=
  if z ∈ (chartAt ℂ p).source then φ ((s : ℤ) * (endCoordinate v p s z).re - T) else 0

variable (v) in
/-- Disjoint closed neighbourhoods of the punctures in their charts. -/
private theorem exists_disjoint_nhds [CompactSpace v.Domain] [T2Space v.Domain] :
    ∃ W : v.Domain → Set v.Domain, (∀ p, W p ∈ 𝓝 p ∧ IsClosed (W p) ∧ W p ⊆ (chartAt ℂ p).source) ∧
      (v.punctures : Set v.Domain).PairwiseDisjoint W := by
  obtain ⟨U, hU, hd⟩ := v.punctures.finite_toSet.t2_separation
  choose W hW hWc hWU using fun p => exists_mem_nhds_isClosed_subset (inter_mem
    ((hU p).2.mem_nhds (hU p).1) ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p)))
  exact ⟨W, fun p => ⟨hW p, hWc p, (hWU p).trans inter_subset_right⟩, fun p hp q hq hpq =>
    (hd hp hq hpq).mono ((hWU p).trans inter_subset_left) ((hWU q).trans inter_subset_left)⟩

/-- Far out the ends lie near the punctures. -/
private theorem eventually_forall_mem {W : v.Domain → Set v.Domain} (hW : ∀ p, W p ∈ 𝓝 p) :
    ∀ᶠ T in atTop, ∀ p ∈ v.punctures, ∀ (s : ℤˣ) (φ : ℝ → ℝ), (∀ x ≤ -1, φ x = 0) →
      ∀ z, cut v p s φ T z ≠ 0 → z ∈ W p := by
  have h (p : v.Domain) (s : ℤˣ) : ∃ R : ℝ, ∀ z ∈ (chartAt ℂ p).source,
      R < (s : ℤ) * (endCoordinate v p s z).re → z ∈ W p := by
    obtain ⟨R, hR⟩ := exists_endMap (P := (· ∈ W p)) s (nhdsWithin_le_nhds (hW p))
    refine ⟨R, fun z hz h => ?_⟩
    by_cases hzp : z = p
    · rw [hzp]
      exact mem_of_mem_nhds (hW p)
    · exact endMap_endCoordinate s hz hzp ▸ (hR _ h).2.2
  choose R hR using h
  refine (eventually_all_finset _).2 fun p _ => eventually_all.2 fun s => ?_
  filter_upwards [eventually_ge_atTop (R p s + 1)] with T hT φ hφ z hz
  rw [cut] at hz
  split_ifs at hz with h
  · refine hR p s z h ?_
    by_contra! h1
    exact hz (hφ _ (by linarith))
  · exact absurd rfl hz

private theorem contMDiffAt_cut [IsManifold 𝓘(ℂ) ω v.Domain] (hφ : ContDiff ℝ ∞ φ)
    {W : Set v.Domain} (hW : IsClosed W) (hWp : W ⊆ (chartAt ℂ p).source)
    (h : ∀ z, cut v p s φ T z ≠ 0 → z ∈ W) (hz : z ≠ p) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (cut v p s φ T) z := by
  by_cases h1 : z ∈ (chartAt ℂ p).source
  · have h2 : ContDiff ℝ ∞ fun x : ℝ => φ ((s : ℤ) * x - T) := hφ.comp (by fun_prop)
    refine (h2.contMDiff.contMDiffAt.comp z
      (contMDiffAt_re_endCoordinate s h1 hz)).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt ℂ p).open_source.mem_nhds h1] with y hy using if_pos hy
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hW.isOpen_compl.mem_nhds fun h2 => h1 (hWp h2)] with y hy
    exact not_not.1 fun h2 => hy (h y h2)

private theorem eventually_cut_eq_one (hφ : ∀ x ≥ 1, φ x = 1) :
    ∀ᶠ z in 𝓝[≠] p, cut v p s φ T z = 1 := by
  filter_upwards [(tendsto_re_endCoordinate p s).eventually_ge_atTop (T + 1),
    nhdsWithin_le_nhds ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))] with z h1 h2
  exact (if_pos h2).trans (hφ _ (by linarith))

/-- The switch as a sum over the ends. -/
private theorem switchFunction_eq {ι : Type*} {u : ι → Parametrisation M} (lab : EndLabels u)
    (T r : ℝ) (k : ι) (z : (u k).Domain) : lab.switchFunction T r k z =
      (1 - r) * ∑ p ∈ (u k).punctures with lab.sign k p = -1,
          cut (u k) p (-1) Real.smoothTransition T z +
        r * (1 - ∑ p ∈ (u k).punctures with lab.sign k p = 1,
          cut (u k) p 1 (fun x => 1 - Real.smoothTransition (-x)) T z) := by
  have h1 (x : ℝ) : -(x + T) = ((-1 : ℤˣ) : ℤ) * x - T := by
    push_cast
    ring
  have h2 (x : ℝ) : T - x = -(((1 : ℤˣ) : ℤ) * x - T) := by
    push_cast
    ring
  simp only [EndLabels.switchFunction, cut, h1, h2]

/-- Near a puncture only the term of this puncture is left. -/
private theorem sum_cut_eq {W : v.Domain → Set v.Domain}
    (hW : (v.punctures : Set v.Domain).PairwiseDisjoint W)
    (h : ∀ p ∈ v.punctures, ∀ z, cut v p s φ T z ≠ 0 → z ∈ W p) {P : v.Domain → Prop}
    [DecidablePred P] (hp : p ∈ v.punctures) (hz : z ∈ W p) :
    ∑ q ∈ v.punctures with P q, cut v q s φ T z = if P p then cut v p s φ T z else 0 := by
  rw [Finset.sum_filter]
  refine Finset.sum_eq_single_of_mem p hp fun q hq hqp => ?_
  split_ifs
  · exact not_not.1 fun h1 => hqp (hW.elim_set hq hp z (h q hq z h1) hz)
  · rfl

/-- The steps from zero to one of the switches. -/
private theorem step_spec (hφ : φ = Real.smoothTransition ∨
    φ = fun x => 1 - Real.smoothTransition (-x)) :
    ContDiff ℝ ∞ φ ∧ (∀ x ≤ -1, φ x = 0) ∧ ∀ x ≥ 1, φ x = 1 := by
  rcases hφ with rfl | rfl
  · exact ⟨Real.smoothTransition.contDiff, fun x hx => Real.smoothTransition.zero_of_nonpos
      (by linarith), fun x hx => Real.smoothTransition.one_of_one_le hx⟩
  · refine ⟨contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_neg), fun x hx => ?_,
      fun x hx => ?_⟩
    · exact sub_eq_zero.2 (Real.smoothTransition.one_of_one_le (by linarith)).symm
    · exact sub_eq_self.2 (Real.smoothTransition.zero_of_nonpos (by linarith))

end Cut

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {ι : Type*}

/-- **The switches of a curve** are smooth, zero near the positive punctures and one near the
negative ones. -/
theorem EndLabels.eventually_switchFunction [Finite ι] {u : ι → Parametrisation M}
    (hu : ∀ k, (u k).IsCurve α J) (lab : EndLabels u) : ∀ᶠ T : ℝ in atTop, ∀ r k,
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (lab.switchFunction T r k) (u k).interior ∧
        ∀ p ∈ (u k).punctures, (lab.sign k p = 1 → ∀ᶠ z in 𝓝[≠] p, lab.switchFunction T r k z = 0) ∧
          (lab.sign k p = -1 → ∀ᶠ z in 𝓝[≠] p, lab.switchFunction T r k z = 1) := by
  suffices h : ∀ k, ∀ᶠ T : ℝ in atTop, ∀ r,
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (lab.switchFunction T r k) (u k).interior ∧
        ∀ p ∈ (u k).punctures, (lab.sign k p = 1 → ∀ᶠ z in 𝓝[≠] p, lab.switchFunction T r k z = 0) ∧
          (lab.sign k p = -1 → ∀ᶠ z in 𝓝[≠] p, lab.switchFunction T r k z = 1) from
    (eventually_all.2 h).mono fun T h r k => h k r
  intro k
  obtain ⟨_, _, -, _, -⟩ := hu k
  obtain ⟨W, hW, hd⟩ := exists_disjoint_nhds (u k)
  filter_upwards [eventually_forall_mem fun p => (hW p).1] with T hT r
  obtain ⟨h1, h2, h3⟩ := step_spec (.inl rfl)
  obtain ⟨h1', h2', h3'⟩ := step_spec (.inr rfl)
  have h4 (p) (hp : p ∈ (u k).punctures) := hT p hp (-1) _ h2
  have h4' (p) (hp : p ∈ (u k).punctures) := hT p hp 1 _ h2'
  refine ⟨fun z hz => ?_, fun p hp => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · have h5 : ∀ p ∈ (u k).punctures, z ≠ p := fun p hp e => hz (e ▸ hp)
    refine ((contMDiffAt_const.mul (contMDiffAt_finsetSum fun p hp => ?_)).add
      (contMDiffAt_const.mul (contMDiffAt_const.sub (contMDiffAt_finsetSum fun p hp => ?_)))
        |>.congr_of_eventuallyEq (.of_forall (switchFunction_eq lab T r k))).contMDiffWithinAt
    · have hp := (Finset.mem_filter.1 hp).1
      exact contMDiffAt_cut h1 (hW p).2.1 (hW p).2.2 (h4 p hp) (h5 p hp)
    · have hp := (Finset.mem_filter.1 hp).1
      exact contMDiffAt_cut h1' (hW p).2.1 (hW p).2.2 (h4' p hp) (h5 p hp)
  · filter_upwards [nhdsWithin_le_nhds (hW p).1, eventually_cut_eq_one h3'] with z hz h6
    rw [switchFunction_eq, sum_cut_eq hd h4 hp hz, sum_cut_eq hd h4' hp hz, hs, if_pos rfl, h6]
    simp
  · filter_upwards [nhdsWithin_le_nhds (hW p).1, eventually_cut_eq_one h3] with z hz h6
    rw [switchFunction_eq, sum_cut_eq hd h4 hp hz, sum_cut_eq hd h4' hp hz, hs, if_pos rfl, h6]
    simp

/-- **The switches at the parameters zero and one.** -/
theorem EndLabels.switchFunction_spec {u : ι → Parametrisation M}
    (hu : ∀ k, (u k).IsCurve α J) (lab : EndLabels u) (k : ι) :
    (∀ T z, lab.switchFunction T 0 k z ≠ 0 → ∃ p ∈ (u k).punctures, lab.sign k p = -1 ∧
      z ∈ (chartAt ℂ p).source ∧ (endCoordinate (u k) p (-1) z).re < -T) ∧
    (∀ T z, lab.switchFunction T 1 k z ≠ 1 → ∃ p ∈ (u k).punctures, lab.sign k p = 1 ∧
      z ∈ (chartAt ℂ p).source ∧ T - 1 < (endCoordinate (u k) p 1 z).re) ∧
    ∀ p ∈ (u k).punctures, ∃ T₀ : ℝ, ∀ᶠ z in 𝓝[≠] p, ∀ T ≥ T₀,
      (lab.sign k p = -1 → lab.switchFunction T 0 k z =
        Real.smoothTransition (-((endCoordinate (u k) p (-1) z).re + T))) ∧
      (lab.sign k p = 1 → lab.switchFunction T 1 k z =
        Real.smoothTransition (-((endCoordinate (u k) p 1 z).re - T))) := by
  refine ⟨fun T z h => ?_, fun T z h => ?_, fun p hp => ?_⟩
  · have h1 : ∑ p ∈ (u k).punctures with lab.sign k p = -1,
        cut (u k) p (-1) Real.smoothTransition T z ≠ 0 := by
      simpa [switchFunction_eq] using h
    obtain ⟨p, hp, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    obtain ⟨hp, hs⟩ := Finset.mem_filter.1 hp
    rw [cut] at h2
    split_ifs at h2 with hz
    · refine ⟨p, hp, hs, hz, ?_⟩
      by_contra! h3
      exact h2 (Real.smoothTransition.zero_of_nonpos (by push_cast; linarith))
    · exact absurd rfl h2
  · have h1 : ∑ p ∈ (u k).punctures with lab.sign k p = 1,
        cut (u k) p 1 (fun x => 1 - Real.smoothTransition (-x)) T z ≠ 0 := by
      simpa [switchFunction_eq] using h
    obtain ⟨p, hp, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    obtain ⟨hp, hs⟩ := Finset.mem_filter.1 hp
    rw [cut] at h2
    split_ifs at h2 with hz
    · refine ⟨p, hp, hs, hz, ?_⟩
      by_contra! h3
      exact h2 (by rw [Real.smoothTransition.one_of_one_le (by push_cast; linarith), sub_self])
    · exact absurd rfl h2
  · obtain ⟨_, _, -, _, -⟩ := hu k
    obtain ⟨W, hW, hd⟩ := exists_disjoint_nhds (u k)
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (eventually_forall_mem fun p => (hW p).1)
    refine ⟨T₀, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (hW p).1, nhdsWithin_le_nhds
      ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))] with z hz hzp T hT
    have h4 (p) (hp : p ∈ (u k).punctures) := hT₀ T hT p hp (-1) _ (step_spec (.inl rfl)).2.1
    have h4' (p) (hp : p ∈ (u k).punctures) := hT₀ T hT p hp 1 _ (step_spec (.inr rfl)).2.1
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · rw [switchFunction_eq, sum_cut_eq hd h4 hp hz, if_pos hs, cut, if_pos hzp]
      simp
      ring_nf
    · rw [switchFunction_eq, sum_cut_eq hd h4' hp hz, if_pos hs, cut, if_pos hzp]
      simp

end FarFloer.Taubes

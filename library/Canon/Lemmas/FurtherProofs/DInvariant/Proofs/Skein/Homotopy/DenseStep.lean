import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Skein.CoreFraming
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Skein.Homotopy.DenseLine

/-!
# A generic perturbation of a closed curve inside a chart

Let `c : ℝ → M` be a smooth closed curve (of period one) in a manifold of dimension three, `e` a
chart of `M` onto the whole of a vector space `V`, and `ρ ≥ 0` a smooth periodic weight such that
`c` runs in the domain of `e` on the closure of the set where `ρ` does not vanish. The curve is
perturbed there to `t ↦ e⁻¹ (e (c t) + ρ t • (w.1 + lam t • w.2))`, with a periodic function `lam`
and a pair `w` of vectors of `V` (`FurtherProofs.DInvariant.Skein.Homotopy.chartPerturb`).

For a generic small `w` the new curve is immersed, without double points and off finitely many given
smooth curves at all parameters where the weight does not vanish, it does not meet the old curve
there, and it stays in any given finite family of open sets that contained the images of given
compact sets of parameters (`FurtherProofs.DInvariant.Skein.Homotopy.exists_perturb_step`). In
particular a parameter at which the old curve was *good*
(`FurtherProofs.DInvariant.Skein.Homotopy.IsGoodAt`: immersed, off the given curves, not a double
point) remains good. Covering the circle by finitely many weights and perturbing one after the other
therefore makes the curve good everywhere. -/

open Set Filter Topology Module

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.Skein.Homotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {e : OpenPartialHomeomorph M V} {c : ℝ → M} {ρ lam : ℝ → ℝ}

/-! ### The perturbed curve -/

open Classical in
/-- The curve `c` perturbed inside the chart `e`: at the parameters where `c` runs in the domain
of `e` its coordinates are perturbed by the weight `ρ` times the moving point
`t ↦ w.1 + lam t • w.2`. -/
def chartPerturb (e : OpenPartialHomeomorph M V) (c : ℝ → M) (ρ lam : ℝ → ℝ) (w : V × V)
    (t : ℝ) : M :=
  if c t ∈ e.source then e.symm (perturb (e ∘ c) ρ lam w t) else c t

omit [ChartedSpace H M] in
/-- Where the weight vanishes the curve is not perturbed. -/
theorem chartPerturb_of_eq_zero (e : OpenPartialHomeomorph M V) (c : ℝ → M) (lam : ℝ → ℝ)
    (w : V × V) {t : ℝ} (h : ρ t = 0) : chartPerturb e c ρ lam w t = c t := by
  unfold chartPerturb
  split_ifs with hs
  · rw [perturb_of_eq_zero _ _ _ h]
    exact e.left_inv hs
  · rfl

omit [ChartedSpace H M] in
/-- The perturbation by the zero pair does nothing. -/
theorem chartPerturb_zero (e : OpenPartialHomeomorph M V) (c : ℝ → M) (ρ lam : ℝ → ℝ) (t : ℝ) :
    chartPerturb e c ρ lam 0 t = c t := by
  unfold chartPerturb
  split_ifs with hs
  · rw [perturb_zero]
    exact e.left_inv hs
  · rfl

omit [ChartedSpace H M] in
/-- The perturbed curve stays in the domain of a chart onto the whole space. -/
theorem chartPerturb_mem_source (het : e.target = univ) (w : V × V) {t : ℝ}
    (h : c t ∈ e.source) : chartPerturb e c ρ lam w t ∈ e.source := by
  rw [chartPerturb, if_pos h]
  exact e.map_target (het ▸ mem_univ _)

omit [ChartedSpace H M] in
/-- The coordinates of the perturbed curve in a chart onto the whole space. -/
theorem chart_chartPerturb (het : e.target = univ) (w : V × V) {t : ℝ} (h : c t ∈ e.source) :
    e (chartPerturb e c ρ lam w t) = perturb (e ∘ c) ρ lam w t := by
  rw [chartPerturb, if_pos h]
  exact e.right_inv (het ▸ mem_univ _)

omit [ChartedSpace H M] in
/-- If the curve, the weight and the second function have period one, so has the perturbed
curve. -/
theorem chartPerturb_add_one (hc1 : ∀ t, c (t + 1) = c t) (hρ1 : ∀ t, ρ (t + 1) = ρ t)
    (hlam1 : ∀ t, lam (t + 1) = lam t) (w : V × V) (t : ℝ) :
    chartPerturb e c ρ lam w (t + 1) = chartPerturb e c ρ lam w t := by
  unfold chartPerturb perturb
  rw [Function.comp_apply, Function.comp_apply, hc1 t, hρ1 t, hlam1 t]

omit [ChartedSpace H M] in
/-- Near a parameter at which the curve lies in the domain of the chart, the perturbed curve is
given by the formula in the chart. -/
theorem chartPerturb_eventuallyEq_of_mem (hc : Continuous c) (w : V × V) {t₀ : ℝ}
    (h : c t₀ ∈ e.source) :
    chartPerturb e c ρ lam w =ᶠ[𝓝 t₀] fun t => e.symm (perturb (e ∘ c) ρ lam w t) := by
  filter_upwards [hc.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds h)] with t ht
  exact if_pos ht

omit [ChartedSpace H M] in
/-- Near a parameter at which the curve lies outside the domain of the chart, the curve is not
perturbed. -/
theorem chartPerturb_eventuallyEq_of_notMem
    (hsupp : ∀ t ∈ closure {t | ρ t ≠ 0}, c t ∈ e.source) (w : V × V) {t₀ : ℝ}
    (h : c t₀ ∉ e.source) : chartPerturb e c ρ lam w =ᶠ[𝓝 t₀] c := by
  have h1 : t₀ ∈ (closure {t | ρ t ≠ 0})ᶜ := fun h' => h (hsupp t₀ h')
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h1] with t ht
  exact chartPerturb_of_eq_zero e c lam w (by_contra fun h' => ht (subset_closure h'))

/-- The perturbed curve is smooth. -/
theorem contMDiff_chartPerturb (he : ContMDiffOn I 𝓘(ℝ, V) ∞ e e.source)
    (hes : ContMDiff 𝓘(ℝ, V) I ∞ e.symm) (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c)
    (hρ : ContDiff ℝ ∞ ρ) (hlam : ContDiff ℝ ∞ lam)
    (hsupp : ∀ t ∈ closure {t | ρ t ≠ 0}, c t ∈ e.source) (w : V × V) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ (chartPerturb e c ρ lam w) := by
  intro t₀
  by_cases h : c t₀ ∈ e.source
  · have h1 : ContDiffAt ℝ ∞ (perturb (e ∘ c) ρ lam w) t₀ :=
      (CoreFraming.contDiffAt_chart_comp he (hc t₀) h).add
        (hρ.contDiffAt.smul (contDiffAt_const.add (hlam.contDiffAt.smul contDiffAt_const)))
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (e.symm ∘ perturb (e ∘ c) ρ lam w) t₀ :=
      hes.contMDiffAt.comp t₀ h1.contMDiffAt
    exact h2.congr_of_eventuallyEq (chartPerturb_eventuallyEq_of_mem hc.continuous w h)
  · exact (hc t₀).congr_of_eventuallyEq (chartPerturb_eventuallyEq_of_notMem hsupp w h)

omit [ChartedSpace H M] in
/-- The perturbed curve depends continuously on the pair `w` and the parameter. -/
theorem continuous_chartPerturb (hes : Continuous e.symm) (hc : Continuous c)
    (hρ : Continuous ρ) (hlam : Continuous lam)
    (hsupp : ∀ t ∈ closure {t | ρ t ≠ 0}, c t ∈ e.source) :
    Continuous fun q : (V × V) × ℝ => chartPerturb e c ρ lam q.1 q.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨w₀, t₀⟩
  by_cases h : c t₀ ∈ e.source
  · have hO : IsOpen (c ⁻¹' e.source) := e.open_source.preimage hc
    have h1 : ContinuousOn (e ∘ c) (c ⁻¹' e.source) :=
      e.continuousOn.comp hc.continuousOn fun t ht => ht
    have hmem : (univ : Set (V × V)) ×ˢ (c ⁻¹' e.source) ∈ 𝓝 (w₀, t₀) :=
      (isOpen_univ.prod hO).mem_nhds ⟨mem_univ _, h⟩
    have h2 : ContinuousAt
        (fun q : (V × V) × ℝ => e.symm (perturb (e ∘ c) ρ lam q.1 q.2)) (w₀, t₀) :=
      hes.continuousAt.comp ((continuousOn_perturb h1 hρ hlam).continuousAt hmem)
    refine h2.congr ?_
    filter_upwards [hmem] with q hq
    exact (if_pos hq.2).symm
  · have h1 : t₀ ∈ (closure {t | ρ t ≠ 0})ᶜ := fun h' => h (hsupp t₀ h')
    have h2 : ContinuousAt (fun q : (V × V) × ℝ => c q.2) (w₀, t₀) :=
      (hc.comp continuous_snd).continuousAt
    refine h2.congr ?_
    filter_upwards [(isOpen_univ.prod isClosed_closure.isOpen_compl).mem_nhds
      (⟨mem_univ w₀, h1⟩ : (w₀, t₀) ∈ (univ : Set (V × V)) ×ˢ (closure {t | ρ t ≠ 0})ᶜ)] with q hq
    exact (chartPerturb_of_eq_zero e c lam q.1
      (by_contra fun h' => hq.2 (subset_closure h'))).symm

omit [ChartedSpace H M] in
/-- For all small pairs `w` the perturbed curve maps a compact set of parameters into an open set
that contains its image under the curve. -/
theorem eventually_forall_chartPerturb_mem (hes : Continuous e.symm) (hc : Continuous c)
    (hρ : Continuous ρ) (hlam : Continuous lam)
    (hsupp : ∀ t ∈ closure {t | ρ t ≠ 0}, c t ∈ e.source) {K : Set ℝ} (hK : IsCompact K)
    {U : Set M} (hU : IsOpen U) (hKU : ∀ t ∈ K, c t ∈ U) :
    ∀ᶠ w in 𝓝 (0 : V × V), ∀ t ∈ K, chartPerturb e c ρ lam w t ∈ U := by
  refine hK.eventually_forall_of_forall_eventually fun t ht => ?_
  have h := (continuous_chartPerturb hes hc hρ hlam hsupp).continuousAt (x := ((0 : V × V), t))
  refine h.eventually (hU.mem_nhds ?_)
  change chartPerturb e c ρ lam 0 t ∈ U
  rw [chartPerturb_zero]
  exact hKU t ht

/-- A curve which is smooth at `t₀` is immersed there exactly if its coordinates in a chart have
nonzero velocity. -/
theorem injective_mfderiv_iff_deriv_chart (he : ContMDiffOn I 𝓘(ℝ, V) ∞ e e.source)
    (hes : ContMDiff 𝓘(ℝ, V) I ∞ e.symm) {f : ℝ → M} {t₀ : ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ f t₀) (hp : f t₀ ∈ e.source) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ) I f t₀) ↔ deriv (e ∘ f) t₀ ≠ 0 := by
  rw [← CoreFraming.injective_fderiv_chart_comp_iff he hes hf hp]
  constructor
  · intro h h0
    have h1 : fderiv ℝ (e ∘ f) t₀ 1 = fderiv ℝ (e ∘ f) t₀ 0 := by
      rw [map_zero]
      exact h0
    exact one_ne_zero (h h1)
  · intro h x y hxy
    have h1 : fderiv ℝ (e ∘ f) t₀ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have h2 : (x - y) • deriv (e ∘ f) t₀ = 0 := by
      rw [← h1]
      have h3 := (fderiv ℝ (e ∘ f) t₀).map_smul (x - y) 1
      rw [smul_eq_mul, mul_one] at h3
      exact h3.symm
    rcases smul_eq_zero.1 h2 with h3 | h3
    · exact sub_eq_zero.1 h3
    · exact (h h3).elim

/-! ### Good parameters -/

/-- The curve `c` is **good at** the parameter `t`, with respect to the curves `f j`: it is
immersed at `t`, the point `c t` lies on none of the curves `f j`, and it is not a double point
of `c`, that is, `c` takes the value `c t` only at the parameters `t + k` with `k` an integer. -/
def IsGoodAt (I : ModelWithCorners ℝ E H) {n : ℕ} (f : Fin n → ℝ → M) (c : ℝ → M) (t : ℝ) :
    Prop :=
  Function.Injective (mfderiv 𝓘(ℝ, ℝ) I c t) ∧ (∀ j s, c t ≠ f j s) ∧
    ∀ t', c t = c t' → ∃ k : ℤ, t' = t + k

/-- **One step.**  Let `c` be a smooth closed curve in a manifold of dimension three, `e` a chart
onto the whole of `V`, and `ρ ≥ 0` a smooth periodic weight such that `c` runs in the domain of
`e` on the closure of the set where `ρ` does not vanish; let `lam` be a smooth periodic function
with nonzero derivative where `ρ` does not vanish, which separates the parameters with nonzero
weight modulo the integers.  Then there is a smooth closed curve `c'` which is good, with respect
to finitely many given smooth curves, at all parameters where `ρ` does not vanish and wherever
`c` was good, and which maps each of finitely many given compact sets `K a` of parameters into
the given open set `U a` that contained its image under `c`.  Where `ρ` vanishes, `c'` agrees
with `c` and is immersed if `c` is. -/
theorem exists_perturb_step [FiniteDimensional ℝ V] (hV : 2 < finrank ℝ V)
    (he : ContMDiffOn I 𝓘(ℝ, V) ∞ e e.source) (hes : ContMDiff 𝓘(ℝ, V) I ∞ e.symm)
    (het : e.target = univ) (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) (hc1 : ∀ t, c (t + 1) = c t)
    (hρ : ContDiff ℝ ∞ ρ) (hlam : ContDiff ℝ ∞ lam) (hρ0 : ∀ t, 0 ≤ ρ t)
    (hρ1 : ∀ t, ρ (t + 1) = ρ t) (hlam1 : ∀ t, lam (t + 1) = lam t)
    (hlamρ : ∀ t, ρ t ≠ 0 → deriv lam t ≠ 0)
    (hinj : ∀ t t', ρ t ≠ 0 → ρ t' ≠ 0 → lam t = lam t' → ∃ k : ℤ, t' = t + k)
    (hsupp : ∀ t ∈ closure {t | ρ t ≠ 0}, c t ∈ e.source) {n : ℕ} {f : Fin n → ℝ → M}
    (hf : ∀ j, ContMDiff 𝓘(ℝ, ℝ) I ∞ (f j)) {ι : Type*} [Finite ι] {K : ι → Set ℝ}
    (hK : ∀ a, IsCompact (K a)) {U : ι → Set M} (hU : ∀ a, IsOpen (U a))
    (hKU : ∀ a, ∀ t ∈ K a, c t ∈ U a) :
    ∃ c' : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ c' ∧ (∀ t, c' (t + 1) = c' t) ∧
      (∀ a, ∀ t ∈ K a, c' t ∈ U a) ∧ (∀ t, ρ t ≠ 0 → IsGoodAt I f c' t) ∧
      (∀ t, IsGoodAt I f c t → IsGoodAt I f c' t) ∧ (∀ t, ρ t = 0 → c' t = c t) ∧
      ∀ t, ρ t = 0 → Function.Injective (mfderiv 𝓘(ℝ, ℝ) I c t) →
        Function.Injective (mfderiv 𝓘(ℝ, ℝ) I c' t) := by
  have hesc : Continuous e.symm := hes.continuous
  have hcc : Continuous c := hc.continuous
  set S : Set ℝ := {t | ρ t ≠ 0} with hSdef
  have hS : IsOpen S := isOpen_ne_fun hρ.continuous continuous_const
  have hSsrc : ∀ t ∈ S, c t ∈ e.source := fun t ht => hsupp t (subset_closure ht)
  have hA : ContDiffOn ℝ ∞ (e ∘ c) S := fun t ht =>
    (CoreFraming.contDiffAt_chart_comp he (hc t) (hSsrc t ht)).contDiffWithinAt
  -- the curves to be missed, read in the chart: the old curve and the given curves
  set g : Option (Fin n) → ℝ → M := fun o => o.elim c f with hgdef
  have hg : ∀ o, ContMDiff 𝓘(ℝ, ℝ) I ∞ (g o) := by
    rintro (_ | j)
    · exact hc
    · exact hf j
  have hW : ∀ o, IsOpen (g o ⁻¹' e.source) := fun o => e.open_source.preimage (hg o).continuous
  have hz : ∀ o, ContDiffOn ℝ 1 (e ∘ g o) (g o ⁻¹' e.source) := fun o s hs =>
    ((CoreFraming.contDiffAt_chart_comp he (hg o s) hs).of_le
      (by exact_mod_cast le_top)).contDiffWithinAt
  -- the small pairs
  have hsmall : ∀ᶠ w in 𝓝 (0 : V × V), ∀ a, ∀ t ∈ K a, chartPerturb e c ρ lam w t ∈ U a :=
    eventually_all.2 fun a => eventually_forall_chartPerturb_mem hesc hcc hρ.continuous
      hlam.continuous hsupp (hK a) (hU a) (hKU a)
  obtain ⟨U₀, hU₀sub, hU₀, h0U₀⟩ := mem_nhds_iff.1 hsmall
  obtain ⟨w, hwU, hw1, hw2, hw3⟩ := exists_perturb hV hS hA hρ hlam (fun t ht => ht) hlamρ hW hz
    hU₀ ⟨0, h0U₀⟩
  set c' : ℝ → M := chartPerturb e c ρ lam w with hc'def
  have hc' : ContMDiff 𝓘(ℝ, ℝ) I ∞ c' := contMDiff_chartPerturb he hes hc hρ hlam hsupp w
  have hc'src : ∀ t, c t ∈ e.source → c' t ∈ e.source := fun t ht =>
    chartPerturb_mem_source het w ht
  have hc'e : ∀ t, c t ∈ e.source → e (c' t) = perturb (e ∘ c) ρ lam w t := fun t ht =>
    chart_chartPerturb het w ht
  -- immersion read in the chart
  have himm : ∀ t, c t ∈ e.source →
      (Function.Injective (mfderiv 𝓘(ℝ, ℝ) I c' t) ↔ deriv (perturb (e ∘ c) ρ lam w) t ≠ 0) := by
    intro t ht
    rw [injective_mfderiv_iff_deriv_chart he hes (hc' t) (hc'src t ht)]
    have heq : e ∘ c' =ᶠ[𝓝 t] perturb (e ∘ c) ρ lam w := by
      filter_upwards [hcc.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds ht)] with s hs
      exact hc'e s hs
    rw [heq.deriv_eq]
  -- the new curve does not meet the old curve or the given curves where the weight is nonzero
  have hmiss : ∀ o t s, ρ t ≠ 0 → c' t ≠ g o s := by
    intro o t s ht heq
    have hs : g o s ∈ e.source := heq ▸ hc'src t (hSsrc t ht)
    refine hw3 o t ht s hs ?_
    rw [← hc'e t (hSsrc t ht), heq]
    rfl
  have hgood : ∀ t, ρ t ≠ 0 → IsGoodAt I f c' t := by
    intro t ht
    refine ⟨(himm t (hSsrc t ht)).2 (hw1 t ht), fun j s => hmiss (some j) t s ht, fun t' heq => ?_⟩
    by_cases ht' : ρ t' = 0
    · rw [hc'def, chartPerturb_of_eq_zero e c lam w ht'] at heq
      exact (hmiss none t t' ht heq).elim
    · by_contra hk
      have hne : lam t ≠ lam t' := fun h => hk (hinj t t' ht ht' h)
      refine hw2 t ht t' ht' hne ?_
      rw [← hc'e t (hSsrc t ht), ← hc'e t' (hSsrc t' ht'), heq]
  -- where the weight vanishes the curve and its velocity are kept
  have hkeep : ∀ t, ρ t = 0 → Function.Injective (mfderiv 𝓘(ℝ, ℝ) I c t) →
      Function.Injective (mfderiv 𝓘(ℝ, ℝ) I c' t) := by
    intro t ht hg1
    by_cases hsrc : c t ∈ e.source
    · rw [himm t hsrc]
      have hAd : DifferentiableAt ℝ (e ∘ c) t :=
        (CoreFraming.contDiffAt_chart_comp he (hc t) hsrc).differentiableAt (by simp)
      rw [deriv_perturb_of_eq_zero hAd ((hρ.differentiable (by simp)) t)
        ((hlam.differentiable (by simp)) t) hρ0 ht]
      exact (injective_mfderiv_iff_deriv_chart he hes (hc t) hsrc).1 hg1
    · rw [(chartPerturb_eventuallyEq_of_notMem hsupp w hsrc).mfderiv_eq]
      exact hg1
  refine ⟨c', hc', chartPerturb_add_one hc1 hρ1 hlam1 w, hU₀sub hwU, hgood, fun t htg => ?_,
    fun t ht => chartPerturb_of_eq_zero e c lam w ht, hkeep⟩
  by_cases ht : ρ t = 0
  · have hct : c' t = c t := chartPerturb_of_eq_zero e c lam w ht
    obtain ⟨hg1, hg2, hg3⟩ := htg
    refine ⟨hkeep t ht hg1, fun j s => hct ▸ hg2 j s, fun t' heq => ?_⟩
    by_cases ht' : ρ t' = 0
    · rw [hct, hc'def, chartPerturb_of_eq_zero e c lam w ht'] at heq
      exact hg3 t' heq
    · rw [hct] at heq
      exact (hmiss none t' t ht' heq.symm).elim
  · exact hgood t ht

end FurtherProofs.DInvariant.Skein.Homotopy

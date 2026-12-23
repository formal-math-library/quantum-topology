/-
Orders and divisors of meromorphic vector functions.
-/
import Canon.Lemmas.FurtherProofs.LaszloTheta.Estimate.Degree

/-!
# The divisor of a function with invariant norm

The order of a meromorphic vector function is determined by its norm.  So a function on the upper
half-plane whose norm is invariant under a marking has a divisor on the surface of the marking.

## Main results

* `LaszloTheta.meromorphicOrderAt_eq_of_norm_eq`: functions of equal norm have equal orders.
* `LaszloTheta.le_meromorphicOrderAt_bilinear`: the order of a product.
* `LaszloTheta.meromorphicAt_of_smul_eq`: the quotient of proportional functions is meromorphic.
* `LaszloTheta.exists_divisor`: the divisor.
-/

noncomputable section

open Set Filter Finsupp Function
open scoped InnerProductSpace Manifold MatrixGroups Topology
open FlatConnection UpperHalfPlane LaszloLoops LowDimensionalTopology.TwistedHodge

namespace LaszloTheta

section

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G] {z : ℂ}

/-- The order of a function is determined by its norm. -/
theorem meromorphicOrderAt_eq_of_norm_eq {f : ℂ → E} {f' : ℂ → F} (hf : MeromorphicAt f z)
    (hf' : MeromorphicAt f' z) (h : ∀ᶠ w in 𝓝[≠] z, ‖f w‖ = ‖f' w‖) :
    meromorphicOrderAt f z = meromorphicOrderAt f' z := by
  have hlt : ∀ {a : WithTop ℤ} (n : ℤ), ((-n : ℤ) : WithTop ℤ) + a < 0 ↔ a < n := fun {a} n => by
    cases a with
    | top => simp
    | coe k =>
      norm_cast
      omega
  have key : ∀ n : ℤ, meromorphicOrderAt f z < n ↔ meromorphicOrderAt f' z < n := fun n => by
    have h1 : MeromorphicAt (fun w : ℂ => (w - z) ^ (-n)) z := by fun_prop
    rw [← hlt, ← hlt, ← fun_meromorphicOrderAt_zpow_id_sub_const (𝕜 := ℂ) (x := z),
      ← meromorphicOrderAt_smul h1 hf, ← meromorphicOrderAt_smul h1 hf',
      ← tendsto_cobounded_iff_meromorphicOrderAt_neg (h1.smul hf),
      ← tendsto_cobounded_iff_meromorphicOrderAt_neg (h1.smul hf'),
      ← tendsto_norm_atTop_iff_cobounded, ← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_congr' (h.mono fun w hw => ?_)
    change ‖(w - z) ^ (-n) • f w‖ = ‖(w - z) ^ (-n) • f' w‖
    rw [norm_smul, norm_smul, hw]
  generalize meromorphicOrderAt f z = a, meromorphicOrderAt f' z = b at key
  cases a with
  | top =>
    cases b with
    | top => rfl
    | coe k => exact absurd ((key (k + 1)).2 (WithTop.coe_lt_coe.2 (lt_add_one k))) (by simp)
  | coe m =>
    cases b with
    | top => exact absurd ((key (m + 1)).1 (WithTop.coe_lt_coe.2 (lt_add_one m))) (by simp)
    | coe k =>
      have h1 := key (k + 1)
      have h2 := key (m + 1)
      norm_cast at h1 h2 ⊢
      omega

/-- A linear map does not lower the order. -/
theorem le_meromorphicOrderAt_clm (L : E →L[ℂ] F) {f : ℂ → E} (hf : MeromorphicAt f z) {n : ℤ}
    (hn : (n : WithTop ℤ) ≤ meromorphicOrderAt f z) :
    (n : WithTop ℤ) ≤ meromorphicOrderAt (fun w => L (f w)) z := by
  obtain ⟨u, hu, hfu⟩ := (le_meromorphicOrderAt_iff hf).1 hn
  exact (le_meromorphicOrderAt_iff (meromorphicAt_clm L hf)).2 ⟨fun w => L (u w),
    (L.analyticAt _).comp hu, hfu.mono fun w hw => by rw [hw, map_smul]⟩

/-- A product of analytic functions is analytic. -/
theorem analyticAt_bilinear (L : E →L[ℂ] F →L[ℂ] G) {f : ℂ → E} {f' : ℂ → F}
    (hf : AnalyticAt ℂ f z) (hf' : AnalyticAt ℂ f' z) :
    AnalyticAt ℂ (fun w => L (f w) (f' w)) z :=
  (L.analyticAt_bilinear _).comp (hf.prod hf')

/-- The order of a product is at least the sum of the orders. -/
theorem le_meromorphicOrderAt_bilinear (L : E →L[ℂ] F →L[ℂ] G) {f : ℂ → E} {f' : ℂ → F}
    (hf : MeromorphicAt f z) (hf' : MeromorphicAt f' z) {m n : ℤ}
    (hm : (m : WithTop ℤ) ≤ meromorphicOrderAt f z)
    (hn : (n : WithTop ℤ) ≤ meromorphicOrderAt f' z) :
    MeromorphicAt (fun w => L (f w) (f' w)) z ∧
      ((m + n : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (fun w => L (f w) (f' w)) z := by
  obtain ⟨u, hu, hfu⟩ := (le_meromorphicOrderAt_iff hf).1 hm
  obtain ⟨u', hu', hfu'⟩ := (le_meromorphicOrderAt_iff hf').1 hn
  have h1 : ∀ᶠ w in 𝓝[≠] z, L (f w) (f' w) = (w - z) ^ (m + n) • L (u w) (u' w) := by
    filter_upwards [hfu, hfu', self_mem_nhdsWithin] with w hw hw' hne
    rw [hw, hw', map_smul, map_smul, _root_.smul_apply, smul_smul, zpow_add₀ (sub_ne_zero.2 hne),
      mul_comm]
  have h2 := analyticAt_bilinear L hu hu'
  have h3 : MeromorphicAt (fun w : ℂ => (w - z) ^ (m + n)) z := by fun_prop
  have h4 : MeromorphicAt (fun w => L (f w) (f' w)) z :=
    (h3.fun_smul h2.meromorphicAt).congr (h1.mono fun w hw => hw.symm)
  exact ⟨h4, (le_meromorphicOrderAt_iff h4).2 ⟨_, h2, h1⟩⟩

/-- The factor between two proportional meromorphic functions is meromorphic. -/
theorem meromorphicAt_of_smul_eq {κ : Type*} [Fintype κ] {ω η : ℂ → EuclideanSpace ℂ κ} {a : ℂ → ℂ}
    (hω : MeromorphicAt ω z) (hη : MeromorphicAt η z) (h0 : meromorphicOrderAt ω z ≠ ⊤)
    (h : ∀ᶠ w in 𝓝[≠] z, η w = a w • ω w) : MeromorphicAt a z := by
  have hc : ∀ {ω : ℂ → EuclideanSpace ℂ κ} (i : κ), MeromorphicAt ω z →
      MeromorphicAt (fun w => ω w i) z := fun i hω =>
    meromorphicAt_clm (EuclideanSpace.proj i : EuclideanSpace ℂ κ →L[ℂ] ℂ) hω
  obtain ⟨i, hi⟩ : ∃ i, meromorphicOrderAt (fun w => ω w i) z ≠ ⊤ := by
    by_contra! hall
    refine h0 (meromorphicOrderAt_eq_top_iff.2 ?_)
    filter_upwards [eventually_all.2 fun i => meromorphicOrderAt_eq_top_iff.1 (hall i)] with w hw
    exact PiLp.ext hw
  refine ((hc i hη).fun_mul (hc i hω).fun_inv).congr ?_
  filter_upwards [h, (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hc i hω)).1 hi]
    with w hw hw'
  rw [hw, PiLp.smul_apply, smul_eq_mul, mul_inv_cancel_right₀ hw']

end

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {g : ℕ}
  {h : SurfaceGroupExtension g →* SL(2, ℝ)} {P : ℂ → X}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The order of a function with invariant norm is invariant. -/
theorem meromorphicOrderAt_smul_eq {ω : ℂ → E} (hω : MeromorphicOn ω upperHalfPlaneSet)
    (hinv : ∀ y (z : ℍ), ‖ω (h y • z : ℍ)‖ = ‖ω z‖) (y : SurfaceGroupExtension g) (z : ℍ) :
    meromorphicOrderAt ω (h y • z : ℍ) = meromorphicOrderAt ω z := by
  have ha : AnalyticAt ℂ (moebius (h y)) z :=
    (differentiableOn_halfPlane_moebius (h y)).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
  have hd : deriv (moebius (h y)) z ≠ 0 := by
    rw [(hasDerivAt_moebius (h y) z.im_pos).deriv]
    exact inv_ne_zero (pow_ne_zero _ (denom_moebius_ne_zero (h y) z.im_pos))
  rw [← moebius_coe, ← meromorphicOrderAt_comp_of_deriv_ne_zero ha hd]
  refine meromorphicOrderAt_eq_of_norm_eq ?_ (hω z z.im_pos) ?_
  · refine (meromorphicAt_comp_iff_of_deriv_ne_zero ha hd).2 (hω _ ?_)
    exact moebius_mem _ z.im_pos
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)]
      with w hw
    exact (congrArg (fun v => ‖ω v‖) (moebius_coe (h y) ⟨w, hw⟩)).trans (hinv y ⟨w, hw⟩)

/-- **The divisor** of a function with invariant norm. -/
theorem exists_divisor [CompactSpace X] (hP : IsUniformisation h P) {ω : ℂ → E}
    (hω : MeromorphicOn ω upperHalfPlaneSet) (hinv : ∀ y (z : ℍ), ‖ω (h y • z : ℍ)‖ = ‖ω z‖)
    (h0 : ∀ z : ℍ, meromorphicOrderAt ω z ≠ ⊤) :
    ∃ D : X →₀ ℤ, ∀ z : ℍ, (D (P z) : WithTop ℤ) = meromorphicOrderAt ω z := by
  obtain ⟨K, hK, hKi, hKc⟩ := hP.exists_isCompact
  choose σ hσK hσ using hKc
  have hωK : MeromorphicOn ω K := fun z hz => hω z (hKi z hz)
  refine ⟨ofSupportFinite (fun x => MeromorphicOn.divisor ω K (σ x))
    ((((MeromorphicOn.divisor ω K).finiteSupport hK).image P).subset fun x hx =>
      ⟨σ x, hx, hσ x⟩), fun z => ?_⟩
  obtain ⟨y, hy⟩ := (hP.eq_iff z ⟨σ (P z), hKi _ (hσK _)⟩).1 (hσ (P z)).symm
  rw [← meromorphicOrderAt_smul_eq hω hinv y z, hy]
  change ((MeromorphicOn.divisor ω K (σ (P z)) : ℤ) : WithTop ℤ) = _
  rw [MeromorphicOn.divisor_apply hωK (hσK _)]
  exact WithTop.coe_untop₀_of_ne_top (h0 ⟨σ (P z), hKi _ (hσK _)⟩)

end LaszloTheta

/-
The differential equation of the holonomy, for connections that are distributions.
-/
import Canon.Lemmas.Geometry.Manifold.LoopGroup.ConnectionDistributions
import Canon.Lemmas.Geometry.Manifold.LoopGroup.HolonomyEquivariance
import Canon.Lemmas.Geometry.Manifold.LoopGroup.OneParameter
import Canon.Lemmas.Geometry.Manifold.LoopGroup.SmoothLoop
import Canon.Lemmas.Manifold.SmoothLoopRepresentative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The differential equation of the holonomy

The holonomy `h` of a connection `A` of class `H^(s-1)`, `s > 1/2`, is the solution of
`h⁻¹ dh/dt = A` with `h 0 = 1`.  The connection may be a distribution; then the equation says that
near each time `h` is a loop `γ` of class `H^s` with `γ⁻¹ dγ = A` there.

## Main definitions

* `LieGroup.IsWeakLoopTransport`: the equation.

## Main results

* `LieGroup.isWeakLoopTransport_iff`: the holonomy solves it, and nothing else does.
* `LieGroup.isWeakLoopTransport_incl_iff`: for connections of class `H^s` it is the classical one.
* `LieGroup.SobolevLoop.eventually_apply_eq`: a loop is constant where its logarithmic derivative
  vanishes.
-/

open Filter Function Topology SobolevCircle Set LoopGauge MeasureTheory
open scoped ContDiff Manifold Matrix.Norms.L2Operator Real

noncomputable section

set_option maxSynthPendingDepth 3

namespace LieGroup

open ChartCalculus

/-- A smooth function on the circle that is `1` near a point and vanishes away from it. -/
theorem exists_testFunction {t₀ : ℝ} {U : Set ℝ} (hU : U ∈ 𝓝 t₀) :
    ∃ φ : testFunctions (1 : ℝ), (∀ᶠ t : ℝ in 𝓝 t₀, φ.1 t = 1) ∧
      (∀ t : ℝ, φ.1 t ≠ 0 → (t : AddCircle (1 : ℝ)) ∈ (fun u : ℝ => (u : AddCircle (1 : ℝ))) '' U) ∧
      ∀ t : ℝ, Real.cos (2 * π * (t - t₀)) ≤ 0 → ∀ᶠ u : ℝ in 𝓝 t, φ.1 u = 0 := by
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  set d := min r (1 / 8) with hd
  have hd0 : 0 < d := lt_min hr (by norm_num)
  have hd8 : d ≤ 1 / 8 := min_le_right _ _
  have hpi := Real.pi_pos
  have hc1 : Real.cos (2 * π * d) < 1 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := 2 * π * d) le_rfl
      (by nlinarith) (by positivity)
    rwa [Real.cos_zero] at h
  have hc0 : 0 < Real.cos (2 * π * d) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  set c := Real.cos (2 * π * d)
  let F : ℝ → ℝ := fun t => 2 * (Real.cos (2 * π * (t - t₀)) - c) / (1 - c)
  have hF : ContDiff ℝ ∞ F := ((contDiff_const.mul ((Real.contDiff_cos.comp (contDiff_const.mul
    (contDiff_id.sub contDiff_const))).sub contDiff_const)).div_const _)
  let f : ℝ → ℝ := fun t => Real.smoothTransition (F t)
  have hf : ContDiff ℝ ∞ f := Real.smoothTransition.contDiff.comp hF
  have hper : Periodic f 1 := fun t => by
    show Real.smoothTransition (2 * (Real.cos (2 * π * (t + 1 - t₀)) - c) / (1 - c)) = _
    rw [show 2 * π * (t + 1 - t₀) = 2 * π * (t - t₀) + 2 * π by ring, Real.cos_add_two_pi]
  refine ⟨⟨⟨hper.lift, Continuous.quotient_liftOn' hf.continuous _⟩, hf⟩, ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · have h1 : ∀ᶠ t : ℝ in 𝓝 t₀, 1 < F t := by
      refine hF.continuous.continuousAt.eventually (lt_mem_nhds ?_)
      show 1 < 2 * (Real.cos (2 * π * (t₀ - t₀)) - c) / (1 - c)
      rw [sub_self, mul_zero, Real.cos_zero, mul_div_assoc, div_self (by linarith)]
      norm_num
    exact h1.mono fun t ht => Real.smoothTransition.one_of_one_le ht.le
  · have h1 : 0 < F t := by
      by_contra h
      exact ht (Real.smoothTransition.zero_of_nonpos (not_lt.1 h))
    have h2 : c < Real.cos (2 * π * (t - t₀)) := by
      by_contra h
      exact h1.not_ge (div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 h]) (by linarith))
    set n := round (t - t₀)
    have h3 : |t - t₀ - n| ≤ 1 / 2 := abs_sub_round _
    have h4 : |t - t₀ - n| < d := by
      by_contra h
      refine h2.not_ge ?_
      rw [show 2 * π * (t - t₀) = 2 * π * (t - t₀ - n) + n * (2 * π) by ring,
        Real.cos_add_int_mul_two_pi, ← Real.cos_abs, abs_mul, abs_of_pos (by positivity)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith)
        (by nlinarith [not_lt.1 h])
    refine ⟨t - n, hrU ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, sub_right_comm]
      exact h4.trans_le (min_le_left _ _)
    · show ((t - n : ℝ) : AddCircle (1 : ℝ)) = t
      rw [AddCircle.coe_sub, sub_eq_self]
      exact (AddCircle.coe_eq_zero_iff _).2 ⟨n, by simp⟩
  · have h1 : ∀ᶠ u : ℝ in 𝓝 t, F u < 0 := by
      refine hF.continuous.continuousAt.eventually (gt_mem_nhds ?_)
      exact div_neg_of_neg_of_pos (by linarith) (by linarith)
    exact h1.mono fun u hu => Real.smoothTransition.zero_of_nonpos hu.le

/-- A smooth periodic function that is the identity near a point. -/
theorem exists_localTime (t₀ : ℝ) : ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ Periodic ρ 1 ∧
    ∀ᶠ t in 𝓝 t₀, ρ t = t := by
  obtain ⟨φ, h1, -, h0⟩ := exists_testFunction (t₀ := t₀) univ_mem
  have hpi := Real.pi_pos
  refine ⟨fun t => t₀ + φ.1 t * (Real.arcsin (Real.sin (2 * π * (t - t₀))) / (2 * π)), ?_,
    fun t => ?_, ?_⟩
  · refine contDiff_const.add (contDiff_iff_contDiffAt.2 fun t => ?_)
    rcases le_or_gt (Real.cos (2 * π * (t - t₀))) 0 with h | h
    · exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq ((h0 t h).mono fun u hu => by
        simp only [hu, zero_mul])
    · refine (contDiff_test φ).contDiffAt.mul (ContDiffAt.div_const ?_ _)
      have hs : Real.sin (2 * π * (t - t₀)) ^ 2 < 1 := by
        nlinarith [Real.sin_sq_add_cos_sq (2 * π * (t - t₀))]
      have hs' := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 hs)
      exact ContDiffAt.comp (g := Real.arcsin) t (Real.contDiffAt_arcsin hs'.1.ne' hs'.2.ne)
        (Real.contDiff_sin.comp
          (contDiff_const.mul (contDiff_id.sub contDiff_const))).contDiffAt
  · show _ + φ.1 ((t + 1 : ℝ) : AddCircle (1 : ℝ)) * _ = _
    rw [AddCircle.coe_add_period, show 2 * π * (t + 1 - t₀) = 2 * π * (t - t₀) + 2 * π by ring,
      Real.sin_add_two_pi]
  · have h2 : ∀ᶠ t : ℝ in 𝓝 t₀, |t - t₀| < 1 / 4 :=
      Metric.eventually_nhds_iff.2 ⟨1 / 4, by norm_num, fun y hy => by rwa [Real.dist_eq] at hy⟩
    filter_upwards [h1, h2] with t ht ht'
    rw [ht, one_mul, Real.arcsin_sin (by nlinarith [(abs_lt.1 ht').1])
      (by nlinarith [(abs_lt.1 ht').2])]
    field_simp
    ring

section Localisation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {s : ℝ}

/-- A smooth multiple of a distribution is paired with `f` as the distribution with the product. -/
theorem pairing_smul (hs : 1 / 2 < s) {φ f g : testFunctions (1 : ℝ)}
    (hg : ∀ x, g.1 x = φ.1 x * f.1 x) {Φ : Vec ℝ s}
    (hΦ : ∀ x, Vec.vals (T := (1 : ℝ)) hs Φ x = φ.1 x) (D : Vec V (s - 1)) :
    Vec.pairing 1 V (s - 1) (Vec.bilin (ContinuousLinearMap.lsmul ℝ ℝ) hs (abs_sub_one_le hs) Φ D)
      f = Vec.pairing 1 V (s - 1) D g := by
  have hts : s - 1 ≤ s := sub_le_self s zero_le_one
  refine congrFun (Vec.eq_of_forall_incl ((Vec.continuous_pairing f).comp
    (ContinuousLinearMap.continuous _)) (Vec.continuous_pairing g) hts fun a => ?_) D
  simp only [comp_apply]
  rw [← Vec.incl_bilin _ hs (abs_sub_one_le hs) (abs_self_le hs) hts, Vec.pairing_incl hs,
    Vec.pairing_incl hs]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp [hg, hΦ, smul_smul, mul_comm]

/-- A product with a function vanishes where the distribution does. -/
theorem pairing_bilin_eq_zero {W X : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (hs : 1 / 2 < s) (B : V →L[ℝ] W →L[ℝ] X) (w : Vec V s) {D : Vec W (s - 1)}
    {f : testFunctions (1 : ℝ)} (h : ∀ g : testFunctions (1 : ℝ), (∀ x, f.1 x = 0 → g.1 x = 0) →
      Vec.pairing 1 W (s - 1) D g = 0) :
    Vec.pairing 1 X (s - 1) (Vec.bilin B hs (abs_sub_one_le hs) w D) f = 0 := by
  obtain ⟨F, hF⟩ := Vec.exists_vals_eq (T := (1 : ℝ)) (contDiff_test f) (fun t => by simp) hs
  have hF' : ∀ x, Vec.vals (T := (1 : ℝ)) hs F x = f.1 x := fun x =>
    QuotientAddGroup.induction_on x hF
  have hD : Vec.bilin (ContinuousLinearMap.lsmul ℝ ℝ) hs (abs_sub_one_le hs) F D = 0 :=
    Vec.pairing_injective (T := (1 : ℝ)) (LinearMap.ext fun g => by
      rw [map_zero, LinearMap.zero_apply, pairing_smul hs
        (g := ⟨f.1 * g.1, (contDiff_test f).mul (contDiff_test g)⟩) (fun _ => rfl) hF']
      exact h _ fun x hx => by simp [hx])
  rw [← pairing_smul hs (f := ⟨1, (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ => (1 : ℝ))⟩)
      (fun x => (mul_one (f.1 x)).symm) hF',
    Vec.bilin_bilin_comm (B' := ContinuousLinearMap.lsmul ℝ ℝ) (C' := B)
      (fun c v y => ((B v).map_smul c y).symm) hs, hD, map_zero, map_zero, LinearMap.zero_apply]

/-- The derivative of a smooth periodic function is its classical derivative. -/
theorem deriv_eq_incl (hs : 1 / 2 < s) {f f' : ℝ → V} (hf : ContDiff ℝ ∞ f) (hp : Periodic f 1)
    (hd : ∀ t, HasDerivAt f (f' t) t) {a a' : Vec V s}
    (ha : ∀ t : ℝ, Vec.vals (T := (1 : ℝ)) hs a (t : AddCircle (1 : ℝ)) = f t)
    (ha' : ∀ t : ℝ, Vec.vals (T := (1 : ℝ)) hs a' (t : AddCircle (1 : ℝ)) = f' t) :
    Vec.deriv (1 : ℝ) a = Vec.incl (sub_le_self s zero_le_one) a' := by
  have hsr : s ≤ s + 1 := le_add_of_nonneg_right zero_le_one
  have hr : 1 / 2 < s + 1 := by linarith
  have hr1 : s ≤ s + 1 - 1 := by linarith
  have hr1' : 1 / 2 < s + 1 - 1 := by linarith
  obtain ⟨w, hw⟩ := Vec.exists_vals_eq (T := (1 : ℝ)) hf hp hr
  have haw : a = Vec.incl hsr w := Vec.ext_vals (T := (1 : ℝ)) hs fun x =>
    QuotientAddGroup.induction_on x fun t =>
      (ha t).trans ((hw t).symm.trans (Vec.vals_incl hs hr hsr w t).symm)
  rw [haw, Vec.deriv_incl, ← Vec.incl_incl (sub_le_self s zero_le_one) hr1]
  refine congrArg _ (Vec.ext_vals (T := (1 : ℝ)) hs fun x =>
    QuotientAddGroup.induction_on x fun t => ?_)
  rw [Vec.vals_incl hs hr1']
  have h := Vec.hasDerivAt_vals (T := (1 : ℝ)) hr1' hr w t
  rw [show (fun z : ℝ => Vec.vals (T := (1 : ℝ)) hr w z) = f from funext hw] at h
  exact (h.unique (hd t)).trans (ha' t).symm

end Localisation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G] {s : ℝ} [hs : Fact (1 / 2 < s)]

/-- **A loop is constant where its logarithmic derivative vanishes.** -/
theorem SobolevLoop.eventually_apply_eq {β : SobolevLoop E G s} {t₀ : ℝ} {U : Set ℝ}
    (hU : U ∈ 𝓝 t₀) (h : ∀ f : testFunctions (1 : ℝ),
      (∀ t : ℝ, f.1 t ≠ 0 → (t : AddCircle (1 : ℝ)) ∈ (fun u : ℝ => (u : AddCircle (1 : ℝ))) '' U) →
      Vec.pairing 1 E (s - 1) β.rightLogDeriv f = 0) :
    ∀ᶠ t : ℝ in 𝓝 t₀, β (t : AddCircle (1 : ℝ)) = β (t₀ : AddCircle (1 : ℝ)) := by
  obtain ⟨n, ι, 𝔤, e, hι, hinj, -, -, hsm, -, -, -⟩ :=
    exists_unitary_lieAlgebra (E := E) (G := G)
  obtain ⟨φ, hφ1, hφU, -⟩ := exists_testFunction hU
  obtain ⟨φ', hφ'⟩ := exists_hasDerivAt φ
  have hper : ∀ f : testFunctions (1 : ℝ), Periodic (fun t : ℝ => f.1 t) 1 := fun f t => by
    simp
  obtain ⟨Φ, hΦ⟩ := Vec.exists_vals_eq (T := (1 : ℝ)) (contDiff_test φ) (hper φ) hs.out
  obtain ⟨Φ', hΦ'⟩ := Vec.exists_vals_eq (T := (1 : ℝ)) (contDiff_test φ') (hper φ') hs.out
  have h1 := abs_sub_one_le hs.out
  set u := β.comp ι hsm
  -- the logarithmic derivative multiplied by `φ` is zero
  have hη : Vec.bilin (ContinuousLinearMap.lsmul ℝ ℝ) hs.out h1 Φ β.rightLogDeriv = 0 := by
    refine Vec.pairing_injective (T := (1 : ℝ)) (LinearMap.ext fun f => ?_)
    rw [map_zero, LinearMap.zero_apply, pairing_smul hs.out
      (g := ⟨φ.1 * f.1, (contDiff_test φ).mul (contDiff_test f)⟩) (fun _ => rfl)
      (fun x => QuotientAddGroup.induction_on x hΦ)]
    exact h _ fun t ht => hφU t (left_ne_zero_of_mul ht)
  have hu : Vec.bilin (ContinuousLinearMap.lsmul ℝ ℝ) hs.out h1 Φ (Vec.deriv (1 : ℝ) u) = 0 := by
    have hchain : Vec.bilin (ContinuousLinearMap.id ℝ (E →L[ℝ] Matrix (Fin n) (Fin n) ℂ)) hs.out h1
        (β.comp (rightDifferential (E := E) ι) (contMDiff_rightDifferential hsm)) β.rightLogDeriv =
          Vec.deriv (1 : ℝ) u :=
      (SobolevLoop.existsUnique_isRightLogDeriv β).choose_spec.1 _ _ _ inferInstance ι hsm
    rw [← hchain, Vec.bilin_bilin_comm (B' := ContinuousLinearMap.lsmul ℝ ℝ)
      (C' := ContinuousLinearMap.id ℝ (E →L[ℝ] Matrix (Fin n) (Fin n) ℂ))
      (fun c L v => (L.map_smul c v).symm) hs.out h1, hη, map_zero]
  -- so the product `φ u` has the derivative `φ' u`
  have hd : Vec.deriv (1 : ℝ) (Vec.bilin (ContinuousLinearMap.lsmul ℝ ℝ) hs.out
      (abs_self_le hs.out) Φ u) = Vec.incl (sub_le_self s zero_le_one)
        (Vec.bilin (ContinuousLinearMap.lsmul ℝ ℝ).flip hs.out (abs_self_le hs.out) u Φ') := by
    rw [Vec.deriv_bilin _ _ hs.out (abs_self_le hs.out) h1, hu, zero_add,
      deriv_eq_incl hs.out (contDiff_test φ) (hper φ) hφ' hΦ hΦ', ← Vec.incl_bilin]
  have hd' : ∀ t : ℝ, HasDerivAt (fun t : ℝ => φ.1 t • ι (β t)) (φ'.1 t • ι (β t)) t := fun t => by
    have h := Vec.hasDerivAt_vals_of_deriv_eq_incl hs.out hd t
    simp only [Vec.vals_bilin _ _ _ hs.out] at h
    simpa [hΦ, hΦ', u] using h
  -- where `φ` is constant the function is constant
  obtain ⟨r, hr, hr1⟩ := Metric.eventually_nhds_iff_ball.1 hφ1
  have hz : ∀ t ∈ Metric.ball t₀ r, φ'.1 t = 0 := fun t ht => (hφ' t).unique
    ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
      (eventually_of_mem (Metric.isOpen_ball.mem_nhds ht) hr1))
  refine eventually_of_mem (Metric.ball_mem_nhds t₀ hr) fun t ht => hinj ?_
  have hc := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball t₀ r).isPreconnected
    (fun t _ => (hd' t).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hd' t).deriv, hz t ht, zero_smul]; rfl) ht (Metric.mem_ball_self hr)
  simpa only [hr1 t ht, hr1 t₀ (Metric.mem_ball_self hr), one_smul] using hc

/-- A classical parallel transport is unique. -/
theorem IsLoopTransport.eq {b : LoopAlgebra E s} {y₁ y₂ : ℝ → G} (h₁ : IsLoopTransport b y₁)
    (h₂ : IsLoopTransport b y₂) : y₁ = y₂ := funext fun t => by
  obtain ⟨n, ι, 𝔤, e, hι, hinj, hu, h𝔤, -, -, he, -⟩ :=
    exists_unitary_lieAlgebra (E := E) (G := G)
  have hc : ∀ u : ℝ, HasDerivAt (fun u => ι (y₁ u) * star (ι (y₂ u))) 0 u := fun u => by
    refine ((hasDerivAt_rep_of_isLoopTransport hι he h₁ u).mul
      (hasDerivAt_rep_of_isLoopTransport hι he h₂ u).star).congr_deriv ?_
    rw [star_mul, star_eq_neg_of_mem hu h𝔤 (e _).2]
    noncomm_ring
  have h := is_const_of_deriv_eq_zero (fun u => (hc u).differentiableAt) (fun u => (hc u).deriv) t 0
  rw [h₁.1, h₂.1, map_one, star_one, mul_one, star_apply_eq_inv hu, ← map_mul] at h
  exact mul_inv_eq_one.1 (hinj (h.trans (map_one ι).symm))

/-- The holonomy of a connection is continuous in time. -/
theorem continuous_loopHolonomy_apply (A : LoopConnection E s) :
    Continuous (loopHolonomy A : ℝ → G) := by
  obtain ⟨n, ι, 𝔤, e, hι, hinj, hu, h𝔤, -, -, he, -⟩ :=
    exists_unitary_lieAlgebra (E := E) (G := G)
  exact (hι.isClosedEmbedding hinj).isEmbedding.continuous_iff.2
    ((continuous_transport hs.out _).congr fun t => (rep_loopHolonomy hι hinj hu h𝔤 he A t).symm)

omit [FiniteDimensional ℝ E] [CompactSpace G] [T2Space G] in
/-- A point that is joined to the unit lies on a smooth path `d` with `d (t + 1) = g d t`. -/
theorem exists_contMDiff_shift {g : G} (p : Path (1 : G) g) : ∃ d : ℝ → G,
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ d ∧ d 0 = 1 ∧ ∀ t, d (t + 1) = g * d t := by
  obtain ⟨f, -, hf, ⟨ε, hε, h0, h1⟩, -, -⟩ :=
    Manifold.exists_contMDiff_path_homotopic (I := 𝓘(ℝ, E)) p
  refine ⟨fun t => g ^ ⌊t⌋ * f (t - ⌊t⌋), fun t => ?_, by simp [h0 0 hε.le], fun t => ?_⟩
  · set n := ⌊t⌋
    have hn : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ fun u : ℝ => g ^ n * f (u - n) :=
      contMDiff_const.mul (hf.comp (contDiff_id.sub contDiff_const).contMDiff)
    refine (hn t).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (a := n - min ε 1) (b := n + 1)
      (by linarith [Int.floor_le t, lt_min hε one_pos]) (Int.lt_floor_add_one t)] with u hu
    rcases le_or_gt (n : ℝ) u with h | h
    · rw [Int.floor_eq_iff.2 ⟨h, hu.2⟩]
    · have h2 : ⌊u⌋ = n - 1 := Int.floor_eq_iff.2
        ⟨by push_cast; linarith [hu.1, min_le_right ε 1], by push_cast; linarith⟩
      rw [h2, h0 (u - n) (by linarith), h1 _ (by push_cast; linarith [hu.1, min_le_left ε 1]),
        mul_one, ← zpow_add_one, sub_add_cancel]
  · show g ^ ⌊t + 1⌋ * f (t + 1 - ⌊t + 1⌋) = _
    rw [Int.floor_add_one, Int.cast_add, Int.cast_one, add_sub_add_right_eq_sub, add_comm ⌊t⌋,
      zpow_one_add, mul_assoc]

/-- Such a path is the parallel transport of a smooth connection. -/
theorem exists_isLoopTransport {g : G} {d : ℝ → G} (hd : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ d)
    (h0 : d 0 = 1) (hg : ∀ t, d (t + 1) = g * d t) :
    ∃ b : LoopAlgebra E s, IsLoopTransport b d ∧ ∀ t : ℝ,
      Vec.vals hs.out b (t : AddCircle (1 : ℝ)) =
        -(show E from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun u => (d u)⁻¹ * ((d t)⁻¹)⁻¹) t (1 : ℝ)) := by
  obtain ⟨n, ι, 𝔤, e, hι, hinj, hu, h𝔤, hsm, -, he, -⟩ :=
    exists_unitary_lieAlgebra (E := E) (G := G)
  let Q : Matrix (Fin n) (Fin n) ℂ →L[ℝ] E := (e.symm : 𝔤 →L[ℝ] E).comp (WittenVolume.proj 𝔤)
  let v : ℝ → E := fun t => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun u => (d u)⁻¹ * ((d t)⁻¹)⁻¹) t (1 : ℝ)
  have hD : ContDiff ℝ ∞ fun t => ι (d t) := contMDiff_iff_contDiff.1 (hsm.comp hd)
  have hD' : ContDiff ℝ ∞ fun t => ι (d t)⁻¹ := contMDiff_iff_contDiff.1 (hsm.comp hd.inv)
  have hv : ∀ t, deriv (fun u => ι (d u)⁻¹) t = e (v t) * ι (d t)⁻¹ := fun t => by
    rw [deriv_comp_eq_rightDifferential hd.inv hsm t]
    exact (DFunLike.congr_fun (rightDifferential_comp_rep (E := E) (F := id) hι contDiff_id
      (d t)⁻¹) (v t)).trans (by simp [he])
  have hvQ : v = fun t => Q (deriv (fun u => ι (d u)⁻¹) t * ι (d t)) := funext fun t => by
    rw [hv, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
    simp [Q, WittenVolume.proj_apply]
  have hvs : ContDiff ℝ ∞ v := by
    rw [hvQ]
    exact Q.contDiff.comp ((contDiff_infty_iff_deriv.1 hD').2.mul hD)
  have hvp : Periodic v 1 := fun t => by
    have h1 : deriv (fun u => ι (d u)⁻¹) (t + 1) = deriv (fun u => ι (d u)⁻¹) t * ι g⁻¹ := by
      rw [← deriv_comp_add_const]
      simp only [hg, mul_inv_rev, map_mul]
      exact deriv_mul_const ((contDiff_infty_iff_deriv.1 hD').1 t) _
    rw [hvQ]
    simp only [h1, hg, map_mul, mul_assoc]
    rw [← mul_assoc (ι g⁻¹), ← map_mul, inv_mul_cancel, map_one, one_mul]
  obtain ⟨b, hb⟩ := Vec.exists_vals_eq (T := (1 : ℝ)) (s := s) hvs.neg
    (fun t => congrArg Neg.neg (hvp t)) hs.out
  refine ⟨b, isLoopTransport_of_hasDerivAt hι hinj he h0 fun t => ?_, hb⟩
  have h := ((contDiff_infty_iff_deriv.1 hD').1 t).hasDerivAt.star
  simp only [← star_apply_eq_inv hu, star_star] at h
  refine h.congr_deriv ?_
  have h2 := hv t
  simp only [← star_apply_eq_inv hu] at h2
  rw [h2, hb, star_mul, star_star, star_eq_neg_of_mem hu h𝔤 (e _).2, map_neg]
  rfl

/-- The path `h` solves `h⁻¹ dh/dt = A`, `h 0 = 1`, for a connection `A` of class `H^(s-1)`, which
may be a distribution: near each time it is a loop `γ` of class `H^s` whose left logarithmic
derivative `γ⁻¹ dγ = -(γ⁻¹)^* θ̄` is `A` there, that is has the same pairings with the smooth
functions that vanish elsewhere. -/
def IsWeakLoopTransport (A : LoopConnection E s) (h : ℝ → G) : Prop :=
  h 0 = 1 ∧ ∀ t₀ : ℝ, ∃ U ∈ 𝓝 t₀, ∃ γ : SobolevLoop E G s,
    (∀ t ∈ U, h t = γ (t : AddCircle (1 : ℝ))) ∧ ∀ f : testFunctions (1 : ℝ),
      (∀ t : ℝ, f.1 t ≠ 0 → (t : AddCircle (1 : ℝ)) ∈ (fun u : ℝ => (u : AddCircle (1 : ℝ))) '' U) →
      Vec.pairing 1 E (s - 1) A f = Vec.pairing 1 E (s - 1) (-γ⁻¹.rightLogDeriv) f

/-- A solution is unique. -/
theorem IsWeakLoopTransport.eq {A : LoopConnection E s} {h k : ℝ → G}
    (hh : IsWeakLoopTransport A h) (hk : IsWeakLoopTransport A k) : h = k := by
  have hc : IsLocallyConstant fun t => h t * (k t)⁻¹ := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t₀ => ?_
    obtain ⟨U, hU, γ, hγ, hγA⟩ := hh.2 t₀
    obtain ⟨W, hW, δ, hδ, hδA⟩ := hk.2 t₀
    have hη : (γ * δ⁻¹).rightLogDeriv = Vec.bilin (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) hs.out
        (abs_sub_one_le hs.out) (γ.comp (adjointMap E) contMDiff_adjointMap)
          (δ⁻¹.rightLogDeriv - γ⁻¹.rightLogDeriv) := by
      have h := SobolevLoop.rightLogDeriv_inv γ⁻¹
      rw [inv_inv] at h
      rw [SobolevLoop.rightLogDeriv_mul, h, map_sub, neg_add_eq_sub]
    have hev := SobolevLoop.eventually_apply_eq (β := γ * δ⁻¹) (inter_mem hU hW) fun f hf => by
      rw [hη]
      refine pairing_bilin_eq_zero hs.out _ _ fun g hg => ?_
      have h1 := hγA g fun t ht => image_mono inter_subset_left (hf t fun h => ht (hg _ h))
      have h2 := hδA g fun t ht => image_mono inter_subset_right (hf t fun h => ht (hg _ h))
      rw [map_neg, LinearMap.neg_apply] at h1 h2
      rw [map_sub, LinearMap.sub_apply, ← neg_eq_iff_eq_neg.2 h1, ← neg_eq_iff_eq_neg.2 h2,
        sub_self]
    filter_upwards [hev, inter_mem hU hW] with t ht htU
    rw [hγ t htU.1, hδ t htU.2, hγ t₀ (mem_of_mem_nhds hU), hδ t₀ (mem_of_mem_nhds hW)]
    exact ht
  funext t
  have ht := hc.apply_eq_of_preconnectedSpace t 0
  simp only [hh.1, hk.1, inv_one, mul_one] at ht
  exact mul_inv_eq_one.1 ht

/-- **The holonomy is the solution of its differential equation.** -/
theorem isWeakLoopTransport_iff {A : LoopConnection E s} {h : ℝ → G} :
    IsWeakLoopTransport A h ↔ h = loopHolonomy A := by
  suffices key : IsWeakLoopTransport A (loopHolonomy A : ℝ → G) from
    ⟨fun h => h.eq key, fun h => h ▸ key⟩
  have h0 : (loopHolonomy A 0 : G) = 1 := by
    obtain ⟨n, ι, 𝔤, e, hι, hinj, hu, h𝔤, -, -, he, -⟩ :=
      exists_unitary_lieAlgebra (E := E) (G := G)
    exact hinj ((rep_loopHolonomy hι hinj hu h𝔤 he A 0).trans
      ((transport_zero hs.out _).trans (map_one ι).symm))
  -- a smooth connection with the same holonomy
  obtain ⟨d, hd, hd0, hdg⟩ := exists_contMDiff_shift (E := E) (g := (loopHolonomy A 1 : G))
    ⟨⟨fun t => loopHolonomy A t, (continuous_loopHolonomy_apply A).comp continuous_subtype_val⟩,
      h0, rfl⟩
  obtain ⟨b, hb, hbv⟩ := exists_isLoopTransport (s := s) hd hd0 hdg
  have hbd : (loopHolonomy (Vec.incl (sub_le_self s zero_le_one) b) : ℝ → G) = d :=
    (existsUnique_isHolonomy.choose_spec.1.2 b).eq hb
  obtain ⟨γ, hγ, hγA⟩ := (loopHolonomy_eq_iff (Vec.incl (sub_le_self s zero_le_one) b) A).1
    (by rw [hbd, ← zero_add (1 : ℝ), hdg, hd0, mul_one, zero_add] : (loopHolonomy _ 1 : G) = _)
  have hA : ∀ t, (loopHolonomy A t : G) = d t * (γ (t : AddCircle (1 : ℝ)))⁻¹ := fun t => by
    rw [← hγA, loopHolonomy_gaugeAction_apply, hbd, show γ (0 : AddCircle (1 : ℝ)) = 1 from hγ,
      one_mul]
  refine ⟨h0, fun t₀ => ?_⟩
  obtain ⟨ρ, hρ, hρp, hρt⟩ := exists_localTime t₀
  obtain ⟨U, hU, hUo, htU⟩ := eventually_nhds_iff.1 hρt
  have hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ fun t => (d (ρ t))⁻¹ := (hd.comp hρ.contMDiff).inv
  obtain ⟨δ, hδ⟩ := SobolevLoop.exists_apply_eq (s := s) hc fun t => by simp [hρp t]
  obtain ⟨a, ha, hav⟩ := SobolevLoop.rightLogDeriv_of_contMDiff hc hδ
  refine ⟨U, hUo.mem_nhds htU, δ⁻¹ * γ⁻¹, fun t ht => ?_, fun f hf => ?_⟩
  · rw [hA, SobolevLoop.mul_apply, SobolevLoop.inv_apply, SobolevLoop.inv_apply, hδ, inv_inv,
      hU t ht]
  -- the two connections differ by the adjoint action on a function that vanishes on `U`
  have hz : ∀ u ∈ U, Vec.vals hs.out (b + a) (u : AddCircle (1 : ℝ)) = 0 := fun u hu => by
    have he : (fun w => (d (ρ w))⁻¹ * ((d (ρ u))⁻¹)⁻¹) =ᶠ[𝓝 u] fun w => (d w)⁻¹ * ((d u)⁻¹)⁻¹ :=
      eventually_of_mem (hUo.mem_nhds hu) fun w hw => by simp only [hU w hw, hU u hu]
    rw [map_add, ContinuousMap.add_apply, hbv, hav, he.mfderiv_eq]
    exact neg_add_cancel _
  have hdiff : A - -(δ⁻¹ * γ⁻¹)⁻¹.rightLogDeriv = Vec.bilin (ContinuousLinearMap.id ℝ (E →L[ℝ] E))
      hs.out (abs_sub_one_le hs.out) (γ.comp (adjointMap E) contMDiff_adjointMap)
        (Vec.incl (sub_le_self s zero_le_one) (b + a)) := by
    rw [mul_inv_rev, inv_inv, inv_inv, SobolevLoop.rightLogDeriv_mul, ha, ← hγA,
      SobolevLoop.gaugeAction, map_add, map_add]
    abel
  rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub, hdiff]
  refine pairing_bilin_eq_zero hs.out _ _ fun g hg => ?_
  rw [Vec.pairing_incl hs.out]
  refine (intervalIntegral.integral_congr fun t _ => ?_).trans intervalIntegral.integral_zero
  by_cases ht : f.1 t = 0
  · simp [hg _ ht]
  · obtain ⟨u, hu, hut⟩ := hf t ht
    simp only [← hut, hz u hu, smul_zero]

/-- **For a connection of class `H^s` the equation is the classical one.** -/
theorem isWeakLoopTransport_incl_iff {b : LoopAlgebra E s} {h : ℝ → G} :
    IsWeakLoopTransport (Vec.incl (sub_le_self s zero_le_one) b) h ↔ IsLoopTransport b h := by
  have hb := (existsUnique_isHolonomy (E := E) (G := G) (s := s)).choose_spec.1.2 b
  exact isWeakLoopTransport_iff.trans ⟨fun h => h ▸ hb, fun h => h.eq hb⟩

end LieGroup

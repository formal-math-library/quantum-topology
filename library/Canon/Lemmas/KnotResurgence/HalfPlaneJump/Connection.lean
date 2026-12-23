import Canon.Lemmas.KnotResurgence.HalfPlaneJump.Crossing

/-!
# The Stokes matrices connect the sums across the half-planes

Let `S` be the Stokes constants of a finite family whose Borel transforms have one exponential type
in all sectors without singular points.  The rays of its singular points accumulate at the imaginary
axis.  Nevertheless the Stokes matrices `S⁺` and `S⁻` composed of `S` connect the Borel sums across
the upper and across the lower half-plane.

## Main results

* `Resurgence.ExponentialFamily.IsStokesData.hasHalfPlaneJump`: the two connection formulas.
-/

open Complex Filter Set
open scoped Real Topology

noncomputable section

namespace Resurgence.ExponentialFamily

open PowerSeries

variable {J : Type*} {F : ExponentialFamily J} {S : J → J → ℤ → ℂ} {A : ℝ}

/-- The weights of the singular points on one side of the real axis have a common local bound. -/
theorem exists_bound_halfPlane [Finite J] {B C θ R : ℝ} (hθ : Real.sin θ = 0)
    (hS : ∀ a b k, ‖S a b k‖ ≤ C * Real.exp (B * |(k : ℝ)|)) (hR0 : 0 ≤ R) (hR : B + 1 ≤ R) {x : ℂ}
    (hx : R < (Circle.exp (θ + π / 2) * x).re) :
    ∃ m : J → J → ℤ → ℂ, (Summable fun q : J × J × ℤ => m q.1 q.2.1 q.2.2) ∧
      ∀ᶠ z in 𝓝 x, ∀ a b k, 0 ≤ Real.cos θ * (F.singularPoint a b k).im →
        ‖F.jumpWeight S z a b k‖ ≤ ‖m a b k‖ := by
  obtain ⟨M, hM⟩ := (finite_range fun p : J × J => |(F.singularPoint p.1 p.2 0).re|).bddAbove
  obtain ⟨N, hN⟩ := (finite_range fun p : J × J => |(F.singularPoint p.1 p.2 0).im|).bddAbove
  have hc : Real.cos θ ^ 2 = 1 := by simpa [hθ] using Real.sin_sq_add_cos_sq θ
  set K := M * (‖x‖ + 1) + R * N with hK
  refine ⟨fun _ _ k => ((C * Real.exp K * Real.exp (-|(k : ℝ)|) : ℝ) : ℂ), ?_, ?_⟩
  · have h1 : Summable fun k : ℤ => Real.exp (-|(k : ℝ)|) := by
      refine Summable.of_nat_of_neg ?_ ?_ <;> simpa using Real.summable_exp_neg_nat
    have h2 : Summable fun _ : J => (1 : ℝ) := Summable.of_finite
    have h3 := h2.mul_of_nonneg (h2.mul_of_nonneg h1 (fun _ => zero_le_one) fun _ =>
      (Real.exp_pos _).le) (fun _ => zero_le_one) fun q => by positivity
    refine ofRealCLM.summable ((h3.mul_left (C * Real.exp K)).congr fun q => ?_)
    simp only [one_mul]
    rfl
  have e1 : ∀ᶠ z in 𝓝 x, ‖z‖ < ‖x‖ + 1 :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  filter_upwards [e1, (isOpen_halfPlane R (θ + π / 2)).mem_nhds hx] with z h1 h2 a b k h3
  have h4 : R < -(Real.cos θ * z.im) := by
    simpa [hθ, mul_re, LogLaplace.re_circle, LogLaplace.im_circle, Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two] using h2
  have h5 : (F.singularPoint a b k).re = (F.singularPoint a b 0).re := by simp [singularPoint]
  have h6 : 2 * π * |(k : ℝ)| - N ≤ Real.cos θ * (F.singularPoint a b k).im := by
    have h7 : |Real.cos θ| = 1 := by
      rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, hc, one_pow]
    rw [← abs_of_nonneg h3, abs_mul, h7, one_mul,
      FurtherProofs.StokesIntegrality.im_singularPoint]
    have h8 := abs_sub_abs_le_abs_sub (2 * π * (k : ℝ)) (-(F.singularPoint a b 0).im)
    rw [sub_neg_eq_add, abs_neg, abs_mul, abs_of_pos Real.two_pi_pos, add_comm (2 * π * (k : ℝ))]
      at h8
    linarith [hN (mem_range_self (a, b))]
  have h9 : (-(F.singularPoint a b k * z)).re ≤ K - (B + 1) * |(k : ℝ)| := by
    have h10 : -((F.singularPoint a b 0).re * z.re) ≤ M * (‖x‖ + 1) := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul]
      exact mul_le_mul (hM (mem_range_self (a, b))) ((abs_re_le_norm z).trans h1.le) (abs_nonneg _)
        ((abs_nonneg _).trans (hM (mem_range_self (a, b))))
    have h11 : (F.singularPoint a b k).im * z.im =
        -(Real.cos θ * (F.singularPoint a b k).im * -(Real.cos θ * z.im)) := by
      linear_combination -(F.singularPoint a b k).im * z.im * hc
    have h12 : (2 * π * |(k : ℝ)| - N) * R ≤
        Real.cos θ * (F.singularPoint a b k).im * -(Real.cos θ * z.im) :=
      (mul_le_mul_of_nonneg_right h6 hR0).trans (mul_le_mul_of_nonneg_left h4.le h3)
    have h13 : (B + 1) * |(k : ℝ)| ≤ 2 * π * |(k : ℝ)| * R := by
      have h14 : R ≤ 2 * π * R := le_mul_of_one_le_left hR0 (by linarith [Real.pi_gt_three])
      have h15 := mul_le_mul_of_nonneg_right (hR.trans h14) (abs_nonneg (k : ℝ))
      linarith
    rw [neg_re, mul_re, h5, h11]
    linarith
  rw [jumpWeight, norm_mul, norm_exp, norm_real]
  refine (mul_le_mul (hS a b k) (Real.exp_le_exp.2 h9) (Real.exp_pos _).le
    ((norm_nonneg _).trans (hS a b k))).trans ((le_of_eq ?_).trans (le_abs_self _))
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  ring_nf

/-- A direction of an open half turn is off the axis. -/
theorem cos_mul_cos_pos {θ x : ℝ} (hθ : Real.sin θ = 0) (hx : x ∈ Ioo (θ - π / 2) (θ + π / 2)) :
    0 < Real.cos θ * Real.cos x := by
  have hc : Real.cos θ ^ 2 = 1 := by simpa [hθ] using Real.sin_sq_add_cos_sq θ
  have h := Real.cos_pos_of_mem_Ioo (x := x - θ) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rwa [Real.cos_sub, hθ, mul_zero, add_zero, mul_comm] at h

/-- The directions of a half turn from the real axis are on one side of it. -/
theorem cos_mul_sin_nonneg {θ x : ℝ} (hθ : Real.sin θ = 0) (hx : x ∈ Icc θ (θ + π)) :
    0 ≤ Real.cos θ * Real.sin x := by
  have h := Real.sin_nonneg_of_nonneg_of_le_pi (x := x - θ) (by linarith [hx.1])
    (by linarith [hx.2])
  rwa [Real.sin_sub, hθ, mul_zero, sub_zero, mul_comm] at h

/-- A function that gives the sums in the directions just below `θ` continues these sums. -/
theorem continuesSumsBelow_of_forall {f : PowerSeries ℂ} {G : ℂ → ℂ} {R β θ δ : ℝ} (hR : 0 ≤ R)
    (hG : DifferentiableOn ℂ G {z | R < (Circle.exp β * z).re}) (hδ : 0 < δ)
    (h : ∀ x ∈ Ioo (θ - δ) θ, ∀ z : ℂ, R < (Circle.exp β * z).re → A < (Circle.exp x * z).re →
      HasBorelSumAlong f z⁻¹ (x - (z⁻¹).arg) (G z)) :
    f.ContinuesSumsBelow θ {τ | R < (Circle.exp β * τ⁻¹).re} fun τ => G τ⁻¹ := by
  have h0 {τ : ℂ} (hτ : R < (Circle.exp β * τ⁻¹).re) : τ ≠ 0 := by
    rintro rfl
    rw [inv_zero, mul_zero, zero_re] at hτ
    exact hτ.not_ge hR
  refine ⟨fun τ hτ => ?_, δ, hδ, fun x hx η hη => ⟨η / (|A| + 1), by positivity,
    fun τ hτ h1 h2 => ?_⟩⟩
  · exact ((hG.analyticAt ((isOpen_halfPlane R β).mem_nhds hτ)).comp
      (analyticAt_inv (h0 hτ))).analyticWithinAt
  · have h3 : (Circle.exp x * τ⁻¹ : ℂ) = (τ * Circle.exp (-x))⁻¹ := by
      rw [mul_inv, ← Circle.coe_inv, ← Circle.exp_neg, neg_neg, mul_comm]
    have hτ0 := norm_pos_iff.2 (h0 hτ)
    have h4 := h x hx τ⁻¹ hτ (by
      rw [h3, inv_re, normSq_eq_norm_sq, norm_mul, Circle.norm_coe, mul_one,
        lt_div_iff₀ (by positivity)]
      refine lt_of_lt_of_le ?_ h2
      have h5 := mul_lt_mul_of_pos_right ((lt_div_iff₀ (by positivity)).1 h1) hτ0
      nlinarith [le_abs_self A, sq_nonneg ‖τ‖])
    rwa [inv_inv] at h4

section Main

variable [Finite J] (hA0 : 0 ≤ A)
  (hF : ∀ (σ : J) (a b : ℝ), a < b → (∀ φ ∈ Ioo a b, ∀ t : ℝ, 0 < t →
      ∀ σ' k, F.singularPoint σ σ' k ≠ t * Circle.exp φ) →
    ∃ g : ℂ → ℂ, HasFPowerSeriesAt g (borelSeries (F.series σ)) 0 ∧
      ∀ a' b', a < a' → b' < b → ∃ C : ℝ, ∀ φ ∈ Icc a' b', ∀ t : ℝ, 0 ≤ t →
        AnalyticAt ℂ g (t * Circle.exp φ) ∧ ‖g (t * Circle.exp φ)‖ ≤ C * Real.exp (A * t))

include hA0 hF in
/-- The connection formula across the half-plane of the directions from `θ` to `θ + π`. -/
theorem IsStokesData.exists_hasHalfPlaneJump (hS : F.IsStokesData S) {B C : ℝ}
    (hSb : ∀ a b k, ‖S a b k‖ ≤ C * Real.exp (B * |(k : ℝ)|)) {θ : ℝ} (hθ : Real.sin θ = 0) :
    ∃ R > 0, F.HasHalfPlaneJump (F.stokesMatrix S (rays (Ico θ (θ + π)))) θ
      {τ | R < (Circle.exp (θ + π / 2) * τ⁻¹).re} := by
  obtain ⟨L, hL⟩ := hS.exists_isDirectionSums hA0 hF
  set β := θ + π / 2 with hβ
  have hπ := Real.pi_pos
  obtain ⟨R, hRA, hRB, hR0⟩ : ∃ R, A ≤ R ∧ B + 1 ≤ R ∧ 0 < R := ⟨max (max A (B + 1)) 1,
    (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
    one_pos.trans_le (le_max_right _ _)⟩
  set U : Set ℂ := {z | R < (Circle.exp β * z).re} with hU
  have hUo : IsOpen U := isOpen_halfPlane R β
  have hw := differentiable_jumpWeight (F := F) S
  -- the weights have local bounds
  have hb {s : Set ℝ} (hs : s ⊆ Icc θ (θ + π)) (x : ℂ) (hx : x ∈ U) :
      ∃ m : J → J → ℤ → ℂ, (Summable fun q : J × J × ℤ => m q.1 q.2.1 q.2.2) ∧
        ∀ᶠ z in 𝓝 x, ∀ a b k, F.singularPoint a b k ∈ rays s →
          ‖F.jumpWeight S z a b k‖ ≤ ‖m a b k‖ := by
    obtain ⟨m, h1, h2⟩ := exists_bound_halfPlane hθ hSb hR0.le hRB hx
    refine ⟨m, h1, h2.mono fun z hz a b k ⟨y, hy, t, ht, h⟩ => hz a b k ?_⟩
    rw [h, im_ofReal_mul, LogLaplace.im_circle, mul_left_comm]
    exact mul_nonneg ht.le (cos_mul_sin_nonneg hθ (hs hy))
  have hhull {φ φ' x : ℝ} {z : ℂ} (hπ : φ' - φ < π) (hx : x ∈ Icc φ φ')
      (h1 : A < (Circle.exp φ * z).re) (h2 : A < (Circle.exp φ' * z).re) :
      A < (Circle.exp x * z).re :=
    (lt_min h1 h2).trans_le (min_le_re_exp_mul hπ hx (hA0.trans h1.le) (hA0.trans h2.le))
  -- the sums just below the imaginary axis
  have hψ (z : ℂ) (hz : z ∈ U) : ∃ ψ ∈ Ioo θ β, A < (Circle.exp ψ * z).re := by
    obtain ⟨ψ, h2, h3⟩ := (((eventually_mem_halfPlane (hRA.trans_lt hz)).filter_mono
      nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT (by linarith : θ < β))).exists
    exact ⟨ψ, h3, h2⟩
  choose! ψ hψ hψz using hψ
  let E (σ : J) (z : ℂ) : ℂ :=
    F.pathSum (F.jumpWeight S z) (rays (Ico (ψ z) β)) (fun a => L (ψ z) a z) σ
  have hcos {x : ℝ} (hx : x ∈ Ioo (θ - π / 2) β) : Real.cos x ≠ 0 := fun h => by
    have h1 := cos_mul_cos_pos hθ hx
    rw [h, mul_zero] at h1
    exact h1.false
  have hsub {φ : ℝ} (hφ : θ ≤ φ) : Ico φ β ⊆ Icc θ (θ + π) := fun x hx =>
    ⟨hφ.trans hx.1, by linarith [hx.2]⟩
  have hE (z : ℂ) (hz : z ∈ U) (φ : ℝ) (hφ : φ ∈ Ico θ β) (hφz : A < (Circle.exp φ * z).re) :
      (fun σ => E σ z) = F.pathSum (F.jumpWeight S z) (rays (Ico φ β)) fun a => L φ a z := by
    have key {φ φ' : ℝ} (h : φ ≤ φ') (hφ : θ ≤ φ) (hφ' : φ' < β) (h1 : A < (Circle.exp φ * z).re)
        (h2 : A < (Circle.exp φ' * z).re) :
        F.pathSum (F.jumpWeight S z) (rays (Ico φ' β)) (fun a => L φ' a z) =
          F.pathSum (F.jumpWeight S z) (rays (Ico φ β)) fun a => L φ a z := by
      obtain ⟨m, hm, hx⟩ := hb (hsub hφ) z hz
      have hx := hx.self_of_nhds
      have hu := Ico_union_Ico_eq_Ico h hφ'.le
      rw [hL.eq_pathSum h (by linarith) (fun x hx => hcos ⟨by linarith [hx.1], hx.2.trans_lt hφ'⟩)
        (fun x hx => hhull (by linarith) hx h1 h2) hm fun a b k hq =>
          hx a b k (rays_mono (Ico_subset_Ico_right hφ'.le) hq), ← hu,
        pathSum_rays_union (α := φ) _ (fun x hx y hy => hy.2.trans_le hx.1) hm (by rwa [hu])]
      rw [hu]
      exact Ico_subset_Ico_right (by linarith)
    have h1 := hψ z hz
    rcases le_total φ (ψ z) with h | h
    · exact key h hφ.1 h1.2 hφz (hψz z hz)
    · exact (key h h1.1.le hφ.2 (hψz z hz) hφz).symm
  have hLd {x : ℝ} (hx : Real.cos x ≠ 0) (σ : J) :
      DifferentiableOn ℂ (L x σ) {z | A < (Circle.exp x * z).re} := by
    obtain ⟨δ, hδ, -, h, -⟩ := hL x hx
    exact (h σ).differentiableOn ⟨by linarith, le_rfl⟩ (by linarith)
  have hEd (σ : J) : DifferentiableOn ℂ (E σ) U := by
    intro x hx
    have h1 := hψ x hx
    have hV : IsOpen (U ∩ {z | A < (Circle.exp (ψ x) * z).re}) := hUo.inter (isOpen_halfPlane A _)
    have h2 := differentiableOn_pathSum hV (w := F.jumpWeight S) (H := rays (Ico (ψ x) β))
      (fun a b k => (hw a b k).differentiableOn) (v := L (ψ x)) (fun a =>
        (hLd (hcos ⟨by linarith [h1.1], h1.2⟩) a).mono inter_subset_right)
      (fun y hy => hb (hsub h1.1.le) y hy.1) σ
    refine ((h2.differentiableAt (hV.mem_nhds ⟨hx, hψz x hx⟩)).congr_of_eventuallyEq
      ?_).differentiableWithinAt
    filter_upwards [hV.mem_nhds ⟨hx, hψz x hx⟩] with z hz
    exact congrFun (hE z hz.1 _ ⟨h1.1.le, h1.2⟩ hz.2) σ
  -- the sums just below `θ`
  have hh (a b : J) (k : ℤ) (hq : F.singularPoint a b k ∈ rays (Ico θ β)) :
      Real.cos θ * (F.action b / (2 * π * I)).re < Real.cos θ * (F.action a / (2 * π * I)).re := by
    obtain ⟨x, hx, t, ht, h⟩ := hq
    have h1 := congrArg re h
    rw [re_ofReal_mul, LogLaplace.re_circle] at h1
    have h2 : (F.singularPoint a b k).re =
        (F.action a / (2 * π * I)).re - (F.action b / (2 * π * I)).re := by
      simp [singularPoint, sub_div]
    rw [← sub_pos, ← mul_sub, ← h2, h1, mul_left_comm]
    exact mul_pos ht (cos_mul_cos_pos hθ ⟨by linarith [hx.1], hx.2⟩)
  obtain ⟨G, hGd, hG⟩ := exists_pathSum_eq hh hUo (fun a b k => (hw a b k).differentiableOn) hEd
    (hb (hsub le_rfl))
  -- the sums above the imaginary axis
  have hcos' {x : ℝ} (hx : x ∈ Ioo β (β + π)) : Real.cos x ≠ 0 := fun h => by
    have h1 := cos_mul_cos_pos (θ := θ + π) (x := x) (by rw [Real.sin_add_pi, hθ, neg_zero])
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [h, mul_zero] at h1
    exact h1.false
  have haxis (φ : ℝ) (hφ : φ ∈ Ioo β (θ + π)) (z : ℂ) (hz : z ∈ U)
      (hφz : A < (Circle.exp φ * z).re) :
      (fun σ => L φ σ z) = F.pathSum (F.jumpWeight S z) (rays (Ico β φ)) fun σ => E σ z := by
    have hV : IsOpen (U ∩ {z | A < (Circle.exp φ * z).re}) := hUo.inter (isOpen_halfPlane A _)
    have hsφ : Ico β φ ⊆ Ico θ (θ + π) := fun x hx => ⟨by linarith [hx.1], hx.2.trans hφ.2⟩
    refine funext fun σ => eqOn_of_eventually_ray hV
      ((convex_halfPlane R β).inter (convex_halfPlane A φ))
      ((hLd (hcos' ⟨hφ.1, by linarith [hφ.2]⟩) σ).mono inter_subset_right)
      (differentiableOn_pathSum hV (fun a b k => (hw a b k).differentiableOn)
        (fun a => (hEd a).mono inter_subset_left)
        (fun y hy => hb (hsφ.trans Ico_subset_Icc_self) y hy.1) σ)
      (Circle.coe_ne_zero (Circle.exp (-β))) ?_ ⟨hz, hφz⟩
    have hc := Real.cos_pos_of_mem_Ioo (x := φ - β) ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
    filter_upwards [hS.hasRayJump β, eventually_gt_atTop R,
      eventually_gt_atTop (A / Real.cos (φ - β))] with u ⟨upper, lower, h1, h2⟩ hu hu'
    set x : ℂ := u * Circle.exp (-β) with hx
    have hre (y : ℝ) : (Circle.exp y * x).re = u * Real.cos (y - β) := by
      rw [hx, mul_left_comm, ← Circle.coe_mul, ← Circle.exp_add, re_ofReal_mul,
        LogLaplace.re_circle, sub_eq_add_neg]
    have hxU : x ∈ U := by
      simp only [hU, mem_ofPred_eq, hre, sub_self, Real.cos_zero, mul_one]
      exact hu
    have hxφ : A < (Circle.exp φ * x).re := by
      rw [hre]
      exact (div_lt_iff₀ hc).1 hu'
    refine ⟨⟨hxU, hxφ⟩, ?_⟩
    have hu0 : 0 < u := hR0.trans hu
    have huA : A < u := hRA.trans_lt hu
    have hxβ : A < (Circle.exp β * x).re := hRA.trans_lt hxU
    obtain ⟨m, hm, hmx⟩ := hb subset_rfl x hxU
    have hmx := hmx.self_of_nhds
    have hlower : (fun a => E a x) = lower := hL.eq_of_lateralLimit hu0 huA hm
      (α := θ) ⟨by linarith, by linarith⟩ (fun y hy => hcos ⟨by linarith [hy.1], hy.2⟩)
      (fun a b k hq => hmx a b k (rays_mono (hsub le_rfl) hq)) (fun a => (h1 a).2) (by
        filter_upwards [Ioo_mem_nhdsLT (by linarith : θ < β),
          nhdsWithin_le_nhds (eventually_mem_halfPlane hxβ)] with y hy hy'
        exact hE x hxU y ⟨hy.1.le, hy.2⟩ hy')
    have hupper := hL.eq_pathSum_of_lateralLimit hu0 huA hm ⟨hφ.1, by linarith [hφ.2]⟩
      (fun y hy => hcos' ⟨hy.1, by linarith [hy.2, hφ.2]⟩)
      (fun y hy => hhull (by linarith [hφ.2]) (Ioc_subset_Icc_self hy) hxβ hxφ)
      (fun a b k hq => hmx a b k (rays_mono
        ((Ioo_subset_Ico_self.trans hsφ).trans Ico_subset_Icc_self) hq)) fun a => (h1 a).1
    have h5 : {β} ∪ Ioo β φ = Ico β φ := by rw [singleton_union, Ioo_insert_left hφ.1]
    rw [congrFun hupper σ, ← pathSum_ray h2, ← hlower, ← h5,
      pathSum_rays_union (α := θ) (by rwa [h5])
      (fun v hv y hy => by rw [mem_singleton_iff.1 hy]; exact hv.1) hm fun a b k hq =>
        hmx a b k (rays_mono (by rw [h5]; exact hsφ.trans Ico_subset_Icc_self) hq)]
  -- the two sums
  have hs1 : Ico θ β ∪ Ico β (θ + π) = Ico θ (θ + π) :=
    Ico_union_Ico_eq_Ico (by linarith) (by linarith)
  have hs2 : Ico β (θ + π) ⊆ Ico θ (θ + π) := by
    rw [← hs1]
    exact subset_union_right
  have hcθ : Real.cos θ ≠ 0 := hcos ⟨by linarith, by linarith⟩
  refine ⟨R, hR0, fun σ τ => F.pathSum (F.jumpWeight S τ⁻¹) (rays (Ico β (θ + π)))
    (fun a => E a τ⁻¹) σ, fun σ τ => G σ τ⁻¹, fun σ => ⟨?_, ?_⟩, fun τ hτ σ => ?_⟩
  · obtain ⟨δ, hδ, h1, h2, -⟩ := hL (θ + π) (hcos' ⟨by linarith, by linarith⟩)
    refine continuesSumsBelow_of_forall (A := A) hR0.le (δ := min δ (π / 2))
      (G := fun z => F.pathSum (F.jumpWeight S z) (rays (Ico β (θ + π))) (fun a => E a z) σ)
      (differentiableOn_pathSum hUo (fun a b k => (hw a b k).differentiableOn) hEd
        (hb (hs2.trans Ico_subset_Icc_self)) σ) (lt_min hδ (by linarith)) fun x hx z hz hz' => ?_
    have hx1 : x ∈ Ioo (θ + π - δ) (θ + π) := ⟨by linarith [hx.1, min_le_left δ (π / 2)], hx.2⟩
    have hx2 : x ∈ Ioo β (θ + π) := ⟨by linarith [hx.1, min_le_right δ (π / 2)], hx.2⟩
    obtain ⟨d, hd, -, h3, -⟩ := hL x (hcos' ⟨hx2.1, by linarith [hx2.2]⟩)
    have h4 : F.pathSum (F.jumpWeight S z) (rays (Ico β x)) (fun a => E a z) =
        F.pathSum (F.jumpWeight S z) (rays (Ico β (θ + π))) fun a => E a z :=
      pathSum_rays_congr (Ico_subset_Ico_right hx.2.le) fun v hv hv' => by
        have hv1 : x ≤ v := le_of_not_gt fun h => hv' ⟨hv.1, h⟩
        exact (h1 v ⟨hx1.1.trans_le hv1, hv.2.trans (lt_add_of_pos_right _ hδ)⟩).2 hv.2.ne
    rw [← congrFun h4 σ, ← congrFun (haxis x hx2 z hz hz') σ, (h2 σ).eq_of_mem hx1 hd (h3 σ) hz']
    exact (h2 σ x hx1 z hz').2
  · obtain ⟨δ, hδ, h1, h2, -⟩ := hL θ hcθ
    refine continuesSumsBelow_of_forall (A := A) hR0.le (δ := min δ (π / 2)) (hGd σ)
      (lt_min hδ (by linarith)) fun x hx z hz hz' => ?_
    have h3 := hψ z hz
    have h4 := hhull (by linarith [hx.1, h3.2, min_le_right δ (π / 2)]) ⟨hx.2.le, h3.1.le⟩ hz'
      (hψz z hz)
    obtain ⟨m, hm, hmx⟩ := hb (hsub le_rfl) z hz
    have h5 := eq_of_pathSum_eq hh hm hmx.self_of_nhds
      ((hG z hz).trans (hE z hz θ ⟨le_rfl, by linarith⟩ h4))
    rw [congrFun h5 σ]
    exact (h2 σ x ⟨by linarith [hx.1, min_le_left δ (π / 2)], hx.2⟩ z hz').2
  · obtain ⟨m, hm, hmx⟩ := hb Ico_subset_Icc_self τ⁻¹ hτ
    have hmx := hmx.self_of_nhds
    have h1 : F.pathSum (F.jumpWeight S τ⁻¹) (rays (Ico θ (θ + π))) (fun a => G a τ⁻¹) =
        F.pathSum (F.jumpWeight S τ⁻¹) (rays (Ico β (θ + π))) fun a => E a τ⁻¹ := by
      rw [← hs1, pathSum_rays_union (α := θ) (by rw [hs1]) (fun x hx y hy => hy.2.trans_le hx.1) hm
        (by rwa [hs1]), hG _ hτ]
    have h2 : |Real.cos θ| = 1 := by
      have h3 : Real.cos θ ^ 2 = 1 := by simpa [hθ] using Real.sin_sq_add_cos_sq θ
      rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, h3, one_pow]
    have h3 : ∀ z ∈ rays (Ico θ (θ + π)), 0 ≤ Real.cos θ * z.im := by
      rintro _ ⟨x, hx, t, ht, rfl⟩
      rw [im_ofReal_mul, LogLaplace.im_circle, mul_left_comm]
      exact mul_nonneg ht.le (cos_mul_sin_nonneg hθ (Ico_subset_Icc_self hx))
    have h4 := hasSum_pathSum (w := F.jumpWeight S τ⁻¹) h2 h3 S (fun a b k => rfl) hm hmx
      (fun a => G a τ⁻¹) σ
    rw [h1] at h4
    exact h4.congr_fun fun p => by rw [neg_div, div_eq_mul_inv]

end Main

/-- **The Stokes matrices connect the sums across the half-planes.**  Let the Borel transforms of a
finite family continue to all sectors without singular points and have one exponential type `A`
there, and let `S` be its Stokes constants, of at most exponential growth.  Then the Stokes matrix
`S⁺` gives the automorphism across the upper half-plane and `S⁻` that across the lower one. -/
theorem IsStokesData.hasHalfPlaneJump [Finite J] (hS : F.IsStokesData S) {A B C : ℝ}
    (hF : ∀ (σ : J) (a b : ℝ), a < b → (∀ φ ∈ Ioo a b, ∀ t : ℝ, 0 < t →
        ∀ σ' k, F.singularPoint σ σ' k ≠ t * Circle.exp φ) →
      ∃ g : ℂ → ℂ, HasFPowerSeriesAt g (borelSeries (F.series σ)) 0 ∧
        ∀ a' b', a < a' → b' < b → ∃ C : ℝ, ∀ φ ∈ Icc a' b', ∀ t : ℝ, 0 ≤ t →
          AnalyticAt ℂ g (t * Circle.exp φ) ∧ ‖g (t * Circle.exp φ)‖ ≤ C * Real.exp (A * t))
    (hSb : ∀ σ σ' k, ‖S σ σ' k‖ ≤ C * Real.exp (B * |(k : ℝ)|)) :
    F.HasUpperHalfPlaneJump (F.upperStokesMatrix S) ∧
      F.HasLowerHalfPlaneJump (F.lowerStokesMatrix S) := by
  have hF' (σ : J) (a b : ℝ) (hab : a < b) (h : ∀ φ ∈ Ioo a b, ∀ t : ℝ, 0 < t →
      ∀ σ' k, F.singularPoint σ σ' k ≠ t * Circle.exp φ) :
      ∃ g : ℂ → ℂ, HasFPowerSeriesAt g (borelSeries (F.series σ)) 0 ∧
        ∀ a' b', a < a' → b' < b → ∃ C : ℝ, ∀ φ ∈ Icc a' b', ∀ t : ℝ, 0 ≤ t →
          AnalyticAt ℂ g (t * Circle.exp φ) ∧ ‖g (t * Circle.exp φ)‖ ≤ C * Real.exp (|A| * t) := by
    refine (hF σ a b hab h).imp fun g hg => ⟨hg.1, fun a' b' ha hb => (hg.2 a' b' ha hb).imp
      fun C hC φ hφ t ht => ⟨(hC φ hφ t ht).1, (hC φ hφ t ht).2.trans ?_⟩⟩
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self A) ht))
      (nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hC φ hφ t ht).2) (Real.exp_pos _))
  constructor
  · obtain ⟨R, hR, h⟩ := hS.exists_hasHalfPlaneJump (abs_nonneg A) hF' hSb Real.sin_zero
    rw [zero_add, zero_add, ← upperHalf_eq_rays] at h
    have hU : {τ : ℂ | R < (-1 / τ).im} = {τ : ℂ | R < (Circle.exp (π / 2) * τ⁻¹ : ℂ).re} := by
      ext τ
      rw [mem_ofPred_eq, mem_ofPred_eq, mul_re, LogLaplace.re_circle, LogLaplace.im_circle,
        Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_sub, neg_div, one_div,
        neg_im]
    exact ⟨R, hR, hU ▸ h⟩
  · obtain ⟨R, hR, h⟩ := hS.exists_hasHalfPlaneJump (abs_nonneg A) hF' hSb Real.sin_pi
    rw [← two_mul, ← lowerHalf_eq_rays] at h
    have hU : {τ : ℂ | (-1 / τ).im < -R} = {τ : ℂ | R < (Circle.exp (π + π / 2) * τ⁻¹ : ℂ).re} := by
      ext τ
      rw [mem_ofPred_eq, mem_ofPred_eq, mul_re, LogLaplace.re_circle, LogLaplace.im_circle,
        add_comm π, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two, Real.sin_pi_div_two,
        neg_zero, zero_mul, neg_one_mul, zero_sub, neg_neg, neg_div, one_div, neg_im,
        neg_lt_neg_iff]
    exact ⟨R, hR, hU ▸ h⟩

end Resurgence.ExponentialFamily

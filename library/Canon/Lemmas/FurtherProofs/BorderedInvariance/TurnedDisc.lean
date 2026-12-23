/-
Homeomorphisms of the plane that turn its rays to given directions near the origin.
-/
import Canon.Lemmas.Analysis.LineGluing
import Canon.Lemmas.FloerAnalysis.EN.SurfaceArea
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Turning the rays of a disc

Finitely many points of an interval are carried to any others in the same order by a smooth
increasing function that is the identity near the ends.  So finitely many rays of the plane, none
of them the positive real axis, are carried near the origin to any others in the same order by a
map that keeps the circles about the origin, is the identity off the disc of radius `3 / 4`, and is
smooth and keeps the orientation off the origin.

## Main results

* `FurtherProofs.BorderedInvariance.exists_increasing_move`: on the line.
* `FurtherProofs.BorderedInvariance.exists_turnedDisc`: in the plane.
-/

open scoped ContDiff Topology Real ComplexConjugate
open Set Filter Function

noncomputable section

namespace FurtherProofs.BorderedInvariance

/-- One point of an interval is carried to any other: near it by a flat line, which meets the
diagonal on neither side. -/
private theorem exists_increasing_move_one {L R p q : ℝ} (hp : p ∈ Ioo L R) (hq : q ∈ Ioo L R) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t, 0 < deriv f t) ∧
      (∃ ε > (0 : ℝ), ∀ t, t < L + ε ∨ R - ε < t → f t = t) ∧ f p = q := by
  obtain ⟨ε, hε, h⟩ : ∃ ε > (0 : ℝ), ε < min (min (p - L) (q - L)) (min (R - p) (R - q)) / 2 :=
    exists_between (half_pos (lt_min (lt_min (sub_pos.2 hp.1) (sub_pos.2 hq.1))
      (lt_min (sub_pos.2 hp.2) (sub_pos.2 hq.2))))
  have h1 := min_le_left (min (p - L) (q - L)) (min (R - p) (R - q))
  have h2 := min_le_right (min (p - L) (q - L)) (min (R - p) (R - q))
  have h3 := min_le_left (p - L) (q - L)
  have h4 := min_le_right (p - L) (q - L)
  have h5 := min_le_left (R - p) (R - q)
  have h6 := min_le_right (R - p) (R - q)
  have hRL : 0 < R - L := by linarith [hp.1, hp.2]
  obtain ⟨m, hm, hmε⟩ : ∃ m > (0 : ℝ), m * (R - L) < min (q - L - 2 * ε) (R - q - 2 * ε) := by
    obtain ⟨m, hm, hm'⟩ := exists_between (div_pos (lt_min (a := (0 : ℝ))
      (show 0 < q - L - 2 * ε by linarith) (show 0 < R - q - 2 * ε by linarith)) hRL)
    exact ⟨m, hm, (lt_div_iff₀ hRL).1 hm'⟩
  have h7 := hmε.trans_le (min_le_left _ _)
  have h8 := hmε.trans_le (min_le_right _ _)
  have hB : ContDiff ℝ ∞ fun t : ℝ => q + m * (t - p) := by fun_prop
  have hB' : ∀ t, 0 < deriv (fun t : ℝ => q + m * (t - p)) t := fun t => by simpa using hm
  obtain ⟨f, hf, hf', hf0, hf1⟩ := Real.exists_contDiff_mix contDiff_id (fun t => by simp) hB hB'
    (show L + ε < L + 2 * ε by linarith) fun t ht => by
      have : m * (p - t) ≤ m * (R - L) := by gcongr <;> linarith [ht.1, hp.2]
      simp only [id]
      linarith [ht.2]
  obtain ⟨g, hg, hg', hg0, hg1⟩ := Real.exists_contDiff_mix hf hf' contDiff_id (fun t => by simp)
    (show R - 2 * ε < R - ε by linarith) fun t ht => by
      have : m * (t - p) ≤ m * (R - L) := by gcongr <;> linarith [ht.2, hp.1]
      rw [hf1 t (by linarith [ht.1]), id]
      linarith [ht.1]
  refine ⟨g, hg, hg', ⟨ε, hε, fun t ht => ?_⟩, ?_⟩
  · rcases ht with ht | ht
    · rw [hg0 t (by linarith), hf0 t ht.le, id]
    · rw [hg1 t ht.le, id]
  · rw [hg0 p (by linarith), hf1 p (by linarith), sub_self, mul_zero, add_zero]

/-- **Finitely many points of an interval** are carried to any others in the same order by a
smooth increasing function that is the identity near the ends. -/
theorem exists_increasing_move {n : ℕ} {L : ℝ} {a b : Fin n → ℝ} (ha : StrictMono a)
    (hb : StrictMono b) {R : ℝ} (hLR : L < R) (haI : ∀ i, a i ∈ Ioo L R)
    (hbI : ∀ i, b i ∈ Ioo L R) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t, 0 < deriv f t) ∧
      (∃ ε > (0 : ℝ), ∀ t, t < L + ε ∨ R - ε < t → f t = t) ∧ ∀ i, f (a i) = b i := by
  induction n generalizing R with
  | zero =>
    exact ⟨id, contDiff_id, fun t => by simp, ⟨1, one_pos, fun _ _ => rfl⟩, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨g, hg, hgd, ⟨ε, hε, hgε⟩, hgp⟩ :=
      exists_increasing_move_one (haI (Fin.last n)) (hbI (Fin.last n))
    have hmono : StrictMono g := strictMono_of_deriv_pos hgd
    have hgL : g L = L := hgε L (Or.inl (by linarith))
    obtain ⟨f, hf, hfd, ⟨δ, hδ, hfδ⟩, hfp⟩ := ih (a := fun i => g (a i.castSucc))
      (b := fun i => b i.castSucc) (fun i j hij => hmono (ha (Fin.castSucc_lt_castSucc_iff.2 hij)))
      (fun i j hij => hb (Fin.castSucc_lt_castSucc_iff.2 hij)) (hbI (Fin.last n)).1
      (fun i => ⟨hgL.symm.trans_lt (hmono (haI _).1),
        (hmono (ha (Fin.castSucc_lt_last i))).trans_eq hgp⟩)
      (fun i => ⟨(hbI _).1, hb (Fin.castSucc_lt_last i)⟩)
    have hfR : ∀ t, b (Fin.last n) - δ < t → f t = t := fun t ht => hfδ t (Or.inr ht)
    refine ⟨f ∘ g, hf.comp hg, fun t => ?_, ⟨min ε δ, lt_min hε hδ, fun t ht => ?_⟩, fun i => ?_⟩
    · rw [deriv_comp t (hf.differentiable (by simp) _) (hg.differentiable (by simp) _)]
      exact mul_pos (hfd _) (hgd _)
    · have hgt : g t = t := hgε t (ht.imp (fun h => h.trans_le (by linarith [min_le_left ε δ]))
        fun h => lt_of_le_of_lt (by linarith [min_le_left ε δ]) h)
      show f (g t) = t
      rw [hgt]
      rcases ht with h | h
      · exact hfδ t (Or.inl (h.trans_le (by linarith [min_le_right ε δ])))
      · exact hfR t (by linarith [min_le_right ε δ, (hbI (Fin.last n)).2])
    · rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · exact hfp j
      · show f (g (a (Fin.last n))) = _
        rw [hgp]
        exact hfR _ (by linarith)

/-- The direction of a point of the plane, between `-2π` and `0`. -/
def clockwise (z : ℂ) : ℝ :=
  (-z).arg - π

theorem clockwise_mem (z : ℂ) : clockwise z ∈ Ioc (-(2 * π)) 0 := by
  have := Complex.neg_pi_lt_arg (-z)
  have := Complex.arg_le_pi (-z)
  constructor <;> simp only [clockwise] <;> linarith

theorem norm_mul_exp_clockwise (z : ℂ) :
    (‖z‖ : ℂ) * Complex.exp (clockwise z * Complex.I) = z := by
  have h := Complex.norm_mul_exp_arg_mul_I (-z)
  rw [norm_neg] at h
  rw [clockwise, Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg,
    div_one, mul_neg, h, neg_neg]

theorem clockwise_polar {r α : ℝ} (hr : 0 < r) (hα : α ∈ Ioc (-(2 * π)) 0) :
    clockwise (r * Complex.exp (α * Complex.I)) = α := by
  have h : -((r : ℂ) * Complex.exp (α * Complex.I)) =
      r * (Complex.cos ((α + π : ℝ) : ℂ) + Complex.sin ((α + π : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_mul_I, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  rw [clockwise, h, Complex.arg_mul_cos_add_sin_mul_I hr ⟨by linarith [hα.1], by linarith [hα.2]⟩]
  ring

/-- Near the positive real axis the direction is near `0` or near `-2π`. -/
theorem eventually_clockwise {x : ℂ} (hx : x ≠ 0) (hs : -x ∉ Complex.slitPlane) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ z in 𝓝 x, clockwise z < -(2 * π) + ε ∨ 0 - ε < clockwise z := by
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not, Complex.neg_re, Complex.neg_im] at hs
  have him : x.im = 0 := neg_eq_zero.1 hs.2
  have hre : 0 < x.re := (neg_nonpos.1 hs.1).lt_of_ne fun h => hx (Complex.ext h.symm him)
  have hx0 : x.arg = 0 := Complex.arg_eq_zero_iff.2 ⟨hre.le, him⟩
  have hc : ContinuousAt Complex.arg x :=
    Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl hre))
  filter_upwards [hc.eventually (Ioo_mem_nhds (a := -ε) (b := ε) (by linarith) (by linarith)),
    Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hre)] with z hz hzr
  rcases lt_trichotomy z.im 0 with h | h | h
  · right
    rw [clockwise, Complex.arg_neg_eq_arg_add_pi_of_im_neg h]
    linarith [hz.1]
  · right
    have : (-z).arg = π := Complex.arg_eq_pi_iff.2 ⟨by simpa using hzr, by simpa using h⟩
    rw [clockwise, this]
    linarith
  · left
    rw [clockwise, Complex.arg_neg_eq_arg_sub_pi_of_im_pos h]
    linarith [hz.2]

/-- A smooth function of the direction that vanishes near both ends is smooth off the origin. -/
theorem contDiffAt_comp_clockwise {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) {ε : ℝ} (hε : 0 < ε)
    (hz : ∀ t, t < -(2 * π) + ε ∨ 0 - ε < t → u t = 0) {x : ℂ} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => u (clockwise z)) x := by
  by_cases hs : -x ∈ Complex.slitPlane
  · have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => Complex.log (-z)) x :=
      ((Complex.contDiffAt_log hs).restrict_scalars ℝ).comp x contDiff_neg.contDiffAt
    have h2 : ContDiffAt ℝ ∞ clockwise x := by
      refine ((Complex.imCLM.contDiff.contDiffAt.comp x h1).sub
        (contDiffAt_const (c := π))).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      simp [clockwise, Complex.log_im]
    exact hu.contDiffAt.comp x h2
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_clockwise hx hs hε] with z h using hz _ h

/-- The derivative of such a function along the circles about the origin. -/
theorem hasDerivAt_comp_clockwise {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) {ε : ℝ} (hε : 0 < ε)
    (hz : ∀ t, t < -(2 * π) + ε ∨ 0 - ε < t → u t = 0) {x : ℂ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => u (clockwise (x * Complex.exp (t * Complex.I))))
      (deriv u (clockwise x)) 0 := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hpol : ∀ t : ℝ, x * Complex.exp (t * Complex.I) =
      (‖x‖ : ℂ) * Complex.exp ((clockwise x + t : ℝ) * Complex.I) := fun t => by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, ← mul_assoc, norm_mul_exp_clockwise]
  rcases (clockwise_mem x).2.eq_or_lt with h0 | h0
  · have hd : deriv u (clockwise x) = 0 := by
      rw [h0, (show u =ᶠ[𝓝 0] fun _ => 0 from
        eventually_of_mem (Ioi_mem_nhds (show (0 : ℝ) - ε < 0 by linarith)) fun t ht =>
          hz t (Or.inr ht)).deriv_eq, deriv_const]
    rw [hd]
    refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
    have hs : -x ∉ Complex.slitPlane := fun hs => by
      have h1 : (-x).arg = π := by rw [clockwise] at h0; linarith
      exact (Complex.mem_slitPlane_iff_arg.1 hs).1 h1
    have hc : ContinuousAt (fun t : ℝ => x * Complex.exp (t * Complex.I)) 0 := by fun_prop
    have hx0 : x * Complex.exp (((0 : ℝ) : ℂ) * Complex.I) = x := by simp
    filter_upwards [hc.eventually (hx0.symm ▸ eventually_clockwise hx hs hε)] with t ht
    exact hz _ ht
  · have he : (fun t : ℝ => u (clockwise (x * Complex.exp (t * Complex.I)))) =ᶠ[𝓝 0]
        fun t => u (clockwise x + t) := by
      filter_upwards [Ioo_mem_nhds (a := -(2 * π) - clockwise x) (b := -clockwise x)
        (by linarith [(clockwise_mem x).1]) (by linarith)] with t ht
      rw [hpol, clockwise_polar hr ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    refine HasDerivAt.congr_of_eventuallyEq ?_ he
    have h := (hu.differentiable (by simp) (clockwise x + 0)).hasDerivAt.comp_const_add
      (clockwise x) 0
    simpa using h

/-- A map that multiplies by a smooth phase keeps the orientation where the phase does not turn
back as fast as the point. -/
theorem det_mul_exp_pos {ρ : ℂ → ℝ} {x : ℂ} (hρ : DifferentiableAt ℝ ρ x)
    (hpos : -1 < fderiv ℝ ρ x (Complex.I * x)) :
    0 < (fderiv ℝ (fun z => z * Complex.exp (ρ z * Complex.I)) x).det := by
  set ℓ := fderiv ℝ ρ x
  have h1 : HasFDerivAt (fun z : ℂ => ((ρ z : ℝ) : ℂ) * Complex.I)
      ((Complex.ofRealCLM.comp ℓ).smulRight Complex.I) x := by
    have h := (Complex.ofRealCLM.hasFDerivAt.comp x hρ.hasFDerivAt).mul_const Complex.I
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [ℓ, mul_comm]
  have h2 : HasFDerivAt (fun z => z * Complex.exp (ρ z * Complex.I)) _ x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).mul h1.cexp
  have h3 : ∀ v, fderiv ℝ (fun z => z * Complex.exp (ρ z * Complex.I)) x v =
      Complex.exp (ρ x * Complex.I) * (v + Complex.I * x * ℓ v) := fun v => by
    rw [h2.fderiv]
    simp
    ring
  have hn : Complex.normSq (Complex.exp (ρ x * Complex.I)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  have hl : ℓ (Complex.I * x) = x.re * ℓ Complex.I - x.im * ℓ 1 := by
    have : Complex.I * x = x.re • Complex.I - x.im • (1 : ℂ) :=
      Complex.ext (by simp) (by simp)
    rw [this, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [FloerAnalysis.det_eq_im_conj_mul, h3, h3, map_mul,
    show ∀ a b c : ℂ, conj a * b * (a * c) = (a * conj a) * (b * c) from fun a b c => by ring,
    Complex.mul_conj, hn, Complex.ofReal_one, one_mul]
  have : (conj (1 + Complex.I * x * (ℓ 1 : ℂ)) *
      (Complex.I + Complex.I * x * (ℓ Complex.I : ℂ))).im = 1 + ℓ (Complex.I * x) := by
    rw [hl]
    simp
    ring
  rw [this]
  linarith

/-- **The rays of a disc are turned** to given directions in the same order near the origin, by a
map of the plane that keeps the circles about the origin and the positive real axis and is the
identity off the disc of radius `3 / 4`. -/
theorem exists_turnedDisc {n : ℕ} {a b : Fin n → ℝ} (ha : StrictAnti a) (hb : StrictAnti b)
    (haI : ∀ q, a q ∈ Ioo (-(2 * π)) 0) (hbI : ∀ q, b q ∈ Ioo (-(2 * π)) 0) :
    ∃ (χ : ℝ → ℝ) (F : ℂ → ℂ), (Continuous χ ∧ StrictMono χ ∧ χ 0 = 0 ∧
        χ (-(2 * π)) = -(2 * π) ∧ ∀ q, χ (a q) = b q) ∧
      (Continuous F ∧ Bijective F ∧ (∀ z, ‖F z‖ = ‖z‖) ∧ ∀ z, 3 / 4 ≤ ‖z‖ → F z = z) ∧
      (∀ z ≠ 0, ContDiffAt ℝ ∞ F z ∧ 0 < (fderiv ℝ F z).det) ∧
      ∀ r ∈ Icc (0 : ℝ) (1 / 2), ∀ α ∈ Icc (-(2 * π)) 0,
        F (r * Complex.exp (α * Complex.I)) = r * Complex.exp (χ α * Complex.I) := by
  have hπ := Real.two_pi_pos
  obtain ⟨χ, hχ, hχd, ⟨ε, hε, hχε⟩, hχp⟩ := exists_increasing_move (a := a ∘ Fin.rev)
    (b := b ∘ Fin.rev) (ha.comp Fin.rev_strictAnti) (hb.comp Fin.rev_strictAnti)
    (show -(2 * π) < 0 by linarith) (fun _ => haI _) fun _ => hbI _
  have hmono : StrictMono χ := strictMono_of_deriv_pos hχd
  have hχ0 : χ 0 = 0 := hχε 0 (Or.inr (by linarith))
  have hχ1 : χ (-(2 * π)) = -(2 * π) := hχε _ (Or.inl (by linarith))
  set τ : ℝ → ℝ := fun s => Real.smoothTransition ((9 / 16 - s) / (5 / 16)) with hτ
  have hτc : ContDiff ℝ ∞ τ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hτ01 : ∀ s, τ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  set u : ℝ → ℝ := fun t => χ t - t with hu
  have huc : ContDiff ℝ ∞ u := hχ.sub contDiff_id
  have hu0 : ∀ t, t < -(2 * π) + ε ∨ 0 - ε < t → u t = 0 := fun t ht => by
    rw [hu]
    simp only [hχε t ht, sub_self]
  set ρ : ℂ → ℝ := fun z => τ (‖z‖ ^ 2) * u (clockwise z) with hρ
  set F : ℂ → ℂ := fun z => z * Complex.exp (ρ z * Complex.I) with hF
  -- the map in polar coordinates
  set h : ℝ → ℝ → ℝ := fun s t => t + τ s * u t with hh
  have hhm : ∀ s, StrictMono (h s) := fun s t t' htt' => by
    have h1 := hmono htt'
    simp only [hh, hu]
    obtain ⟨h2, h3⟩ := hτ01 s
    rcases h2.eq_or_lt with h2 | h2
    · rw [← h2]; linarith
    · nlinarith
  have hh0 : ∀ s, h s 0 = 0 := fun s => by simp [hh, hu, hχ0]
  have hh1 : ∀ s, h s (-(2 * π)) = -(2 * π) := fun s => by simp [hh, hu, hχ1]
  have hhI : ∀ s, ∀ t ∈ Ioc (-(2 * π)) 0, h s t ∈ Ioc (-(2 * π)) 0 := fun s t ht =>
    ⟨(hh1 s).symm.trans_lt (hhm s ht.1), ((hhm s).monotone ht.2).trans_eq (hh0 s)⟩
  have hFpol : ∀ z, F z = (‖z‖ : ℂ) * Complex.exp (h (‖z‖ ^ 2) (clockwise z) * Complex.I) :=
    fun z => by
      rw [hh]
      simp only [Complex.ofReal_add, add_mul, Complex.exp_add]
      rw [← mul_assoc, norm_mul_exp_clockwise]
  have hFn : ∀ z, ‖F z‖ = ‖z‖ := fun z => by
    rw [hF]
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hFclock : ∀ z ≠ 0, clockwise (F z) = h (‖z‖ ^ 2) (clockwise z) := fun z hz => by
    rw [hFpol, clockwise_polar (norm_pos_iff.2 hz) (hhI _ _ (clockwise_mem z))]
  have hF0 : F 0 = 0 := by simp [hF]
  -- smoothness off the origin
  have hρc : ∀ z ≠ 0, ContDiffAt ℝ ∞ ρ z := fun z hz =>
    (hτc.contDiffAt.comp z (contDiff_norm_sq ℝ).contDiffAt).mul
      (contDiffAt_comp_clockwise huc hε hu0 hz)
  have hFc : ∀ z ≠ 0, ContDiffAt ℝ ∞ F z := fun z hz =>
    contDiffAt_id.mul (((Complex.ofRealCLM.contDiff.contDiffAt.comp z (hρc z hz)).mul
      contDiffAt_const).cexp)
  refine ⟨χ, F, ⟨hχ.continuous, hmono, hχ0, hχ1, fun q => by simpa using hχp q.rev⟩,
    ⟨continuous_iff_continuousAt.2 fun z => ?_, ⟨fun z w hzw => ?_, fun w => ?_⟩, hFn,
      fun z hz => ?_⟩, fun z hz => ⟨hFc z hz, det_mul_exp_pos
        ((hρc z hz).differentiableAt (by simp)) ?_⟩, fun r hr α hα => ?_⟩
  · rcases eq_or_ne z 0 with rfl | hz
    · rw [ContinuousAt, hF0, tendsto_zero_iff_norm_tendsto_zero]
      simp only [hFn]
      exact tendsto_norm_zero
    · exact (hFc z hz).continuousAt
  · have hn : ‖z‖ = ‖w‖ := by rw [← hFn, hzw, hFn]
    rcases eq_or_ne z 0 with rfl | hz
    · exact (norm_eq_zero.1 (hn.symm.trans norm_zero)).symm
    have hw : w ≠ 0 := fun h' => hz (norm_eq_zero.1 (by rw [hn, h', norm_zero]))
    have hc := hFclock z hz
    rw [hzw, hFclock w hw, ← hn] at hc
    rw [← norm_mul_exp_clockwise z, ← norm_mul_exp_clockwise w, hn, (hhm _).injective hc]
  · rcases eq_or_ne w 0 with rfl | hw
    · exact ⟨0, hF0⟩
    have hc : ContinuousOn (h (‖w‖ ^ 2)) (Icc (-(2 * π)) 0) :=
      (continuous_id.add (continuous_const.mul huc.continuous)).continuousOn
    obtain ⟨β, hβ, hβw⟩ := intermediate_value_Icc (by linarith) hc
      (show clockwise w ∈ Icc (h (‖w‖ ^ 2) (-(2 * π))) (h (‖w‖ ^ 2) 0) by
        rw [hh0, hh1]; exact Ioc_subset_Icc_self (clockwise_mem w))
    have hβ' : β ∈ Ioc (-(2 * π)) 0 := ⟨hβ.1.lt_of_ne fun h' => by
      rw [← h', hh1] at hβw
      exact (clockwise_mem w).1.ne hβw, hβ.2⟩
    refine ⟨‖w‖ * Complex.exp (β * Complex.I), ?_⟩
    have hn : ‖(‖w‖ : ℂ) * Complex.exp (β * Complex.I)‖ = ‖w‖ := by simp
    rw [hFpol, hn, clockwise_polar (norm_pos_iff.2 hw) hβ', hβw, norm_mul_exp_clockwise]
  · have : τ (‖z‖ ^ 2) = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by norm_num))
    simp [hF, hρ, this]
  · have hc : HasDerivAt (fun t : ℝ => z * Complex.exp (t * Complex.I)) (Complex.I * z) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) (1 * Complex.I) 0 :=
        (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I
      have h2 := h1.cexp.const_mul z
      simpa [mul_comm] using h2
    have hz1 : z * Complex.exp (((0 : ℝ) : ℂ) * Complex.I) = z := by simp
    have h1 : HasDerivAt (fun t : ℝ => ρ (z * Complex.exp (t * Complex.I)))
        (fderiv ℝ ρ z (Complex.I * z)) 0 := by
      refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := ρ) ?_ hc
      rw [hz1]
      exact ((hρc z hz).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => ρ (z * Complex.exp (t * Complex.I)))
        (τ (‖z‖ ^ 2) * deriv u (clockwise z)) 0 := by
      refine ((hasDerivAt_comp_clockwise huc hε hu0 hz).const_mul
        (τ (‖z‖ ^ 2))).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      simp [hρ]
    rw [h1.unique h2]
    have h3 : deriv u (clockwise z) = deriv χ (clockwise z) - 1 :=
      ((hχ.differentiable (by simp) (clockwise z)).hasDerivAt.fun_sub (hasDerivAt_id' _)).deriv
    rw [h3]
    obtain ⟨h4, h5⟩ := hτ01 (‖z‖ ^ 2)
    have h6 := hχd (clockwise z)
    rcases h4.eq_or_lt with h4 | h4
    · rw [← h4]; linarith
    · nlinarith
  · rcases hr.1.eq_or_lt with rfl | hr0
    · simp [hF0]
    have hn : ‖(r : ℂ) * Complex.exp (α * Complex.I)‖ = r := by simp [abs_of_pos hr0]
    have hτ1 : τ (r ^ 2) = 1 := Real.smoothTransition.one_of_one_le
      ((one_le_div (by norm_num)).2 (by nlinarith [hr.2]))
    rcases hα.1.eq_or_lt with h' | h'
    · have e1 : Complex.exp ((α : ℂ) * Complex.I) = 1 := by
        rw [← h', Complex.exp_eq_one_iff]
        exact ⟨-1, by push_cast; ring⟩
      have e2 : Complex.exp ((χ α : ℂ) * Complex.I) = 1 := by
        rw [← h', hχ1, h', e1]
      rw [e1, e2, mul_one, hFpol]
      have h0 : clockwise (r : ℂ) = 0 := by
        have := clockwise_polar hr0 (α := 0) ⟨by linarith, le_rfl⟩
        simpa using this
      rw [h0, hh0]
      simp [abs_of_pos hr0]
    · rw [hFpol, hn, clockwise_polar hr0 ⟨h', hα.2⟩]
      simp [hh, hu, hτ1]

end FurtherProofs.BorderedInvariance

end

/-
The coefficients of a single peak function from its value and its derivative near its centre.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.Jets

/-!
# The own coefficient

Near the centre of a term, two combinations of its value and its derivative determine its three
coefficients, if one of them is zero.

## Main definitions

* `FurtherProofs.ContactClass.Stein.affineValue β d`: the affine factor of a term.
* `FurtherProofs.ContactClass.Stein.relativePeak A R i a`: its peak function over the weight.

## Main results

* `FurtherProofs.ContactClass.Stein.jet_basicTerm`: the jet of a single term near its centre.
* `FurtherProofs.ContactClass.Stein.exists_le_norm_jet_boundary`: on the boundary, the value and
  the derivative along the complex tangent line determine the coefficients.
* `FurtherProofs.ContactClass.Stein.exists_le_norm_jet_wall`: elsewhere, the derivative determines
  the coefficients.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter

noncomputable section

namespace FurtherProofs.ContactClass.Stein

/-- The value of the affine function with the coefficients `d` at the point `β`. -/
def affineValue (β : ℂ × ℂ) (d : Fin 3 → ℂ) : ℂ := d 0 + (β.1 * d 1 + β.2 * d 2)

/-- The value and the derivative along `τ` determine the coefficients of an affine function, if a
suitable one is zero. -/
theorem exists_norm_le_of_tangent {B : ℝ} {β τ : ℂ × ℂ} {w : ℂ} (hB : 0 < B) (hβ : ‖β‖ ≤ 1)
    (hw : ‖w‖ ≤ B * ‖τ‖) (hτ : 1 ≤ 4 * B * ‖τ‖) : ∃ m : Fin 3, ∀ d : Fin 3 → ℂ, d m = 0 →
      ‖d‖ ≤ (1 + 5 * B) * ‖![affineValue β d,
        w * affineValue β d + (d 1 * τ.1 + d 2 * τ.2)]‖ := by
  have hτ0 : 0 < ‖τ‖ := by
    by_contra! h
    nlinarith [norm_nonneg τ]
  have key : ∀ {P d₀ d b t : ℂ} {S : ℝ}, ‖b‖ ≤ 1 → ‖τ‖ = ‖t‖ → P = d₀ + b * d → ‖P‖ ≤ S →
      ‖w * P + d * t‖ ≤ S → ‖d₀‖ ≤ (1 + 5 * B) * S ∧ ‖d‖ ≤ (1 + 5 * B) * S := by
    intro P d₀ d b t S hb ht hP h1 h2
    have hS : 0 ≤ S := (norm_nonneg _).trans h1
    have h3 : ‖d‖ * ‖τ‖ ≤ S + B * ‖τ‖ * S := by
      have h4 := norm_sub_le (w * P + d * t) (w * P)
      rw [add_sub_cancel_left, norm_mul, norm_mul, ← ht] at h4
      have h5 : ‖w‖ * ‖P‖ ≤ B * ‖τ‖ * S := by gcongr
      exact h4.trans (add_le_add h2 h5)
    have h4 : ‖d‖ ≤ 5 * B * S := by
      refine le_of_mul_le_mul_right (h3.trans ?_) hτ0
      nlinarith
    have h5 := norm_sub_le P (b * d)
    rw [hP, add_sub_cancel_right, ← hP, norm_mul] at h5
    have h6 : ‖b‖ * ‖d‖ ≤ 1 * ‖d‖ := by gcongr
    constructor <;> linarith
  let F : (Fin 3 → ℂ) → Fin 2 → ℂ := fun d =>
    ![affineValue β d, w * affineValue β d + (d 1 * τ.1 + d 2 * τ.2)]
  have h0 : ∀ d, ‖affineValue β d‖ ≤ ‖F d‖ := fun d => norm_le_pi_norm (F d) 0
  have h1 : ∀ d, ‖w * affineValue β d + (d 1 * τ.1 + d 2 * τ.2)‖ ≤ ‖F d‖ := fun d =>
    norm_le_pi_norm (F d) 1
  have hF : ∀ d, 0 ≤ (1 + 5 * B) * ‖F d‖ := fun d => by positivity
  rcases max_choice ‖τ.1‖ ‖τ.2‖ with h | h
  · refine ⟨2, fun d hd => (pi_norm_le_iff_of_nonneg (hF d)).2 fun k => ?_⟩
    obtain ⟨h2, h3⟩ := key (d₀ := d 0) (d := d 1) ((norm_fst_le β).trans hβ) h
      (by simp [affineValue, hd]) (h0 d) (by simpa [hd] using h1 d)
    fin_cases k
    exacts [h2, h3, by simpa [hd] using hF d]
  · refine ⟨1, fun d hd => (pi_norm_le_iff_of_nonneg (hF d)).2 fun k => ?_⟩
    obtain ⟨h2, h3⟩ := key (d₀ := d 0) (d := d 2) ((norm_snd_le β).trans hβ) h
      (by simp [affineValue, hd]) (h0 d) (by simpa [hd] using h1 d)
    fin_cases k
    exacts [h2, by simpa [hd] using hF d, h3]

/-- The derivative of an affine function, changed by multiples `w` of its value, determines its
coefficients, if a suitable one is zero. -/
theorem exists_norm_le_of_derivative {β w : ℂ × ℂ} (hβ : ‖β‖ ≤ 1) :
    ∃ m : Fin 3, ∀ d : Fin 3 → ℂ, d m = 0 →
      ‖d‖ ≤ 10 * ‖![w.1 * affineValue β d + d 1, w.2 * affineValue β d + d 2]‖ := by
  have hβ1 := (norm_fst_le β).trans hβ
  have hβ2 := (norm_snd_le β).trans hβ
  have key : ∀ {P d₀ d b u u' : ℂ} {S : ℝ}, ‖b‖ ≤ 1 → 1 / 8 ≤ ‖u‖ → ‖u'‖ ≤ ‖u‖ → P = d₀ + b * d →
      ‖u * P‖ ≤ S → ‖u' * P + d‖ ≤ S → ‖d₀‖ ≤ 10 * S ∧ ‖d‖ ≤ 10 * S := by
    intro P d₀ d b u u' S hb hu hu' hP h1 h2
    rw [norm_mul] at h1
    have h3 : 1 / 8 * ‖P‖ ≤ ‖u‖ * ‖P‖ := by gcongr
    have h4 : ‖u'‖ * ‖P‖ ≤ ‖u‖ * ‖P‖ := by gcongr
    have h5 := norm_sub_le (u' * P + d) (u' * P)
    rw [add_sub_cancel_left, norm_mul] at h5
    have h6 := norm_sub_le P (b * d)
    rw [hP, add_sub_cancel_right, ← hP, norm_mul] at h6
    have h7 : ‖b‖ * ‖d‖ ≤ 1 * ‖d‖ := by gcongr
    have := norm_nonneg P
    constructor <;> linarith
  let F : (Fin 3 → ℂ) → Fin 2 → ℂ := fun d =>
    ![w.1 * affineValue β d + d 1, w.2 * affineValue β d + d 2]
  have h1 : ∀ d, ‖w.1 * affineValue β d + d 1‖ ≤ ‖F d‖ := fun d => norm_le_pi_norm (F d) 0
  have h2 : ∀ d, ‖w.2 * affineValue β d + d 2‖ ≤ ‖F d‖ := fun d => norm_le_pi_norm (F d) 1
  have hF : ∀ d, 0 ≤ 10 * ‖F d‖ := fun d => by positivity
  by_cases hw : 1 / 8 ≤ ‖w‖
  · rw [Prod.norm_def] at hw
    rcases max_cases ‖w.1‖ ‖w.2‖ with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] at hw
    · refine ⟨1, fun d hd => (pi_norm_le_iff_of_nonneg (hF d)).2 fun k => ?_⟩
      obtain ⟨h3, h4⟩ := key (d₀ := d 0) hβ2 hw h' (by simp [affineValue, hd])
        (by simpa [hd] using h1 d) (h2 d)
      fin_cases k
      exacts [h3, by simp [hd], h4]
    · refine ⟨2, fun d hd => (pi_norm_le_iff_of_nonneg (hF d)).2 fun k => ?_⟩
      obtain ⟨h3, h4⟩ := key (d₀ := d 0) hβ1 hw h'.le (by simp [affineValue, hd])
        (by simpa [hd] using h2 d) (h1 d)
      fin_cases k
      exacts [h3, h4, by simp [hd]]
  · refine ⟨0, fun d hd => (pi_norm_le_iff_of_nonneg (hF d)).2 fun k => ?_⟩
    have hP : ‖affineValue β d‖ ≤ ‖d 1‖ + ‖d 2‖ := by
      rw [affineValue, hd, zero_add]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul]
      exacts [mul_le_of_le_one_left (norm_nonneg _) hβ1, mul_le_of_le_one_left (norm_nonneg _) hβ2]
    have h3 : ∀ {u e : ℂ}, ‖u‖ ≤ ‖w‖ → ‖u * affineValue β d + e‖ ≤ ‖F d‖ →
        ‖e‖ ≤ ‖F d‖ + 1 / 8 * (‖d 1‖ + ‖d 2‖) := fun {u e} hu he => by
      have h4 := norm_sub_le (u * affineValue β d + e) (u * affineValue β d)
      rw [add_sub_cancel_left, norm_mul] at h4
      have h5 : ‖u‖ * ‖affineValue β d‖ ≤ 1 / 8 * (‖d 1‖ + ‖d 2‖) := by
        gcongr
        exact (hu.trans_lt (not_le.1 hw)).le
      linarith
    have h4 := h3 (norm_fst_le w) (h1 d)
    have h5 := h3 (norm_snd_le w) (h2 d)
    have h6 := norm_nonneg (F d)
    fin_cases k
    · simp [hd]
    · change ‖d 1‖ ≤ _
      linarith
    · change ‖d 2‖ ≤ _
      linarith

variable {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V] {ρ : V → ℝ} {c : ℝ}

/-- The peak function relative to the weight. -/
def relativePeak (A : PotentialAtlas ρ c) (R : ℝ) (i : Fin A.card) (a z : ℂ × ℂ) : ℂ :=
  Real.exp (-(R ^ 2 / 2 * ρ ((A.chart i).symm z))) * peak (R ^ 2) (A.convexPart i) (A.pot i) a z

/-- The jet of a single term near its centre. -/
theorem jet_basicTerm {A : PotentialAtlas ρ c} {R T : ℝ} {N : Finset (ℂ × ℂ)} (hR : 3 ≤ R)
    (hT : 0 ≤ T) (p : Fin A.card × N) (hp : ‖(p.2 : ℂ × ℂ)‖ ≤ 1) {z : ℂ × ℂ}
    (hz : ‖z - p.2‖ ≤ 1 / R) (d : Fin 3 → ℂ) (α : ℂ) (v : ℂ × ℂ) :
    jet A R p.1 z (basicTerm A R T p d) α v = relativePeak A R p.1 p.2 z *
      ((α + R * (fderiv ℂ (A.pot p.1) z v + holoDeriv (A.convexPart p.1) p.2 v)) *
        affineValue ((R : ℂ) • (z - p.2)) d + (d 1 * v.1 + d 2 * v.2)) := by
  have hR0 : R ≠ 0 := (zero_lt_three.trans_le hR).ne'
  have hz2 : ‖z‖ ≤ 4 / 3 := by
    have h1 := norm_le_norm_add_norm_sub' z (p.2 : ℂ × ℂ)
    have h2 : 1 / R ≤ 1 / 3 := by gcongr
    linarith
  have hzt : z ∈ (A.chart p.1).target :=
    A.subset_target p.1 (mem_closedBall_zero_iff.2 (hz2.trans (by norm_num)))
  let G : ℂ × ℂ → ℂ := fun w => d 0 + R * (d 1 * (w.1 - p.2.1.1) + d 2 * (w.2 - p.2.1.2))
  have hG : HasFDerivAt G ((R : ℂ) • (d 1 • ContinuousLinearMap.fst ℝ ℂ ℂ +
      d 2 • ContinuousLinearMap.snd ℝ ℂ ℂ)) z :=
    ((((hasFDerivAt_fst.sub_const _).const_mul (d 1)).add
      ((hasFDerivAt_snd.sub_const _).const_mul (d 2))).const_mul (R : ℂ)).const_add (d 0)
  have hF : basicTerm A R T p d ∘ (A.chart p.1).symm =ᶠ[𝓝 z]
      fun w => peak (R ^ 2) (A.convexPart p.1) (A.pot p.1) p.2 w * G w := by
    have h1 : sqNorm (A.chart p.1 ((A.chart p.1).symm z)) < 4 := by
      rw [(A.chart p.1).right_inv hzt]
      nlinarith [sqNorm_le z, norm_nonneg z]
    filter_upwards [((A.chart p.1).continuousAt_symm hzt).eventually (spread_eventuallyEq
      (S := peakTerm R (A.convexPart p.1) (A.pot p.1) p.2 d) hT ((A.chart p.1).map_target hzt) h1),
      (A.chart p.1).open_target.mem_nhds hzt] with w hw hwt
    rw [Function.comp_apply, basicTerm, hw, Function.comp_apply, (A.chart p.1).right_inv hwt,
      peakTerm]
  rw [jet_eq hR0 hF hG.differentiableAt, hG.fderiv, relativePeak]
  simp only [G, affineValue, add_apply, smul_apply, ContinuousLinearMap.coe_fst', Prod.smul_fst,
    ContinuousLinearMap.coe_snd', smul_eq_mul, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub]
  have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR0
  field_simp
  ring

/-- The complex tangent vector is large where the derivative of `ρ` is. -/
theorem norm_fderiv_le_norm_complexTangent (A : PotentialAtlas ρ c) (i : Fin A.card) (z : ℂ × ℂ) :
    ‖fderiv ℝ (ρ ∘ (A.chart i).symm) z‖ ≤ 4 * ‖complexTangent A i z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  set f := holoDeriv (ρ ∘ (A.chart i).symm) z with hf
  have h1 : f v = v.1 * (complexTangent A i z).2 - v.2 * (complexTangent A i z).1 := by
    have h2 : v = v.1 • ((1, 0) : ℂ × ℂ) + v.2 • ((0, 1) : ℂ × ℂ) := by simp
    conv_lhs => rw [h2]
    rw [map_add, map_smul, map_smul, complexTangent, smul_eq_mul, smul_eq_mul]
    ring
  have h2 : ‖f v‖ ≤ ‖v‖ * ‖complexTangent A i z‖ + ‖v‖ * ‖complexTangent A i z‖ := by
    rw [h1]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    gcongr
    exacts [norm_fst_le v, norm_snd_le _, norm_snd_le v, norm_fst_le _]
  have h3 : fderiv ℝ (ρ ∘ (A.chart i).symm) z v = 2 * (f v).re := by
    rw [hf, re_holoDeriv]
    ring
  have h4 := Complex.abs_re_le_norm (f v)
  rw [h3, norm_mul, Real.norm_two, Real.norm_eq_abs]
  linarith

variable (A : PotentialAtlas ρ c)
  (hρ : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ ρ)
include hρ

/-- The complex linear part of the derivative of the convex summand is Lipschitz. -/
theorem norm_holoDeriv_convexPart_sub_le (i : Fin A.card) {a z : ℂ × ℂ} (ha : a ∈ closedBall 0 4)
    (hz : z ∈ closedBall 0 4) (v : ℂ × ℂ) : ‖holoDeriv (A.convexPart i) a v -
      holoDeriv (A.convexPart i) z v‖ ≤ A.bound * ‖z - a‖ * ‖v‖ := by
  set D := fderiv ℝ (A.convexPart i) a - fderiv ℝ (A.convexPart i) z with hD
  have h1 : ‖D‖ ≤ A.bound * ‖z - a‖ := by
    rw [norm_sub_rev z a]
    exact (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le (fun b hb =>
      (((contDiffAt_convexPart hρ i hb).of_le (m := 2) ENat.LEInfty.out).fderiv_right (m := 1)
        le_rfl).differentiableAt one_ne_zero)
      (A.norm_hessian_le i) hz ha
  have h2 : holoDeriv (A.convexPart i) a v - holoDeriv (A.convexPart i) z v =
      ((D v : ℝ) - Complex.I * (D (Complex.I • v) : ℝ)) / 2 := by
    rw [holoDeriv_apply, holoDeriv_apply, hD, sub_apply, sub_apply]
    push_cast
    ring
  have h3 : ∀ w : ℂ × ℂ, ‖w‖ = ‖v‖ → ‖D w‖ ≤ A.bound * ‖z - a‖ * ‖v‖ := fun w hw =>
    hw ▸ D.le_of_opNorm_le h1 w
  rw [h2, norm_div, RCLike.norm_two, div_le_iff₀ two_pos, mul_two]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [Complex.norm_real]
    exact h3 v rfl
  · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    exact h3 _ (by rw [norm_smul, Complex.norm_I, one_mul])

variable {R : ℝ} {i : Fin A.card} {a z : ℂ × ℂ}

/-- Near its centre a peak function has the size of the weight. -/
theorem exp_le_norm_relativePeak (hR : 3 ≤ R) (ha : ‖a‖ ≤ 1) (hz : ‖z - a‖ ≤ 1 / R) :
    z ∈ closedBall 0 4 ∧ Real.exp (-(4 * A.bound)) ≤ ‖relativePeak A R i a z‖ := by
  have hR0 : 0 < R := zero_lt_three.trans_le hR
  have hz4 : z ∈ closedBall (0 : ℂ × ℂ) 4 := by
    have h1 := norm_le_norm_add_norm_sub' z a
    have h2 : 1 / R ≤ 1 / 3 := by gcongr
    exact mem_closedBall_zero_iff.2 (by linarith)
  refine ⟨hz4, ?_⟩
  have h := le_norm_peak hρ i hR0 (mem_closedBall_zero_iff.2 (ha.trans (by norm_num))) hz4
    (hz.trans (by gcongr; norm_num))
  rw [relativePeak, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

omit hρ in
/-- A factor of the size of the weight can be dropped. -/
theorem norm_le_mul_exp {K B : ℝ} {E x y : ℂ} {d : Fin 3 → ℂ} (hK : 0 ≤ K)
    (hE : Real.exp (-B) ≤ ‖E‖) (h : ‖d‖ ≤ K * ‖![x, y]‖) :
    ‖d‖ ≤ K * Real.exp B * ‖![E * x, E * y]‖ := by
  have h1 : ![E * x, E * y] = E • ![x, y] := by simp
  have h2 : 1 ≤ Real.exp B * ‖E‖ := by
    rw [← Real.exp_zero, ← add_neg_cancel B, Real.exp_add]
    gcongr
  rw [h1, norm_smul, mul_assoc]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hK)
  nlinarith [norm_nonneg ![x, y]]

/-- **The own coefficient, on the boundary.**  At a boundary point near the centre of a term, the
value and the derivative along the complex tangent line determine the coefficients of the term, if
one of them is zero. -/
theorem exists_le_norm_jet_boundary :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {R T : ℝ} {N : Finset (ℂ × ℂ)}, K ≤ R → 1 ≤ T →
      ∀ p : Fin A.card × N, ‖(p.2 : ℂ × ℂ)‖ ≤ 1 → ∀ z : ℂ × ℂ, ‖z - p.2‖ ≤ 1 / R →
        ρ ((A.chart p.1).symm z) = c → ∃ m : Fin 3, ∀ d : Fin 3 → ℂ, d m = 0 →
          ‖d‖ ≤ K * ‖![jet A R p.1 z (basicTerm A R T p d) 1 0,
            jet A R p.1 z (basicTerm A R T p d) 0 (complexTangent A p.1 z)]‖ := by
  have hB := A.one_le_bound
  have hB0 : 0 < A.bound := zero_lt_one.trans_le hB
  have hE : 1 ≤ Real.exp (4 * A.bound) := Real.one_le_exp
      (mul_nonneg (by norm_num) (zero_le_one.trans hB))
  have hK : 3 ≤ (1 + 5 * A.bound) * Real.exp (4 * A.bound) := by nlinarith
  refine ⟨(1 + 5 * A.bound) * Real.exp (4 * A.bound), le_trans (by norm_num) hK, ?_⟩
  intro R T N hR hT p hp z hz hρz
  have hR3 : 3 ≤ R := hK.trans hR
  have hR0 : 0 < R := (zero_lt_three.trans_le hK).trans_le hR
  obtain ⟨hz4, hE⟩ := exp_le_norm_relativePeak A hρ (i := p.1) hR3 hp hz
  have ha4 : (p.2 : ℂ × ℂ) ∈ closedBall (0 : ℂ × ℂ) 4 := mem_closedBall_zero_iff.2
      (hp.trans (by norm_num))
  set τ := complexTangent A p.1 z with hτ
  have hRz : R * ‖z - p.2‖ ≤ 1 := by rwa [le_div_iff₀' hR0] at hz
  have h1 : fderiv ℂ (A.pot p.1) z τ = -holoDeriv (A.convexPart p.1) z τ := by
    have h2 : ρ ∘ (A.chart p.1).symm = fun z => A.convexPart p.1 z + 2 * (A.pot p.1 z).re := by
      funext b
      simp [PotentialAtlas.convexPart]
    have h3 := holoDeriv_complexTangent (A := A) (i := p.1) (b := z)
    rw [h2, holoDeriv_add_re ((contDiffAt_convexPart hρ p.1 hz4).differentiableAt (by simp))
      (A.differentiable_pot p.1 z), add_apply] at h3
    exact eq_neg_of_add_eq_zero_right h3
  obtain ⟨m, hm⟩ := exists_norm_le_of_tangent (β := (R : ℂ) • (z - p.2)) (τ := τ)
    (w := R * (fderiv ℂ (A.pot p.1) z τ + holoDeriv (A.convexPart p.1) p.2 τ)) hB0
    (by rwa [norm_smul, Complex.norm_real, Real.norm_of_nonneg hR0.le])
    (by
      rw [h1, neg_add_eq_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le]
      calc _ ≤ R * (A.bound * ‖z - p.2‖ * ‖τ‖) := by
            gcongr
            exact norm_holoDeriv_convexPart_sub_le A hρ p.1 ha4 hz4 τ
        _ = R * ‖z - p.2‖ * (A.bound * ‖τ‖) := by ring
        _ ≤ 1 * (A.bound * ‖τ‖) := by gcongr
        _ = _ := one_mul _)
    (by
      have h2 := (A.le_norm_fderiv p.1 z hz4 hρz).trans (norm_fderiv_le_norm_complexTangent A p.1 z)
      rw [inv_le_iff_one_le_mul₀ hB0] at h2
      linarith)
  refine ⟨m, fun d hd => ?_⟩
  have h2 := norm_le_mul_exp (by positivity) hE (hm d hd)
  rw [jet_basicTerm hR3 (zero_le_one.trans hT) p hp hz, jet_basicTerm hR3 (zero_le_one.trans hT) p
      hp hz]
  simpa using h2

/-- **The own coefficient, inside.**  At a point near the centre of a term, the derivative
determines the coefficients of the term, if one of them is zero. -/
theorem exists_le_norm_jet_wall :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {R T : ℝ} {N : Finset (ℂ × ℂ)}, K ≤ R → 1 ≤ T →
      ∀ p : Fin A.card × N, ‖(p.2 : ℂ × ℂ)‖ ≤ 1 → ∀ z : ℂ × ℂ, ‖z - p.2‖ ≤ 1 / R →
        ∃ m : Fin 3, ∀ d : Fin 3 → ℂ, d m = 0 →
          ‖d‖ ≤ K * ‖![jet A R p.1 z (basicTerm A R T p d) 0 (1, 0),
            jet A R p.1 z (basicTerm A R T p d) 0 (0, 1)]‖ := by
  have hB := A.one_le_bound
  have hK : 1 ≤ Real.exp (4 * A.bound) := Real.one_le_exp
      (mul_nonneg (by norm_num) (zero_le_one.trans hB))
  refine ⟨10 * Real.exp (4 * A.bound), hK.trans
      (le_mul_of_one_le_left (zero_le_one.trans hK) (by norm_num)), ?_⟩
  intro R T N hR hT p hp z hz
  have hR3 : 3 ≤ R := by linarith
  have hR0 : 0 < R := (mul_pos (by norm_num) (zero_lt_one.trans_le hK)).trans_le hR
  have hE := (exp_le_norm_relativePeak A hρ (i := p.1) hR3 hp hz).2
  let f : ℂ × ℂ → ℂ := fun v =>
    R * (fderiv ℂ (A.pot p.1) z v + holoDeriv (A.convexPart p.1) p.2 v)
  obtain ⟨m, hm⟩ := exists_norm_le_of_derivative (β := (R : ℂ) • (z - p.2))
    (w := (f (1, 0), f (0, 1))) (by
      rwa [norm_smul, Complex.norm_real, Real.norm_of_nonneg hR0.le, ← le_div_iff₀' hR0])
  refine ⟨m, fun d hd => ?_⟩
  have h2 := norm_le_mul_exp (by norm_num) hE (hm d hd)
  rw [jet_basicTerm hR3 (zero_le_one.trans hT) p hp hz, jet_basicTerm hR3 (zero_le_one.trans hT) p
      hp hz]
  simpa using h2

end FurtherProofs.ContactClass.Stein

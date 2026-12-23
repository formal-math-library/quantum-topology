/-
Jets relative to the weight at neighbouring points.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.Covers
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.Jets

/-!
# Jets at neighbouring points

The value and the derivative of a function with a local form change little between neighbouring
points.

## Main results

* `FurtherProofs.ContactClass.Stein.norm_jet_boundary_le`: the value and the derivative along the
  complex tangent line, on the boundary.
* `FurtherProofs.ContactClass.Stein.norm_jet_wall_le`: the derivative.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter ContactOpenBook

noncomputable section

namespace FurtherProofs.ContactClass.Stein

/-- The complex linear part of a difference of derivatives. -/
theorem norm_holoDeriv_sub_le (u u' : ℂ × ℂ → ℝ) (a a' v : ℂ × ℂ) :
    ‖holoDeriv u a v - holoDeriv u' a' v‖ ≤ ‖fderiv ℝ u a - fderiv ℝ u' a'‖ * ‖v‖ := by
  have h1 : |fderiv ℝ u a v - fderiv ℝ u' a' v| ≤ ‖fderiv ℝ u a - fderiv ℝ u' a'‖ * ‖v‖ :=
    (fderiv ℝ u a - fderiv ℝ u' a').le_opNorm v
  have h2 : |fderiv ℝ u a (Complex.I • v) - fderiv ℝ u' a' (Complex.I • v)| ≤
      ‖fderiv ℝ u a - fderiv ℝ u' a'‖ * ‖v‖ :=
    ((fderiv ℝ u a - fderiv ℝ u' a').le_opNorm _).trans_eq (by simp [norm_smul])
  have h3 : holoDeriv u a v - holoDeriv u' a' v =
      (((fderiv ℝ u a v - fderiv ℝ u' a' v : ℝ) : ℂ) - Complex.I *
        ((fderiv ℝ u a (Complex.I • v) - fderiv ℝ u' a' (Complex.I • v) : ℝ) : ℂ)) / 2 := by
    rw [holoDeriv_apply, holoDeriv_apply]
    push_cast
    ring
  rw [h3, norm_div, Complex.norm_ofNat, div_le_iff₀ zero_lt_two]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  linarith

/-- The complex linear part is bounded by the derivative. -/
theorem norm_holoDeriv_le (u : ℂ × ℂ → ℝ) (a v : ℂ × ℂ) :
    ‖holoDeriv u a v‖ ≤ ‖fderiv ℝ u a‖ * ‖v‖ := by
  have h := norm_holoDeriv_sub_le u 0 a a v
  simpa [holoDeriv_apply] using h

variable {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V] {ρ : V → ℝ} {c : ℝ}
  {A : PotentialAtlas ρ c}

section

variable (hρ : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ ρ) {i : Fin A.card} {b z : ℂ × ℂ}
  (hb : b ∈ closedBall 0 4) (hz : z ∈ closedBall 0 4)
include hρ hb hz

/-- The derivative of the convex summand is Lipschitz. -/
theorem norm_fderiv_convexPart_sub_le : ‖fderiv ℝ (A.convexPart i) z -
    fderiv ℝ (A.convexPart i) b‖ ≤ A.bound * ‖z - b‖ :=
  (convex_closedBall (0 : ℂ × ℂ) 4).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw => ((contDiffAt_convexPart hρ i hw).fderiv_right (m := ∞)
      (by simp)).differentiableAt (by simp))
    (fun w hw => A.norm_hessian_le i w hw) hb hz

omit hb in
/-- The derivative of a potential from those of `ρ` and the convex summand. -/
theorem fderiv_pot_apply (v : ℂ × ℂ) : fderiv ℂ (A.pot i) z v =
    holoDeriv (ρ ∘ (A.chart i).symm) z v - holoDeriv (A.convexPart i) z v := by
  have h := holoDeriv_add_re (u := A.convexPart i) (h := A.pot i) (b := z)
    ((contDiffAt_convexPart hρ i hz).differentiableAt (by simp)) (A.differentiable_pot i z)
  have h' : (fun w => A.convexPart i w + 2 * (A.pot i w).re) = ρ ∘ (A.chart i).symm := by
    funext w
    simp [PotentialAtlas.convexPart]
  rw [← h', h]
  simp

/-- The peak functions are at most the weight. -/
theorem norm_exp_mul_peak_le (R : ℝ) : ‖(Real.exp (-(R ^ 2 / 2 * ρ ((A.chart i).symm z))) : ℂ) *
    peak (R ^ 2) (A.convexPart i) (A.pot i) b z‖ ≤ 1 := by
  have h1 := (remainder_convexPart_mem_Icc hρ i hb hz).1
  have h2 : 0 ≤ remainder (A.convexPart i) b z := le_trans (by
    have := A.one_le_bound
    positivity) h1
  have h3 : 2 * (A.pot i z).re + A.convexPart i z = ρ ((A.chart i).symm z) := by
    rw [PotentialAtlas.convexPart]; exact add_sub_cancel _ _
  rw [norm_mul, norm_peak, h3, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    ← Real.exp_add, Real.exp_le_one_iff]
  nlinarith [mul_nonneg (sq_nonneg R) h2]

omit hρ hb hz in
/-- At its centre a peak function has the size of the weight. -/
theorem norm_exp_mul_peak_self (R : ℝ) :
    ‖(Real.exp (-(R ^ 2 / 2 * ρ ((A.chart i).symm b))) : ℂ) *
      peak (R ^ 2) (A.convexPart i) (A.pot i) b b‖ = 1 := by
  have h3 : 2 * (A.pot i b).re + A.convexPart i b = ρ ((A.chart i).symm b) := by
    rw [PotentialAtlas.convexPart]; ring
  rw [norm_mul, norm_peak, h3, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    ← Real.exp_add, Real.exp_eq_one_iff]
  simp [remainder]

/-- The size of a jet. -/
theorem norm_jet_le {R M : ℝ} (hR : 1 ≤ R) {G : ℂ × ℂ → ℂ}
    (hG : IsScaledBound (R ^ 2) M (ball b (1 / R)) G) {F : V → ℂ}
    (hF : ∀ w ∈ ball b (1 / R), F ((A.chart i).symm w) =
      peak (R ^ 2) (A.convexPart i) (A.pot i) b w * G w) (hzb : ‖z - b‖ < 1 / R) (α : ℂ)
    (v : ℂ × ℂ) : ‖jet A R i z F α v‖ ≤ M * (‖α‖ + 3 * A.bound * R * ‖v‖) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hB := A.one_le_bound
  have hzU : z ∈ ball b (1 / R) := mem_ball_iff_norm.2 hzb
  have e3 : ‖fderiv ℝ G z‖ ≤ M * R := by
    have h := hG.norm_fderiv_le hzU
    rwa [Real.sqrt_sq hR0.le] at h
  have e4 := hG.norm_le hzU
  have hM : 0 ≤ M := (norm_nonneg _).trans e4
  rw [jet_eq hR0.ne' (eventually_of_mem (isOpen_ball.mem_nhds hzU) hF)
    ((hG.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hzU)).differentiableAt (by simp)), norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (norm_exp_mul_peak_le hρ hb hz R)).trans ?_
  have h1 : ‖fderiv ℂ (A.pot i) z v + holoDeriv (A.convexPart i) b v‖ ≤ 2 * A.bound * ‖v‖ := by
    rw [fderiv_pot_apply hρ hz, sub_add]
    refine (norm_sub_le _ _).trans ?_
    have h3 := (norm_holoDeriv_le (ρ ∘ (A.chart i).symm) z v).trans
      (mul_le_mul_of_nonneg_right (A.norm_fderiv_le i z hz).1 (norm_nonneg _))
    have h4 := (norm_holoDeriv_sub_le (A.convexPart i) (A.convexPart i) z b v).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_convexPart_sub_le hρ hb hz) (norm_nonneg _))
    have h5 : ‖z - b‖ ≤ 1 := hzb.le.trans (by rw [div_le_one hR0]; exact hR)
    have h6 : A.bound * ‖z - b‖ * ‖v‖ ≤ A.bound * 1 * ‖v‖ := by gcongr
    linarith
  have n1 : ‖α * G z‖ ≤ M * ‖α‖ := by
    rw [norm_mul, mul_comm]
    gcongr
  have n2 : ‖(R : ℂ)⁻¹ * fderiv ℝ G z v‖ ≤ M * ‖v‖ := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR0.le]
    calc _ ≤ R⁻¹ * (M * R * ‖v‖) := by
          gcongr
          exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
      _ = _ := by field_simp
  have n3 : ‖(R : ℂ) * ((fderiv ℂ (A.pot i) z v + holoDeriv (A.convexPart i) b v) * G z)‖ ≤
      R * (2 * A.bound * ‖v‖ * M) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le, norm_mul]
    gcongr
  refine norm_add₃_le.trans ((add_le_add (add_le_add n1 n2) n3).trans ?_)
  have h7 : M * ‖v‖ ≤ M * ‖v‖ * (A.bound * R) :=
    le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hB hR)
  linarith

/-- **Jets at neighbouring points.** -/
theorem norm_jet_le_add {R M s K κ : ℝ} (hR : 1 ≤ R) (hM : 0 ≤ M) (hK : 1 ≤ K)
    {G : ℂ × ℂ → ℂ} (hG : IsScaledBound (R ^ 2) M (ball b (1 / R)) G) {F : V → ℂ}
    (hF : ∀ w ∈ ball b (1 / R), F ((A.chart i).symm w) =
      peak (R ^ 2) (A.convexPart i) (A.pot i) b w * G w) (hzb : ‖z - b‖ < 1 / R)
    (hs : ‖z - b‖ ≤ s) {α : ℂ} (hα : ‖α‖ ≤ 1) {v v' : ℂ × ℂ} (hv : ‖v‖ ≤ K)
    (hvv : ‖v - v'‖ ≤ K * s) (hκ : ‖holoDeriv (ρ ∘ (A.chart i).symm) b v'‖ ≤ κ)
    (hd : ‖fderiv ℂ (A.pot i) z v + holoDeriv (A.convexPart i) b v -
      holoDeriv (ρ ∘ (A.chart i).symm) b v'‖ ≤ K * s) :
    ‖jet A R i z F α v‖ ≤ ‖jet A R i b F α v'‖ + M * (R * s) * (4 * K + κ * R) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hzU : z ∈ ball b (1 / R) := mem_ball_iff_norm.2 hzb
  have hbU : b ∈ ball b (1 / R) := mem_ball_self (by positivity)
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hs
  have hdG : ∀ w ∈ ball b (1 / R), DifferentiableAt ℝ G w := fun w hw =>
    (hG.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt (by simp)
  have hev : ∀ w ∈ ball b (1 / R), F ∘ (A.chart i).symm =ᶠ[𝓝 w]
      fun w => peak (R ^ 2) (A.convexPart i) (A.pot i) b w * G w := fun w hw =>
    eventually_of_mem (isOpen_ball.mem_nhds hw) hF
  have hsq : √(R ^ 2) = R := Real.sqrt_sq hR0.le
  have e1 : ‖G z - G b‖ ≤ M * R * s := by
    have h := hG.norm_sub_le isOpen_ball (convex_ball _ _) hbU hzU
    rw [hsq] at h
    exact h.trans (by gcongr)
  have e2 : ‖fderiv ℝ G z - fderiv ℝ G b‖ ≤ M * R ^ 2 * s :=
    (hG.norm_fderiv_sub_le (by positivity) isOpen_ball (convex_ball _ _) hbU hzU).trans (by gcongr)
  have e3 : ‖fderiv ℝ G b‖ ≤ M * R := by
    have h := hG.norm_fderiv_le hbU
    rwa [hsq] at h
  have e4 := hG.norm_le hzU
  rw [jet_eq hR0.ne' (hev z hzU) (hdG z hzU), jet_eq hR0.ne' (hev b hbU) (hdG b hbU), norm_mul,
    norm_mul _ (α * G b + _ + _), norm_exp_mul_peak_self, one_mul]
  have h5 : fderiv ℂ (A.pot i) b v' + holoDeriv (A.convexPart i) b v' =
      holoDeriv (ρ ∘ (A.chart i).symm) b v' := by
    rw [fderiv_pot_apply hρ hb, sub_add_cancel]
  rw [h5]
  set L := fderiv ℂ (A.pot i) z v + holoDeriv (A.convexPart i) b v
  set L' := holoDeriv (ρ ∘ (A.chart i).symm) b v'
  refine (mul_le_of_le_one_left (norm_nonneg _) (norm_exp_mul_peak_le hρ hb hz R)).trans ?_
  have h6 : α * G z + (R : ℂ)⁻¹ * fderiv ℝ G z v + R * (L * G z) =
      α * G b + (R : ℂ)⁻¹ * fderiv ℝ G b v' + R * (L' * G b) + (α * (G z - G b) +
        (R : ℂ)⁻¹ * ((fderiv ℝ G z - fderiv ℝ G b) v + fderiv ℝ G b (v - v')) +
          R * ((L - L') * G z + L' * (G z - G b))) := by
    rw [map_sub, sub_apply]
    ring
  rw [h6]
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  have n1 : ‖α * (G z - G b)‖ ≤ M * R * s := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hα).trans e1
  have n2 : ‖(R : ℂ)⁻¹ * ((fderiv ℝ G z - fderiv ℝ G b) v + fderiv ℝ G b (v - v'))‖ ≤
      R⁻¹ * (M * R ^ 2 * s * K + M * R * (K * s)) := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR0.le]
    gcongr
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
    · exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
  have n3 : ‖(R : ℂ) * ((L - L') * G z + L' * (G z - G b))‖ ≤
      R * (K * s * M + κ * (M * R * s)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le]
    gcongr
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul] <;> gcongr
    exact (norm_nonneg _).trans hκ
  refine (norm_add₃_le).trans ((add_le_add (add_le_add n1 n2) n3).trans ?_)
  have h7 : R⁻¹ * (M * R ^ 2 * s * K + M * R * (K * s)) = M * R * s * K + M * K * s := by
    field_simp
  rw [h7]
  have h8 : M * K * s ≤ M * (R * s) * K := by
    have : 0 ≤ M * K * s := by positivity
    nlinarith
  have h9 : M * (R * s) ≤ M * (R * s) * K := le_mul_of_one_le_right (by positivity) hK
  linarith

omit hρ hz in
/-- The size of the tangent vector. -/
theorem norm_complexTangent_le : ‖complexTangent A i b‖ ≤ A.bound := by
  have h : ∀ v : ℂ × ℂ, ‖v‖ ≤ 1 → ‖holoDeriv (ρ ∘ (A.chart i).symm) b v‖ ≤ A.bound := fun v hv =>
    (norm_holoDeriv_le _ _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hv).trans
      (A.norm_fderiv_le i b hb).1)
  refine norm_prod_le_iff.2 ⟨?_, h _ (by simp [Prod.norm_def])⟩
  rw [complexTangent, norm_neg]
  exact h _ (by simp [Prod.norm_def])

/-- The tangent vectors at neighbouring points. -/
theorem norm_complexTangent_sub_le :
    ‖complexTangent A i z - complexTangent A i b‖ ≤ A.bound * ‖z - b‖ := by
  have h : ∀ v : ℂ × ℂ, ‖v‖ ≤ 1 → ‖holoDeriv (ρ ∘ (A.chart i).symm) z v -
      holoDeriv (ρ ∘ (A.chart i).symm) b v‖ ≤ A.bound * ‖z - b‖ := fun v hv =>
    (norm_holoDeriv_sub_le _ _ _ _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hv).trans
      (norm_fderiv_comp_symm_sub_le A hρ i hb hz))
  refine norm_prod_le_iff.2 ⟨?_, h _ (by simp [Prod.norm_def])⟩
  rw [complexTangent, complexTangent, Prod.fst_sub, neg_sub_neg, norm_sub_rev]
  exact h _ (by simp [Prod.norm_def])

/-- **Jets at neighbouring points of the boundary.** -/
theorem norm_jet_boundary_le {R M s : ℝ} (hR : 1 ≤ R) (hM : 0 ≤ M) {G : ℂ × ℂ → ℂ}
    (hG : IsScaledBound (R ^ 2) M (ball b (1 / R)) G) {F : V → ℂ}
    (hF : ∀ w ∈ ball b (1 / R), F ((A.chart i).symm w) =
      peak (R ^ 2) (A.convexPart i) (A.pot i) b w * G w) (hzb : ‖z - b‖ < 1 / R)
    (hs : ‖z - b‖ ≤ s) :
    ‖jet A R i z F 1 0‖ ≤ ‖jet A R i b F 1 0‖ + M * (R * s) * (4 * A.bound ^ 2) ∧
      ‖jet A R i z F 0 (complexTangent A i z)‖ ≤
        ‖jet A R i b F 0 (complexTangent A i b)‖ + M * (R * s) * (4 * A.bound ^ 2) := by
  have hB := A.one_le_bound
  have hB2 : A.bound ≤ A.bound ^ 2 := by nlinarith
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hs
  have key := @norm_jet_le_add V _ _ ρ c A hρ i b z hb hz R M s (A.bound ^ 2) 0 hR hM (hB.trans hB2)
    G hG F hF hzb hs
  simp only [zero_mul, add_zero] at key
  refine ⟨key (by simp) (by simp; positivity) (by simp; positivity) (by simp)
    (by simp; positivity), key (by simp) ((norm_complexTangent_le hz).trans hB2)
      ((norm_complexTangent_sub_le hρ hb hz).trans (by gcongr)) (by simp [holoDeriv_complexTangent])
      ?_⟩
  rw [fderiv_pot_apply hρ hz, holoDeriv_complexTangent, holoDeriv_complexTangent, sub_zero,
    zero_sub, neg_add_eq_sub]
  refine (norm_holoDeriv_sub_le _ _ _ _ _).trans ?_
  rw [norm_sub_rev]
  calc _ ≤ A.bound * ‖z - b‖ * A.bound := by
        gcongr
        · exact norm_fderiv_convexPart_sub_le hρ hb hz
        · exact norm_complexTangent_le hz
    _ ≤ A.bound ^ 2 * s := by
        rw [mul_right_comm, ← sq]
        gcongr

/-- **Jets at neighbouring points.** -/
theorem norm_jet_wall_le {R M s : ℝ} (hR : 1 ≤ R) (hM : 0 ≤ M) {G : ℂ × ℂ → ℂ}
    (hG : IsScaledBound (R ^ 2) M (ball b (1 / R)) G) {F : V → ℂ}
    (hF : ∀ w ∈ ball b (1 / R), F ((A.chart i).symm w) =
      peak (R ^ 2) (A.convexPart i) (A.pot i) b w * G w) (hzb : ‖z - b‖ < 1 / R)
    (hs : ‖z - b‖ ≤ s) {v : ℂ × ℂ} (hv : ‖v‖ ≤ 1) :
    ‖jet A R i z F 0 v‖ ≤ ‖jet A R i b F 0 v‖ + M * (R * s) * (9 * A.bound * R) := by
  have hB := A.one_le_bound
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hs
  have h1 : ‖holoDeriv (ρ ∘ (A.chart i).symm) b v‖ ≤ A.bound :=
    (norm_holoDeriv_le _ _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hv).trans
      (A.norm_fderiv_le i b hb).1)
  refine (norm_jet_le_add hρ hb hz hR hM (K := 2 * A.bound) (κ := A.bound)
      ((le_add_of_le_of_nonneg hB (zero_le_one.trans hB)).trans_eq (two_mul _).symm) hG hF hzb
    hs (by simp) (by linarith) (by simp; positivity) h1 ?_).trans ?_
  · rw [fderiv_pot_apply hρ hz]
    have h2 : ∀ p q r t : ℂ, p - q + r - t = (p - t) - (q - r) := fun p q r t => by ring
    rw [h2]
    refine (norm_sub_le _ _).trans ?_
    have h3 := (norm_holoDeriv_sub_le (ρ ∘ (A.chart i).symm) (ρ ∘ (A.chart i).symm) z b v).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hv).trans (norm_fderiv_comp_symm_sub_le A hρ i hb hz))
    have h4 := (norm_holoDeriv_sub_le (A.convexPart i) (A.convexPart i) z b v).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hv).trans (norm_fderiv_convexPart_sub_le hρ hb hz))
    have h5 : A.bound * ‖z - b‖ ≤ A.bound * s := by gcongr
    linarith
  · gcongr
    nlinarith

end

end FurtherProofs.ContactClass.Stein

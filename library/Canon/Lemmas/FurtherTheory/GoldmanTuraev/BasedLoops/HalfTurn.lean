/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.BasedLoops.Turn
import Canon.Lemmas.GoldmanTuraev.Geometry.Representatives
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Paths that make half a turn

A smooth plane path that ends with the reverse of its first direction, straight near its ends, is
corrugated by a fast small figure eight, so that its velocity turns by minus one half or, if the
figure eight is reflected, by one half.

## Main results

* `GoldmanTuraev.rotationNumber_eq_neg_half`, `GoldmanTuraev.rotationNumber_eq_half`: half a turn,
  read from a direction that the velocity avoids.
* `GoldmanTuraev.exists_corrugation`: the corrugated path.
-/

open Filter Set Topology
open scoped ContDiff Real
open FurtherTheory.GoldmanTuraev (turn turn_cos_sin)

noncomputable section

namespace GoldmanTuraev

/-- **Half a turn.**  A velocity that ends with the reverse of its first direction and never points
to the left of it at a right angle makes half a turn clockwise. -/
theorem rotationNumber_eq_neg_half {V : ℝ → EuclideanSpace ℝ (Fin 2)} {β : ℝ}
    (hV : ContinuousOn V (Icc 0 1))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, (turn β).symm (V t) 0 = 0 → (turn β).symm (V t) 1 < 0)
    (h0 : ∃ r : ℝ, 0 < r ∧ V 0 = r • turn β !₂[1, 0])
    (h1 : ∃ r : ℝ, 0 < r ∧ V 1 = -(r • turn β !₂[1, 0])) :
    rotationNumber V 0 1 = -(1 / 2) := by
  let w : ℝ → ℂ := fun t =>
    Complex.equivRealProdCLM.symm (-((turn β).symm (V t) 1), (turn β).symm (V t) 0)
  have hre : ∀ t, (w t).re = -((turn β).symm (V t) 1) := fun t => by simp [w]
  have him : ∀ t, (w t).im = (turn β).symm (V t) 0 := fun t => by simp [w]
  have hslit : ∀ t ∈ Icc (0 : ℝ) 1, w t ∈ Complex.slitPlane := fun t ht => by
    rw [Complex.mem_slitPlane_iff, hre, him, neg_pos]
    rcases eq_or_ne ((turn β).symm (V t) 0) 0 with h0 | h0
    · exact .inl (h t ht h0)
    · exact .inr h0
  have hwc : ContinuousOn w (Icc 0 1) := by
    have hV' : ∀ i, ContinuousOn (fun t => (turn β).symm (V t) i) (Icc 0 1) := fun i =>
      (EuclideanSpace.proj i).continuous.comp_continuousOn
        ((turn β).symm.continuous.comp_continuousOn hV)
    exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn ((hV' 1).neg.prodMk (hV' 0))
  have key : ∀ t, V t = ‖w t‖ •
      !₂[Real.cos (Complex.arg (w t) - π / 2 + β), Real.sin (Complex.arg (w t) - π / 2 + β)] := by
    intro t
    rw [← turn_cos_sin, ← map_smul, ← LinearIsometryEquiv.symm_apply_eq]
    ext i
    fin_cases i
    · simp [Real.cos_sub_pi_div_two, Complex.norm_mul_sin_arg, him]
    · simp [Real.sin_sub_pi_div_two, Complex.norm_mul_cos_arg, hre]
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < ‖w t‖ := fun t ht =>
    norm_pos_iff.2 (Complex.slitPlane_ne_zero (hslit t ht))
  have hw0 : Complex.arg (w 0) = π / 2 := by
    obtain ⟨r, hr, h0⟩ := h0
    rw [Complex.arg_eq_pi_div_two_iff, hre, him, h0]
    simp [hr]
  have hw1 : Complex.arg (w 1) = -(π / 2) := by
    obtain ⟨r, hr, h1⟩ := h1
    rw [Complex.arg_eq_neg_pi_div_two_iff, hre, him, h1]
    simp [hr]
  rw [rotationNumber_eq zero_le_one (φ := fun t => Complex.arg (w t) - π / 2 + β)
    (fun t ht => (eq_norm_smul_of_pos (hpos t ht) (key t)).2)
    ⟨?_, fun t ht => (eq_norm_smul_of_pos (hpos t ht) (key t)).1⟩, hw0, hw1]
  · field_simp
    ring
  · refine (ContinuousOn.sub (fun t ht => ?_) continuousOn_const).add continuousOn_const
    exact (Complex.continuousAt_arg (hslit t ht)).comp_continuousWithinAt (hwc t ht)

/-- The velocity of the reversed path turns by the opposite number. -/
theorem rotationNumber_reverse {V : ℝ → EuclideanSpace ℝ (Fin 2)} (hV : ContinuousOn V (Icc 0 1))
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, V t ≠ 0) :
    rotationNumber (fun t => -V (1 - t)) 0 1 = -rotationNumber V 0 1 := by
  obtain ⟨φ, hφ⟩ := exists_isAngleOn zero_le_one hV h0
  have hm : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hφ' : IsAngleOn (fun t => φ (1 - t) + π) (fun t => -V (1 - t)) (Icc 0 1) := by
    refine ⟨(hφ.1.comp (continuous_const.sub continuous_id).continuousOn hm).add
      continuousOn_const, fun t ht => ?_⟩
    show -V (1 - t) = ‖-V (1 - t)‖ • _
    conv_lhs => rw [show V (1 - t) = _ from hφ.2 _ (hm ht)]
    ext i
    fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]
  rw [rotationNumber_eq zero_le_one h0 hφ,
    rotationNumber_eq zero_le_one (fun t ht => neg_ne_zero.2 (h0 _ (hm ht))) hφ', sub_self,
    sub_zero]
  ring

/-- **Half a turn, counterclockwise.**  A velocity that ends with the reverse of its first
direction and never points to the right of it at a right angle makes half a turn
counterclockwise. -/
theorem rotationNumber_eq_half {V : ℝ → EuclideanSpace ℝ (Fin 2)} {β : ℝ}
    (hV : ContinuousOn V (Icc 0 1))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, (turn β).symm (V t) 0 = 0 → 0 < (turn β).symm (V t) 1)
    (h0 : ∃ r : ℝ, 0 < r ∧ V 0 = r • turn β !₂[1, 0])
    (h1 : ∃ r : ℝ, 0 < r ∧ V 1 = -(r • turn β !₂[1, 0])) :
    rotationNumber V 0 1 = 1 / 2 := by
  have hm : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, V t ≠ 0 := fun t ht e => by simpa [e] using h t ht
  obtain ⟨r, hr, h0⟩ := h0
  obtain ⟨s, hs, h1⟩ := h1
  refine neg_injective ((rotationNumber_reverse hV hne).symm.trans (rotationNumber_eq_neg_half
    (β := β) (hV.comp (continuous_const.sub continuous_id).continuousOn hm).neg (fun t ht => ?_)
    ⟨s, hs, by simp [h1]⟩ ⟨r, hr, by simp [h0]⟩))
  simpa using h _ (hm ht)

/-- The reflection of the plane in the first axis. -/
def reflect : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := !₂[v 0, -v 1]
  map_add' v w := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' r v := by ext i; fin_cases i <;> simp
  invFun v := !₂[v 0, -v 1]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  norm_map' v := by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]

/-- **A phase.**  It is constant near the ends, where the first and last unit of it are passed
forwards, and has the constant speed `K` between them. -/
theorem exists_phase {K : ℝ} (hK : 16 < K) : ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧
    (∀ t ≤ 1 / 16, φ t = 0) ∧ (∀ t, 15 / 16 ≤ t → φ t = 7 / 8 * K) ∧
    ∀ t, deriv φ t = K ∨ (t < 1 / 8 ∧ φ t ∈ Icc 0 1 ∧ 0 ≤ deriv φ t) ∨
      (7 / 8 < t ∧ 7 / 8 * K - φ t ∈ Icc 0 1 ∧ 0 ≤ deriv φ t) := by
  set S : ℝ → ℝ := fun x => x * Real.smoothTransition x
  have hS : ContDiff ℝ ∞ S := contDiff_id.mul Real.smoothTransition.contDiff
  have hS0 : ∀ x ≤ 0, S x = 0 := fun x hx => by
    simp [S, Real.smoothTransition.zero_of_nonpos hx]
  have hS1 : ∀ x, 1 ≤ x → S x = x := fun x hx => by
    simp [S, Real.smoothTransition.one_of_one_le hx]
  have hmono : Monotone S := fun x y hxy => by
    rcases le_or_gt x 0 with hx | hx
    · rw [hS0 x hx]
      rcases le_or_gt y 0 with hy | hy
      · rw [hS0 y hy]
      · exact mul_nonneg hy.le (Real.smoothTransition.nonneg y)
    · exact mul_le_mul hxy (Real.smoothTransition.monotone hxy) (Real.smoothTransition.nonneg x)
        (hx.le.trans hxy)
  have hI : ∀ x ≤ 1, S x ∈ Icc (0 : ℝ) 1 := fun x hx => by
    refine ⟨?_, (hmono hx).trans_eq (hS1 1 le_rfl)⟩
    rcases le_or_gt x 0 with h | h
    · exact (hS0 x h).ge
    · exact (hS0 0 le_rfl).symm.trans_le (hmono h.le)
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, ∀ t,
      φ t = S (K * (t - 1 / 16)) - S (K * (15 / 16 - t)) + K * (15 / 16 - t) := ⟨_, fun _ => rfl⟩
  refine ⟨φ, ?_, fun t ht => ?_, fun t ht => ?_, fun t => ?_⟩
  · rw [funext hφ]
    fun_prop
  · rw [hφ, hS0 (K * (t - 1 / 16)) (by nlinarith), hS1 _ (by nlinarith)]
    ring
  · rw [hφ, hS0 (K * (15 / 16 - t)) (by nlinarith), hS1 _ (by nlinarith)]
    ring
  · have hK0 : 0 < K := by linarith
    have hx : Continuous fun t : ℝ => K * (t - 1 / 16) := by fun_prop
    have hy : Continuous fun t : ℝ => K * (15 / 16 - t) := by fun_prop
    rcases le_or_gt (K * (t - 1 / 16)) 1 with h | h
    · have h' : 1 < K * (15 / 16 - t) := by nlinarith
      refine .inr (.inl ⟨by nlinarith, ?_, ?_⟩)
      · rw [hφ, hS1 _ h'.le, sub_add_cancel]
        exact hI _ h
      · rw [Filter.EventuallyEq.deriv_eq (f := fun t => S (K * (t - 1 / 16)))
          ((hy.continuousAt.eventually_const_lt h').mono fun u hu => by
            rw [hφ, hS1 _ hu.le, sub_add_cancel])]
        exact Monotone.deriv_nonneg fun u v huv => hmono (by gcongr)
    rcases le_or_gt (K * (15 / 16 - t)) 1 with h' | h'
    · refine .inr (.inr ⟨by nlinarith, ?_, ?_⟩)
      · rw [hφ, hS1 _ h.le]
        convert hI _ h' using 1
        ring
      · rw [Filter.EventuallyEq.deriv_eq (f := fun t => 7 / 8 * K - S (K * (15 / 16 - t)))
          ((hx.continuousAt.eventually_const_lt h).mono fun u hu => by
            rw [hφ, hS1 _ hu.le]
            ring)]
        exact Monotone.deriv_nonneg fun u v huv => sub_le_sub_left (hmono (by gcongr)) _
    · refine .inl ?_
      rw [Filter.EventuallyEq.deriv_eq (f := fun t => K * (t - 1 / 16))
        ((hx.continuousAt.eventually_const_lt h).mp ((hy.continuousAt.eventually_const_lt h').mono
          fun u hu hu' => by rw [hφ, hS1 _ hu.le, hS1 _ hu'.le, sub_add_cancel]))]
      simp

/-- The figure eight moved by an isometry, run through with a phase. -/
theorem hasDerivAt_eight (T : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    {φ : ℝ → ℝ} {φ' t : ℝ} (h : HasDerivAt φ φ' t) :
    HasDerivAt (fun t => T !₂[Real.sin (φ t), Real.sin (φ t) * Real.cos (φ t)])
      (φ' • T !₂[Real.cos (φ t), Real.cos (φ t) ^ 2 - Real.sin (φ t) ^ 2]) t := by
  refine (T.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t
    (FigureEight.hasDerivAt_pair h.sin (h.sin.fun_mul h.cos))).congr_deriv
      ((congrArg T ?_).trans (map_smul T φ' _))
  ext i
  fin_cases i <;> simp <;> ring

theorem norm_eight_le (T : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    ‖T !₂[Real.sin θ, Real.sin θ * Real.cos θ]‖ ≤ 2 := by
  rw [LinearIsometryEquiv.norm_map, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_iff]
  refine ⟨zero_le_two, ?_⟩
  simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [Real.sin_sq_add_cos_sq θ, mul_le_mul_of_nonneg_left (Real.cos_sq_le_one θ)
    (sq_nonneg (Real.sin θ))]

theorem deriv_eq_of_eventually_affine {c : ℝ → EuclideanSpace ℝ (Fin 2)}
    {x v : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (h : ∀ᶠ u in 𝓝 t, c u = x + u • v) :
    deriv c t = v := by
  have h' : HasDerivAt (fun u : ℝ => x + u • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  exact (h'.congr_of_eventuallyEq h).deriv

/-- **Corrugation.**  A smooth path with straight ends in opposite directions is moved slightly,
away from its ends, so that the velocities near that of the new path never point in one of the two
directions at right angles to the first one. -/
theorem exists_corrugation {c : ℝ → EuclideanSpace ℝ (Fin 2)} (hc : ContDiff ℝ ∞ c)
    {T : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {p q : EuclideanSpace ℝ (Fin 2)}
    (h0 : ∀ t ≤ 1 / 8, c t = p + t • a • T !₂[1, 0])
    (h1 : ∀ t, 7 / 8 ≤ t → c t = q + (1 - t) • b • T !₂[1, 0]) {μ : ℝ} (hμ : 0 < μ) :
    ∃ g : ℝ → EuclideanSpace ℝ (Fin 2), ContDiff ℝ ∞ g ∧ (∀ t ≤ 1 / 16, g t = c t) ∧
      (∀ t, 15 / 16 ≤ t → g t = c t) ∧ (∀ t, ‖g t - c t‖ < μ) ∧
      ∃ ε > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ v, ‖v - deriv g t‖ ≤ ε →
        T.symm v 0 = 0 → T.symm v 1 < 0 := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.image (hc.continuous_deriv (by simp))
    ).isBounded.exists_norm_le (s := deriv c '' Icc (0 : ℝ) 1)
  set A := M + 2
  have hA : 0 < A := by
    have := (norm_nonneg _).trans (hM _ (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one)))
    linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (4 * π * A / μ + 16)
  set K : ℝ := 8 / 7 * ((2 * m + 1) * π)
  have hπ := Real.pi_gt_three
  have hm0 : 0 < 4 * π * A / μ := by positivity
  have hKm : (m : ℝ) ≤ K := by
    simp only [K]
    nlinarith [m.cast_nonneg (α := ℝ)]
  have hK : 16 < K := by linarith
  have hK0 : 0 < K := by linarith
  have hKμ : 2 * π * A / K * 2 < μ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hK0, mul_comm μ, ← div_lt_iff₀ hμ]
    refine Eq.trans_lt ?_ (show 4 * π * A / μ < K by linarith)
    ring
  obtain ⟨φ, hφ, hφ0, hφ1, hφ'⟩ := exists_phase hK
  have hK' : 7 / 8 * K = (2 * m + 1) * π := by simp only [K]; ring
  rw [hK'] at hφ1 hφ'
  have hsin : Real.sin ((2 * m + 1) * π) = 0 := by
    rw [show (2 * m + 1) * π = ((2 * m + 1 : ℕ) : ℝ) * π by push_cast; ring]
    exact Real.sin_nat_mul_pi _
  obtain ⟨g, hg⟩ : ∃ g : ℝ → EuclideanSpace ℝ (Fin 2), ∀ t, g t = c t + (2 * π * A / K) •
      T !₂[Real.sin (φ t), Real.sin (φ t) * Real.cos (φ t)] := ⟨_, fun _ => rfl⟩
  have hg' : ∀ t, deriv g t = deriv c t + (2 * π * A / K * deriv φ t) •
      T !₂[Real.cos (φ t), Real.cos (φ t) ^ 2 - Real.sin (φ t) ^ 2] := fun t => by
    have h := ((hφ.differentiable (by simp)) t).hasDerivAt
    rw [funext hg, mul_smul]
    exact (((hc.differentiable (by simp)) t).hasDerivAt.add
      ((hasDerivAt_eight T h).const_smul (2 * π * A / K))).deriv
  have heq : ∀ t, Real.sin (φ t) = 0 → g t = c t := fun t ht => by
    rw [hg, ht, zero_mul, show (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) = 0 by
      ext i; fin_cases i <;> rfl, map_zero, smul_zero, add_zero]
  refine ⟨g, ?_, fun t ht => heq t (by rw [hφ0 t ht, Real.sin_zero]),
    fun t ht => heq t (by rw [hφ1 t ht, hsin]), fun t => ?_, ?_⟩
  · rw [funext hg]
    refine hc.add ((T.contDiff.comp (contDiff_euclidean.2 fun i => ?_)).const_smul _)
    fin_cases i <;> simp <;> fun_prop
  · rw [hg, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (norm_eight_le _ _) (by positivity)).trans_lt hKμ
  · refine ⟨min 1 (min a b / 2), by positivity, fun t ht v hv hv0 => ?_⟩
    have hv1 := hv.trans (min_le_left _ _)
    have hva := hv.trans ((min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left a b)
      zero_le_two))
    have hvb := hv.trans ((min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_right a b)
      zero_le_two))
    have hc0 : |T.symm (deriv g t) 0| ≤ ‖v - deriv g t‖ := by
      have h := PiLp.norm_apply_le (T.symm (v - deriv g t)) 0
      rwa [LinearIsometryEquiv.norm_map, map_sub, PiLp.sub_apply, hv0, zero_sub, norm_neg,
        Real.norm_eq_abs] at h
    rcases hφ' t with h | ⟨h, hI, hφt⟩ | ⟨h, hI, hφt⟩
    · refine apply_one_neg_of_near hA (θ := φ t) ?_ hv0
      rw [← T.norm_map, map_sub, LinearIsometryEquiv.apply_symm_apply, map_smul,
        show v - (2 * π * A) • T !₂[Real.cos (φ t), Real.cos (φ t) ^ 2 - Real.sin (φ t) ^ 2] =
          (v - deriv g t) + deriv c t by rw [hg', h, div_mul_cancel₀ _ hK0.ne']; abel]
      exact (norm_add_le _ _).trans_lt (by linarith [hM _ (mem_image_of_mem _ ht)])
    · have hct : deriv c t = a • T !₂[1, 0] :=
        deriv_eq_of_eventually_affine ((eventually_lt_nhds h).mono fun u hu => h0 u hu.le)
      have e : T.symm (deriv g t) 0 = a + 2 * π * A / K * deriv φ t * Real.cos (φ t) := by
        simp [hg', hct]
      have hcos : 0 ≤ Real.cos (φ t) :=
        Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hI.1]) (by linarith [hI.2])
      have hpos : 0 ≤ 2 * π * A / K * deriv φ t * Real.cos (φ t) := by positivity
      linarith [le_abs_self (T.symm (deriv g t) 0)]
    · have hct : deriv c t = -(b • T !₂[1, 0]) :=
        deriv_eq_of_eventually_affine (x := q + b • T !₂[1, 0])
          ((eventually_gt_nhds h).mono fun u hu => by rw [h1 u hu.le]; module)
      have e : T.symm (deriv g t) 0 = -b + 2 * π * A / K * deriv φ t * Real.cos (φ t) := by
        simp [hg', hct]
      have hcos : Real.cos (φ t) ≤ 0 := by
        have h : Real.cos (φ t) = -Real.cos ((2 * m + 1) * π - φ t) := by
          rw [Real.cos_sub, hsin, show (2 * m + 1) * π = m * (2 * π) + π by ring,
            Real.cos_nat_mul_two_pi_add_pi]
          ring
        rw [h, neg_nonpos]
        exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hI.1]) (by linarith [hI.2])
      have hneg : 2 * π * A / K * deriv φ t * Real.cos (φ t) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hcos
      linarith [neg_abs_le (T.symm (deriv g t) 0)]

end GoldmanTuraev

end

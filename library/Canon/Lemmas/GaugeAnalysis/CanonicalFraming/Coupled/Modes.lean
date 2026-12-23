/-
The modes of the end equation with the potential `π` and a turned conjugation.
-/
import Canon.Lemmas.FloerApplications.Taubes.HyperbolicEquation

/-!
# Modes of `∂ₛ f + i ∂ₜ f + (π - w) f + κ a (s) exp (2π i m t) f̄`

Here `a` is the step from `0` before time `-1` to `1` after time `0`, `|m| ≤ 1`, `|κ| ≤ 1` and `w`
is a weight.  The modes `n` and `m - n` are coupled, and their exponents have size at least `π`, so
the coupling is a contraction.  This gives for bounded right-hand sides exactly one bounded family
of modes, with a bound at each time by the size of the right-hand side near it, uniform in `κ`.

## Main results

* `GaugeAnalysis.Coupled.exists_isModes`: existence.
* `GaugeAnalysis.Coupled.IsModes.norm_le`: the bound.
* `GaugeAnalysis.Coupled.eq_zero_of_modes`: uniqueness below the gap.
-/

open Set Filter
open scoped Topology ContDiff ComplexConjugate

noncomputable section

open FarFloer.Taubes

namespace GaugeAnalysis.Coupled

open Hyperbolic (step step_mem contDiff_step)

/-- The coefficient of the conjugate. -/
def coupling (κ s : ℝ) : ℂ := ((κ * step s : ℝ) : ℂ)

theorem conj_coupling (κ s : ℝ) : conj (coupling κ s) = coupling κ s := Complex.conj_ofReal _

theorem contDiff_coupling (κ : ℝ) : ContDiff ℝ ∞ (coupling κ) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_step)

theorem norm_coupling_le {κ : ℝ} (hκ : κ ∈ Icc (-1 : ℝ) 1) (s : ℝ) : ‖coupling κ s‖ ≤ 1 := by
  rw [coupling, Complex.norm_real, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (step_mem s).1]
  exact (mul_le_mul (abs_le.2 hκ) (step_mem s).2 (step_mem s).1 zero_le_one).trans_eq (mul_one 1)

/-! ### The exponents -/

theorem modeExponent_weight (w : ℝ) (n : ℤ) :
    modeExponent (Real.pi - w) n = modeExponent Real.pi n + w := by
  simp only [modeExponent]
  ring

/-- The exponents have size at least `π` and grow with the mode. -/
theorem le_abs_exponent (n : ℤ) :
    Real.pi ≤ |modeExponent Real.pi n| ∧ 1 + |(n : ℝ)| ≤ |modeExponent Real.pi n| := by
  have h1 : (1 : ℝ) ≤ |2 * (n : ℝ) - 1| := by
    exact_mod_cast Int.one_le_abs (show (2 * n - 1) ≠ 0 by omega)
  have h2 : 2 * |(n : ℝ)| - 1 ≤ |2 * (n : ℝ) - 1| := by
    refine le_trans ?_ (abs_sub_abs_le_abs_sub _ _)
    rw [abs_mul, abs_two, abs_one]
  have e : |modeExponent Real.pi n| = Real.pi * |2 * (n : ℝ) - 1| := by
    rw [← abs_of_pos Real.pi_pos, ← abs_mul, abs_of_pos Real.pi_pos, modeExponent]
    ring_nf
  rw [e]
  exact ⟨le_mul_of_one_le_right Real.pi_pos.le h1, by nlinarith [Real.pi_gt_three]⟩

/-- The smaller size of the exponents of a pair. -/
def pairSize (m n : ℤ) : ℝ := min |modeExponent Real.pi n| |modeExponent Real.pi (m - n)|

theorem pairSize_swap (m n : ℤ) : pairSize m (m - n) = pairSize m n := by
  rw [pairSize, pairSize, sub_sub_cancel, min_comm]

theorem one_add_abs_le {m : ℤ} (hm : |m| ≤ 1) (n : ℤ) :
    1 + |(n : ℝ)| ≤ 2 * (1 + |((m - n : ℤ) : ℝ)|) := by
  have h : |n| ≤ 1 + |m - n| := by linarith [abs_sub_abs_le_abs_sub n m, abs_sub_comm n m]
  have : |(n : ℝ)| ≤ 1 + |((m - n : ℤ) : ℝ)| := by exact_mod_cast h
  linarith [abs_nonneg ((m - n : ℤ) : ℝ)]

theorem pi_le_pairSize (m n : ℤ) : Real.pi ≤ pairSize m n :=
  le_min (le_abs_exponent n).1 (le_abs_exponent _).1

theorem one_add_abs_le_pairSize {m : ℤ} (hm : |m| ≤ 1) (n : ℤ) :
    1 + |(n : ℝ)| ≤ 2 * pairSize m n := by
  rw [pairSize, mul_min_of_nonneg _ _ zero_le_two]
  exact le_min (by linarith [(le_abs_exponent n).2, abs_nonneg (n : ℝ)])
    ((one_add_abs_le hm n).trans (by linarith [(le_abs_exponent (m - n)).2]))

/-! ### The coupled modes -/

/-- Bounded modes of the weighted equation for the right-hand sides `g`. -/
structure IsModes (m : ℤ) (κ w : ℝ) (g V : ℤ → ℝ → ℂ) : Prop where
  /-- The equations. -/
  ode : ∀ n s, HasDerivAt (V n)
    ((modeExponent (Real.pi - w) n : ℂ) * V n s - coupling κ s * conj (V (m - n) s) + g n s) s
  /-- One bound for all modes and times. -/
  bounded : ∃ N : ℝ, ∀ n s, ‖V n s‖ ≤ N

variable {m : ℤ} {κ w M : ℝ} {g V : ℤ → ℝ → ℂ}

/-- The coupling of a pair. -/
def pairMap (κ s : ℝ) (z : ℂ × ℂ) : ℂ × ℂ := (-coupling κ s * z.2, -coupling κ s * z.1)

theorem continuous_pairMap (κ : ℝ) : Continuous fun q : ℝ × (ℂ × ℂ) => pairMap κ q.1 q.2 := by
  have := (contDiff_coupling κ).continuous
  simp only [pairMap]
  fun_prop

theorem norm_pairMap_le (hκ : κ ∈ Icc (-1 : ℝ) 1) (s : ℝ) (z : ℂ × ℂ) :
    ‖pairMap κ s z‖ ≤ 1 * ‖z‖ := by
  have h : ∀ x : ℂ, ‖-coupling κ s * x‖ ≤ 1 * ‖x‖ := fun x => by
    rw [norm_mul, norm_neg]
    exact mul_le_mul_of_nonneg_right (norm_coupling_le hκ s) (norm_nonneg _)
  exact max_le ((h _).trans (mul_le_mul_of_nonneg_left (norm_snd_le z) zero_le_one))
    ((h _).trans (mul_le_mul_of_nonneg_left (norm_fst_le z) zero_le_one))

theorem le_abs_weighted (hw : 0 ≤ w) (hw' : w ≤ 1 / 2) (m n : ℤ) :
    pairSize m n - 1 / 2 ≤ |modeExponent (Real.pi - w) n| ∧
      pairSize m n - 1 / 2 ≤ |modeExponent (Real.pi - w) (m - n)| := by
  have key : ∀ i, |modeExponent Real.pi i| - 1 / 2 ≤ |modeExponent (Real.pi - w) i| := fun i => by
    rw [modeExponent_weight]
    have := abs_sub_abs_le_abs_sub (modeExponent Real.pi i) (-w)
    rw [abs_neg, abs_of_nonneg hw, sub_neg_eq_add] at this
    linarith
  exact ⟨(sub_le_sub_right (min_le_left _ _) _).trans (key n),
    (sub_le_sub_right (min_le_right _ _) _).trans (key _)⟩

theorem IsModes.isCoupledSolution (hV : IsModes m κ w g V) (n : ℤ) :
    IsCoupledSolution (modeExponent (Real.pi - w) n) (modeExponent (Real.pi - w) (m - n))
      (pairMap κ) (fun s => (g n s, conj (g (m - n) s)))
      fun s => (V n s, conj (V (m - n) s)) := fun s => by
  refine ⟨(hV.ode n s).congr_deriv (by simp only [pairMap]; ring),
    (hV.ode (m - n) s).star.congr_deriv ?_⟩
  show conj _ = _
  simp only [map_add, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_conj, conj_coupling,
    sub_sub_cancel, pairMap]
  ring

/-- **The bound**: a bounded family of modes is small at `s₀` where the right-hand side is. -/
theorem IsModes.norm_le (hV : IsModes m κ w g V) (hκ : κ ∈ Icc (-1 : ℝ) 1) (hw : 0 ≤ w)
    (hw' : w ≤ 1 / 2) (hg : ∀ n, Continuous (g n)) (hM : ∀ n s, ‖g n s‖ ≤ M) {n : ℤ} {s₀ C : ℝ}
    (h : ∀ r, ‖g n r‖ ≤ C * Real.exp (pairSize m n / 8 * |r - s₀|))
    (h' : ∀ r, ‖g (m - n) r‖ ≤ C * Real.exp (pairSize m n / 8 * |r - s₀|)) :
    ‖V n s₀‖ ≤ 4 * C / pairSize m n := by
  set c := pairSize m n with hc
  have hc3 : 3 < c := Real.pi_gt_three.trans_le (pi_le_pairSize m n)
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (h s₀)
  obtain ⟨N, hN⟩ := hV.bounded
  obtain ⟨h1, h2⟩ := le_abs_weighted hw hw' m n
  have := (hV.isCoupledSolution n).norm_le h1 h2 (continuous_pairMap κ) (norm_pairMap_le hκ)
    zero_le_one (θ := c / 8) (by linarith) (by linarith)
    ((hg n).prodMk (Complex.continuous_conj.comp (hg (m - n))))
    (fun s => max_le (hM n s) ((Complex.norm_conj _).trans_le (hM (m - n) s)))
    (fun s => max_le (hN n s) ((Complex.norm_conj _).trans_le (hN (m - n) s)))
    (C := C) (s₀ := s₀) fun r => max_le (h r) ((Complex.norm_conj _).trans_le (h' r))
  refine ((norm_fst_le _).trans this).trans ?_
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- So the modes decay at least like the inverse of the exponent. -/
theorem IsModes.norm_le_div (hV : IsModes m κ w g V) (hκ : κ ∈ Icc (-1 : ℝ) 1) (hw : 0 ≤ w)
    (hw' : w ≤ 1 / 2) (hg : ∀ n, Continuous (g n)) (hM : ∀ n s, ‖g n s‖ ≤ M) (n : ℤ) (s : ℝ) :
    ‖V n s‖ ≤ 4 * M / pairSize m n := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 0)
  have := Real.pi_pos.le.trans (pi_le_pairSize m n)
  refine hV.norm_le hκ hw hw' hg hM (fun r => ?_) fun r => ?_ <;>
    exact (hM _ r).trans (le_mul_of_one_le_right hM0 (Real.one_le_exp (by positivity)))

theorem IsModes.norm_le_const (hV : IsModes m κ w g V) (hκ : κ ∈ Icc (-1 : ℝ) 1) (hw : 0 ≤ w)
    (hw' : w ≤ 1 / 2) (hg : ∀ n, Continuous (g n)) (hM : ∀ n s, ‖g n s‖ ≤ M) (n : ℤ) (s : ℝ) :
    ‖V n s‖ ≤ 2 * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 0)
  have := Real.pi_gt_three.trans_le (pi_le_pairSize m n)
  refine (hV.norm_le_div hκ hw hw' hg hM n s).trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- **Existence**: bounded right-hand sides have bounded modes. -/
theorem exists_isModes (hκ : κ ∈ Icc (-1 : ℝ) 1) (hw : 0 ≤ w) (hw' : w ≤ 1 / 2)
    (hg : ∀ n, Continuous (g n)) (hM : ∀ n s, ‖g n s‖ ≤ M) : ∃ V, IsModes m κ w g V := by
  let G : ℤ → ℝ → ℂ × ℂ := fun n s => (g n s, conj (g (m - n) s))
  have hG : ∀ n, Continuous (G n) := fun n => (hg n).prodMk (Complex.continuous_conj.comp (hg _))
  have hGM : ∀ n s, ‖G n s‖ ≤ M := fun n s =>
    max_le (hM _ s) ((Complex.norm_conj _).trans_le (hM _ s))
  have he : ∀ n, Real.pi - 1 / 2 ≤ |modeExponent (Real.pi - w) n| ∧
      Real.pi - 1 / 2 ≤ |modeExponent (Real.pi - w) (m - n)| := fun n =>
    ⟨(sub_le_sub_right (pi_le_pairSize m n) _).trans (le_abs_weighted hw hw' m n).1,
      (sub_le_sub_right (pi_le_pairSize m n) _).trans (le_abs_weighted hw hw' m n).2⟩
  have hπ : (0 : ℝ) + 1 < Real.pi - 1 / 2 := by linarith [Real.pi_gt_three]
  choose z hzc hzb hz using fun n => exists_isCoupledSolution (G := G n) (he n).1 (he n).2
    zero_le_one (by linarith) (continuous_pairMap κ)
    (fun s v u => by simp only [pairMap, Prod.fst_sub, Prod.snd_sub, Prod.mk_sub_mk]; ring_nf)
    (norm_pairMap_le hκ) (hG n) (hGM n)
  choose N hN using hzb
  have hm : ∀ n s, ‖z n s‖ ≤ M / (Real.pi - 1 / 2 - 0 - 1) := fun n s =>
    (hz n).norm_le (he n).1 (he n).2 (continuous_pairMap κ) (norm_pairMap_le hκ) zero_le_one le_rfl
      hπ (hG n) (hGM n) (hN n) fun r => (hGM n r).trans_eq (by simp)
  -- the pair of `m - n`, conjugated and exchanged, is the pair of `n`
  have hswap : ∀ n s, (z n s).2 = conj (z (m - n) s).1 := fun n s₀ => by
    let D : ℝ → ℂ × ℂ := fun s =>
      ((z n s).1 - conj (z (m - n) s).2, (z n s).2 - conj (z (m - n) s).1)
    have hD : IsCoupledSolution (modeExponent (Real.pi - w) n) (modeExponent (Real.pi - w) (m - n))
        (pairMap κ) 0 D := fun s => by
      refine ⟨((hz n s).1.sub (hz (m - n) s).2.star).congr_deriv ?_,
        ((hz n s).2.sub (hz (m - n) s).1.star).congr_deriv ?_⟩ <;>
      · show _ - conj _ = _
        simp only [D, G, pairMap, sub_sub_cancel, map_add, map_mul, map_neg, Complex.conj_ofReal,
          Complex.conj_conj, conj_coupling, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero]
        ring
    have h0 := hD.norm_le (he n).1 (he n).2 (continuous_pairMap κ) (norm_pairMap_le hκ) zero_le_one
      le_rfl hπ continuous_const (M := 0) (C := 0) (s₀ := s₀) (fun r => by simp)
      (N := N n + N (m - n)) (fun s => by
        refine max_le ((_root_.norm_sub_le _ _).trans ?_) ((_root_.norm_sub_le _ _).trans ?_) <;>
          rw [Complex.norm_conj]
        exacts [add_le_add ((norm_fst_le _).trans (hN n s)) ((norm_snd_le _).trans (hN _ s)),
          add_le_add ((norm_snd_le _).trans (hN n s)) ((norm_fst_le _).trans (hN _ s))])
      fun r => by simp
    rw [zero_div] at h0
    exact sub_eq_zero.1 (norm_le_zero_iff.1 ((norm_snd_le (D s₀)).trans h0))
  refine ⟨fun n s => (z n s).1, fun n s => (hz n s).1.congr_deriv ?_,
    M / (Real.pi - 1 / 2 - 0 - 1), fun n s => (norm_fst_le _).trans (hm n s)⟩
  simp only [pairMap, G, hswap]
  ring

/-- **Continuity**: the modes are Lipschitz in `κ`. -/
theorem IsModes.norm_sub_le {κ' : ℝ} {V' : ℤ → ℝ → ℂ} (hV : IsModes m κ w g V)
    (hV' : IsModes m κ' w g V') (hκ : κ ∈ Icc (-1 : ℝ) 1) (hκ' : κ' ∈ Icc (-1 : ℝ) 1) (hw : 0 ≤ w)
    (hw' : w ≤ 1 / 2) (hg : ∀ n, Continuous (g n)) (hM : ∀ n s, ‖g n s‖ ≤ M) (n : ℤ) (s : ℝ) :
    ‖V n s - V' n s‖ ≤ 4 * M * |κ - κ'| := by
  let D : ℤ → ℝ → ℂ := fun n s => V n s - V' n s
  let G : ℤ → ℝ → ℂ := fun n s =>
    (((κ' - κ) * step s : ℝ) : ℂ) * conj (V' (m - n) s)
  have hD : IsModes m κ w G D := by
    refine ⟨fun n s => ((hV.ode n s).sub (hV'.ode n s)).congr_deriv ?_, 2 * M + 2 * M,
      fun n s => (_root_.norm_sub_le _ _).trans (add_le_add (hV.norm_le_const hκ hw hw' hg hM n s)
        (hV'.norm_le_const hκ' hw hw' hg hM n s))⟩
    simp only [D, G, coupling, map_sub]
    push_cast
    ring
  have hG : ∀ n, Continuous (G n) := fun n =>
    (Complex.continuous_ofReal.comp (continuous_const.mul contDiff_step.continuous)).mul
      (Complex.continuous_conj.comp
        (continuous_iff_continuousAt.2 fun s => (hV'.ode (m - n) s).continuousAt))
  have hGM : ∀ n s, ‖G n s‖ ≤ |κ - κ'| * (2 * M) := fun n s => by
    simp only [G, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_sub_comm κ' κ, abs_of_nonneg (step_mem s).1]
    exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (step_mem s).2)
      (hV'.norm_le_const hκ' hw hw' hg hM _ s) (norm_nonneg _) (abs_nonneg _)
  exact (hD.norm_le_const hκ hw hw' hG hGM n s).trans_eq (by ring)

/-- **Uniqueness**: modes of the homogeneous equation without weight that grow slower than the
gap vanish. -/
theorem eq_zero_of_modes (hκ : κ ∈ Icc (-1 : ℝ) 1) {d : ℤ → ℝ → ℂ} {K : ℝ}
    (hd : ∀ n s, HasDerivAt (d n)
      ((modeExponent Real.pi n : ℂ) * d n s - coupling κ s * conj (d (m - n) s)) s)
    (hb : ∀ n s, ‖d n s‖ ≤ K * Real.exp (|s| / 2)) (n : ℤ) : d n = 0 := by
  -- the weight `exp (-√(1 + s²) / 2)` makes them bounded and moves the exponents by at most `1/2`
  let φ : ℝ → ℝ := fun s => Real.exp (-(Real.sqrt (1 + s ^ 2) / 2))
  let ψ : ℝ → ℝ := fun s => -(s / (2 * Real.sqrt (1 + s ^ 2)))
  have hs0 : ∀ s : ℝ, 0 < Real.sqrt (1 + s ^ 2) := fun s => Real.sqrt_pos.2 (by positivity)
  have hsle : ∀ s : ℝ, |s| ≤ Real.sqrt (1 + s ^ 2) := fun s =>
    Real.abs_le_sqrt (le_add_of_nonneg_left zero_le_one)
  have hφ : ∀ s, HasDerivAt φ (ψ s * φ s) s := fun s => by
    refine ((((hasDerivAt_pow 2 s).const_add (1 : ℝ)).sqrt (by positivity)).div_const 2).neg.exp
      |>.congr_deriv ?_
    simp only [φ, ψ, Pi.neg_apply]
    have := (hs0 s).ne'
    field_simp
    ring
  have hψ : ∀ s, |ψ s| ≤ 1 / 2 := fun s => by
    rw [abs_neg, abs_div, abs_of_pos (mul_pos two_pos (hs0 s)), div_le_iff₀ (by linarith [hs0 s])]
    linarith [hsle s]
  have hψc : Continuous ψ :=
    (continuous_id.div (by fun_prop) fun s => (mul_pos two_pos (hs0 s)).ne').neg
  let B : ℝ → ℂ × ℂ → ℂ × ℂ := fun s z => pairMap κ s z + ((ψ s : ℂ) * z.1, (ψ s : ℂ) * z.2)
  let z : ℝ → ℂ × ℂ := fun s => ((φ s : ℂ) * d n s, (φ s : ℂ) * conj (d (m - n) s))
  have hz : IsCoupledSolution (modeExponent Real.pi n) (modeExponent Real.pi (m - n)) B 0 z :=
    fun s => by
    refine ⟨((hφ s).ofReal_comp.fun_mul (hd n s)).congr_deriv ?_,
      ((hφ s).ofReal_comp.fun_mul (hd (m - n) s).star).congr_deriv ?_⟩
    · simp only [B, z, pairMap, Prod.mk_add_mk, Pi.zero_apply, Prod.fst_zero]
      push_cast
      ring
    · show _ + _ * conj _ = _
      simp only [B, z, pairMap, Prod.mk_add_mk, Pi.zero_apply, Prod.snd_zero, sub_sub_cancel,
        map_sub, map_mul, Complex.conj_ofReal, Complex.conj_conj, conj_coupling]
      push_cast
      ring_nf
      rfl
  have hBn : ∀ s v, ‖B s v‖ ≤ 3 / 2 * ‖v‖ := fun s v => by
    have h : ∀ x : ℂ, ‖(ψ s : ℂ) * x‖ ≤ 1 / 2 * ‖x‖ := fun x => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hψ s) (norm_nonneg _)
    refine (norm_add_le _ _).trans ((add_le_add (norm_pairMap_le hκ s v) (max_le
      ((h _).trans (mul_le_mul_of_nonneg_left (norm_fst_le v) (by norm_num)))
      ((h _).trans (mul_le_mul_of_nonneg_left (norm_snd_le v) (by norm_num))))).trans_eq
        (by ring))
  have hzK : ∀ s, ‖z s‖ ≤ K := fun s => by
    have h : ∀ x : ℂ, ‖x‖ ≤ K * Real.exp (|s| / 2) → ‖(φ s : ℂ) * x‖ ≤ K := fun x hx => by
      have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg x).trans hx) (Real.exp_pos _)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le).trans ?_
      rw [mul_left_comm, ← Real.exp_add]
      exact mul_le_of_le_one_right hK (Real.exp_le_one_iff.2 (by linarith [hsle s]))
    exact max_le (h _ (hb n s)) (h _ ((Complex.norm_conj _).trans_le (hb _ s)))
  funext s
  have h0 := hz.norm_le (le_abs_exponent n).1 (le_abs_exponent _).1
    ((continuous_pairMap κ).add (by fun_prop)) hBn (by norm_num) le_rfl
    (by linarith [Real.pi_gt_three]) continuous_const (M := 0) (C := 0) (s₀ := s)
    (fun r => by simp) hzK fun r => by simp
  rw [zero_div] at h0
  have h1 : (φ s : ℂ) * d n s = 0 := norm_le_zero_iff.1 ((norm_fst_le (z s)).trans h0)
  exact (mul_eq_zero.1 h1).resolve_left (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')

end GaugeAnalysis.Coupled

end

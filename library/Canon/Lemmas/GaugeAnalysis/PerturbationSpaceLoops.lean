/-
The loops of a space of perturbations, and its functions along lines of connections.
-/
import Canon.InstantonFloer.Closed.Perturbation
import Canon.Lemmas.InstantonFloer.ModelTubes
import Canon.Lemmas.InstantonFloer.PerturbationSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# What density and the weights give

In a space of perturbations the loops approximate any given tuple of loops, as smooth functions on
the manifold see them, so that the loops of a space on the torus are not all one tube.  The
weights make the function of every element smooth along each line of connections.

## Main results

* `GaugeAnalysis.exists_data_near_loops`: the loops of a space approximate those of any data.
* `GaugeAnalysis.exists_data_near_loops_deriv`: with their derivatives of every order.
* `GaugeAnalysis.not_exists_space_single_tube`: no space on the torus has one tube for all its loops.
* `GaugeAnalysis.contDiff_eval_line`: the function of an element is smooth along lines.
-/

open scoped Manifold ContDiff Quaternion
open MeasureTheory
open InstantonFloer.Closed
open Manifold.FlatTorus (proj)

noncomputable section

namespace GaugeAnalysis

section General

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- The loops of a space are dense with their derivatives: those of each order up to `m` differ
by less than the tolerance, read in finitely many smooth functions. -/
theorem exists_data_near_loops_deriv (P : PerturbationSpace e) (D : CylinderData M) {N : ℕ}
    (Φ : Fin N → M → ℝ) (hΦ : ∀ n, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (Φ n)) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (i : ℕ) (hl : (P.data i).l = D.l), ∀ d ≤ m, ∀ j n τ y, ‖y‖ ≤ 1 →
      ‖iteratedFDeriv ℝ d (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => Φ n (D.q j p.1 p.2)) (τ, y) -
        iteratedFDeriv ℝ d (fun p : ℝ × EuclideanSpace ℝ (Fin 2) =>
          Φ n ((P.data i).q (Fin.cast hl.symm j) p.1 p.2)) (τ, y)‖ < ε := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨i, hl, h⟩ := P.dense D N Φ hΦ (max k m)
  refine ⟨i, hl, fun d hd j n τ y hy => ((h d (hd.trans (le_max_right k m))).1 j n τ y hy).trans
    (lt_of_le_of_lt ?_ hk)⟩
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ (le_max_left k m))

/-- **The loops of a space are dense**: for any cylinder data, finitely many smooth functions and
a tolerance, some data of the space have as many solid tori, on which the functions differ by less
than the tolerance from their values on the given ones. -/
theorem exists_data_near_loops (P : PerturbationSpace e) (D : CylinderData M) {N : ℕ}
    (Φ : Fin N → M → ℝ) (hΦ : ∀ n, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (Φ n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (i : ℕ) (hl : (P.data i).l = D.l), ∀ j n τ y, ‖y‖ ≤ 1 →
      |Φ n (D.q j τ y) - Φ n ((P.data i).q (Fin.cast hl.symm j) τ y)| < ε := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨i, hl, h⟩ := P.dense D N Φ hΦ k
  refine ⟨i, hl, fun j n τ y hy => ?_⟩
  have h1 := (h 0 (Nat.zero_le k)).1 j n τ y hy
  rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
    Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map, Real.norm_eq_abs] at h1
  exact h1.trans hk

/-- One cylinder function is smooth along a line. -/
theorem contDiff_data_eval_line (P : PerturbationFamily e) (i : ℕ) {A b : Form M}
    (hA : IsConnection A) (hb : IsConnection b) :
    ContDiff ℝ ∞ fun r : ℝ => (P.data i).eval e (A + r • b) := by
  have h := (P.smooth i 1 A (fun _ => b) hA fun _ => hb).1
  have h' : ContDiff ℝ ∞ fun r : ℝ => (P.data i).eval e
      (A + ∑ k : Fin 1, (fun _ : Fin 1 => r) k • b) :=
    ContDiff.comp (f := fun r : ℝ => fun _ : Fin 1 => r) h (contDiff_pi.2 fun _ => contDiff_id)
  simpa only [Fin.sum_univ_one] using h'

/-- Along a line every derivative of one cylinder function is bounded by a multiple of its
weight, uniformly in the time and the index. -/
theorem exists_norm_iteratedDeriv_eval_line_le (P : PerturbationFamily e) {A b : Form M}
    (hA : IsConnection A) (hb : IsConnection b) (j : ℕ) :
    ∃ C, ∀ i t, ‖iteratedDeriv j (fun r : ℝ => (P.data i).eval e (A + r • b)) t‖ ≤
      C * P.weight i := by
  have := P.compactSpace
  obtain ⟨R, hR0, hR⟩ := hb.exists_hasCBound e 0
  obtain ⟨K, hK⟩ := P.bound_eval j
  set S : ℝ := R + 1
  have hS : 0 < S := by positivity
  refine ⟨S ^ j * K, fun i t => ?_⟩
  set B : Form M := S⁻¹ • b
  have hB : IsConnection B := hb.smul _
  have hB1 : HasCBound e 0 1 B := fun w hw a x => by
    obtain rfl : w = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hw)
    have h := hR [] le_rfl a x
    simp only [OrientedFrame.iteratedDeriv, List.foldr_nil] at h ⊢
    change ‖S⁻¹ • b a x‖ ≤ 1
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hS.le, inv_mul_le_iff₀ hS, mul_one]
    exact h.trans (le_add_of_nonneg_right zero_le_one)
  have hA' : IsConnection (A + t • b) := hA.add (hb.smul t)
  set g : ℝ → ℝ := fun u => (P.data i).eval e (A + t • b + u • B)
  have hg : ContDiff ℝ ∞ g := contDiff_data_eval_line P i hA' hB
  have he : (fun r : ℝ => (P.data i).eval e (A + r • b)) = fun r => g (S * (-t + r)) := by
    funext r
    simp only [g, B, smul_smul]
    rw [show S * (-t + r) * S⁻¹ = -t + r by field_simp, add_assoc, ← add_smul,
      add_neg_cancel_left]
  have hcm : iteratedDeriv j (fun r => g (S * r)) = fun r => S ^ j * iteratedDeriv j g (S * r) :=
    iteratedDeriv_comp_const_mul (hg.of_le (by exact_mod_cast le_top)) S
  rw [he, iteratedDeriv_comp_const_add j (fun r => g (S * r)) (-t), hcm]
  simp only [neg_add_cancel, mul_zero, norm_mul, norm_pow, Real.norm_of_nonneg hS.le, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hK i _ B hA' hB hB1) (pow_nonneg hS.le j)

/-- **The function of an element is smooth along every line of connections.** -/
theorem contDiff_eval_line (P : PerturbationFamily e) (π : P.Element) {A b : Form M}
    (hA : IsConnection A) (hb : IsConnection b) :
    ContDiff ℝ ∞ fun r : ℝ => P.eval π (A + r • b) := by
  choose C hC using exists_norm_iteratedDeriv_eval_line_le P hA hb
  have hf := fun i => contDiff_data_eval_line P i hA hb
  refine contDiff_tsum (f := fun i r => π.1 i * (P.data i).eval e (A + r • b))
    (v := fun m i => C m * (P.weight i * |π.1 i|)) (fun i => contDiff_const.mul (hf i))
    (fun m _ => π.2.mul_left _) fun m i r _ => ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_const_mul_field, norm_mul,
    Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (hC m i r) (abs_nonneg _)).trans_eq (by ring)

end General

/-- One loop round the first circle of the torus, started half a turn late. -/
def lateTubeData : CylinderData (Manifold.FlatTorus 3) where
  l := 1
  q _ τ y := tube (τ + Real.pi) y
  h _ := 0
  μ := discDensity
  contMDiff_q _ := contMDiff_tube_comp
    ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)
  periodic_q _ y τ := by
    change tube (τ + 2 * Real.pi + Real.pi) y = tube (τ + Real.pi) y
    rw [add_right_comm, tube_add_two_pi]
  immersion_q _ τ y _ := injective_mfderiv_tube_comp
    (((hasFDerivAt_fst.add (hasFDerivAt_const Real.pi (τ, y))).prodMk hasFDerivAt_snd))
    fun v w h => by simpa [Prod.ext_iff] using h
  base_q := ⟨1, one_pos, fun _ _ _ _ _ _ => rfl⟩
  contDiff_h := contDiff_const
  invariant_h _ _ _ := rfl
  contDiff_μ := ContDiffBump.contDiff_normed _
  nonneg_μ y := ContDiffBump.nonneg_normed _ y
  support_μ := ⟨1 / 2, by norm_num, fun y hy => Function.notMem_support.1 fun h => by
    rw [discDensity, ContDiffBump.support_normed_eq, mem_ball_zero_iff] at h
    exact absurd h hy.not_gt⟩
  integral_μ := ContDiffBump.integral_normed _

/-- **No space of perturbations on the torus has one tube for all its loops**, whatever its
functions and densities. -/
theorem not_exists_space_single_tube {o : Manifold.Orientation (𝓡 3) (Manifold.FlatTorus 3)}
    {e : OrientedFrame o} [MeasurableSpace (Manifold.FlatTorus 3)]
    [BorelSpace (Manifold.FlatTorus 3)] :
    ¬ ∃ P : PerturbationSpace e, ∀ i j, (P.data i).q j = tube := by
  rintro ⟨P, hP⟩
  set Φ : Fin 1 → Manifold.FlatTorus 3 → ℝ :=
    fun _ q => (Manifold.FlatTorus.torusPhase ![1, 0, 0] q).re
  have hΦ : ∀ n, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (Φ n) := fun n =>
    (Manifold.FlatTorus.contMDiff_iff_contDiff_comp_proj _).2
      (Complex.reCLM.contDiff.comp (Manifold.FlatTorus.contDiff_torusPhase _))
  have he : ∀ t, Φ 0 (tube t 0) = Real.cos t := by
    intro t
    change (Manifold.FlatTorus.torusPhase ![1, 0, 0] (proj (tubeMap (t, 0)))).re = Real.cos t
    rw [Manifold.FlatTorus.torusPhase_proj, tubeMap_apply]
    have hs : (2 * Real.pi * Complex.I * ∑ j : Fin 3, ((![1, 0, 0] : Fin 3 → ℤ) j : ℂ) *
        (((t / (2 * Real.pi)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          (0 : ℝ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
          (0 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) j : ℂ)) = (t : ℂ) * Complex.I := by
      simp [Fin.sum_univ_three]
      field_simp
    simp only [PiLp.zero_apply]
    rw [hs, Complex.exp_ofReal_mul_I_re]
  obtain ⟨i, hl, h⟩ := exists_data_near_loops P lateTubeData Φ hΦ (by norm_num : (0 : ℝ) < 1)
  have h1 := h ⟨0, Nat.one_pos⟩ 0 0 (0 : EuclideanSpace ℝ (Fin 2)) (by simp)
  rw [hP, show lateTubeData.q ⟨0, Nat.one_pos⟩ 0 0 = tube (0 + Real.pi) 0 from rfl, zero_add, he,
    he, Real.cos_pi, Real.cos_zero] at h1
  norm_num at h1

end GaugeAnalysis

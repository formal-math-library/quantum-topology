/-
Regular replacement of box loops.
-/
import Canon.Lemmas.HomotopyGroup.BoxLoopRegular
import Canon.Lemmas.FurtherProofs.RationalSurgery.HomotopyGroup.SphereConnectivity
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Regular replacement of box loops

The loop of an admissible pair `(A, g)` is homotopic to the loop of a regular pair `(A, q)`: the
map `g` is approximated on the cube by a continuously differentiable map `p`, and by Sard's lemma
some small vector `c` is not a critical value of `p`; then `q = 2 (p - c)` is regular, and the
segment from `g` to `q` has norm at least one on the frontier of `A`.

## Main results

* `BoxLoop.exists_norm_lt_forall_det_fderiv_ne_zero`: a continuously differentiable map of `ℝ^k`
  to itself has regular values of arbitrarily small norm.
* `BoxLoop.exists_isRegular_homotopic`: the loop of an admissible pair is homotopic to the loop of
  a regular admissible pair on the same set.
-/

open Set MeasureTheory
open scoped unitInterval Topology Topology.Homotopy

namespace FurtherProofs.RationalSurgery.BoxLoop

open _root_.BoxLoop

variable {k : ℕ} {A : Set (Fin k → ℝ)} {g q : (Fin k → ℝ) → Fin k → ℝ}

variable {T : Type*} [TopologicalSpace T] {y : T}

/-- **Sard's lemma**, in the form used here: a continuously differentiable map `p : ℝ^k → ℝ^k`
has regular values of arbitrarily small norm: vectors `c` such that the derivative of `p` has a
nonzero determinant at every point of `p ⁻¹' {c}`. -/
theorem exists_norm_lt_forall_det_fderiv_ne_zero {p : (Fin k → ℝ) → Fin k → ℝ}
    (hp : ContDiff ℝ 1 p) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : Fin k → ℝ, ‖c‖ < ε ∧ ∀ z, p z = c → (fderiv ℝ p z).det ≠ 0 := by
  have := isAddHaarMeasure_volume_pi (Fin k)
  have hnull : volume (p '' {z | (fderiv ℝ p z).det = 0}) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun z _ => ((hp.differentiable one_ne_zero z).hasFDerivAt).hasFDerivWithinAt)
      fun z hz => hz
  have hball : volume (Metric.ball (0 : Fin k → ℝ) ε) ≠ 0 :=
    (Metric.measure_ball_pos volume 0 hε).ne'
  obtain ⟨c, hc, hc'⟩ : ∃ c ∈ Metric.ball (0 : Fin k → ℝ) ε,
      c ∉ p '' {z | (fderiv ℝ p z).det = 0} := by
    by_contra hcon
    exact hball (measure_mono_null (fun c hc => by_contra fun hc' => hcon ⟨c, hc, hc'⟩) hnull)
  exact ⟨c, mem_ball_zero_iff.1 hc, fun z hz hdet => hc' ⟨z, hdet, hz⟩⟩

/-- **Regular replacement.** The loop of an admissible pair `(A, g)` is homotopic to the loop of
an admissible pair `(A, q)` that is regular. -/
theorem exists_isRegular_homotopic (ℓ : Ω^ (Fin k) T y) (h : IsAdmissible A g) :
    ∃ (q : (Fin k → ℝ) → Fin k → ℝ) (h' : IsAdmissible A q),
      GenLoop.Homotopic (loop ℓ h) (loop ℓ h') ∧ BoxLoop.IsRegular A q := by
  -- a continuously differentiable map `p` within `1 / 4` of `g` on the cube
  choose P hP hPg using fun j : Fin k =>
    SphereConnectivity.exists_contDiff_approx_real
      (⟨fun x : Fin k → I => g (fun i => (x i : ℝ)) j,
        (continuous_apply j).comp (h.continuous.comp (continuous_pi fun i =>
          continuous_subtype_val.comp (continuous_apply i)))⟩ : C(Fin k → I, ℝ))
      (show (0 : ℝ) < 1 / 4 by norm_num)
  have hp : ContDiff ℝ 1 fun v : Fin k → ℝ => (fun j => P j v : Fin k → ℝ) :=
    contDiff_pi.2 hP
  set p : (Fin k → ℝ) → Fin k → ℝ := fun v j => P j v with hpdef
  have hpg : ∀ z ∈ A, ‖p z - g z‖ ≤ 1 / 4 := fun z hz => by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun j => ?_
    have hz' := h.subset hz
    have := hPg j fun i => ⟨z i, hz'.1 i, hz'.2 i⟩
    exact this.le
  -- a regular value `c` of `p` of norm less than `1 / 4`
  obtain ⟨c, hc, hreg⟩ := exists_norm_lt_forall_det_fderiv_ne_zero hp
    (show (0 : ℝ) < 1 / 4 by norm_num)
  have hfr : ∀ z ∈ frontier A, ‖p z - c - g z‖ ≤ 1 / 2 := fun z hz => by
    have h1 := hpg z (h.isClosed.frontier_subset hz)
    have e : p z - c - g z = (p z - g z) - c := by abel
    rw [e]
    exact (norm_sub_le _ _).trans (by linarith)
  have hsegment : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ frontier A,
      1 ≤ ‖(1 - t) • g z + t • (2 : ℝ) • (p z - c)‖ := fun t ht z hz => by
    have e : (1 - t) • g z + t • (2 : ℝ) • (p z - c) =
        (1 + t) • g z + (2 * t) • (p z - c - g z) := by
      module
    have h1 : (1 + t) * 1 ≤ ‖(1 + t) • g z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.1])]
      exact mul_le_mul_of_nonneg_left (h.one_le_norm z hz) (by linarith [ht.1])
    have h2 : ‖(2 * t) • (p z - c - g z)‖ ≤ 2 * t * (1 / 2) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.1])]
      exact mul_le_mul_of_nonneg_left (hfr z hz) (by linarith [ht.1])
    have h3 := norm_sub_le_norm_add ((1 + t) • g z) ((2 * t) • (p z - c - g z))
    rw [e]
    linarith [norm_sub_norm_le ((1 + t) • g z) (-((2 * t) • (p z - c - g z))),
      norm_neg ((2 * t) • (p z - c - g z)),
      sub_neg_eq_add ((1 + t) • g z) ((2 * t) • (p z - c - g z))]
  have h' : IsAdmissible A fun z => (2 : ℝ) • (p z - c) :=
    { isClosed := h.isClosed
      subset := h.subset
      continuous := by
        have hcont := hp.continuous
        fun_prop
      one_le_norm := fun z hz => by
        have := hsegment 1 ⟨zero_le_one, le_rfl⟩ z hz
        rwa [sub_self, zero_smul, zero_add, one_smul] at this }
  refine ⟨_, h', homotopic_loop_lerp ℓ h h' hsegment, IsRegular.smul (fun z _ hz => ?_) two_ne_zero⟩
  exact ⟨fderiv ℝ p z, ((hp.differentiable one_ne_zero z).hasFDerivAt).sub_const c,
    hreg z (sub_eq_zero.1 hz)⟩

end FurtherProofs.RationalSurgery.BoxLoop

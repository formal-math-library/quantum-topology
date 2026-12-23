/-
The frame of a flat connection at the cusps of the chart.
-/
import Canon.Lemmas.Gauge.SeifertFlow.Configurations.CoreFrame
import Canon.Lemmas.Gauge.SeifertFlow.Configurations.Moves

/-!
# Flat connections at the cusps

The primitive of a solid torus, brought back along the fibres to the plane, is a map of a punctured
disc to `SU(2)`; the three of them are the values at the cusps of one map of the plane.

## Main results

* `Gauge.SeifertFlow.exists_cuspMap`: the map of a punctured disc.
* `Gauge.SeifertFlow.exists_planeMap`: the map of the plane.
* `Gauge.SeifertFlow.exists_torusToChart_eq`: the parameters of a point near a cusp.
-/

open Set Metric Manifold3.SeifertBlocks
open scoped ContDiff Topology Matrix Matrix.Norms.L2Operator

open Matrix (specialUnitaryGroup)

noncomputable section

namespace Gauge.SeifertFlow

/-- The coordinate of the point with the cusp coordinate `ξ`. -/
theorem cuspCoord_cusp (i : Fin 3) (ξ : ℂ) : cuspCoord i (cusp i ξ) = ξ := by
  fin_cases i <;> simp [cuspCoord, cusp]
  all_goals ring

/-- The point with the coordinate of `z`. -/
theorem cusp_cuspCoord (i : Fin 3) (z : ℂ) : cusp i (cuspCoord i z) = z := by
  fin_cases i <;> simp [cuspCoord, cusp]

/-- **The map of a punctured disc.** A map to `SU(2)` of the parameters of a solid torus which is
periodic along the core, read on the points of the plane reached along the fibres. -/
theorem exists_cuspMap {α β a : ℤ} {K : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hK : ContDiff ℝ ∞ K) (hKm : ∀ q, K q ∈ specialUnitaryGroup (Fin 2) ℂ)
    (hper : ∀ w, Function.Periodic (fun t => K (t, w)) (2 * Real.pi)) :
    ∃ f : ℂ → Matrix (Fin 2) (Fin 2) ℂ, ContDiffOn ℝ ∞ f {0}ᶜ ∧
      (∀ ξ, ξ ≠ 0 → f ξ ∈ specialUnitaryGroup (Fin 2) ℂ) ∧
      ∀ L : ℂ, f (Complex.exp L) =
        K (-(α : ℝ) * L.im, Complex.exp ((L.re / β : ℝ) + ((a : ℝ) * L.im : ℝ) * Complex.I)) := by
  refine (exists_descent_exp (Ψ := fun L : ℂ =>
    K (-(α : ℝ) * L.im, Complex.exp ((L.re / β : ℝ) + ((a : ℝ) * L.im : ℝ) * Complex.I)))
      ?_ ?_).elim fun f hf =>
    ⟨f, hf.1, fun ξ hξ => by rw [← Complex.exp_log hξ, hf.2]; exact hKm _, hf.2⟩
  · exact hK.comp ((contDiff_const.mul Complex.imCLM.contDiff).prodMk
      ((Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.div_const _)).add
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul Complex.imCLM.contDiff)).mul
          contDiff_const)).cexp)
  · intro L k
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, mul_one, add_zero, sub_zero]
    rw [show -(α : ℝ) * (L.im + k * (2 * Real.pi)) =
        -(α : ℝ) * L.im + ((-α * k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      show ((L.re / β : ℝ) : ℂ) + (((a : ℝ) * (L.im + k * (2 * Real.pi)) : ℝ) : ℂ) * Complex.I =
        ((L.re / β : ℝ) + ((a : ℝ) * L.im : ℝ) * Complex.I) +
          (a * k : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    exact (hper _).int_mul _ _

/-- **The map of the plane.** Maps to `SU(2)` of three punctured discs are the values at the
three cusps of one map of the plane without `0` and `1`. -/
theorem exists_planeMap {f : Fin 3 → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) {0}ᶜ)
    (hfm : ∀ i ξ, ξ ≠ 0 → f i ξ ∈ specialUnitaryGroup (Fin 2) ℂ) :
    ∃ S : ℂ → Matrix (Fin 2) (Fin 2) ℂ, ContDiffOn ℝ ∞ S {0, 1}ᶜ ∧
      (∀ z ∈ ({0, 1} : Set ℂ)ᶜ, S z ∈ specialUnitaryGroup (Fin 2) ℂ) ∧
      ∀ i ξ, ξ ≠ 0 → ‖ξ‖ < 1 / 4 → S (cusp i ξ) = f i ξ := by
  choose T hT hTm hTin hTout using fun i => exists_cutoff_specialUnitary one_pos
    ((hf i).mono fun _ h => h.2) (fun ξ hξ => hfm i ξ hξ.2)
  refine ⟨fun z => T 0 (cuspCoord 0 z) * T 1 (cuspCoord 1 z) * T 2 (cuspCoord 2 z),
    fun z hz => ?_, fun z hz => ?_, fun i ξ h0 hξ => ?_⟩
  · simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hz
    have h : ∀ j, ContDiffAt ℝ ∞ (fun y => T j (cuspCoord j y)) z := fun j =>
      ((hT j).contDiffAt (isOpen_compl_singleton.mem_nhds
        (contDiffAt_cuspCoord j hz.1 hz.2).2)).comp z (contDiffAt_cuspCoord j hz.1 hz.2).1
    exact (((h 0).mul (h 1)).mul (h 2)).contDiffWithinAt
  · simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hz
    have h := fun j => hTm j _ (contDiffAt_cuspCoord j hz.1 hz.2).2
    exact mul_mem (mul_mem (h 0) (h 1)) (h 2)
  · have hz0 : cusp i ξ ≠ 0 := (cusp_ne h0 (by linarith) i).1
    have hi : T i (cuspCoord i (cusp i ξ)) = f i ξ := by
      rw [cuspCoord_cusp, hTin i ξ h0 hξ]
    have hne : ∀ j, j ≠ i → T j (cuspCoord j (cusp i ξ)) = 1 := fun j hj => by
      refine hTout j _ ?_
      have := one_le_cuspRadius hz0 (by rw [cuspRadius_cusp]; linarith) hj
      rw [norm_cuspCoord]
      linarith
    fin_cases i
    · simp only [hne 1 (by decide), hne 2 (by decide), mul_one]; exact hi
    · simp only [hne 0 (by decide), hne 2 (by decide), one_mul, mul_one]; exact hi
    · simp only [hne 0 (by decide), hne 1 (by decide), one_mul]; exact hi

variable {α β a b : Fin 3 → ℤ}

/-- Every point close to a cusp has parameters in the solid torus, arbitrarily close to the
core. -/
theorem exists_torusToChart_eq (hβ : ∀ i, 1 ≤ β i) (hdet : ∀ i, α i * b i - β i * a i = 1)
    (i : Fin 3) {r : ℝ} (hr : 0 < r) {p : ℝ × ℂ} (hp : p.2 ∈ ({0, 1} : Set ℂ)ᶜ)
    (hs : cuspRadius i p.2 < Real.exp (β i * Real.log r)) :
    ∃ q : ℝ × ℂ, Real.exp q.2.re < r ∧ torusToChart α β a b i q = p := by
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hp
  set ξ := cuspCoord i p.2 with hξ
  have h0 : ξ ≠ 0 := (contDiffAt_cuspCoord i hp.1 hp.2).2
  have hb : (0 : ℝ) < β i := by exact_mod_cast (by linarith [hβ i] : (0 : ℤ) < β i)
  have hd : (α i : ℝ) * b i - β i * a i = 1 := by exact_mod_cast hdet i
  refine ⟨(-(α i : ℝ) * ξ.arg - (β i : ℝ) * p.1,
    ((Real.log ‖ξ‖ / β i : ℝ) : ℂ) + ((b i * p.1 + a i * ξ.arg : ℝ) : ℂ) * Complex.I), ?_, ?_⟩
  · have hn : Real.log ‖ξ‖ < β i * Real.log r := by
      rw [← Real.exp_lt_exp, Real.exp_log (norm_pos_iff.2 h0), hξ, norm_cuspCoord]
      exact hs
    simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
      add_zero]
    rw [← Real.exp_log hr, Real.exp_lt_exp, div_lt_iff₀ hb]
    linarith
  · refine Prod.ext ?_ ?_
    · simp [torusToChart]
      linear_combination p.1 * hd
    · conv_rhs => rw [← cusp_cuspCoord i p.2, ← hξ, ← Complex.exp_log h0]
      simp only [torusToChart, torusCusp]
      congr 2
      refine Complex.ext ?_ ?_
      · simp [Complex.log_re]
        field_simp
      · simp [Complex.log_im]
        linear_combination ξ.arg * hd

/-- The passage from a solid torus to the chart has surjective differentials. -/
theorem surjective_fderiv_torusToChart (hβ : ∀ i, 1 ≤ β i)
    (hdet : ∀ i, α i * b i - β i * a i = 1) (i : Fin 3) {p : ℝ × ℂ} (hp : Real.exp p.2.re < 1) :
    Function.Surjective (fderiv ℝ (torusToChart α β a b i) p) := by
  have hd : (α i : ℝ) * b i - β i * a i = 1 := by exact_mod_cast hdet i
  have hb : (β i : ℝ) ≠ 0 := by exact_mod_cast (by linarith [hβ i] : (0 : ℤ) < β i).ne'
  have hne := cusp_ne (Complex.exp_ne_zero _) (norm_torusCusp_lt hβ b i p.1 p.2.im le_rfl hp) i
  have hc : ((torusToChart α β a b i p).2 - puncture i) * (cuspSign i : ℂ) ≠ 0 :=
    mul_ne_zero (sub_puncture_ne_zero hne.1 hne.2 i) (by fin_cases i <;> simp [cuspSign])
  refine (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ (torusToChart α β a b i) p : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ))).1
    ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
  rw [ContinuousLinearMap.coe_coe, (hasFDerivAt_torusToChart i p).fderiv] at hv
  simp only [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero, _root_.smul_apply,
    smul_eq_mul, mul_eq_zero, hc, false_or] at hv
  obtain ⟨h1, h2⟩ := hv
  simp only [torusRate, Complex.ext_iff] at h2
  simp at h1 h2
  have hv1 : v.1 = 0 := by
    linear_combination (α i : ℝ) * (neg_eq_zero.1 (by linarith [h2.2] : -((β i : ℝ) * v.2.im +
      (b i : ℝ) * v.1) = 0)) - (β i : ℝ) * h1 - v.1 * hd
  refine Prod.ext hv1 (Complex.ext ?_ ?_)
  · simpa [Int.cast_ne_zero.1 hb] using h2.1
  · simpa [Int.cast_ne_zero.1 hb, hv1] using h2.2

end Gauge.SeifertFlow

end

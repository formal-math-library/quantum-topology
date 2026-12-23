import Canon.Lemmas.FurtherTheory.Faithful.Hormander.PositiveLine
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Bochner's identity for fields of type `(1, 0)`

With the weight `e^{-ψ}` on `ℂ^m` the derivative `∂̄ₐ` has the formal adjoint `-δₐ`,
`δₐ u = ∂ₐ u - (∂ₐ ψ) u`, and the commutator of `∂̄_c` and `δₐ` is multiplication by `-ψ_{a c̄}`.
For the divergence `div W = ∑ δₐ Wₐ` of a field `W` of type `(1, 0)` this gives

`Re div (∂̄_W W - conj (div W) W) = ψ(W, W) + tr (∂̄W ∂̄W) - |div W|²`

with the Levi form of `ψ`, and the divergence theorem makes the left side vanish in the mean.

## Main definitions

* `FurtherTheory.Faithful.weightedDiv`: the divergence for a weight.

## Main results

* `FurtherTheory.Faithful.re_weightedDiv`: the identity.
* `FurtherTheory.Faithful.integral_mul_weightedDiv`: the divergence theorem.
-/

open MeasureTheory
open scoped ContDiff ComplexConjugate Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {m : ℕ} {ψ : (Fin m → ℂ) → ℝ} {u : (Fin m → ℂ) → ℂ} {W V : (Fin m → ℂ) → Fin m → ℂ}
  {z : Fin m → ℂ}

/-- The operator `δₑ u = ∂ₑ u - (∂ₑ ψ) u`, up to sign the formal adjoint of `∂̄ₑ` for the weight
`e^{-ψ}`. -/
def weightedHol (ψ : (Fin m → ℂ) → ℝ) (e : Fin m → ℂ) (u : (Fin m → ℂ) → ℂ) (z : Fin m → ℂ) : ℂ :=
  dHol e u z - dHol e (fun y => (ψ y : ℂ)) z * u z

/-- The divergence of a field of type `(1, 0)` for the weight `e^{-ψ}`. -/
def weightedDiv (ψ : (Fin m → ℂ) → ℝ) (W : (Fin m → ℂ) → Fin m → ℂ) (z : Fin m → ℂ) : ℂ :=
  ∑ a, weightedHol ψ (Pi.single a 1) (fun y => W y a) z

/-- A smooth weight is smooth as a complex function. -/
theorem contDiffAt_ofReal_comp (hψ : ContDiffAt ℝ ∞ ψ z) : ContDiffAt ℝ ∞ (fun y => (ψ y : ℂ)) z :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp z hψ

/-- The conjugate of a smooth function is smooth. -/
theorem contDiffAt_conj (hu : ContDiffAt ℝ ∞ u z) : ContDiffAt ℝ ∞ (fun y => conj (u y)) z :=
  Complex.conjCLE.contDiff.contDiffAt.comp z hu

/-- The operator `δₑ` keeps functions smooth. -/
theorem contDiffAt_weightedHol (hψ : ContDiffAt ℝ ∞ ψ z) (hu : ContDiffAt ℝ ∞ u z)
    (e : Fin m → ℂ) : ContDiffAt ℝ ∞ (weightedHol ψ e u) z :=
  (contDiffAt_wirtinger hu _ e).sub
    ((contDiffAt_wirtinger (contDiffAt_ofReal_comp hψ) _ e).mul hu)

/-- The divergence of a smooth field is smooth. -/
theorem contDiffAt_weightedDiv (hψ : ContDiffAt ℝ ∞ ψ z) (hW : ContDiffAt ℝ ∞ W z) :
    ContDiffAt ℝ ∞ (weightedDiv ψ W) z :=
  ContDiffAt.sum fun a _ => contDiffAt_weightedHol hψ (contDiffAt_pi.1 hW a) _

/-- The derivative of a smooth field along itself is smooth. -/
theorem contDiffAt_dBar_self (hW : ContDiffAt ℝ ∞ W z) :
    ContDiffAt ℝ ∞ (fun y => dBar (W y) W y) z := by
  simp only [dBar_eq_sum (W _)]
  exact ContDiffAt.sum fun b _ =>
    (contDiffAt_conj (contDiffAt_pi.1 hW b)).smul (contDiffAt_wirtinger hW _ _)

/-- The commutator of `∂̄` and `δ` is the Levi form of the weight. -/
theorem dBar_weightedHol (hψ : ContDiffAt ℝ ∞ ψ z) (hu : ContDiffAt ℝ ∞ u z) (a c : Fin m) :
    dBar (Pi.single c 1) (weightedHol ψ (Pi.single a 1) u) z =
      weightedHol ψ (Pi.single a 1) (dBar (Pi.single c 1) u) z - levi ψ z a c * u z := by
  have h1 := (contDiffAt_wirtinger (contDiffAt_ofReal_comp hψ) (-Complex.I)
    (Pi.single a 1)).differentiableAt (by simp)
  have h2 := hu.differentiableAt (by simp)
  have h4 := wirtinger_sub (c := Complex.I) (e := Pi.single c 1)
    ((contDiffAt_wirtinger hu (-Complex.I) (Pi.single a 1)).differentiableAt (by simp))
    (h1.fun_mul h2)
  rw [wirtinger_mul h1 h2, wirtinger_comm hu] at h4
  refine h4.trans ?_
  rw [weightedHol, levi, Matrix.of_apply]
  ring

/-- Where two fields agree near a point, so do their divergences. -/
theorem weightedDiv_congr (h : W =ᶠ[𝓝 z] V) : weightedDiv ψ W z = weightedDiv ψ V z := by
  have h1 : ∀ a, (fun y => W y a) =ᶠ[𝓝 z] fun y => V y a := fun a => by
    filter_upwards [h] with y hy
    rw [hy]
  simp only [weightedDiv, weightedHol, dHol, wirtinger_congr (h1 _), h.eq_of_nhds]

/-- The product rule for the divergence. -/
theorem weightedDiv_smul (hW : DifferentiableAt ℝ W z) (hu : DifferentiableAt ℝ u z) :
    weightedDiv ψ (fun y => u y • W y) z = u z * weightedDiv ψ W z + dHol (W z) u z := by
  rw [weightedDiv, weightedDiv, dHol_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := wirtinger_mul (c := -Complex.I) (e := Pi.single a 1) hu (differentiableAt_pi.1 hW a)
  simp only [Pi.smul_apply, smul_eq_mul, weightedHol, dHol, h]
  ring

/-- The divergence of a difference. -/
theorem weightedDiv_sub (hW : DifferentiableAt ℝ W z) (hV : DifferentiableAt ℝ V z) :
    weightedDiv ψ (fun y => W y - V y) z = weightedDiv ψ W z - weightedDiv ψ V z := by
  rw [weightedDiv, weightedDiv, weightedDiv, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := wirtinger_sub (c := -Complex.I) (e := Pi.single a 1) (differentiableAt_pi.1 hW a)
    (differentiableAt_pi.1 hV a)
  simp only [weightedHol, Pi.sub_apply, dHol, h]
  ring

/-- The divergence of the derivative of a field along itself. -/
theorem weightedDiv_dBar (hψ : ContDiffAt ℝ ∞ ψ z) (hW : ContDiffAt ℝ ∞ W z) :
    weightedDiv ψ (fun y => dBar (W y) W y) z =
      (∑ a, ∑ c, levi ψ z a c * (W z a * conj (W z c))) +
      (∑ a, ∑ c, dBar (Pi.single c 1) (fun y => W y a) z *
        conj (dBar (Pi.single a 1) (fun y => W y c) z)) + dBar (W z) (weightedDiv ψ W) z := by
  have hWa := contDiffAt_pi.1 hW
  have hd : ∀ a c, DifferentiableAt ℝ (dBar (Pi.single c 1) fun y => W y a) z := fun a c =>
    (contDiffAt_wirtinger (hWa a) _ _).differentiableAt (by simp)
  have hc : ∀ c, DifferentiableAt ℝ (fun y => conj (W y c)) z := fun c =>
    (contDiffAt_conj (hWa c)).differentiableAt (by simp)
  have hX : ∀ a, (fun y => dBar (W y) W y a) =ᶠ[𝓝 z]
      fun y => ∑ c, conj (W y c) * dBar (Pi.single c 1) (fun x => W x a) y := fun a => by
    filter_upwards [((hW.of_le (m := 1) (by simp)).eventually (by simp))] with y hy
    rw [dBar_eq_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun c _ => congrArg (conj (W y c) * ·) ?_
    exact (wirtinger_clm_comp (ContinuousLinearMap.proj a) (hy.differentiableAt (by simp))).symm
  have h1 : ∀ a, weightedHol ψ (Pi.single a 1) (fun y => dBar (W y) W y a) z =
      ∑ c, (conj (dBar (Pi.single a 1) (fun y => W y c) z) *
        dBar (Pi.single c 1) (fun y => W y a) z + conj (W z c) *
          weightedHol ψ (Pi.single a 1) (dBar (Pi.single c 1) fun y => W y a) z) := fun a => by
    rw [weightedHol, dHol, wirtinger_congr (hX a), (hX a).eq_of_nhds,
      wirtinger_sum (f := fun c y => conj (W y c) * dBar (Pi.single c 1) (fun x => W x a) y)
        fun c _ => (hc c).fun_mul (hd a c), Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [wirtinger_mul (hc c) (hd a c), wirtinger_conj, weightedHol, map_neg, Complex.conj_I,
      neg_neg]
    ring
  have h2 : dBar (W z) (weightedDiv ψ W) z = ∑ a, ∑ c, conj (W z c) *
      dBar (Pi.single c 1) (weightedHol ψ (Pi.single a 1) fun y => W y a) z := by
    refine (wirtinger_sum (f := fun a => weightedHol ψ (Pi.single a 1) fun y => W y a) fun a _ =>
      (contDiffAt_weightedHol hψ (hWa a) _).differentiableAt (by simp)).trans ?_
    exact Finset.sum_congr rfl fun a _ => dBar_eq_sum _ _ _
  rw [weightedDiv, h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [dBar_weightedHol hψ (hWa a)]
  ring

/-- **Bochner's identity** for a field of type `(1, 0)`. -/
theorem re_weightedDiv (hψ : ContDiffAt ℝ ∞ ψ z) (hW : ContDiffAt ℝ ∞ W z) :
    (weightedDiv ψ (fun y => dBar (W y) W y - conj (weightedDiv ψ W y) • W y) z).re =
      (∑ a, ∑ c, levi ψ z a c * (W z a * conj (W z c))).re +
      (∑ a, ∑ c, dBar (Pi.single c 1) (fun y => W y a) z *
        conj (dBar (Pi.single a 1) (fun y => W y c) z)).re - ‖weightedDiv ψ W z‖ ^ 2 := by
  have hu := contDiffAt_conj (contDiffAt_weightedDiv hψ hW)
  rw [weightedDiv_sub (V := fun y => conj (weightedDiv ψ W y) • W y)
    ((contDiffAt_dBar_self hW).differentiableAt (by simp))
    ((hu.smul hW).differentiableAt (by simp)), weightedDiv_dBar hψ hW,
    weightedDiv_smul (hW.differentiableAt (by simp)) (hu.differentiableAt (by simp)), dHol,
    wirtinger_conj, map_neg, Complex.conj_I, neg_neg, ← dBar, Complex.sub_re, Complex.add_re,
    Complex.add_re, Complex.add_re, Complex.conj_re, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.ofReal_re]
  ring

/-- The derivatives of the weight `e^{-ψ}`. -/
theorem wirtinger_exp_neg (hψ : DifferentiableAt ℝ ψ z) (c : ℂ) (e : Fin m → ℂ) :
    wirtinger c e (fun y => (Real.exp (-ψ y) : ℂ)) z =
      -(wirtinger c e (fun y => (ψ y : ℂ)) z * (Real.exp (-ψ z) : ℂ)) := by
  have h : HasFDerivAt (fun y => (ψ y : ℂ)) (Complex.ofRealCLM ∘L fderiv ℝ ψ z) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z hψ.hasFDerivAt
  have h' := h.fun_neg.cexp
  simp only [Complex.ofReal_exp, Complex.ofReal_neg, wirtinger, h.fderiv, h'.fderiv, smul_apply,
    neg_apply, smul_eq_mul]
  ring

/-- A weight can be moved from the divergence to the field. -/
theorem weightedDiv_exp_smul {φ : (Fin m → ℂ) → ℝ} (hφ : DifferentiableAt ℝ φ z)
    (hψ : DifferentiableAt ℝ ψ z) (hW : DifferentiableAt ℝ W z) :
    weightedDiv ψ (fun y => (Real.exp (-φ y) : ℂ) • W y) z =
      Real.exp (-φ z) * weightedDiv (fun y => φ y + ψ y) W z := by
  rw [weightedDiv, weightedDiv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : DifferentiableAt ℝ (fun y => (Real.exp (-φ y) : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z hφ.neg.exp
  have h2 := wirtinger_mul (c := -Complex.I) (e := Pi.single a 1) h1 (differentiableAt_pi.1 hW a)
  have h3 : dHol (Pi.single a 1) (fun y => (φ y : ℂ) + (ψ y : ℂ)) z =
      dHol (Pi.single a 1) (fun y => (φ y : ℂ)) z + dHol (Pi.single a 1) (fun y => (ψ y : ℂ)) z :=
    wirtinger_add (Complex.ofRealCLM.differentiableAt.comp z hφ)
      (Complex.ofRealCLM.differentiableAt.comp z hψ)
  simp only [weightedHol, Pi.smul_apply, smul_eq_mul, dHol, h2, wirtinger_exp_neg hφ,
    Complex.ofReal_add] at h3 ⊢
  rw [h3]
  ring

/-- **The divergence theorem** for a field near the support of a smooth function. -/
theorem integral_mul_weightedDiv {χ : (Fin m → ℂ) → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hψ : ∀ z ∈ tsupport χ, ContDiffAt ℝ ∞ ψ z)
    (hW : ∀ z ∈ tsupport χ, ContDiffAt ℝ ∞ W z) :
    ∫ z, χ z * (Real.exp (-ψ z) * weightedDiv ψ W z) =
      -∫ z, Real.exp (-ψ z) * dHol (W z) χ z := by
  have hρ : ∀ z ∈ tsupport χ, ContDiffAt ℝ ∞ (fun y => (Real.exp (-ψ y) : ℂ)) z := fun z hz =>
    contDiffAt_ofReal_comp (hψ z hz).neg.exp
  have hg : ∀ a, ∀ z ∈ tsupport χ, ContDiffAt ℝ ∞ (fun y => (Real.exp (-ψ y) : ℂ) * W y a) z :=
    fun a z hz => (hρ z hz).mul (contDiffAt_pi.1 (hW z hz) a)
  have h1 : ∀ z, χ z * (Real.exp (-ψ z) * weightedDiv ψ W z) =
      ∑ a, χ z * dHol (Pi.single a 1) (fun y => (Real.exp (-ψ y) : ℂ) * W y a) z := fun z => by
    by_cases hz : z ∈ tsupport χ
    · rw [← Finset.mul_sum, weightedDiv, Finset.mul_sum]
      refine congrArg (χ z * ·) (Finset.sum_congr rfl fun a _ => ?_)
      rw [dHol, wirtinger_mul ((hρ z hz).differentiableAt (by simp))
        ((contDiffAt_pi.1 (hW z hz) a).differentiableAt (by simp)),
        wirtinger_exp_neg ((hψ z hz).differentiableAt (by simp)), weightedHol]
      ring
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have h2 : ∀ z, Real.exp (-ψ z) * dHol (W z) χ z =
      ∑ a, dHol (Pi.single a 1) χ z * (Real.exp (-ψ z) * W z a) := fun z => by
    rw [dHol_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [smul_eq_mul]; ring
  simp only [h1, h2]
  rw [integral_finsetSum _ fun a _ => integrable_mul_of_continuousAt _ hχ.continuous hc
      fun z hz => (contDiffAt_wirtinger (hg a z hz) _ _).continuousAt,
    integral_finsetSum _ fun a _ => integrable_mul_of_continuousAt _
      (continuous_iff_continuousAt.2 fun z =>
        (contDiffAt_wirtinger hχ.contDiffAt _ _).continuousAt)
      (hc.mono' (subset_closure.trans (tsupport_wirtinger_subset _ _ _)))
      fun z hz => (hg a z (tsupport_wirtinger_subset _ _ _ hz)).continuousAt,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _ => integral_mul_wirtinger _ hχ hc (hg a)

end FurtherTheory.Faithful

/-
The semilinear equation for the phase of a gauge transformation.
-/
import Canon.Lemmas.Manifold.Diagonalisation.MonopoleMap.FieldMul
import Canon.Lemmas.MeasureTheory.FieldMulL
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.MetricSpace.Contracting

/-!
# The equation for the phase of a gauge transformation

A pair of a form and a spinor near a given one is carried to the slice through the given one by a
gauge transformation `exp (i ξ)`.  The function `ξ` solves an equation `d*dξ + w ξ + .. = d*b`; its
other terms of order zero are small.

## Main results

* `FurtherProofs.MonopoleKnot.IsGapped.exists_isPhase`: the equation has a small solution.
* `FurtherProofs.MonopoleKnot.IsGapped.isPhase_unique`: small solutions are unique.
-/

open MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace InnerProduct

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {M : Type*} [MeasurableSpace M] {μ : Measure M} {W : Type*} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {v : H →L[ℝ] Lp ℝ 2 μ} {d : H →L[ℝ] Lp W 2 μ} {w α ρ : M → ℝ} {C : ℝ≥0}

/-- The values `v` and the derivatives `d` of functions of class `L²_1`, and a potential `w`: the
values lie in `L⁴`, and the operator `d*d + w` has a gap, with the constant `C`. -/
structure IsGapped (v : H →L[ℝ] Lp ℝ 2 μ) (d : H →L[ℝ] Lp W 2 μ) (w : M → ℝ) (C : ℝ≥0) : Prop where
  aestronglyMeasurable : AEStronglyMeasurable w μ
  nonneg (x : M) : 0 ≤ w x
  le (x : M) : w x ≤ C
  norm_le (h : H) : ‖v h‖ ≤ ‖h‖ ∧ ‖d h‖ ≤ ‖h‖
  eLpNorm_le (h : H) : eLpNorm (v h) 4 μ ≤ C * ‖h‖ₑ
  sq_norm_le (h : H) : ‖h‖ ^ 2 ≤ C * (‖d h‖ ^ 2 + ∫ x, w x * v h x ^ 2 ∂μ)

/-- The function `ξ` solves the equation of the phase: `d*dξ + α cos ξ + (w + ρ) sin ξ = d*b`. -/
def IsPhase (v : H →L[ℝ] Lp ℝ 2 μ) (d : H →L[ℝ] Lp W 2 μ) (w α ρ : M → ℝ) (b : Lp W 2 μ) (ξ : H) :
    Prop :=
  ∀ h, ⟪d ξ, d h⟫ + ∫ x, (α x * Real.cos (v ξ x) + (w x + ρ x) * Real.sin (v ξ x)) * v h x ∂μ =
    ⟪b, d h⟫

/-- The part of the equation which is not linear or small. -/
def phaseTerm (w α ρ : M → ℝ) (f : M → ℝ) (x : M) : ℝ :=
  α x * Real.cos (f x) + ρ x * Real.sin (f x) + w x * (Real.sin (f x) - f x)

private theorem abs_sin_sub_sub_le (s t : ℝ) :
    |Real.sin s - s - (Real.sin t - t)| ≤ (|s| + |t|) * |s - t| := by
  have hf (x : ℝ) : HasDerivAt (fun x => Real.sin x - x) (Real.cos x - 1) x :=
    (Real.hasDerivAt_sin x).sub (hasDerivAt_id x)
  have hb (x : ℝ) (hx : x ∈ Set.uIcc t s) : ‖Real.cos x - 1‖ ≤ |s| + |t| := by
    have h1 : |x| ≤ |s| + |t| := by
      rcases Set.mem_uIcc.1 hx with h | h <;>
        exact abs_le.2 ⟨by linarith [neg_abs_le s, neg_abs_le t, abs_nonneg s, abs_nonneg t],
          by linarith [le_abs_self s, le_abs_self t, abs_nonneg s, abs_nonneg t]⟩
    refine le_trans ?_ h1
    have h2 := Real.abs_cos_sub_cos_le x 0
    rwa [Real.cos_zero, sub_zero] at h2
  have h := (convex_uIcc t s).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hf x).hasDerivWithinAt) hb Set.left_mem_uIcc Set.right_mem_uIcc
  exact h

omit [MeasurableSpace M] in
/-- The Lipschitz bound at one point. -/
private theorem abs_phaseTerm_sub_le {f g : M → ℝ} {x : M} (h0 : 0 ≤ w x) (hw : w x ≤ C) :
    |phaseTerm w α ρ f x - phaseTerm w α ρ g x| ≤
      (|α x| + |ρ x| + C * (|f x| + |g x|)) * |f x - g x| := by
  have h1 : phaseTerm w α ρ f x - phaseTerm w α ρ g x = α x * (Real.cos (f x) - Real.cos (g x)) +
      ρ x * (Real.sin (f x) - Real.sin (g x)) +
      w x * (Real.sin (f x) - f x - (Real.sin (g x) - g x)) := by
    simp only [phaseTerm]
    ring
  rw [h1]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h0, add_mul, add_mul, mul_assoc]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le _ _)
    (abs_nonneg _)) (mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le _ _) (abs_nonneg _)))
    (mul_le_mul hw (abs_sin_sub_sub_le _ _) (abs_nonneg _) C.coe_nonneg)

/-- The arithmetic of the smallness of the data. -/
private theorem mul_self_mul_le {c e r : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e)
    (h : e * (32 * (1 + c) ^ 5) ≤ 1) (hr : r ≤ 4 * (1 + c) * e) :
    c * (2 * e + c ^ 2 * (r + r)) * c ≤ 1 / 2 := by
  have h2 : c ^ 2 ≤ (1 + c) ^ 5 := (pow_le_pow_left₀ hc (by linarith) 2).trans
    (pow_le_pow_right₀ (by linarith) (by norm_num))
  have h3 : c ^ 4 ≤ (1 + c) ^ 4 := pow_le_pow_left₀ hc (by linarith) 4
  calc c * (2 * e + c ^ 2 * (r + r)) * c
      ≤ c * (2 * e + c ^ 2 * (4 * (1 + c) * e + 4 * (1 + c) * e)) * c := by gcongr
    _ = e * (2 * c ^ 2 + 8 * (c ^ 4 * (1 + c))) := by ring
    _ ≤ e * (2 * (1 + c) ^ 5 + 8 * ((1 + c) ^ 4 * (1 + c))) := by gcongr
    _ ≤ 1 / 2 := by nlinarith

namespace IsGapped

variable (h : IsGapped v d w C)

include h

theorem memLp_phaseTerm (hα : MemLp α 2 μ) (hρ : MemLp ρ 2 μ) (ξ : H) :
    MemLp (phaseTerm w α ρ (v ξ)) 2 μ := by
  have hξ := (Lp.aestronglyMeasurable (v ξ))
  have hm : AEStronglyMeasurable (phaseTerm w α ρ (v ξ)) μ :=
    ((hα.1.mul (Real.continuous_cos.comp_aestronglyMeasurable hξ)).add
      (hρ.1.mul (Real.continuous_sin.comp_aestronglyMeasurable hξ))).add
        (h.aestronglyMeasurable.mul ((Real.continuous_sin.comp_aestronglyMeasurable hξ).sub hξ))
  refine ((hα.norm.add hρ.norm).add ((Lp.memLp (v ξ)).norm.const_mul (2 * C : ℝ))).mono hm
    (ae_of_all _ fun x => ?_)
  have h1 : |Real.sin (v ξ x) - v ξ x| ≤ 2 * |v ξ x| := by
    refine (abs_sub _ _).trans ?_
    rw [two_mul]
    exact add_le_add_left Real.abs_sin_le_abs _
  refine ((abs_add_three _ _ _).trans ?_).trans (le_abs_self _)
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (h.nonneg x), Pi.add_apply, Pi.add_apply, mul_assoc,
    mul_left_comm]
  exact add_le_add (add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
    (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)))
    (mul_le_mul (h.le x) h1 (abs_nonneg _) C.coe_nonneg)

/-- **The Lipschitz bound.** -/
theorem eLpNorm_phaseTerm_sub_le (hα : MemLp α 4 μ) (hρ : MemLp ρ 4 μ) (ξ ζ : H) :
    eLpNorm (phaseTerm w α ρ (v ξ) - phaseTerm w α ρ (v ζ)) 2 μ ≤
      (eLpNorm α 4 μ + eLpNorm ρ 4 μ + C * (C * ‖ξ‖ₑ + C * ‖ζ‖ₑ)) * (C * ‖ξ - ζ‖ₑ) := by
  have := SeibergWitten.holderTriple_four
  have h4 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  have hξ := (Lp.aestronglyMeasurable (v ξ))
  have hζ := (Lp.aestronglyMeasurable (v ζ))
  set g : M → ℝ := fun x => |α x| + |ρ x| + C * (|v ξ x| + |v ζ x|) with hg
  have hgm : AEStronglyMeasurable g μ :=
    (hα.1.norm.add hρ.1.norm).add ((hξ.norm.add hζ.norm).const_mul (C : ℝ))
  have h1 : eLpNorm (phaseTerm w α ρ (v ξ) - phaseTerm w α ρ (v ζ)) 2 μ ≤
      eLpNorm (g • (⇑(v ξ) - ⇑(v ζ))) 2 μ := by
    refine eLpNorm_mono fun x => ?_
    rw [Pi.sub_apply, Real.norm_eq_abs, Pi.smul_apply', smul_eq_mul, norm_mul, Real.norm_eq_abs,
      Real.norm_eq_abs, Pi.sub_apply]
    exact (abs_phaseTerm_sub_le (h.nonneg x) (h.le x)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))
  have h2 : eLpNorm g 4 μ ≤ eLpNorm α 4 μ + eLpNorm ρ 4 μ + C * (C * ‖ξ‖ₑ + C * ‖ζ‖ₑ) := by
    refine (eLpNorm_add_le (hα.1.norm.add hρ.1.norm) ((hξ.norm.add hζ.norm).const_mul (C : ℝ))
      h4).trans (add_le_add ((eLpNorm_add_le hα.1.norm hρ.1.norm h4).trans_eq ?_) ?_)
    · rw [eLpNorm_norm, eLpNorm_norm]
    · refine (eLpNorm_const_smul (C : ℝ) (fun x => |v ξ x| + |v ζ x|) 4 μ).trans_le ?_
      rw [Real.enorm_eq_ofReal C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      refine mul_le_mul_right ((eLpNorm_add_le hξ.norm hζ.norm h4).trans ?_) _
      rw [eLpNorm_norm, eLpNorm_norm]
      exact add_le_add (h.eLpNorm_le ξ) (h.eLpNorm_le ζ)
  have h3 : eLpNorm (⇑(v ξ) - ⇑(v ζ)) 4 μ ≤ C * ‖ξ - ζ‖ₑ := by
    refine (eLpNorm_congr_ae ?_).trans_le (h.eLpNorm_le (ξ - ζ))
    rw [map_sub]
    exact (Lp.coeFn_sub _ _).symm
  exact h1.trans ((eLpNorm_smul_le_mul_eLpNorm (hξ.sub hζ) hgm).trans (mul_le_mul' h2 h3))

/-- The product with the potential. -/
theorem exists_mul : ∃ m : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ, (∀ f, m f =ᵐ[μ] fun x => w x * f x) ∧
    ∀ f g, ⟪m f, g⟫ = ∫ x, w x * f x * g x ∂μ := by
  have hA : MemLp (fun x => w x • ContinuousLinearMap.id ℝ ℝ) ∞ μ :=
    memLp_top_of_bound (h.aestronglyMeasurable.smul_const _) C (ae_of_all _ fun x => by
      rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_of_nonneg (h.nonneg x)]
      exact h.le x)
  refine ⟨fieldMulL μ _ hA, coeFn_fieldMulL hA, fun f g => ?_⟩
  rw [L2.inner_def]
  exact integral_congr_ae ((coeFn_fieldMulL hA f).mono fun x hx =>
    (congrArg (g x * ·) hx).trans (mul_comm _ _))

/-- **The linear equation** has a solution, with the constant of the gap. -/
private theorem exists_linear [CompleteSpace H] [CompleteSpace W] :
    ∃ R : H →L[ℝ] H, (∀ x, ‖R x‖ ≤ C * ‖x‖) ∧
      ∀ x k, ⟪d (R x), d k⟫ + ∫ y, w y * v (R x) y * v k y ∂μ = ⟪x, k⟫ := by
  obtain ⟨m, -, hm⟩ := h.exists_mul
  set L : H →L[ℝ] H := (d†) ∘L d + (v†) ∘L m ∘L v
  set B : H →L[ℝ] H →L[ℝ] ℝ := (innerSL ℝ).comp L
  have hB (x k : H) : B x k = ⟪d x, d k⟫ + ∫ y, w y * v x y * v k y ∂μ := by
    rw [← hm, ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.adjoint_inner_left,
      ← inner_add_left]
    rfl
  have hBx (x : H) : ‖x‖ ^ 2 ≤ C * B x x := by
    rw [hB, real_inner_self_eq_norm_sq]
    simpa only [mul_assoc, sq] using h.sq_norm_le x
  have hco : IsCoercive B := by
    refine ⟨1 / (C + 1), by positivity, fun x => ?_⟩
    have h0 : 0 ≤ B x x := by
      rw [hB, real_inner_self_eq_norm_sq]
      refine add_nonneg (sq_nonneg _) (integral_nonneg fun y => ?_)
      rw [Pi.zero_apply, mul_assoc]
      exact mul_nonneg (h.nonneg y) (mul_self_nonneg _)
    rw [mul_assoc, ← sq, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith [hBx x]
  set E := hco.continuousLinearEquivOfBilin
  have hE (x k : H) : B (E.symm x) k = ⟪x, k⟫ := by
    rw [← IsCoercive.continuousLinearEquivOfBilin_apply hco, E.apply_symm_apply]
  refine ⟨E.symm, fun x => ?_, fun x k => by rw [← hE, hB]; rfl⟩
  change ‖E.symm x‖ ≤ _
  by_cases h0 : ‖E.symm x‖ = 0
  · exact h0.trans_le (by positivity)
  · refine le_of_mul_le_mul_right ?_ ((norm_nonneg (E.symm x)).lt_of_ne' h0)
    rw [← sq, mul_assoc]
    refine (hBx _).trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
    rw [hE]
    exact real_inner_le_norm _ _

/-- **The linear equation** `d*dξ + w ξ = f` has a solution. -/
theorem exists_linear_eq [CompleteSpace H] [CompleteSpace W] (f : Lp ℝ 2 μ) :
    ∃ (ξ : H) (g : Lp ℝ 2 μ), (g =ᵐ[μ] fun x => f x - w x * v ξ x) ∧
      ∀ k, ⟪d ξ, d k⟫ = ⟪g, v k⟫ := by
  obtain ⟨R, -, hR⟩ := h.exists_linear
  obtain ⟨m, hm, hm'⟩ := h.exists_mul
  set ξ := R ((v†) f)
  refine ⟨ξ, f - m (v ξ), (Lp.coeFn_sub _ _).trans ((hm (v ξ)).mono fun x hx =>
    congrArg (f x - ·) hx), fun k => ?_⟩
  rw [inner_sub_left, hm', ← v.adjoint_inner_left, ← hR, add_sub_cancel_right]

omit h [InnerProductSpace ℝ H] in
private theorem exists_fixed [CompleteSpace H] {Φ : H → H} {r : ℝ} (hr : 0 ≤ r)
    (h0 : ‖Φ 0‖ ≤ r / 2)
    (hlip : ∀ ξ ζ, ‖ξ‖ ≤ r → ‖ζ‖ ≤ r → ‖Φ ξ - Φ ζ‖ ≤ 1 / 2 * ‖ξ - ζ‖) :
    ∃ ξ, ‖ξ‖ ≤ r ∧ Φ ξ = ξ := by
  have hmaps : Set.MapsTo Φ (Metric.closedBall 0 r) (Metric.closedBall 0 r) := fun ξ hξ => by
    rw [mem_closedBall_zero_iff] at hξ ⊢
    have h1 := hlip ξ 0 hξ (by rwa [norm_zero])
    rw [sub_zero] at h1
    linarith [norm_le_insert' (Φ ξ) (Φ 0)]
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict Φ _ _) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    exact (hlip _ _ (mem_closedBall_zero_iff.1 x.2) (mem_closedBall_zero_iff.1 y.2)).trans_eq
      (by norm_num)
  obtain ⟨ξ, hξ, hfix, -⟩ := hcontr.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hmaps
    (Metric.mem_closedBall_self hr) (edist_ne_top _ _)
  exact ⟨ξ, mem_closedBall_zero_iff.1 hξ, hfix⟩

theorem norm_toLp_phaseTerm_sub_le (hα : MemLp α 2 μ) (hρ : MemLp ρ 2 μ) {δ : ℝ≥0}
    (hα4 : eLpNorm α 4 μ ≤ δ) (hρ4 : eLpNorm ρ 4 μ ≤ δ) (ξ ζ : H) :
    ‖(h.memLp_phaseTerm hα hρ ξ).toLp _ - (h.memLp_phaseTerm hα hρ ζ).toLp _‖ ≤
      (2 * δ + C ^ 2 * (‖ξ‖ + ‖ζ‖)) * (C * ‖ξ - ζ‖) := by
  rw [← MemLp.toLp_sub, Lp.norm_toLp]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((h.eLpNorm_phaseTerm_sub_le
    ⟨hα.1, hα4.trans_lt ENNReal.coe_lt_top⟩ ⟨hρ.1, hρ4.trans_lt ENNReal.coe_lt_top⟩ ξ ζ).trans ?_)
  have h1 : (2 * δ + C ^ 2 * (‖ξ‖ + ‖ζ‖)) * (C * ‖ξ - ζ‖) =
      ((δ + δ + C * (C * ‖ξ‖₊ + C * ‖ζ‖₊)) * (C * ‖ξ - ζ‖₊) : ℝ≥0) := by
    push_cast
    ring
  rw [h1, ENNReal.ofReal_coe_nnreal]
  push_cast
  exact mul_le_mul_left (add_le_add_left (add_le_add hα4 hρ4) _) _

theorem integrable_mul_mul (f g : Lp ℝ 2 μ) :
    Integrable (fun x => w x * f x * g x) μ := by
  have h2 := ((Lp.memLp f).integrable_mul (Lp.memLp g)).bdd_mul h.aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_of_nonneg (h.nonneg x)).trans_le (h.le x))
  simpa only [mul_assoc, Pi.mul_apply] using h2

/-- The equation in the form of a perturbed linear one. -/
theorem isPhase_iff (hα : MemLp α 2 μ) (hρ : MemLp ρ 2 μ) {b : Lp W 2 μ} {ξ : H} :
    IsPhase v d w α ρ b ξ ↔ ∀ k, ⟪d ξ, d k⟫ + ∫ x, w x * v ξ x * v k x ∂μ +
      ⟪(h.memLp_phaseTerm hα hρ ξ).toLp _, v k⟫ = ⟪b, d k⟫ := by
  refine forall_congr' fun k => ?_
  have h2 : ⟪(h.memLp_phaseTerm hα hρ ξ).toLp _, v k⟫ =
      ∫ x, phaseTerm w α ρ (v ξ) x * v k x ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(h.memLp_phaseTerm hα hρ ξ).coeFn_toLp] with x hx
    rw [hx]
    exact mul_comm (v k x) _
  have h3 : Integrable (fun x => phaseTerm w α ρ (v ξ) x * v k x) μ :=
    (h.memLp_phaseTerm hα hρ ξ).integrable_mul (Lp.memLp (v k))
  rw [h2, add_assoc, ← integral_add (h.integrable_mul_mul _ _) h3]
  refine Eq.congr (congrArg _ (integral_congr_ae (ae_of_all _ fun x => ?_))) rfl
  simp only [phaseTerm]
  ring

/-- **The equation has a solution.** -/
theorem exists_isPhase [CompleteSpace H] [CompleteSpace W] (hα : MemLp α 2 μ) (hρ : MemLp ρ 2 μ)
    {δ : ℝ≥0} (hδ : δ * (32 * (1 + C) ^ 5) ≤ 1) (hα4 : eLpNorm α 4 μ ≤ δ) (hρ4 : eLpNorm ρ 4 μ ≤ δ)
    (hα2 : eLpNorm α 2 μ ≤ δ) {b : Lp W 2 μ} (hb : ‖b‖ ≤ δ) :
    ∃ ξ, ‖ξ‖ ≤ 2 * C * (‖b‖ + (eLpNorm α 2 μ).toReal) ∧ IsPhase v d w α ρ b ξ := by
  obtain ⟨R, hR, hRs⟩ := h.exists_linear
  set N : H → Lp ℝ 2 μ := fun ξ => (h.memLp_phaseTerm hα hρ ξ).toLp _
  have ha : (eLpNorm α 2 μ).toReal ≤ δ := ENNReal.toReal_le_coe_of_le_coe hα2
  have hN0 : ‖N 0‖ = (eLpNorm α 2 μ).toReal := by
    rw [Lp.norm_toLp]
    refine congrArg _ (eLpNorm_congr_ae ?_)
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    rw [phaseTerm, map_zero, hx]
    simp
  have hd (f : Lp W 2 μ) : ‖(d†) f‖ ≤ ‖f‖ := by
    refine ((d†).le_opNorm f).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
    rw [LinearIsometryEquiv.norm_map]
    exact d.opNorm_le_bound zero_le_one fun k => (h.norm_le k).2.trans_eq (one_mul _).symm
  have hv (f : Lp ℝ 2 μ) : ‖(v†) f‖ ≤ ‖f‖ := by
    refine ((v†).le_opNorm f).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
    rw [LinearIsometryEquiv.norm_map]
    exact v.opNorm_le_bound zero_le_one fun k => (h.norm_le k).1.trans_eq (one_mul _).symm
  set r := 2 * C * (‖b‖ + (eLpNorm α 2 μ).toReal)
  have hr : r ≤ 4 * (1 + C) * δ := by
    refine (mul_le_mul_of_nonneg_left (add_le_add hb ha) (by positivity)).trans ?_
    nlinarith [δ.coe_nonneg]
  have h0 : ‖R ((d†) b - (v†) (N 0))‖ ≤ r / 2 := by
    refine (hR _).trans ((mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (hd b) ((hv _).trans_eq hN0))) C.coe_nonneg).trans_eq ?_)
    simp only [r]
    ring
  have hlip (ξ ζ : H) (hξ : ‖ξ‖ ≤ r) (hζ : ‖ζ‖ ≤ r) :
      ‖R ((d†) b - (v†) (N ξ)) - R ((d†) b - (v†) (N ζ))‖ ≤ 1 / 2 * ‖ξ - ζ‖ := by
    rw [← map_sub, sub_sub_sub_cancel_left, ← map_sub]
    refine (hR _).trans ?_
    have h1 : ‖(v†) (N ζ - N ξ)‖ ≤ (2 * δ + C ^ 2 * (r + r)) * (C * ‖ξ - ζ‖) := by
      refine (hv _).trans ?_
      rw [norm_sub_rev]
      exact (h.norm_toLp_phaseTerm_sub_le hα hρ hα4 hρ4 ξ ζ).trans
        (mul_le_mul_of_nonneg_right (by gcongr) (by positivity))
    refine (mul_le_mul_of_nonneg_left h1 C.coe_nonneg).trans ?_
    rw [← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact mul_self_mul_le C.coe_nonneg δ.coe_nonneg (mod_cast hδ) hr
  obtain ⟨ξ, hξ, hfix⟩ := exists_fixed (by positivity) h0 hlip
  refine ⟨ξ, hξ, (h.isPhase_iff hα hρ).2 fun k => ?_⟩
  have h1 := hRs ((d†) b - (v†) (N ξ)) k
  rw [hfix, inner_sub_left, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left] at h1
  rw [h1, sub_add_cancel]

/-- **Small solutions are unique.** -/
theorem isPhase_unique (hα : MemLp α 2 μ) (hρ : MemLp ρ 2 μ) {δ : ℝ≥0}
    (hδ : δ * (32 * (1 + C) ^ 5) ≤ 1) (hα4 : eLpNorm α 4 μ ≤ δ) (hρ4 : eLpNorm ρ 4 μ ≤ δ)
    {b : Lp W 2 μ} {ξ ζ : H} (hξ : ‖ξ‖ ≤ δ) (hζ : ‖ζ‖ ≤ δ) (h1 : IsPhase v d w α ρ b ξ)
    (h2 : IsPhase v d w α ρ b ζ) : ξ = ζ := by
  have h3 := (h.isPhase_iff hα hρ).1 h1 (ξ - ζ)
  have h4 := (h.isPhase_iff hα hρ).1 h2 (ξ - ζ)
  have h5 : ∫ x, w x * v (ξ - ζ) x ^ 2 ∂μ =
      ∫ x, w x * v ξ x * v (ξ - ζ) x ∂μ - ∫ x, w x * v ζ x * v (ξ - ζ) x ∂μ := by
    rw [← integral_sub (h.integrable_mul_mul _ _) (h.integrable_mul_mul _ _)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (v ξ) (v ζ)] with x hx
    rw [map_sub, hx, Pi.sub_apply]
    ring
  set N : H → Lp ℝ 2 μ := fun ξ => (h.memLp_phaseTerm hα hρ ξ).toLp _
  have h6 : ‖d (ξ - ζ)‖ ^ 2 + ∫ x, w x * v (ξ - ζ) x ^ 2 ∂μ = ⟪N ζ - N ξ, v (ξ - ζ)⟫ := by
    rw [h5, ← real_inner_self_eq_norm_sq]
    nth_rw 1 [map_sub]
    rw [inner_sub_left, inner_sub_left]
    linarith
  have h7 : ⟪N ζ - N ξ, v (ξ - ζ)⟫ ≤ (2 * δ + C ^ 2 * (δ + δ)) * (C * ‖ξ - ζ‖) * ‖ξ - ζ‖ := by
    refine (real_inner_le_norm _ _).trans (mul_le_mul ?_ (h.norm_le _).1 (norm_nonneg _)
      (by positivity))
    rw [norm_sub_rev]
    exact (h.norm_toLp_phaseTerm_sub_le hα hρ hα4 hρ4 ξ ζ).trans
      (mul_le_mul_of_nonneg_right (by gcongr) (by positivity))
  have h8 := (h.sq_norm_le (ξ - ζ)).trans
    (mul_le_mul_of_nonneg_left (h6.trans_le h7) C.coe_nonneg)
  by_contra hne
  have h9 : 0 < ‖ξ - ζ‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)) 2
  have h10 := mul_self_mul_le (r := δ) C.coe_nonneg δ.coe_nonneg (mod_cast hδ)
    (by nlinarith [δ.coe_nonneg, mul_nonneg C.coe_nonneg δ.coe_nonneg])
  nlinarith [mul_le_mul_of_nonneg_right h10 h9.le]

end IsGapped

end FurtherProofs.MonopoleKnot

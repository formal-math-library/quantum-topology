/-
The product of the exterior derivative of a one-form of compact support with itself.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Basic
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductShift
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductTime
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.ExactEnd
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.PerturbationSum
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.TurnedDeformation
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Glue
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfForms

/-!
# The product of an exact two-form with itself

The product of the exterior derivative of a one-form with itself is a divergence, so its integral
vanishes if the form has compact support.  In a turned frame the product is the same.

## Main results

* `FurtherProofs.PropertyP.integral_inner_extDeriv_eq_zero`: the integral.
* `FurtherProofs.PropertyP.sum_inner_rotated`: the product in a turned frame.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x}

/-- **The product of an exact two-form with itself** has the integral zero, if the one-form has
compact support. -/
theorem integral_inner_extDeriv_eq_zero (he : IsLocalFrameOn I E ∞ e univ)
    {a : Fin 4 → M → ℍ[ℝ]} (ha : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a i))
    (hc : ∀ i, HasCompactSupport (a i)) :
    ∫ x, ∑ i : Fin 3, ⟪extDeriv he a 0 i.succ x, extDeriv he a (i + 1).succ (i + 2).succ x⟫
      ∂frameVolume e = 0 := by
  have hF := isClosedTwoForm_extDeriv he ha
  set W : Fin 4 → M → ℝ := fun l x => wedgeField (fun i => a i x) (fun i j => extDeriv he a i j x) l
  have hW : ∀ l, ContMDiff I 𝓘(ℝ) 1 (W l) := fun l =>
    (contMDiff_wedgeField ha hF.contMDiff l).of_le (by simp)
  have hWc : ∀ l, HasCompactSupport (W l) := fun l =>
    HasCompactSupport.intro (isCompact_iUnion fun i => hc i) fun x hx => by
      have h0 : (fun i => a i x) = 0 := funext fun i =>
        image_eq_zero_of_notMem_tsupport fun h => hx (mem_iUnion.2 ⟨i, h⟩)
      simp only [W, h0]
      exact Fin.cases (by simp [wedgeField]) (fun l => by simp [wedgeField]) l
  have key : ∀ x, ∑ l, (frameDeriv e l (W l) x + frameDivergence he l x • W l x) =
      -2 * ∑ i : Fin 3, ⟪extDeriv he a 0 i.succ x, extDeriv he a (i + 1).succ (i + 2).succ x⟫ :=
    fun x => (hF.sum_frameDeriv_wedgeField he ha x).trans (by
      rw [Finset.sum_add_distrib]
      ring)
  have h2 := integral_finsetSum (μ := frameVolume e) Finset.univ fun l _ =>
    integrable_frameDeriv_add_frameDivergence_smul he l (hW l) (hWc l)
  simp only [key, integral_frameDeriv_add_frameDivergence_smul he _ (hW _) (hWc _),
    Finset.sum_const_zero, integral_const_mul] at h2
  linarith

/-- The square of a two-form as a sum over all pairs of fields. -/
theorem sum_norm_sq_eq_of_neg {F : Fin 4 → Fin 4 → ℍ[ℝ]} (hF : ∀ i j, F i j = -F j i) :
    ∑ i, ∑ j, ‖F i j‖ ^ 2 =
      2 * ∑ i : Fin 3, (‖F 0 i.succ‖ ^ 2 + ‖F (i + 1).succ (i + 2).succ‖ ^ 2) := by
  have h0 (i) : F i i = 0 := by
    have h := hF i i
    rw [eq_neg_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero] at h
    exact h.resolve_left two_ne_zero
  have h1 (i j) : ‖F i j‖ = ‖F j i‖ := by rw [hF, norm_neg]
  have e1 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have e2 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have e3 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  have e4 : (1 : Fin 3) + 1 = 2 := rfl
  have e5 : (2 : Fin 3) + 1 = 0 := rfl
  have e6 : (1 : Fin 3) + 2 = 0 := rfl
  have e7 : (2 : Fin 3) + 2 = 1 := rfl
  simp only [Fin.sum_univ_three, zero_add, e1, e2, e3, e4, e5, e6, e7, Fin.sum_univ_four, h0,
    h1 1 0, h1 2 0, h1 3 0, h1 2 1, h1 3 1, h1 3 2, norm_zero]
  ring

/-- The rotation of the self-dual parts preserves the norm. -/
theorem sum_norm_selfDualTurn_sq {R : Matrix (Fin 4) (Fin 4) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (v : Fin 3 → ℍ[ℝ]) :
    ∑ i, ‖∑ k, selfDualTurn R i k • v k‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  have h2 (v : FormSpace) : ‖v‖ ^ 2 = ‖v 0‖ ^ 2 + ∑ i : Fin 3, ‖v i.succ‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
  have h := congrArg (· ^ 2) (norm_formTurn_valueTurn hR (WithLp.toLp 2 (Fin.cons 0 v)))
  simpa only [h2, formTurn_valueTurn_zero, formTurn_valueTurn_succ, Fin.cons_zero, Fin.cons_succ,
    add_right_inj] using h

/-- **The product of a two-form with itself** in a turned frame. -/
theorem sum_inner_rotated {R : Matrix (Fin 4) (Fin 4) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) {F : Fin 4 → Fin 4 → ℍ[ℝ]}
    (hF : ∀ i j, F i j = -F j i) :
    ∑ i : Fin 3, ⟪rotated R F 0 i.succ, rotated R F (i + 1).succ (i + 2).succ⟫ =
      ∑ i : Fin 3, ⟪F 0 i.succ, F (i + 1).succ (i + 2).succ⟫ := by
  have hF' : ∀ i j, rotated R F i j = -rotated R F j i := fun i j => by
    simp only [rotated]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [hF, smul_neg, mul_comm]
  have key : ∀ F : Fin 4 → Fin 4 → ℍ[ℝ], (∀ i j, F i j = -F j i) →
      ∑ i, ‖selfDual F i‖ ^ 2 = (∑ i, ∑ j, ‖F i j‖ ^ 2) / 2 +
        2 * ∑ i : Fin 3, ⟪F 0 i.succ, F (i + 1).succ (i + 2).succ⟫ := fun F hF => by
    simp only [selfDual, norm_add_sq_real, sum_norm_sq_eq_of_neg hF, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    ring
  have h1 := key _ hF'
  rw [sum_norm_rotated_sq (Matrix.mem_specialOrthogonalGroup_iff.1 hR).1] at h1
  simp only [selfDual_rotated_eq hR hF, sum_norm_selfDualTurn_sq hR] at h1
  have h2 := key F hF
  linarith

end FurtherProofs.PropertyP

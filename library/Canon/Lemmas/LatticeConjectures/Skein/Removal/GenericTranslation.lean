/-
Generic translations of moving curves relative to fixed curves in space.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Generic translations of moving curves relative to fixed curves

For almost every vector `c` of space, the translate by `c` of a moving curve meets a fixed curve
only transversally in space-time, and the translate of a moving point does not meet it at all.

## Main results

* `LatticeConjectures.Removal.ae_translate_moving_point_ne`: a moving point misses a curve.
* `LatticeConjectures.Removal.ae_translate_transversal`: a moving curve crosses a curve
  transversally.
-/

open Set MeasureTheory Filter
open scoped ContDiff Topology

namespace LatticeConjectures.Removal

theorem isAddHaarMeasure_volume : (volume : Measure (ℝ × ℝ × ℝ)).IsAddHaarMeasure :=
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    MeasureTheory.Measure.prod.instIsAddHaarMeasure _ _
  MeasureTheory.Measure.prod.instIsAddHaarMeasure _ _

/-- The critical values of a differentiable map of space into itself have measure zero. -/
theorem volume_critical_values {F : (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ} {S : Set (ℝ × ℝ × ℝ)}
    (hF : ∀ x ∈ S, DifferentiableAt ℝ F x) (hS : ∀ x ∈ S, ¬ Function.Injective (fderiv ℝ F x)) :
    volume (F '' S) = 0 := by
  have := isAddHaarMeasure_volume
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun x => fderiv ℝ F x) (fun x hx => (hF x hx).hasFDerivAt.hasFDerivWithinAt)
    fun x hx => ?_
  by_contra h
  exact hS x hx ((LinearMap.equivOfDetNeZero
    (fderiv ℝ F x : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ)) h).injective)

/-- A moving point translated by almost every vector never meets a given curve. -/
theorem ae_translate_moving_point_ne {g a : ℝ → ℝ × ℝ × ℝ} {O : Set ℝ} (hg : Differentiable ℝ g)
    (hO : IsOpen O) (ha : DifferentiableOn ℝ a O) :
    ∀ᵐ c : ℝ × ℝ × ℝ, ∀ t, ∀ z ∈ O, g t + c ≠ a z := by
  have hnull : volume ((fun q : ℝ × ℝ × ℝ => a q.2.1 - g q.1) '' {q | q.2.1 ∈ O}) = 0 := by
    refine volume_critical_values (fun q hq => ?_) fun q hq hinj => ?_
    · exact (((ha.differentiableAt (hO.mem_nhds hq)).comp q
        (differentiableAt_fst.comp q differentiableAt_snd))).sub
          ((hg _).comp q differentiableAt_fst)
    · have hd := (((ha.differentiableAt (hO.mem_nhds hq)).hasFDerivAt.comp q
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt)).sub
        ((hg _).hasFDerivAt.comp q (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt)
      have hd' : HasFDerivAt (fun q : ℝ × ℝ × ℝ => a q.2.1 - g q.1) _ q := hd
      rw [hd'.fderiv] at hinj
      have h01 : ((0, 0, 1) : (ℝ × ℝ × ℝ)) = 0 := hinj (by simp)
      simp [Prod.ext_iff] at h01
  refine measure_mono_null (fun c hc => ?_) hnull
  simp only [ne_eq, mem_compl_iff, mem_ofPred_eq, not_forall, not_not] at hc
  obtain ⟨t, z, hz, e⟩ := hc
  exact ⟨(t, z, 0), hz, by simp [← e]⟩

/-- The difference of a curve and a moving curve, as a map of time and the two parameters, has
injective derivative where the three velocities are linearly independent, and only there. -/
theorem hasStrictFDerivAt_crossing {f : ℝ × ℝ → ℝ × ℝ × ℝ} {a : ℝ → ℝ × ℝ × ℝ} {O : Set ℝ}
    (hf : ContDiff ℝ ∞ f) (hO : IsOpen O) (ha : ContDiffOn ℝ ∞ a O)
    {q : ℝ × ℝ × ℝ} (hq : q.2.2 ∈ O) :
    ∃ L : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ),
      HasStrictFDerivAt (fun q : ℝ × ℝ × ℝ => a q.2.2 - f (q.1, q.2.1)) L q ∧
      (Function.Injective L ↔ LinearIndependent ℝ
        ![fderiv ℝ f (q.1, q.2.1) (1, 0), fderiv ℝ f (q.1, q.2.1) (0, 1), deriv a q.2.2]) := by
  set u := fderiv ℝ f (q.1, q.2.1) (1, 0)
  set v := fderiv ℝ f (q.1, q.2.1) (0, 1)
  set w := deriv a q.2.2
  have ha' := (ha.contDiffAt (hO.mem_nhds hq)).hasStrictFDerivAt (by simp)
  have hf' := (hf.contDiffAt (x := (q.1, q.2.1))).hasStrictFDerivAt (by simp)
  set L : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
    (fderiv ℝ a q.2.2).comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) -
      (fderiv ℝ f (q.1, q.2.1)).comp ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) with hLdef
  refine ⟨L, (ha'.comp q ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasStrictFDerivAt).sub
    (hf'.comp q ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).hasStrictFDerivAt), ?_⟩
  have hL : ∀ x y z : ℝ, L (x, y, z) = z • w - (x • u + y • v) := fun x y z => by
    simp only [u, v, w, ← map_smul, ← map_add]
    rw [← fderiv_apply_one_eq_deriv, ← map_smul]
    simp [hLdef]
  rw [injective_iff_map_eq_zero, Fintype.linearIndependent_iff]
  constructor
  · intro h g hg i
    have h0 := h (g 0, g 1, -g 2) (by
      rw [hL]
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.sum_univ_three, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
      rw [neg_smul, ← neg_add', neg_eq_zero, add_comm]
      exact hg)
    simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h0
    fin_cases i
    exacts [h0.1, h0.2.1, h0.2.2]
  · intro h x hx
    obtain ⟨x, y, z⟩ := x
    rw [hL] at hx
    have h0 := h ![x, y, -z] (by
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.sum_univ_three, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, neg_smul]
      rw [← neg_eq_zero, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]
      exact hx)
    have h1 := h0 0
    have h2 := h0 1
    have h3 := h0 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, neg_eq_zero] at h1 h2 h3
    simp [h1, h2, h3]

/-- A moving curve translated by almost every vector meets a given curve only at points where its
velocities in time and along it and the velocity of the curve are linearly independent. -/
theorem ae_translate_transversal {f : ℝ × ℝ → ℝ × ℝ × ℝ} {a : ℝ → ℝ × ℝ × ℝ} {O : Set ℝ}
    (hf : ContDiff ℝ ∞ f) (hO : IsOpen O) (ha : ContDiffOn ℝ ∞ a O) :
    ∀ᵐ c : ℝ × ℝ × ℝ, ∀ x, ∀ z ∈ O, f x + c = a z → LinearIndependent ℝ
      ![fderiv ℝ f x (1, 0), fderiv ℝ f x (0, 1), deriv a z] := by
  have hnull : volume ((fun q : ℝ × ℝ × ℝ => a q.2.2 - f (q.1, q.2.1)) '' {q | q.2.2 ∈ O ∧
      ¬ LinearIndependent ℝ ![fderiv ℝ f (q.1, q.2.1) (1, 0), fderiv ℝ f (q.1, q.2.1) (0, 1),
        deriv a q.2.2]}) = 0 := by
    refine volume_critical_values (fun q hq => ?_) fun q hq hinj => ?_
    · obtain ⟨L, hL, -⟩ := hasStrictFDerivAt_crossing hf hO ha hq.1
      exact hL.hasFDerivAt.differentiableAt
    · obtain ⟨L, hL, hLi⟩ := hasStrictFDerivAt_crossing hf hO ha hq.1
      rw [hL.hasFDerivAt.fderiv] at hinj
      exact hq.2 (hLi.1 hinj)
  refine measure_mono_null (fun c hc => ?_) hnull
  simp only [mem_compl_iff, mem_ofPred_eq, not_forall] at hc
  obtain ⟨x, z, hz, e, hn⟩ := hc
  exact ⟨(x.1, x.2, z), ⟨hz, hn⟩, by simp [← e]⟩

end LatticeConjectures.Removal

/-
Frames of a four-manifold which are close to a frame.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.Deformation
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.TurnedDeformation
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

/-!
# Frames close to a frame

Let the matrix of the frame `f` in the frame `e` be close to one with its derivatives.  Then so is
the inverse matrix, and the structure functions, the volumes and the part of order zero of the
deformation operator are close.

## Main definition

* `FurtherProofs.PropertyP.IsFrameNear he f K δ`: the frame `f` is equal to `e` outside `K` and
  differs from it by at most `δ`.

## Main results

* `FurtherProofs.PropertyP.IsFrameNear.abs_structureFunction_sub_le`: the structure functions.
* `FurtherProofs.PropertyP.IsFrameNear.frameVolume_le`: the volumes.
* `FurtherProofs.PropertyP.norm_deformationPotential_sub_le`: the part of order zero.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

section Matrix

/-- The entries of the matrix `R - 1` are at most `δ`. -/
def IsNearOne (R : Matrix (Fin 4) (Fin 4) ℝ) (δ : ℝ) : Prop :=
  ∀ i j, |R i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j| ≤ δ

variable {R S : Matrix (Fin 4) (Fin 4) ℝ} {δ : ℝ}

private theorem abs_one_apply_le (i j : Fin 4) : |(1 : Matrix (Fin 4) (Fin 4) ℝ) i j| ≤ 1 := by
  rw [Matrix.one_apply]
  split_ifs <;> simp

theorem IsNearOne.nonneg (hR : IsNearOne R δ) : 0 ≤ δ := (abs_nonneg _).trans (hR 0 0)

theorem IsNearOne.abs_apply_le (hR : IsNearOne R δ) (i j : Fin 4) : |R i j| ≤ 1 + δ := by
  have h := abs_add_le ((1 : Matrix (Fin 4) (Fin 4) ℝ) i j) (R i j - (1 : Matrix _ _ ℝ) i j)
  rw [add_sub_cancel] at h
  linarith [abs_one_apply_le i j, hR i j]

/-- The inverse of a matrix close to one is close to one. -/
theorem IsNearOne.inverse (hR : IsNearOne R δ) (h : S * R = 1) (hδ : δ ≤ 1 / 8) :
    IsNearOne S (2 * δ) := fun i j => by
  set T := S - 1 with hT
  obtain ⟨⟨p, r⟩, -, hp⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4 × Fin 4))
    (fun k => |T k.1 k.2|) Finset.univ_nonempty
  have h1 : T = -(T * (R - 1) + (R - 1)) := by
    rw [hT, sub_mul, mul_sub, h]
    noncomm_ring
  have h2 : |T p r| ≤ 4 * (|T p r| * δ) + δ := by
    calc |T p r| = |∑ k, T p k * (R - 1) k r + (R - 1) p r| := by
          conv_lhs => rw [h1, Matrix.neg_apply, abs_neg, Matrix.add_apply, Matrix.mul_apply]
      _ ≤ ∑ k, |T p k * (R - 1) k r| + |(R - 1) p r| :=
          (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl)
      _ ≤ ∑ _k : Fin 4, |T p r| * δ + δ := by
          refine add_le_add (Finset.sum_le_sum fun k _ => ?_) (hR p r)
          rw [abs_mul]
          exact mul_le_mul (hp (p, k) (Finset.mem_univ _)) (hR k r) (abs_nonneg _) (abs_nonneg _)
      _ = 4 * (|T p r| * δ) + δ := by simp
  have h3 : |T p r| * δ ≤ |T p r| * (1 / 8) := mul_le_mul_of_nonneg_left hδ (abs_nonneg _)
  have h4 : |T i j| ≤ |T p r| := hp (i, j) (Finset.mem_univ _)
  exact h4.trans (by linarith)

/-- A matrix close to one moves vectors little. -/
theorem IsNearOne.norm_sum_smul_sub_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hR : IsNearOne R δ) {v : Fin 4 → V} {C : ℝ} (hC : ∀ j, ‖v j‖ ≤ C) (i : Fin 4) :
    ‖∑ j, R i j • v j - v i‖ ≤ 4 * (δ * C) := by
  have h1 : ∑ j, R i j • v j - v i = ∑ j, (R i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j) • v j := by
    simp [sub_smul, Finset.sum_sub_distrib, Matrix.one_apply]
  rw [h1]
  refine (norm_sum_le_of_le _ fun j _ => ?_).trans_eq (by simp : ∑ _ : Fin 4, δ * C = _)
  rw [norm_smul]
  exact mul_le_mul (hR i j) (hC j) (norm_nonneg _) hR.nonneg

theorem IsNearOne.norm_formTurn_sub_le (hR : IsNearOne R δ) (a : FormSpace) :
    ‖formTurn R a - a‖ ≤ 16 * (δ * ‖a‖) := by
  refine (norm_le_sum_norm _).trans ((Finset.sum_le_sum fun i _ =>
    hR.norm_sum_smul_sub_le (PiLp.norm_apply_le a) i).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- The products of the entries of a matrix close to one. -/
theorem IsNearOne.abs_mul_sub_le (hR : IsNearOne R δ) (hδ : δ ≤ 1) (i j k l : Fin 4) :
    |R i k * R j l - (1 : Matrix (Fin 4) (Fin 4) ℝ) i k * (1 : Matrix (Fin 4) (Fin 4) ℝ) j l| ≤
      3 * δ := by
  set o : Matrix (Fin 4) (Fin 4) ℝ := 1
  have h1 : |R j l| ≤ 2 := (hR.abs_apply_le j l).trans (by linarith)
  have h2 : R i k * R j l - o i k * o j l = (R i k - o i k) * R j l + o i k * (R j l - o j l) := by
    ring
  rw [h2]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h3 := mul_le_mul (hR i k) h1 (abs_nonneg _) hR.nonneg
  have h4 := mul_le_mul (abs_one_apply_le i k) (hR j l) (abs_nonneg _) zero_le_one
  linarith

/-- A matrix close to one moves two-forms little. -/
theorem IsNearOne.norm_rotated_sub_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hR : IsNearOne R δ) (hδ : δ ≤ 1) (F : Fin 4 → Fin 4 → V) (i j : Fin 4) :
    ‖rotated R F i j - F i j‖ ≤ 3 * δ * ∑ k, ∑ l, ‖F k l‖ := by
  have h1 : rotated R F i j - F i j = ∑ k, ∑ l, (R i k * R j l -
      (1 : Matrix (Fin 4) (Fin 4) ℝ) i k * (1 : Matrix (Fin 4) (Fin 4) ℝ) j l) • F k l := by
    simp [rotated, sub_smul, Finset.sum_sub_distrib, Matrix.one_apply]
  rw [h1, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun k _ => ?_
  rw [Finset.mul_sum]
  refine norm_sum_le_of_le _ fun l _ => ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hR.abs_mul_sub_le hδ i j k l) (norm_nonneg _)

/-- **The change of structure constants** under a matrix close to one. -/
theorem IsNearOne.abs_structure_sub_le (hR : IsNearOne R δ) (h : R * S = 1) (hδ : δ ≤ 1 / 8)
    {c c' D : Fin 4 → Fin 4 → Fin 4 → ℝ} {N : ℝ} (hN : ∀ i j k, |c i j k| ≤ N)
    (hD : ∀ i j k, |D i j k| ≤ 5 * δ) (hc : ∀ i j n, ∑ m, c' i j m * R m n =
      ∑ k, ∑ l, R i k * R j l * c k l n + D i j n - D j i n) (i j m : Fin 4) :
    |c' i j m - c i j m| ≤ 400 * (N + 1) * δ := by
  have hδ0 : 0 ≤ δ := hR.nonneg
  have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN 0 0 0)
  have hS := hR.inverse (mul_eq_one_comm.1 h) hδ
  set B : Fin 4 → ℝ := fun n => ∑ m, c' i j m * R m n
  have h1 : c' i j m = ∑ n, B n * S n m := by
    have h2 : ∀ k, ∑ n, R k n * S n m = (1 : Matrix (Fin 4) (Fin 4) ℝ) k m := fun k => by
      rw [← Matrix.mul_apply, h]
    simp only [B, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, h2]
    simp [Matrix.one_apply]
  have h2 : ∀ n, |B n - c i j n| ≤ (48 * N + 10) * δ := fun n => by
    have h3 : B n - c i j n = ∑ k, ∑ l, (R i k * R j l - (1 : Matrix (Fin 4) (Fin 4) ℝ) i k *
        (1 : Matrix (Fin 4) (Fin 4) ℝ) j l) * c k l n + D i j n - D j i n := by
      simp only [B, hc, sub_mul, Finset.sum_sub_distrib]
      simp [Matrix.one_apply]
      ring
    have h4 : |∑ k, ∑ l, (R i k * R j l - (1 : Matrix (Fin 4) (Fin 4) ℝ) i k *
        (1 : Matrix (Fin 4) (Fin 4) ℝ) j l) * c k l n| ≤ ∑ _k : Fin 4, ∑ _l : Fin 4, 3 * δ * N := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_))
      rw [abs_mul]
      exact mul_le_mul (hR.abs_mul_sub_le (by linarith) i j k l) (hN k l n) (abs_nonneg _)
        (by positivity)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
    push_cast at h4
    rw [h3]
    have h5 := abs_le.1 h4
    have h6 := abs_le.1 (hD i j n)
    have h7 := abs_le.1 (hD j i n)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h3 : c' i j m - c i j m = ∑ n, ((B n - c i j n) * S n m +
      c i j n * (S n m - (1 : Matrix (Fin 4) (Fin 4) ℝ) n m)) := by
    rw [h1]
    simp only [sub_mul, mul_sub, sub_add_sub_cancel, Finset.sum_sub_distrib]
    simp [Matrix.one_apply]
  have hS2 : ∀ n, |S n m| ≤ 2 := fun n => (hS.abs_apply_le n m).trans (by linarith)
  rw [h3]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun n _ =>
    (abs_add_le _ _).trans (add_le_add (b := (48 * N + 10) * δ * 2) (d := N * (2 * δ))
      ?_ ?_)).trans ?_)
  · rw [abs_mul]
    exact mul_le_mul (h2 n) (hS2 n) (abs_nonneg _) (by positivity)
  · rw [abs_mul]
    exact mul_le_mul (hN i j n) (hS n m) (abs_nonneg _) hN0
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    nlinarith [mul_nonneg hN0 hδ0]

end Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e f : Fin 4 → (x : M) → TangentSpace I x}

/-- The matrices of two frames in each other are inverse to each other. -/
theorem frameMatrix_mul_symm (he : IsLocalFrameOn I E ∞ e univ)
    (hf : IsLocalFrameOn I E ∞ f univ) (x : M) : frameMatrix he f x * frameMatrix hf e x = 1 := by
  have h1 : f = fun i y => ∑ j, (frameMatrix he f y * frameMatrix hf e y) i j • f j y := by
    funext i y
    conv_lhs => rw [← sum_frameMatrix_smul he f i y]
    simp only [Matrix.mul_apply, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.smul_sum, sum_frameMatrix_smul]
  have h2 := frameMatrix_eq hf (f := f) (x := x) fun i => congrFun (congrFun h1 i) x
  rw [← h2]
  refine frameMatrix_eq hf fun i => ?_
  simp [Matrix.one_apply]

/-- The frame `f` is equal to the frame `e` outside `K`, and the matrix of `f` in `e` differs from
one at most by `δ`, with its derivatives. -/
structure IsFrameNear (he : IsLocalFrameOn I E ∞ e univ) (f : Fin 4 → (x : M) → TangentSpace I x)
    (K : Set M) (δ : ℝ) : Prop where
  eq_of_notMem (i : Fin 4) {x : M} : x ∉ K → f i x = e i x
  isNearOne (x : M) : IsNearOne (frameMatrix he f x) δ
  abs_frameDeriv_le (k i j : Fin 4) (x : M) :
    |frameDeriv e k (fun y => frameMatrix he f y i j) x| ≤ δ

variable {he : IsLocalFrameOn I E ∞ e univ} {hf : IsLocalFrameOn I E ∞ f univ} {K : Set M} {δ : ℝ}

namespace IsFrameNear

variable (h : IsFrameNear he f K δ) {x : M}

include h

theorem frameMatrix_of_notMem (hx : x ∉ K) : frameMatrix he f x = 1 :=
  frameMatrix_eq he fun i => by simp [h.eq_of_notMem i hx, Matrix.one_apply]

/-- The inverse matrix. -/
theorem isNearOne_symm (hf : IsLocalFrameOn I E ∞ f univ) (hδ : δ ≤ 1 / 8) (x : M) :
    IsNearOne (frameMatrix hf e x) (2 * δ) :=
  (h.isNearOne x).inverse (frameMatrix_mul_symm hf he x) hδ

/-- **The structure functions of a frame close to `e`.** -/
theorem abs_structureFunction_sub_le [CompleteSpace E] (hf : IsLocalFrameOn I E ∞ f univ)
    (hδ : δ ≤ 1 / 8) {N : ℝ} (hN : ∀ i j k, |structureFunction he i j k x| ≤ N) (i j k : Fin 4) :
    |structureFunction hf i j k x - structureFunction he i j k x| ≤ 400 * (N + 1) * δ := by
  have h0 := (h.isNearOne x).nonneg
  refine (h.isNearOne x).abs_structure_sub_le (frameMatrix_mul_symm he hf x) hδ
    (D := fun i j n => frameDeriv f i (fun y => frameMatrix he f y j n) x) hN (fun i j n => ?_)
    (fun i j n => sum_structureFunction_mul_frameMatrix he hf i j n x) i j k
  rw [frameDeriv_eq_sum_frameMatrix_smul he f i]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans_eq
    (by simp; ring : ∑ _k : Fin 4, 5 / 4 * δ = 5 * δ))
  rw [smul_eq_mul, abs_mul]
  exact mul_le_mul (((h.isNearOne x).abs_apply_le i k).trans (by linarith))
    (h.abs_frameDeriv_le k j n x) (abs_nonneg _) (by norm_num)

section Volume

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]

omit h in
private theorem frameVolume_le_of_isNearOne (he : IsLocalFrameOn I E ∞ e univ)
    (hf : IsLocalFrameOn I E ∞ f univ) (h : ∀ x, IsNearOne (frameMatrix hf e x) δ)
    (hδ : δ ≤ 1 / 4) : frameVolume f ≤ ((64 : ℝ≥0) : ℝ≥0∞) • frameVolume e := by
  rw [ENNReal.coe_ofNat, frameVolume_eq_withDensity_frameRatio he hf, ← withDensity_const]
  refine withDensity_mono (ae_of_all _ fun x => ?_)
  have h1 : (frameMatrix he f x).det * (frameMatrix hf e x).det = 1 := by
    rw [← Matrix.det_mul, frameMatrix_mul_symm he hf, Matrix.det_one]
  have h2 : frameRatio he f x = |(frameMatrix hf e x).det| := by
    rw [frameRatio, inv_eq_iff_eq_inv, ← one_div, eq_div_iff, ← abs_mul, h1, abs_one]
    exact abs_ne_zero.2 fun h3 => by simp [h3] at h1
  have h3 := Matrix.det_le (A := frameMatrix hf e x) (abv := AbsoluteValue.abs) (x := 5 / 4)
    fun i j => ((h x).abs_apply_le i j).trans (by linarith)
  refine (ENNReal.ofReal_le_ofReal (h2.trans_le (h3.trans ?_))).trans_eq (ENNReal.ofReal_ofNat 64)
  norm_num [Nat.factorial]

/-- **The volume of a frame close to `e`.** -/
theorem frameVolume_le (hf : IsLocalFrameOn I E ∞ f univ) (hδ : δ ≤ 1 / 8) :
    frameVolume f ≤ ((64 : ℝ≥0) : ℝ≥0∞) • frameVolume e :=
  frameVolume_le_of_isNearOne he hf (h.isNearOne_symm hf hδ) (by linarith)

theorem frameVolume_ge (hf : IsLocalFrameOn I E ∞ f univ) (hδ : δ ≤ 1 / 8) :
    frameVolume e ≤ ((64 : ℝ≥0) : ℝ≥0∞) • frameVolume f :=
  frameVolume_le_of_isNearOne hf he h.isNearOne (by linarith)

theorem absolutelyContinuous (hf : IsLocalFrameOn I E ∞ f univ) (hδ : δ ≤ 1 / 8) :
    frameVolume f ≪ frameVolume e :=
  Measure.absolutelyContinuous_of_le_smul (h.frameVolume_le hf hδ)

end Volume

end IsFrameNear

/-- **The part of order zero of the deformation operator** depends on the structure functions and
the connection with a uniform constant. -/
theorem norm_deformationPotential_sub_le {A B : Fin 4 → M → ℍ[ℝ]} {N K : ℝ} {x : M}
    (hN : ∀ i j k, |structureFunction hf i j k x - structureFunction he i j k x| ≤ N)
    (hK : ∀ i, ‖B i x - A i x‖ ≤ K) :
    ‖deformationPotential hf B x - deformationPotential he A x‖ ≤ 64 * (N + K) := by
  have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN 0 0 0)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
  have hNa := mul_nonneg hN0 (norm_nonneg a)
  have hKa := mul_nonneg hK0 (norm_nonneg a)
  have hl : ∀ i j, ‖⁅B i x, a j⁆ - ⁅A i x, a j⁆‖ ≤ 2 * (K * ‖a‖) := fun i j => by
    have h1 : ⁅B i x, a j⁆ - ⁅A i x, a j⁆ = (B i x - A i x) * a j - a j * (B i x - A i x) := by
      simp only [Ring.lie_def]
      noncomm_ring
    have h2 : ‖B i x - A i x‖ * ‖a j‖ ≤ K * ‖a‖ :=
      mul_le_mul (hK i) (PiLp.norm_apply_le a j) (norm_nonneg _) hK0
    have h3 := norm_sub_le ((B i x - A i x) * a j) (a j * (B i x - A i x))
    rw [norm_mul, norm_mul, mul_comm ‖a j‖] at h3
    rw [h1]
    linarith
  have hs : ∀ i j, ‖∑ k, structureFunction hf i j k x • a k -
      ∑ k, structureFunction he i j k x • a k‖ ≤ 4 * (N * ‖a‖) := fun i j => by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le_of_le _ fun k _ => ?_).trans_eq (by simp : ∑ _ : Fin 4, N * ‖a‖ = _)
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hN i j k) (PiLp.norm_apply_le a k) (norm_nonneg _) hN0
  have hd : ∀ k, ‖frameDivergence hf k x • a k - frameDivergence he k x • a k‖ ≤
      4 * (N * ‖a‖) := fun k => by
    have h1 : |frameDivergence hf k x - frameDivergence he k x| ≤ 4 * N := by
      rw [frameDivergence, frameDivergence, ← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hN j k j).trans_eq
        (by simp))
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul h1 (PiLp.norm_apply_le a k) (norm_nonneg _) (by positivity)
  have hi : ∀ i, ‖deformationPotential hf B x a i - deformationPotential he A x a i‖ ≤
      16 * ((N + K) * ‖a‖) := fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [deformationPotential_apply_zero]
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le_of_le _ fun k _ => ?_).trans
        (b := ∑ _k : Fin 4, (4 * (N * ‖a‖) + 2 * (K * ‖a‖))) ?_
      · rw [add_sub_add_comm]
        exact norm_add_le_of_le (hd k) (hl k k)
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        linarith
    · have hF : ∀ j l, ‖(⁅B j x, a l⁆ - ⁅B l x, a j⁆ - ∑ k, structureFunction hf j l k x • a k) -
          (⁅A j x, a l⁆ - ⁅A l x, a j⁆ - ∑ k, structureFunction he j l k x • a k)‖ ≤
          2 * (K * ‖a‖) + 2 * (K * ‖a‖) + 4 * (N * ‖a‖) := fun j l => by
        rw [sub_sub_sub_comm, sub_sub_sub_comm ⁅B j x, a l⁆]
        exact norm_sub_le_of_le (norm_sub_le_of_le (hl j l) (hl l j)) (hs j l)
      simp only [deformationPotential_apply_succ, selfDual]
      rw [add_sub_add_comm]
      refine (norm_add_le_of_le (hF _ _) (hF _ _)).trans ?_
      linarith
  refine (norm_le_sum_norm _).trans ((Finset.sum_le_sum fun i _ => hi i).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end FurtherProofs.PropertyP

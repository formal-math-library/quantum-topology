/-
The Levi-Civita connection of a Riemannian manifold in its gauges.
-/
import Canon.Lemmas.Manifold.FrameComparison.StructureFunction
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OfFrames
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Volume

/-!
# The Levi-Civita connection in the gauges

A Riemannian manifold is given by an orthonormal frame which need not be continuous, and by gauges:
smooth orthonormal frames on open sets.  In each gauge the Levi-Civita connection is given by the
brackets of the fields of the frame.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricFrame.bracket`: the structure functions of a gauge.
* `FurtherProofs.InstantonKnot.MetricFrame.leviCivita`: the Levi-Civita connection in a gauge.
* `FurtherProofs.InstantonKnot.MetricFrame.change`: the rotation between two gauges.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.leviCivita_sub`: it has no torsion.
* `FurtherProofs.InstantonKnot.MetricFrame.leviCivita_change`: the change of gauge.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} (T : MetricFrame I M n) {x : M} {k l : T.Index}

/-- The structure functions of the frame of a gauge. -/
def bracket (k : T.Index) (i j m : Fin n) (x : M) : ℝ :=
  (T.isLocalFrameOn_gauge k).coeff m x (VectorField.mlieBracket I (T.gauge k i) (T.gauge k j) x)

/-- The function `g (∇_(e i) (e j), e m)` for the frame `e` of a gauge and the Levi-Civita
connection. -/
def leviCivita (k : T.Index) (i j m : Fin n) (x : M) : ℝ :=
  (T.bracket k i j m x - T.bracket k j m i x + T.bracket k m i j x) / 2

theorem bracket_swap (k : T.Index) (i j m : Fin n) (x : M) :
    T.bracket k i j m x = -T.bracket k j i m x := by
  rw [bracket, VectorField.mlieBracket_swap_apply, map_neg, bracket]

/-- The connection is metric. -/
theorem leviCivita_swap (k : T.Index) (i j m : Fin n) (x : M) :
    T.leviCivita k i j m x = -T.leviCivita k i m j x := by
  rw [leviCivita, leviCivita, T.bracket_swap k i m j, T.bracket_swap k m j i,
    T.bracket_swap k j i m]
  ring

/-- The connection has no torsion. -/
theorem leviCivita_sub (k : T.Index) (i j m : Fin n) (x : M) :
    T.leviCivita k i j m x - T.leviCivita k j i m x = T.bracket k i j m x := by
  rw [leviCivita, leviCivita, T.bracket_swap k j i m, T.bracket_swap k i m j,
    T.bracket_swap k m j i]
  ring

/-- The rotation to the gauge `k` from the gauge `l`. -/
def change (k l : T.Index) (x : M) : Matrix (Fin n) (Fin n) ℝ :=
  T.turn k x * (T.turn l x).transpose

theorem turn_mul_transpose (k : T.Index) (x : M) : T.turn k x * (T.turn k x).transpose = 1 :=
  (Matrix.mem_orthogonalGroup_iff _ _).1 (Matrix.mem_specialOrthogonalGroup_iff.1 (T.turn_mem k x)).1

theorem transpose_mul_turn (k : T.Index) (x : M) : (T.turn k x).transpose * T.turn k x = 1 :=
  (Matrix.mem_orthogonalGroup_iff' _ _).1 (Matrix.mem_specialOrthogonalGroup_iff.1 (T.turn_mem k x)).1

theorem change_mul_transpose (k l : T.Index) (x : M) :
    T.change k l x * (T.change k l x).transpose = 1 := by
  rw [change, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (T.turn l x).transpose, transpose_mul_turn, Matrix.one_mul,
    turn_mul_transpose]

theorem gauge_eq_sum_change (k l : T.Index) (i : Fin n) (x : M) :
    T.gauge k i x = ∑ j, T.change k l x i j • T.gauge l j x := by
  have h : T.turn k x = T.change k l x * T.turn l x := by
    rw [change, Matrix.mul_assoc, transpose_mul_turn, Matrix.mul_one]
  rw [gauge, h]
  simp only [Matrix.mul_apply, gauge, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

theorem change_eq_coeff (hl : x ∈ T.source l) (k : T.Index) (i j : Fin n) :
    T.change k l x i j = (T.isLocalFrameOn_gauge l).coeff j x (T.gauge k i x) := by
  rw [T.gauge_eq_sum_change k l, map_sum]
  simp [(T.isLocalFrameOn_gauge l).coeff_self hl]

/-- The rotation between two gauges is smooth. -/
theorem contMDiffAt_change (hk : x ∈ T.source k) (hl : x ∈ T.source l) (i j : Fin n) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun x => T.change k l x i j) x := by
  refine (contMDiffAt_coeff (T.isLocalFrameOn_gauge l) (T.isOpen_source l) hl
    ((T.isLocalFrameOn_gauge k).contMDiffAt (T.isOpen_source k) hk i) j).congr_of_eventuallyEq ?_
  filter_upwards [(T.isOpen_source l).mem_nhds hl] with y hy
  exact T.change_eq_coeff hy k i j

variable [CompleteSpace E]

/-- **The structure functions of two gauges.** -/
theorem bracket_change (hk : x ∈ T.source k) (hl : x ∈ T.source l) (i j m : Fin n) :
    ∑ p, T.bracket k i j p x * T.change k l x p m =
      ∑ a, ∑ b, T.change k l x i a * T.change k l x j b * T.bracket l a b m x +
        frameDeriv (T.gauge k) i (fun y => T.change k l y j m) x -
        frameDeriv (T.gauge k) j (fun y => T.change k l y i m) x := by
  have hA (a b) : MDifferentiableAt I 𝓘(ℝ) (fun y => T.change k l y a b) x :=
    (T.contMDiffAt_change hk hl a b).mdifferentiableAt (by simp)
  have hE (a) : MDifferentiableAt I I.tangent (fun y => (⟨y, T.gauge l a y⟩ : TangentBundle I M)) x :=
    ((T.isLocalFrameOn_gauge l).contMDiffAt (T.isOpen_source l) hl a).mdifferentiableAt (by simp)
  have hi (i : Fin n) : T.gauge k i = fun y => ∑ a, T.change k l y i a • T.gauge l a y :=
    funext fun y => T.gauge_eq_sum_change k l i y
  -- the bracket of the fields of one gauge in terms of the other
  have h1 : VectorField.mlieBracket I (T.gauge k i) (T.gauge k j) x =
      ∑ b, (mvfderiv I (fun y => T.change k l y j b) x (T.gauge k i x) • T.gauge l b x
        + T.change k l x j b • VectorField.mlieBracket I (T.gauge k i) (T.gauge l b) x) := by
    conv_lhs => rw [hi j]
    exact mlieBracket_sum_fun_smul_right Finset.univ (T.gauge k i)
      (g := fun b y => T.change k l y j b) (fun b => hA j b) hE
  have h2 (b : Fin n) : VectorField.mlieBracket I (T.gauge k i) (T.gauge l b) x =
      ∑ a, (-(mvfderiv I (fun y => T.change k l y i a) x (T.gauge l b x) • T.gauge l a x)
        + T.change k l x i a • VectorField.mlieBracket I (T.gauge l a) (T.gauge l b) x) := by
    conv_lhs => rw [hi i]
    exact mlieBracket_sum_fun_smul_left Finset.univ (T.gauge l b)
      (f := fun a y => T.change k l y i a) (fun a => hA i a) hE
  -- the left side is the coefficient of the bracket
  have hL : ∑ p, T.bracket k i j p x * T.change k l x p m = (T.isLocalFrameOn_gauge l).coeff m x
      (VectorField.mlieBracket I (T.gauge k i) (T.gauge k j) x) := by
    conv_rhs => rw [(T.isLocalFrameOn_gauge k).coeff_sum_eq
      (VectorField.mlieBracket I (T.gauge k i) (T.gauge k j)) hk]
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, smul_eq_mul, ← T.change_eq_coeff hl]
    rfl
  -- the derivative along `e j` as a combination of derivatives in the other gauge
  have hd : frameDeriv (T.gauge k) j (fun y => T.change k l y i m) x =
      ∑ b, T.change k l x j b * mvfderiv I (fun y => T.change k l y i m) x (T.gauge l b x) := by
    unfold frameDeriv
    conv_lhs => rw [T.gauge_eq_sum_change k l j x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul]
    rfl
  have hs := (T.isLocalFrameOn_gauge l).coeff_self hl
  rw [hL, h1, map_sum, hd]
  simp only [map_add, map_smul, smul_eq_mul, h2, map_sum, map_neg, hs]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_neg_distrib, Finset.mul_sum, mul_add, mul_neg]
  have hc : ∑ b, ∑ a, T.change k l x j b * (T.change k l x i a *
        (T.isLocalFrameOn_gauge l).coeff m x
          (VectorField.mlieBracket I (T.gauge l a) (T.gauge l b) x)) =
      ∑ a, ∑ b, T.change k l x i a * T.change k l x j b * T.bracket l a b m x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [bracket]
    ring
  rw [hc]
  have hf : mvfderiv I (fun y => T.change k l y j m) x (T.gauge k i x) =
      frameDeriv (T.gauge k) i (fun y => T.change k l y j m) x := rfl
  rw [hf]
  ring

/-- A metric connection is determined by its torsion. -/
private theorem eq_of_sub_eq {G G' : Fin n → Fin n → Fin n → ℝ} (h : ∀ i j m, G i j m = -G i m j)
    (h' : ∀ i j m, G' i j m = -G' i m j) (ht : ∀ i j m, G i j m - G j i m = G' i j m - G' j i m)
    (i j m : Fin n) : G i j m = G' i j m := by
  linarith [h i j m, h j i m, h m i j, h' i j m, h' j i m, h' m i j, ht i j m, ht j m i, ht m i j]

omit [CompleteSpace E] in
/-- The derivative of a rotation. -/
private theorem sum_change_mul_frameDeriv (hk : x ∈ T.source k) (hl : x ∈ T.source l)
    (e : Fin n → (x : M) → TangentSpace I x) (i j p : Fin n) :
    ∑ m, (T.change k l x j m * frameDeriv e i (fun y => T.change k l y p m) x +
      frameDeriv e i (fun y => T.change k l y j m) x * T.change k l x p m) = 0 := by
  have hd (a b) : MDifferentiableAt I 𝓘(ℝ) (fun y => T.change k l y a b) x :=
    (T.contMDiffAt_change hk hl a b).mdifferentiableAt (by simp)
  have h0 (y : M) : ∑ m, T.change k l y j m • T.change k l y p m =
      (1 : Matrix (Fin n) (Fin n) ℝ) j p := by
    rw [← T.change_mul_transpose k l y]
    rfl
  have h1 : frameDeriv e i (fun y => ∑ m, T.change k l y j m • T.change k l y p m) x = 0 := by
    simp only [h0]
    exact frameDeriv_fun_const e i _ x
  rw [← h1]
  refine ((frameDeriv_finsetSum e i Finset.univ fun m _ => (hd j m).smul (hd p m)).trans ?_).symm
  exact Finset.sum_congr rfl fun m _ => frameDeriv_fun_smul e i (hd j m) (hd p m)

/-- Rows and columns of a rotation are orthonormal. -/
private theorem sum_mul_sum_mul {A : Matrix (Fin n) (Fin n) ℝ} (hA : A * A.transpose = 1)
    (v : Fin n → ℝ) (p : Fin n) : ∑ m, (∑ q, v q * A q m) * A p m = v p := by
  have h : ((A * A.transpose).vecMul v) p = v p := by rw [hA, Matrix.vecMul_one]
  rw [← Matrix.vecMul_vecMul] at h
  exact h

/-- **The Levi-Civita connection in two gauges.** -/
theorem leviCivita_change (hk : x ∈ T.source k) (hl : x ∈ T.source l) (i j m : Fin n) :
    ∑ p, T.leviCivita k i j p x * T.change k l x p m =
      ∑ a, ∑ b, T.change k l x i a * T.change k l x j b * T.leviCivita l a b m x +
        frameDeriv (T.gauge k) i (fun y => T.change k l y j m) x := by
  set A := T.change k l x with hA
  set R : Fin n → Fin n → Fin n → ℝ := fun i j m =>
    ∑ a, ∑ b, A i a * A j b * T.leviCivita l a b m x +
      frameDeriv (T.gauge k) i (fun y => T.change k l y j m) x with hR
  have hAA : A * A.transpose = 1 := T.change_mul_transpose k l x
  have hA' : A.transpose * A.transpose.transpose = 1 := mul_eq_one_comm.1 hAA
  have hG : ∀ i j p, T.leviCivita k i j p x = ∑ m, R i j m * A p m := by
    refine eq_of_sub_eq (fun i j p => T.leviCivita_swap k i j p x) (fun i j p => ?_)
      fun i j p => ?_
    · have h1 (j p : Fin n) : ∑ m, (∑ a, ∑ b, A i a * A j b * T.leviCivita l a b m x) * A p m =
          ∑ a, A i a * ∑ b, ∑ m, A j b * A p m * T.leviCivita l a b m x := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun m _ => ?_
        ring
      have h2 (a : Fin n) : ∑ b, ∑ m, A j b * A p m * T.leviCivita l a b m x =
          -∑ b, ∑ m, A p b * A j m * T.leviCivita l a b m x := by
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [T.leviCivita_swap]
        ring
      have h3 := T.sum_change_mul_frameDeriv hk hl (T.gauge k) i j p
      simp only [hR, add_mul, Finset.sum_add_distrib] at h3 ⊢
      rw [h1, h1, Finset.sum_congr rfl fun a _ => by rw [h2 a, mul_neg], Finset.sum_neg_distrib]
      have h4 : ∑ m, A j m * frameDeriv (T.gauge k) i (fun y => T.change k l y p m) x =
        ∑ m, frameDeriv (T.gauge k) i (fun y => T.change k l y p m) x * A j m :=
          Finset.sum_congr rfl fun m _ => mul_comm _ _
      rw [h4] at h3
      linarith
    · rw [leviCivita_sub, ← Finset.sum_sub_distrib, ← sum_mul_sum_mul hAA
        (fun q => T.bracket k i j q x) p]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [T.bracket_change hk hl, ← sub_mul]
      congr 1
      have h5 : ∑ a, ∑ b, A j a * A i b * T.leviCivita l a b m x =
          ∑ a, ∑ b, A i a * A j b * T.leviCivita l b a m x := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      simp only [hR, h5, ← T.leviCivita_sub l, mul_sub, Finset.sum_sub_distrib]
      ring
  simp only [hG]
  exact sum_mul_sum_mul hA' (R i j) m

/-- The structure functions are smooth. -/
theorem contMDiffAt_bracket (hk : x ∈ T.source k) (i j m : Fin n) :
    ContMDiffAt I 𝓘(ℝ) ∞ (T.bracket k i j m) x := by
  have h2 : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le h2
  have h3 : (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) = ∞ := rfl
  have : IsManifold I (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) M := by
    rw [h3]
    infer_instance
  have h (i) := (T.isLocalFrameOn_gauge k).contMDiffAt (T.isOpen_source k) hk i
  exact contMDiffAt_coeff (T.isLocalFrameOn_gauge k) (T.isOpen_source k) hk
    (ContMDiffAt.mlieBracket_vectorField (m := ⊤) (n := ⊤) (h i) (h j) (by simp)) m

theorem contMDiffAt_leviCivita (hk : x ∈ T.source k) (i j m : Fin n) :
    ContMDiffAt I 𝓘(ℝ) ∞ (T.leviCivita k i j m) x :=
  (((T.contMDiffAt_bracket hk i j m).sub (T.contMDiffAt_bracket hk j m i)).add
    (T.contMDiffAt_bracket hk m i j)).div_const 2

end FurtherProofs.InstantonKnot.MetricFrame

/-
The bundle of the values of the deformation operator.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Tensor
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.TurnedDeformation
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The values of the deformation operator

On a four-manifold the operator `(d*, d⁺)` carries one-forms with values in a bundle to pairs of a
section and a self-dual two-form with values in this bundle.  These pairs are the sections of a
metric bundle, and the symbol of the operator is parallel.

## Main definitions

* `FurtherProofs.InstantonKnot.valueSymbol`: the symbol of the operator.
* `FurtherProofs.InstantonKnot.MetricBundle.values`: the bundle of the pairs.

## Main results

* `FurtherProofs.InstantonKnot.isDiracSymbol_valueSymbol`: the symbol is of Dirac type.
* `FurtherProofs.InstantonKnot.MetricBundle.values_turn_valueSymbol`,
  `FurtherProofs.InstantonKnot.MetricBundle.values_form_valueSymbol`: the symbol is parallel.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The matrix of the symbol of the operator `(d*, d⁺)` at the covector dual to the `k`-th field of
a frame: the contraction and the self-dual part of the exterior product with it. -/
def symbolMatrix : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![1, !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0],
    !![0, 0, 1, 0; 0, 0, 0, 1; -1, 0, 0, 0; 0, -1, 0, 0],
    !![0, 0, 0, 1; 0, 0, -1, 0; 0, 1, 0, 0; -1, 0, 0, 0]]

theorem symbolMatrix_mul_transpose (k : Fin 4) :
    symbolMatrix k * (symbolMatrix k).transpose = 1 := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [symbolMatrix, Matrix.mul_apply, Fin.sum_univ_four]

theorem deformationSymbol_apply (k : Fin 4) (a : PropertyP.FormSpace) (i : Fin 4) :
    PropertyP.deformationSymbol k a i = ∑ m, symbolMatrix k i m • a m := by
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [PropertyP.deformationSymbol_apply_zero]
    fin_cases k <;> simp [symbolMatrix, Fin.sum_univ_four]
  · rw [PropertyP.deformationSymbol_apply_succ]
    fin_cases k <;> fin_cases i <;>
      simp [symbolMatrix, Fin.sum_univ_four, PropertyP.selfDual]

/-- **The symbol in a turned frame.** -/
theorem valueTurn_mul_symbolMatrix {R : Matrix (Fin 4) (Fin 4) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (l : Fin 4) :
    PropertyP.valueTurn R * symbolMatrix l = ∑ k, R k l • (symbolMatrix k * R) := by
  ext i m
  have h := congrArg (fun b : PropertyP.FormSpace => b i)
    (PropertyP.formTurn_deformationSymbol hR l (WithLp.toLp 2 (Pi.single m 1)))
  refine smul_left_injective ℝ (one_ne_zero (α := ℍ[ℝ])) ?_
  simpa [PropertyP.formTurn_apply, deformationSymbol_apply, Pi.single_apply, Matrix.mul_apply,
    Matrix.sum_apply, Finset.sum_smul, mul_smul, Finset.smul_sum] using h

/-- The derivative of `PropertyP.valueTurn`. -/
def valueForm (c : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  c - ∑ m, c 0 m • symbolMatrix m

theorem valueForm_mul_symbolMatrix {c : Matrix (Fin 4) (Fin 4) ℝ} (hc : ∀ i j, c i j = -c j i)
    (l : Fin 4) : valueForm c * symbolMatrix l =
      symbolMatrix l * c - ∑ m, c l m • symbolMatrix m := by
  have h0 (i) : c i i = 0 := by linarith [hc i i]
  have h1 := hc 1 0
  have h2 := hc 2 0
  have h3 := hc 3 0
  have h4 := hc 2 1
  have h5 := hc 3 1
  have h6 := hc 3 2
  ext i j
  simp only [valueForm, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  fin_cases l <;> fin_cases i <;> fin_cases j <;>
    simp [symbolMatrix, h0, h1, h2, h3, h4, h5, h6] <;> ring

theorem valueForm_swap {c : Matrix (Fin 4) (Fin 4) ℝ} (hc : ∀ i j, c i j = -c j i) (i j : Fin 4) :
    valueForm c i j = -valueForm c j i := by
  have h0 : c 0 0 = 0 := self_eq_neg.1 (hc 0 0)
  simp only [valueForm, Matrix.sub_apply, Fin.sum_univ_four, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, hc i j, h0]
  fin_cases i <;> fin_cases j <;> simp [symbolMatrix] <;> ring

section Turn

variable {R S : Matrix (Fin 4) (Fin 4) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
  (hS : S ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)

include hR in
theorem valueTurn_eq_sum : PropertyP.valueTurn R = ∑ k, R k 0 • (symbolMatrix k * R) := by
  simpa [symbolMatrix] using valueTurn_mul_symbolMatrix hR 0

include hR hS in
theorem valueTurn_mul : PropertyP.valueTurn (R * S) =
    PropertyP.valueTurn R * PropertyP.valueTurn S := by
  rw [valueTurn_eq_sum (mul_mem hR hS), valueTurn_eq_sum hS, Finset.mul_sum]
  simp only [Matrix.mul_smul, ← Matrix.mul_assoc, valueTurn_mul_symbolMatrix hR, Finset.sum_mul,
    Matrix.smul_mul, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

include hR in
theorem valueTurn_mul_transpose :
    PropertyP.valueTurn R * (PropertyP.valueTurn R).transpose = 1 := by
  rw [mul_eq_one_comm]
  ext i j
  let f : PropertyP.FormSpace →ₗᵢ[ℝ] PropertyP.FormSpace :=
    ⟨(PropertyP.formTurn (PropertyP.valueTurn R)).toLinearMap, PropertyP.norm_formTurn_valueTurn hR⟩
  have h : ⟪PropertyP.formTurn (PropertyP.valueTurn R) (WithLp.toLp 2 (Pi.single i 1)),
      PropertyP.formTurn (PropertyP.valueTurn R) (WithLp.toLp 2 (Pi.single j 1))⟫ =
      ⟪(WithLp.toLp 2 (Pi.single i 1) : PropertyP.FormSpace), WithLp.toLp 2 (Pi.single j 1)⟫ :=
    f.inner_map_map _ _
  have h' (a : Fin 4) : ⟪(if a = i then 1 else 0 : ℍ[ℝ]), if a = j then 1 else 0⟫ =
      if a = i then if a = j then 1 else 0 else 0 := by
    split_ifs <;> simp
  simp only [PiLp.inner_apply] at h
  simpa [PropertyP.formTurn_apply, Pi.single_apply, Matrix.mul_apply, Matrix.one_apply,
    real_inner_smul_left, real_inner_smul_right, h', mul_comm] using h

/-- **The law of the change of gauge** for the connections on the values. -/
theorem valueForm_mul_valueTurn {c c' D : Matrix (Fin 4) (Fin 4) ℝ} (hc : ∀ i j, c i j = -c j i)
    (hc' : ∀ i j, c' i j = -c' j i) (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hD : c * R = R * c' + D) : valueForm c * PropertyP.valueTurn R =
      PropertyP.valueTurn R * valueForm c' +
        ∑ q, (D q 0 • (symbolMatrix q * R) + R q 0 • (symbolMatrix q * D)) := by
  have h1 : valueForm c * PropertyP.valueTurn R =
      ∑ q, R q 0 • (symbolMatrix q * (c * R)) + ∑ m, (c * R) m 0 • (symbolMatrix m * R) := by
    have h (m : Fin 4) : (c * R) m 0 = -∑ q, R q 0 * c q m := by
      rw [Matrix.mul_apply, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun q _ => by rw [hc m q, neg_mul, mul_comm]
    rw [valueTurn_eq_sum hR, Finset.mul_sum]
    simp only [Matrix.mul_smul, ← Matrix.mul_assoc, valueForm_mul_symbolMatrix hc, Matrix.sub_mul,
      Finset.sum_mul, smul_sub, Finset.sum_sub_distrib, Matrix.smul_mul, Finset.smul_sum, smul_smul,
      h, neg_smul, Finset.sum_neg_distrib, Finset.sum_smul]
    rw [sub_eq_add_neg, Finset.sum_comm]
  have h2 : PropertyP.valueTurn R * valueForm c' =
      ∑ q, R q 0 • (symbolMatrix q * (R * c')) + ∑ q, (R * c') q 0 • (symbolMatrix q * R) := by
    have h (q : Fin 4) : (R * c') q 0 = -∑ m, c' 0 m * R q m := by
      rw [Matrix.mul_apply, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun m _ => by rw [hc' m 0, mul_neg, mul_comm]
    rw [valueForm, Matrix.mul_sub, Finset.mul_sum]
    simp only [Matrix.mul_smul, valueTurn_mul_symbolMatrix hR, h, neg_smul, Finset.sum_neg_distrib,
      Finset.sum_smul, sub_eq_add_neg, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm, valueTurn_eq_sum hR, Finset.sum_mul]
    simp only [Matrix.smul_mul, Matrix.mul_assoc]
  rw [h1, h2, hD]
  simp only [Matrix.mul_add, Matrix.add_apply, add_smul, smul_add, Finset.sum_add_distrib]
  abel

end Turn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {x : M} {k l : T.Index}

omit [CompleteSpace E] in
theorem MetricFrame.change_mem {n : ℕ} (T : MetricFrame I M n) (k l : T.Index) (x : M) :
    T.change k l x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  have h := Matrix.mem_specialOrthogonalGroup_iff.1 (T.turn_mem l x)
  exact mul_mem (T.turn_mem k x) (Matrix.mem_specialOrthogonalGroup_iff.2
    ⟨Unitary.star_mem h.1, (Matrix.det_transpose _).trans h.2⟩)

omit [CompleteSpace E] in
private theorem valueTurn_turn (T : MetricFrame I M 4) (k l : T.Index) (x : M) :
    PropertyP.valueTurn (T.turn k x) * (PropertyP.valueTurn (T.turn l x)).transpose =
      PropertyP.valueTurn (T.change k l x) := by
  have h : T.turn k x = T.change k l x * T.turn l x := by
    rw [MetricFrame.change, Matrix.mul_assoc, T.transpose_mul_turn, Matrix.mul_one]
  rw [h, valueTurn_mul (T.change_mem k l x) (T.turn_mem l x), Matrix.mul_assoc,
    valueTurn_mul_transpose (T.turn_mem l x), Matrix.mul_one]

omit [CompleteSpace E] in
private theorem valueTurn_change_apply (T : MetricFrame I M 4) (k l : T.Index) (x : M)
    (a b : Fin 4) : PropertyP.valueTurn (T.change k l x) a b =
      ∑ q, T.change k l x q 0 * ∑ j, symbolMatrix q a j * T.change k l x j b := by
  rw [valueTurn_eq_sum (T.change_mem k l x)]
  simp [Matrix.sum_apply, Matrix.mul_apply]

/-- Pairs of a function and a self-dual two-form. -/
def MetricFrame.values (T : MetricFrame I M 4) : MatrixBundle T 4 where
  turn k x := PropertyP.valueTurn (T.turn k x)
  turn_mul_transpose k x := valueTurn_mul_transpose (T.turn_mem k x)
  measurable_turn k a b := by
    borelize M
    simp only [valueTurn_eq_sum (T.turn_mem k _), Matrix.sum_apply, Matrix.smul_apply,
      Matrix.mul_apply, smul_eq_mul]
    exact Finset.measurable_sum _ fun q _ => (T.measurable_turn k q 0).mul
      (Finset.measurable_sum _ fun j _ => (T.measurable_turn k j b).const_mul _)
  contMDiffOn_turn k l a b x hx := by
    simp only [valueTurn_turn, valueTurn_change_apply]
    exact (contMDiffAt_finsetSum fun q _ => (T.contMDiffAt_change hx.1 hx.2 q 0).mul
      (contMDiffAt_finsetSum fun j _ => contMDiffAt_const.mul
        (T.contMDiffAt_change hx.1 hx.2 j b))).contMDiffWithinAt
  form k i x := valueForm (T.connection k i x)
  form_swap k i x a b := valueForm_swap (fun i' j => T.connection_swap k i i' j x) a b
  contMDiffOn_form k i a b x hx := by
    have h (y : M) : ∑ j, T.turn k y i j * valueForm (T.connection k j y) a b =
        T.leviCivita k i a b y - ∑ m, T.leviCivita k i 0 m y * symbolMatrix m a b := by
      simp only [← T.sum_turn_mul_connection, valueForm, Matrix.sub_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum,
        Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    simp only [h]
    exact ((T.contMDiffAt_leviCivita hx i a b).sub (contMDiffAt_finsetSum fun m _ =>
      (T.contMDiffAt_leviCivita hx i 0 m).mul contMDiffAt_const)).contMDiffWithinAt
  form_mul k l i x a b hk hl := by
    simp only [valueTurn_turn]
    have hD := valueForm_mul_valueTurn (fun i' j => T.connection_swap k i i' j x)
      (fun i' j => T.connection_swap l i i' j x) (T.change_mem k l x)
      (D := Matrix.of fun j m => frameDeriv T.frame i (fun y => T.change k l y j m) x) (by
        ext j m
        exact T.connection_change hk hl i j m)
    rw [hD, Matrix.add_apply]
    refine congrArg _ ?_
    have hA (a b) := T.contMDiffAt_change hk hl a b
    have hA' (a b) : MDifferentiableAt I 𝓘(ℝ) (fun y => T.change k l y a b) x :=
      (hA a b).mdifferentiableAt (by simp)
    have hS (q) : ContMDiffAt I 𝓘(ℝ) ∞ (fun y => ∑ j, symbolMatrix q a j * T.change k l y j b) x :=
      contMDiffAt_finsetSum fun j _ => contMDiffAt_const.mul (hA j b)
    have hm (q j) : MDifferentiableAt I 𝓘(ℝ) (fun y => symbolMatrix q a j * T.change k l y j b) x :=
      (contMDiffAt_const.mul (hA j b)).mdifferentiableAt (by simp)
    have hp (q) : MDifferentiableAt I 𝓘(ℝ) (fun y => T.change k l y q 0 *
        ∑ j, symbolMatrix q a j * T.change k l y j b) x :=
      ((hA q 0).mul (hS q)).mdifferentiableAt (by simp)
    simp only [valueTurn_change_apply]
    rw [frameDeriv_finsetSum T.frame i Finset.univ fun q _ => hp q, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [frameDeriv_fun_mul T.frame i (hA' q 0) ((hS q).mdifferentiableAt (by simp)),
      frameDeriv_finsetSum T.frame i Finset.univ fun j _ => hm q j]
    simp only [frameDeriv_fun_mul T.frame i mdifferentiableAt_const (hA' _ b), frameDeriv_fun_const,
      zero_mul, add_zero, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul,
      Matrix.of_apply]
    exact add_comm _ _

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable (V) in
/-- The symbol of the operator `(d*, d⁺)` on the values of one-forms. -/
def valueSymbol (k : Fin 4) :
    (PiLp 2 fun _ : Fin 4 => V) →L[ℝ] PiLp 2 fun _ : Fin 4 => V :=
  ((rotateForm (V := V) (symbolMatrix k)
    (symbolMatrix_mul_transpose k)).toContinuousLinearEquiv : _ →L[ℝ] _)

theorem valueSymbol_apply (k : Fin 4) (a : PiLp 2 fun _ : Fin 4 => V) (i : Fin 4) :
    valueSymbol V k a i = ∑ j, symbolMatrix k i j • a j := rfl

theorem valueSymbol_quaternion (k : Fin 4) :
    valueSymbol ℍ[ℝ] k = PropertyP.deformationSymbol k := by
  ext a i : 2
  exact (deformationSymbol_apply k a i).symm

/-- **The symbol is of Dirac type.** -/
theorem isDiracSymbol_valueSymbol : PropertyP.IsDiracSymbol (valueSymbol V) where
  inner_add_inner k l p q := by
    simp only [PiLp.inner_apply, Fin.sum_univ_four, valueSymbol_apply]
    fin_cases k <;> fin_cases l <;> simp [symbolMatrix] <;> ring
  surjective k := (rotateForm (V := V) (symbolMatrix k) (symbolMatrix_mul_transpose k)).surjective

namespace MetricBundle

variable [FiniteDimensional ℝ V] (F : MetricBundle T V)

/-- The bundle of the pairs of a section and a self-dual two-form with values in `F`. -/
def values : MetricBundle T (PiLp 2 fun _ : Fin 4 => V) := F.tensor T.values

theorem values_turn_apply (k : T.Index) (x : M) (a : PiLp 2 fun _ : Fin 4 => V) (i : Fin 4) :
    F.values.turn k x a i = ∑ j, PropertyP.valueTurn (T.turn k x) i j • F.turn k x (a j) := rfl

theorem values_form_apply (k : T.Index) (i : Fin 4) (x : M) (a : PiLp 2 fun _ : Fin 4 => V)
    (j : Fin 4) : F.values.form k i x a j =
      F.form k i x (a j) - ∑ m, valueForm (T.connection k i x) j m • a m := rfl

/-- **The symbol turns with the gauges.** -/
theorem values_turn_valueSymbol (k : T.Index) (x : M) (j : Fin 4)
    (p : PiLp 2 fun _ : Fin 4 => V) : F.values.turn k x (valueSymbol V j p) =
      ∑ i, T.turn k x i j • valueSymbol V i (F.forms.turn k x p) := by
  ext a : 1
  have h1 (b : Fin 4) : F.turn k x (valueSymbol V j p b) =
      ∑ c, symbolMatrix j b c • F.turn k x (p c) := by
    rw [valueSymbol_apply, map_sum]
    exact Finset.sum_congr rfl fun c _ => map_smul _ _ _
  have h2 := sum_smul_sum_smul (PropertyP.valueTurn (T.turn k x)) (symbolMatrix j)
    (fun c => F.turn k x (p c)) a
  have h3 (i : Fin 4) := sum_smul_sum_smul (symbolMatrix i) (T.turn k x)
    (fun c => F.turn k x (p c)) a
  rw [values_turn_apply, WithLp.ofLp_sum, Finset.sum_apply]
  refine (Finset.sum_congr rfl fun b _ => congrArg _ (h1 b)).trans (h2.trans ?_)
  simp only [PiLp.smul_apply, valueSymbol_apply, forms_turn_apply, h3]
  simp only [valueTurn_mul_symbolMatrix (T.turn_mem k x), Matrix.sum_apply, Matrix.smul_apply,
    Finset.sum_smul, Finset.smul_sum, smul_eq_mul, mul_smul]
  exact Finset.sum_comm

/-- **The symbol is parallel.** -/
theorem values_form_valueSymbol (k : T.Index) (i : Fin 4) (x : M) (j : Fin 4)
    (p : PiLp 2 fun _ : Fin 4 => V) : F.values.form k i x (valueSymbol V j p) =
      valueSymbol V j (F.forms.form k i x p) +
        ∑ m, T.connection k i x j m • valueSymbol V m p := by
  ext a : 1
  have h1 : F.form k i x (valueSymbol V j p a) =
      ∑ c, symbolMatrix j a c • F.form k i x (p c) := by
    rw [valueSymbol_apply, map_sum]
    exact Finset.sum_congr rfl fun c _ => map_smul _ _ _
  have h2 := sum_smul_sum_smul (valueForm (T.connection k i x)) (symbolMatrix j) p a
  have h3 := sum_smul_sum_smul (symbolMatrix j) (T.connection k i x) p a
  rw [values_form_apply, h1, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [PiLp.smul_apply, valueSymbol_apply, forms_form_apply, smul_sub,
    Finset.sum_sub_distrib, h3, h2]
  simp only [valueForm_mul_symbolMatrix fun i' j => T.connection_swap k i i' j x, Matrix.sub_apply,
    sub_smul, Matrix.sum_apply, Matrix.smul_apply, Finset.sum_smul, Finset.smul_sum, smul_eq_mul,
    mul_smul, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  abel

/-- The first component of a pair is a section of the bundle. -/
theorem isParallel_values_proj : IsParallel F.values F (PiLp.projₗ 2 (fun _ : Fin 4 => V) 0) where
  turn {k x} _ p := by
    show F.turn k x (p 0) = F.values.turn k x p 0
    simp [values_turn_apply, PropertyP.valueTurn, Pi.single_apply]
  form {k x} _ i p := by
    show F.form k i x (p 0) = F.values.form k i x p 0
    have h (m : Fin 4) : valueForm (T.connection k i x) 0 m = 0 := by
      simp only [valueForm, Matrix.sub_apply, Fin.sum_univ_four, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]
      fin_cases m <;> simp [symbolMatrix]
    simp [values_form_apply, h]

end MetricBundle

end FurtherProofs.InstantonKnot

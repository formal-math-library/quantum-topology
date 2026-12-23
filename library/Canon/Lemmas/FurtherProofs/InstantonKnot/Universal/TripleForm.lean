/-
The antisymmetric fields which belong to one-forms on a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SliceForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.DualForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.Trivector

/-!
# One-forms as trivector fields

On an oriented Riemannian four-manifold a one-form is the same as an antisymmetric field with three
indices, the determinant with three vectors of the frame.  The field has no divergence if the form
is closed.

## Main definition

* `FurtherProofs.InstantonKnot.tripleForm`: the field of a form, at a point.

## Main results

* `FurtherProofs.InstantonKnot.sum_tripleForm_zero_mul`: on a cylinder the part in the direction
  of the line is the antisymmetric field with two indices of the form on the slices.
* `FurtherProofs.InstantonKnot.isParallel_tripleForm`: the map is parallel.
* `FurtherProofs.InstantonKnot.isTrivector_smul_tripleForm`,
  `FurtherProofs.InstantonKnot.divergence_smul_tripleForm`: the field of a closed form, cut off,
  and its divergence.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The determinant of four vectors. -/
private def box (u v w a : Fin 4 → ℝ) : ℝ := Matrix.det (Matrix.of ![u, v, w, a])

private theorem box_eq (u v w a : Fin 4 → ℝ) : box u v w a =
    u 0 * (v 1 * (w 2 * a 3 - w 3 * a 2) - v 2 * (w 1 * a 3 - w 3 * a 1) +
        v 3 * (w 1 * a 2 - w 2 * a 1)) -
      u 1 * (v 0 * (w 2 * a 3 - w 3 * a 2) - v 2 * (w 0 * a 3 - w 3 * a 0) +
        v 3 * (w 0 * a 2 - w 2 * a 0)) +
      u 2 * (v 0 * (w 1 * a 3 - w 3 * a 1) - v 1 * (w 0 * a 3 - w 3 * a 0) +
        v 3 * (w 0 * a 1 - w 1 * a 0)) -
      u 3 * (v 0 * (w 1 * a 2 - w 2 * a 1) - v 1 * (w 0 * a 2 - w 2 * a 0) +
        v 2 * (w 0 * a 1 - w 1 * a 0)) := by
  rw [box, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]
  ring

/-- The antisymmetric form with three indices which belongs to a one-form in dimension four. -/
def tripleForm : (PiLp 2 fun _ : Fin 4 => ℝ) →ₗ[ℝ]
    PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ where
  toFun a := WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => WithLp.toLp 2 fun k =>
    box (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) a
  map_add' a b := by
    ext i j k
    simp only [PiLp.add_apply, box_eq]
    ring
  map_smul' c a := by
    ext i j k
    simp only [PiLp.smul_apply, box_eq, smul_eq_mul, RingHom.id_apply]
    ring

private theorem tripleForm_apply (a : PiLp 2 fun _ : Fin 4 => ℝ) (i j k : Fin 4) :
    tripleForm a i j k = box (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) a := rfl

theorem tripleForm_swap_left (a : PiLp 2 fun _ : Fin 4 => ℝ) (i j k : Fin 4) :
    tripleForm a j i k = -tripleForm a i j k := by
  simp only [tripleForm_apply, box_eq]
  ring

theorem tripleForm_swap_right (a : PiLp 2 fun _ : Fin 4 => ℝ) (i j k : Fin 4) :
    tripleForm a i k j = -tripleForm a i j k := by
  simp only [tripleForm_apply, box_eq]
  ring

/-- The part in the direction of the line on a cylinder. -/
theorem sum_tripleForm_zero_mul (a : PiLp 2 fun _ : Fin 4 => ℝ) (c : Fin 4 → Fin 4 → ℝ) :
    ∑ i, ∑ j, tripleForm a 0 i j * c i j =
      ∑ i : Fin 3, ∑ j : Fin 3, dualForm (tailForm 3 ℝ a) i j * c i.succ j.succ := by
  have h (i j : Fin 3) : tripleForm a 0 i.succ j.succ = dualForm (tailForm 3 ℝ a) i j := by
    rw [tripleForm_apply, box_eq, dualForm_apply]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three]
  have h1 (j : Fin 4) : tripleForm a 0 0 j = 0 := self_eq_neg.1 (tripleForm_swap_left a 0 0 j)
  have h2 (j : Fin 4) : tripleForm a 0 j 0 = 0 := by rw [tripleForm_swap_right, h1, neg_zero]
  simp only [Fin.sum_univ_succ (n := 3), h, h1, h2, zero_mul, Finset.sum_const_zero, zero_add]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}

private theorem sum_mul_left (u v w a : Fin 4 → ℝ) :
    ∑ i, u i * box (Pi.single i 1) v w a = box u v w a := by
  simp only [box_eq, Fin.sum_univ_four]
  simp
  ring

private theorem sum_mul_middle (u v w a : Fin 4 → ℝ) :
    ∑ i, v i * box u (Pi.single i 1) w a = box u v w a := by
  simp only [box_eq, Fin.sum_univ_four]
  simp
  ring

private theorem sum_mul_right (u v w a : Fin 4 → ℝ) :
    ∑ i, w i * box u v (Pi.single i 1) a = box u v w a := by
  simp only [box_eq, Fin.sum_univ_four]
  simp
  ring

/-- Rotations preserve the determinant. -/
private theorem box_rotate {R : Matrix (Fin 4) (Fin 4) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (i j k : Fin 4) (a : Fin 4 → ℝ) :
    box (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) (fun l => ∑ m, R l m * a m) =
      box (R i) (R j) (R k) a := by
  have h := Matrix.mem_specialOrthogonalGroup_iff.1 hR
  have h1 : R.transpose * R = 1 := mul_eq_one_comm.1 ((Matrix.mem_orthogonalGroup_iff _ ℝ).1 h.1)
  have h2 : Matrix.of ![R i, R j, R k, a] = Matrix.of ![Pi.single i 1, Pi.single j 1,
      Pi.single k 1, R.mulVec a] * R := by
    have h3 : Matrix.vecMul (R.mulVec a) R = a := by
      rw [← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, h1, Matrix.vecMul_one]
    refine funext fun p => ?_
    rw [Matrix.mul_apply_eq_vecMul]
    fin_cases p
    · exact (Matrix.single_one_vecMul i R).symm
    · exact (Matrix.single_one_vecMul j R).symm
    · exact (Matrix.single_one_vecMul k R).symm
    · exact h3.symm
  rw [box, box, h2, Matrix.det_mul, h.2, mul_one]
  rfl

/-- The derivative of the determinant along a skew matrix. -/
private theorem box_skew {G : Matrix (Fin 4) (Fin 4) ℝ} (hG : ∀ i j, G i j = -G j i)
    (i j k : Fin 4) (a : Fin 4 → ℝ) :
    box (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) (fun l => ∑ m, G l m * a m) =
      box (G i) (Pi.single j 1) (Pi.single k 1) a + box (Pi.single i 1) (G j) (Pi.single k 1) a +
        box (Pi.single i 1) (Pi.single j 1) (G k) a := by
  have h (u v w : Fin 4 → ℝ) : box u v w (fun l => ∑ m, G l m * a m) =
      box (Matrix.vecMul u G) v w a + box u (Matrix.vecMul v G) w a +
        box u v (Matrix.vecMul w G) a := by
    have h0 (i : Fin 4) : G i i = 0 := by linarith [hG i i]
    simp only [box_eq, Matrix.vecMul, dotProduct, Fin.sum_univ_four, h0, hG 1 0, hG 2 0, hG 3 0,
      hG 2 1, hG 3 1, hG 3 2]
    ring
  have h1 := h (Pi.single i 1) (Pi.single j 1) (Pi.single k 1)
  rwa [Matrix.single_one_vecMul, Matrix.single_one_vecMul, Matrix.single_one_vecMul] at h1

theorem isParallel_tripleForm : IsParallel (MetricBundle.trivial T ℝ).forms
    (MetricBundle.trivial T ℝ).forms.forms.forms tripleForm where
  turn {k x} hk a := by
    ext p q r
    refine Eq.trans ?_ (box_rotate (T.turn_mem k x) p q r a).symm
    rw [← sum_mul_left]
    have h1 (i : Fin 4) : box (Pi.single i 1) (T.turn k x q) (T.turn k x r) a =
        ∑ j, T.turn k x q j * ∑ l, T.turn k x r l * tripleForm a i j l := by
      rw [← sum_mul_middle]
      exact Finset.sum_congr rfl fun j _ => congrArg _ (sum_mul_right _ _ _ _).symm
    simp only [h1]
    simp [MetricBundle.forms_turn_apply]
  form {k x} hk i a := by
    ext p q r
    have h := box_skew (G := T.connection k i x) (fun l m => T.connection_swap k i l m x) p q r a
    rw [← sum_mul_left (T.connection k i x p), ← sum_mul_middle _ (T.connection k i x q),
      ← sum_mul_right _ _ (T.connection k i x r)] at h
    have h1 : tripleForm ((MetricBundle.trivial T ℝ).forms.form k i x a) p q r =
        -box (Pi.single p 1) (Pi.single q 1) (Pi.single r 1)
          (fun l => ∑ m, T.connection k i x l m * a m) := by
      simp only [tripleForm_apply, box_eq, MetricBundle.forms_form_apply, smul_eq_mul,
        MetricBundle.trivial_form, LinearMap.zero_apply]
      ring
    rw [h1, h]
    simp [MetricBundle.forms_form_apply, tripleForm_apply]
    ring

variable {χ : M → ℝ} {η : M → PiLp 2 fun _ : Fin 4 => ℝ} (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
  (hη : (MetricBundle.trivial T ℝ).forms.IsSmooth η)
include hχ hη

/-- The field of a one-form, cut off. -/
theorem isTrivector_smul_tripleForm (hc : HasCompactSupport χ) :
    IsTrivector T fun x => χ x • tripleForm (η x) where
  isSmooth := (isParallel_tripleForm.isSmooth hη).smul hχ
  hasCompactSupport := hc.smul_right
  swap_left x _ _ _ := (congrArg (χ x * ·) (tripleForm_swap_left _ _ _ _)).trans (mul_neg _ _)
  swap_right x _ _ _ := (congrArg (χ x * ·) (tripleForm_swap_right _ _ _ _)).trans (mul_neg _ _)

/-- **The field of a closed one-form has no divergence.** -/
theorem divergence_smul_tripleForm (h0 : ∀ i j x, (MetricBundle.trivial T ℝ).extDeriv η i j x = 0)
    (x : M) (j k : Fin 4) :
    (MetricBundle.trivial T ℝ).forms.forms.divergence (fun x => χ x • tripleForm (η x)) x j k =
      ∑ i, frameDeriv T.frame i χ x * tripleForm (η x) i j k := by
  have h1 :
      (MetricBundle.trivial T ℝ).forms.forms.divergence (fun x => tripleForm (η x)) x = 0 := by
    have h := (isParallel_tripleForm (T := T)).deriv (hη.isDiffAt x)
    have h2 : (MetricBundle.trivial T ℝ).forms.forms.divergence (fun x => tripleForm (η x)) x =
        ∑ i, tripleForm ((MetricBundle.trivial T ℝ).forms.deriv i η x) i :=
      Finset.sum_congr rfl fun i _ => by rw [← h i]
    have h3 (i l : Fin 4) : (MetricBundle.trivial T ℝ).forms.deriv i η x l =
        (MetricBundle.trivial T ℝ).forms.deriv l η x i := sub_eq_zero.1 (h0 i l x)
    rw [h2, Fin.sum_univ_four]
    ext p q
    simp only [PiLp.add_apply, tripleForm_apply, box_eq, h3 1 0, h3 2 0, h3 3 0, h3 2 1, h3 3 1,
      h3 3 2]
    simp
    ring
  rw [MetricBundle.divergence_smul _ (hχ.mdifferentiableAt (by simp))
    ((isParallel_tripleForm.isSmooth hη).isDiffAt x), h1, smul_zero, zero_add]
  simp

end FurtherProofs.InstantonKnot

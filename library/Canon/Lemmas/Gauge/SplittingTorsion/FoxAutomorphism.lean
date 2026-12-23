/-
The determinant of the Fox Jacobian of an automorphism of a free group.
-/
import Canon.Lemmas.Gauge.SplittingTorsion.Fox
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The Fox Jacobian of an automorphism of a free group

Let the words `w i` generate a free group, so that `lift w` is an automorphism.  By the chain rule
the determinant of the Fox Jacobian of `w` at a representation over a commutative ring is a unit.
At representations in `SL(n)` of a field it does not move along a transvection, where it is a
unit of a polynomial ring, and so it is that of the trivial representation, which is `±1`.

* `Gauge.SplittingTorsion.isUnit_det_foxJacobian`: the determinant is a unit.
* `Gauge.SplittingTorsion.abs_det_foxJacobian_eq_one`: it is `±1` at representations with
  values of determinant one.
-/

open Matrix

noncomputable section

namespace Gauge.SplittingTorsion

variable {ι κ n R S : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R]
  [CommRing S]

/-- Fox derivatives commute with a change of scalars. -/
theorem fox_map (φ : R →+* S) (ρ : FreeGroup ι →* Matrix n n R) (w : FreeGroup ι) :
    fox ((φ.mapMatrix (m := n) : Matrix n n R →* Matrix n n S).comp ρ) w = (fox ρ w).map φ := by
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of i =>
    ext a p
    simp [apply_ite φ]
  | inv_of i h =>
    rw [fox_inv, fox_inv, h]
    ext a p
    simp [Matrix.mul_apply, apply_ite φ]
  | mul x y hx hy =>
    rw [fox_mul, fox_mul, hx, hy]
    ext a p
    simp [Matrix.mul_apply]

/-- The Fox Jacobian commutes with a change of scalars. -/
theorem foxJacobian_map (φ : R →+* S) (ρ : FreeGroup ι →* Matrix n n R)
    (w : κ → FreeGroup ι) :
    foxJacobian ((φ.mapMatrix (m := n) : Matrix n n R →* Matrix n n S).comp ρ) w =
      (foxJacobian ρ w).map φ := by
  ext p q
  simp only [foxJacobian, fox_map, Matrix.map_apply]

/-- The Fox Jacobian of words that generate the free group has a unit as determinant. -/
theorem isUnit_det_foxJacobian (ρ : FreeGroup ι →* Matrix n n R) {w v : ι → FreeGroup ι}
    (hv : ∀ i, FreeGroup.lift w (v i) = FreeGroup.of i) : IsUnit (foxJacobian ρ w).det :=
  Matrix.isUnit_det_of_left_inverse ((foxJacobian_comp ρ w v).symm.trans
    ((congrArg (foxJacobian ρ) (funext hv)).trans (foxJacobian_of ρ)))

/-- The representation with the given values of determinant one at the generators. -/
def specialRep (U : ι → SpecialLinearGroup n R) : FreeGroup ι →* Matrix n n R :=
  SpecialLinearGroup.coeMonoidHom.comp (FreeGroup.lift U)

omit [Fintype ι] [DecidableEq ι] in
/-- A change of scalars of the representation changes the values at the generators. -/
theorem mapMatrix_comp_specialRep (φ : R →+* S) (U : ι → SpecialLinearGroup n R) :
    (φ.mapMatrix (m := n) : Matrix n n R →* Matrix n n S).comp (specialRep U) =
      specialRep fun i => SpecialLinearGroup.map φ (U i) := by
  refine FreeGroup.ext_hom _ _ fun i => ?_
  simp [specialRep]

omit [Fintype ι] [DecidableEq ι] in
/-- A diagonal matrix with two inverse entries is a product of transvections. -/
theorem diag2n_eq_transvection_prod {F : Type*} [Field F] {i j : n} (hij : i ≠ j) {a : F}
    (ha : a ≠ 0) :
    SpecialLinearGroup.diag2n hij a ha =
      SpecialLinearGroup.transvection hij a * SpecialLinearGroup.transvection hij.symm (-a⁻¹) *
        SpecialLinearGroup.transvection hij a *
      (SpecialLinearGroup.transvection hij (-1) * SpecialLinearGroup.transvection hij.symm 1 *
        SpecialLinearGroup.transvection hij (-1)) := by
  apply Subtype.ext
  simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.transvection_coe,
    SpecialLinearGroup.diag2n_coe]
  simp only [mul_add, add_mul, single_mul_single_same,
    single_mul_single_of_ne _ _ _ _ hij, single_mul_single_of_ne _ _ _ _ hij.symm,
    add_zero, mul_neg, neg_mul, mul_one, one_mul, neg_neg,
    mul_inv_cancel₀ ha, inv_mul_cancel₀ ha]
  ext p q
  simp only [diagonal_apply, Matrix.add_apply, one_apply, single_apply]
  rcases eq_or_ne p i with rfl | hpi <;> rcases eq_or_ne q p with rfl | hqp <;> grind

/-- Changing one generator by a transvection keeps the determinant of the Fox Jacobian. -/
theorem det_foxJacobian_update_transvection {w v : ι → FreeGroup ι}
    (hv : ∀ i, FreeGroup.lift w (v i) = FreeGroup.of i) (i : ι) {a b : n} (hab : a ≠ b) (c : ℝ)
    (U : ι → SpecialLinearGroup n ℝ) :
    (foxJacobian (specialRep (Function.update U i
      (U i * SpecialLinearGroup.transvection hab c))) w).det =
      (foxJacobian (specialRep U) w).det := by
  let P : ι → SpecialLinearGroup n (Polynomial ℝ) := fun k =>
    if k = i then SpecialLinearGroup.map Polynomial.C (U k) *
      SpecialLinearGroup.transvection hab Polynomial.X
    else SpecialLinearGroup.map Polynomial.C (U k)
  have key : ∀ t : ℝ,
      (foxJacobian (specialRep (Function.update U i
        (U i * SpecialLinearGroup.transvection hab t))) w).det =
      Polynomial.eval t (foxJacobian (specialRep P) w).det := fun t => by
    have hP : (fun k => SpecialLinearGroup.map (Polynomial.evalRingHom t) (P k)) =
        Function.update U i (U i * SpecialLinearGroup.transvection hab t) := by
      funext k
      rcases eq_or_ne k i with rfl | hk
      · apply Subtype.ext
        ext p q
        simp [P, SpecialLinearGroup.transvection_coe, Matrix.mul_apply, one_apply, single_apply,
          apply_ite (Polynomial.eval t)]
      · apply Subtype.ext
        ext p q
        simp [P, hk]
    rw [← hP, ← mapMatrix_comp_specialRep, foxJacobian_map, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det, Polynomial.coe_evalRingHom]
  obtain ⟨d, -, hd⟩ := Polynomial.isUnit_iff.1 (isUnit_det_foxJacobian (specialRep P) hv)
  have h0 := key 0
  rw [SpecialLinearGroup.transvection_coeff_zero, mul_one, Function.update_eq_self] at h0
  rw [key c, h0, ← hd]
  simp

/-- Changing one generator by an element of `SL(n)` keeps the determinant of the Fox Jacobian. -/
theorem det_foxJacobian_update_mul {w v : ι → FreeGroup ι}
    (hv : ∀ i, FreeGroup.lift w (v i) = FreeGroup.of i) (i : ι)
    (M : SpecialLinearGroup n ℝ) (U : ι → SpecialLinearGroup n ℝ) :
    (foxJacobian (specialRep (Function.update U i (U i * M))) w).det =
      (foxJacobian (specialRep U) w).det := by
  rcases subsingleton_or_nontrivial n with hn | hn
  · simp [Subsingleton.elim M 1]
  revert U
  have hmul : ∀ A B : SpecialLinearGroup n ℝ,
      (∀ U : ι → SpecialLinearGroup n ℝ,
        (foxJacobian (specialRep (Function.update U i (U i * A))) w).det =
          (foxJacobian (specialRep U) w).det) →
      (∀ U : ι → SpecialLinearGroup n ℝ,
        (foxJacobian (specialRep (Function.update U i (U i * B))) w).det =
          (foxJacobian (specialRep U) w).det) →
      ∀ U : ι → SpecialLinearGroup n ℝ,
        (foxJacobian (specialRep (Function.update U i (U i * (A * B)))) w).det =
          (foxJacobian (specialRep U) w).det := fun A B hA hB U => by
    have h := hB (Function.update U i (U i * A))
    rwa [Function.update_idem, Function.update_self, mul_assoc, hA U] at h
  refine SpecialLinearGroup.diagonal_transvection_induction'
    (P := fun M => ∀ U : ι → SpecialLinearGroup n ℝ,
      (foxJacobian (specialRep (Function.update U i (U i * M))) w).det =
        (foxJacobian (specialRep U) w).det) M (fun a b hab c hc => ?_)
    (fun a b hab c => det_foxJacobian_update_transvection hv i hab c) hmul
  rw [diag2n_eq_transvection_prod hab hc]
  refine hmul _ _ (hmul _ _ (hmul _ _ ?_ ?_) ?_) (hmul _ _ (hmul _ _ ?_ ?_) ?_)
  all_goals exact det_foxJacobian_update_transvection hv i _ _

/-- **The Fox Jacobian of an automorphism** has determinant `±1` at every representation with
values of determinant one. -/
theorem abs_det_foxJacobian_eq_one (ρ : FreeGroup ι →* Matrix n n ℝ)
    (hρ : ∀ i, (ρ (FreeGroup.of i)).det = 1) {w v : ι → FreeGroup ι}
    (hv : ∀ i, FreeGroup.lift w (v i) = FreeGroup.of i) :
    |(foxJacobian ρ w).det| = 1 := by
  let U : ι → SpecialLinearGroup n ℝ := fun i => ⟨ρ (FreeGroup.of i), hρ i⟩
  have hU : ρ = specialRep U := FreeGroup.ext_hom _ _ fun i => by
    simp only [specialRep, MonoidHom.comp_apply, FreeGroup.lift_apply_of]
    rfl
  have key : ∀ s : Finset ι,
      (foxJacobian (specialRep fun k => if k ∈ s then U k else 1) w).det =
        (foxJacobian (specialRep fun _ : ι => (1 : SpecialLinearGroup n ℝ)) w).det := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [← ih, ← det_foxJacobian_update_mul hv a (U a) fun k => if k ∈ s then U k else 1]
      congr 3
      funext k
      rcases eq_or_ne k a with rfl | hk <;> simp [*]
  have h1 := key Finset.univ
  simp only [Finset.mem_univ, if_true] at h1
  have h2 : specialRep (fun _ : ι => (1 : SpecialLinearGroup n ℝ)) =
      ((Int.castRingHom ℝ).mapMatrix (m := n) : Matrix n n ℤ →* Matrix n n ℝ).comp
        (specialRep fun _ : ι => (1 : SpecialLinearGroup n ℤ)) := by
    rw [mapMatrix_comp_specialRep]
    simp
  rw [hU, h1, h2, foxJacobian_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  rcases Int.isUnit_iff.1 (isUnit_det_foxJacobian
    (specialRep fun _ : ι => (1 : SpecialLinearGroup n ℤ)) hv) with h | h <;> simp [h]

end Gauge.SplittingTorsion

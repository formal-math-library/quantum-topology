/-
The polynomial of a wheel for the weight system of `so(3)`.
-/
import Canon.Lemmas.Jacobi.GaussianParts.Recolour
import Canon.Lemmas.Jacobi.SO3Gaussian
import Canon.Lemmas.QuantumTrace.Classical.TraceSum
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The polynomial of a wheel

The wheel with `2 m` spokes, all legs at one colour, has the polynomial `2 (-r) ^ m`, for `r` the
squared length of the vector of the colour and `m ≥ 1`.

* `Jacobi.so3Polynomial_atColour_wheel_two_mul`
-/

noncomputable section

namespace Jacobi

open Finset MvPolynomial GaussianParts

variable {p : ℕ}

/-- The squared length of the vector of a colour. -/
def colourNormSq (c : Colour p) : MvPolynomial (Colour p × Fin 3) ℂ :=
  ∑ a, X (c, a) ^ 2

/-- The matrix of the cross product with the vector of a colour, read along the rim. -/
def rimMatrix (c : Colour p) : Matrix (Fin 3) (Fin 3) (MvPolynomial (Colour p × Fin 3) ℂ) :=
  Matrix.of fun a b => ∑ e, C (epsilon ℂ e b a) * X (c, e)

/-- The rim matrix in coordinates. -/
theorem rimMatrix_eq (c : Colour p) :
    rimMatrix c = !![0, -X (c, 2), X (c, 1); X (c, 2), 0, -X (c, 0); -X (c, 1), X (c, 0), 0] := by
  have hε : epsilonInt = fun a b d => (![![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]],
      ![![0, 0, -1], ![0, 0, 0], ![1, 0, 0]], ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]] a b d : ℤ) :=
    by decide
  ext a b : 2
  fin_cases a <;> fin_cases b <;> simp [rimMatrix, epsilon, hε, Fin.sum_univ_three]

/-- The rim matrix satisfies its characteristic equation `N³ = -r N`. -/
theorem rimMatrix_pow_three (c : Colour p) :
    rimMatrix c ^ 3 = -colourNormSq c • rimMatrix c := by
  rw [rimMatrix_eq, pow_succ, pow_two, colourNormSq, Fin.sum_univ_three]
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- The trace of an even power of the rim matrix. -/
theorem trace_rimMatrix_pow (c : Colour p) (m : ℕ) :
    (rimMatrix c ^ (2 * (m + 1))).trace = 2 * (-colourNormSq c) ^ (m + 1) := by
  induction m with
  | zero =>
    rw [rimMatrix_eq, colourNormSq, Fin.sum_univ_three, zero_add, mul_one, pow_two, pow_one]
    simp [Matrix.trace, Fin.sum_univ_three]
    ring
  | succ m ih =>
    rw [show 2 * (m + 1 + 1) = 3 + (2 * m + 1) by ring, pow_add, rimMatrix_pow_three,
      Matrix.smul_mul, ← pow_succ', Matrix.trace_smul, show 2 * m + 1 + 1 = 2 * (m + 1) by ring,
      ih, smul_eq_mul]
    ring

/-- The edge of a wheel to which a half-edge belongs: a spoke or a rim edge, named by the vertex
from which it leaves. -/
def wheelEdge (n : ℕ) : HalfEdge (Fin n) (Fin n) → Fin n ⊕ Fin n
  | Sum.inl (i, j) =>
    if j = 0 then Sum.inl i else if j = 1 then Sum.inr i else Sum.inr ((finRotate n).symm i)
  | Sum.inr i => Sum.inl i

/-- Every edge of a wheel has a half-edge. -/
theorem wheelEdge_surjective (n : ℕ) : Function.Surjective (wheelEdge n) := by
  rintro (i | i)
  · exact ⟨Sum.inr i, rfl⟩
  · exact ⟨Sum.inl (i, 1), by simp [wheelEdge]⟩

/-- Two half-edges lie on the same edge exactly when they are equal or partners. -/
theorem wheelEdge_eq_iff (n : ℕ) (x y : HalfEdge (Fin n) (Fin n)) :
    wheelEdge n x = wheelEdge n y ↔ y = x ∨ y = (wheelGraph n).pair x := by
  change _ ↔ _ ∨ y = wheelFun n x
  rcases x with ⟨a, i⟩ | a <;> rcases y with ⟨b, j⟩ | b
  · have : NeZero n := NeZero.of_pos a.pos
    fin_cases i <;> fin_cases j <;>
      simp [wheelEdge, wheelFun, eq_sub_iff_add_eq, sub_eq_iff_eq_add] <;> grind
  · fin_cases i <;> (simp [wheelEdge, wheelFun]; try grind)
  · fin_cases j <;> (simp [wheelEdge, wheelFun]; try grind)
  · simp [wheelEdge, wheelFun]
    grind

/-- Every component of a wheel has a leg. -/
theorem allLinked_wheelGraph (n : ℕ) : AllLinked (wheelGraph n) :=
  (wheelDiagram n).linked_leg

/-- The polynomial of a wheel with all legs at one colour is the trace of a power of the rim
matrix. -/
theorem so3Polynomial_atColour_wheel (c : Colour p) (n : ℕ) [NeZero n] :
    so3Polynomial ℂ p (atColour ℂ c (wheel ℂ n)) = (rimMatrix c ^ n).trace := by
  classical
  have hsite : ∀ l : Fin n, (colouredTangle (wheelGraph n) (fun _ : Fin n => c)
      (allLinked_wheelGraph n)).site l = c := fun l =>
    TangleDiagram.site_eq_of_mem _ ((mem_colouredTangle_legs _ _ _ _ _).2 rfl)
  rw [atColour, AlgHom.ofLinearMap_apply, wheel, recolour_of]
  change so3Polynomial ℂ p (openClass ℂ (fun _ : Fin n => c) ((wheelGraph n).cls ℂ)) = _
  rw [openClass_cls, openValue_of_linked _ (allLinked_wheelGraph n), so3Polynomial_of]
  change ∑ col : Fin n → Fin 3,
    (wheelGraph n).stateSum (epsilon ℂ) col • ∏ l : Fin n, X (_, col l) = _
  simp only [hsite]
  have hN : rimMatrix c ^ n = (List.ofFn fun _ : Fin n => rimMatrix c).prod := by simp
  rw [hN, Matrix.trace_list_prod_ofFn]
  simp only [Diagram.stateSum_eq_sum_comp (epsilon ℂ) (wheelGraph n) _ (wheelEdge n)
    (wheelEdge_surjective n) (wheelEdge_eq_iff n), Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  simp only [show ∀ (k : Fin n ⊕ Fin n → Fin 3) (col : Fin n → Fin 3),
    (∀ l, k (wheelEdge n (Sum.inr l)) = col l) ↔ k ∘ Sum.inl = col from
      fun _ _ => funext_iff.symm, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← (Equiv.sumArrowEquivProdArrow (Fin n) (Fin n) (Fin 3)).symm.sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [rimMatrix, Matrix.of_apply, Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [← (Equiv.arrowCongr (finRotate n) (Equiv.refl (Fin 3))).sum_comp]
  refine Finset.sum_congr rfl fun e _ => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [smul_eq_C_mul, Diagram.vertexProd, map_prod, ← Finset.prod_mul_distrib]
  refine (Equiv.prod_comp (finRotate (j + 1)) _).symm.trans (Finset.prod_congr rfl fun i _ => ?_)
  simp [wheelEdge, Equiv.arrowCongr]

/-- **The polynomial of the wheel with `2 m` spokes at one colour.** -/
theorem so3Polynomial_atColour_wheel_two_mul (c : Colour p) {m : ℕ} (hm : 0 < m) :
    so3Polynomial ℂ p (atColour ℂ c (wheel ℂ (2 * m))) = 2 * (-colourNormSq c) ^ m := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have : NeZero (2 * (j + 1)) := ⟨by omega⟩
  rw [so3Polynomial_atColour_wheel, trace_rimMatrix_pow]

end Jacobi

end

import Canon.Lemmas.Links2.Proofs.Hyperbolic.IdealSphere
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.OrthonormalFrame
import Canon.Published2.HyperbolicFrame

/-!
# Orthonormal frames of hyperbolic 3-space

The proofs describe a tangent vector at a point of hyperbolic 3-space by a Hermitian form that is
orthogonal to the form of the point, and an orthonormal frame by three such forms.  In the
coordinates of Minkowski space these are the orthonormal frames of the hyperboloid model.  The
expansion of every form in the frame, which the proofs ask for as well, follows from the other
conditions.

* `isFrame_toOther_iff`: the two notions of a frame agree.
-/

open Canon.UpperHalfSpace3 Matrix
open Hyperbolic.UpperHalfSpace (toOther)
open Published2.Links.IdealSphere Published2.LorentzModel

namespace Published2.Links.HyperbolicFrame

/-- The product of forms is the negative of the form of the hyperboloid model. -/
theorem minkowskiForm_toMinkowski (x y : Fin 4 → ℝ) :
    Hyperboloid.minkowskiForm (toMinkowski x) (toMinkowski y) = -formInner x y := by
  rw [Hyperboloid.minkowskiForm, toMinkowski_apply, toMinkowski_apply, formInner]
  simp [Fin.sum_univ_three]
  ring

/-- Every form is expanded in a point and three forms that are orthonormal at it. -/
theorem eq_sub_sum_of_gram {p : Canon.UpperHalfSpace3} {u : Fin 3 → Fin 4 → ℝ}
    (h : ∀ i, formInner (lorentzPoint p) (u i) = 0)
    (hu : ∀ i j, formInner (u i) (u j) = if i = j then -1 else 0) (x : Fin 4 → ℝ) :
    x = formInner (lorentzPoint p) x • lorentzPoint p - ∑ i, formInner (u i) x • u i := by
  set w : Fin 4 → Fin 4 → ℝ := Fin.cons (lorentzPoint p) u
  set D : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, -1, -1, -1]
  have hD : D * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp
  have hw : formGram w = D := by
    have h1 : formInner (lorentzPoint p) (lorentzPoint p) = 1 := by
      rw [formInner_lorentzPoint, dist_self, Real.cosh_zero]
    have hc := fun k => (formInner_comm (u k) (lorentzPoint p)).trans (h k)
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simpa [formGram, w, D] using h1
    · simpa [formGram, w, D, Matrix.diagonal, (Fin.succ_ne_zero j).symm] using h j
    · simpa [formGram, w, D, Matrix.diagonal] using hc i
    · refine (hu i j).trans ?_
      fin_cases i <;> fin_cases j <;> simp [D, Matrix.diagonal]
  have h1 : Matrix.of w * (formMatrix * (Matrix.of w)ᵀ * D) = 1 := by
    rw [← hD, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← formGram_eq, hw]
  have h2 : (Matrix.of w)ᵀ * (D * (Matrix.of w * formMatrix)) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_eq_one_comm, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, mul_eq_one_comm]
    exact h1
  have h3 : (Matrix.of w * formMatrix) *ᵥ x = fun i => formInner (w i) x := by
    rw [← Matrix.mulVec_mulVec]
    funext i
    simp only [Matrix.mulVec, dotProduct, formMatrix, formInner, Fin.sum_univ_four]
    simp
    ring
  conv_lhs => rw [← Matrix.one_mulVec x, ← h2, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h3]
  funext k
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  simp [Matrix.mulVec_diagonal, D, w, Fin.sum_univ_three]
  ring

/-- Three Hermitian forms are a frame of the proofs at a point of hyperbolic 3-space,
`Canon.UpperHalfSpace3.IsFrame`, exactly when their vectors in Minkowski space are an orthonormal
frame, `Published2.HyperbolicFrame.IsFrame`, at the corresponding point of the hyperboloid model.
This holds for all points and all forms. -/
theorem isFrame_toOther_iff (p : Hyperbolic.UpperHalfSpace) (u : Fin 3 → Fin 4 → ℝ) :
    IsFrame (toOther p) u ↔
      HyperbolicFrame.IsFrame (hyperboloidPoint p) fun i => toMinkowski (u i) := by
  rw [← toMinkowski_lorentzPoint]
  constructor
  · refine fun h => ⟨⟨?_, ?_⟩, fun i => ?_, fun i j => ?_⟩
    · rw [minkowskiForm_toMinkowski, formInner_lorentzPoint, dist_self, Real.cosh_zero]
    · rw [toMinkowski_lorentzPoint]
      exact div_pos (by have := p.t_pos; have := Complex.normSq_nonneg p.z; positivity)
        (mul_pos two_pos p.t_pos)
    · rw [minkowskiForm_toMinkowski, h.orthogonal, neg_zero]
    · rw [minkowskiForm_toMinkowski, h.gram]
      split_ifs <;> simp
  · intro h
    have h1 : ∀ i, formInner (lorentzPoint (toOther p)) (u i) = 0 := fun i =>
      neg_eq_zero.1 ((minkowskiForm_toMinkowski _ _).symm.trans (h.tangent i))
    have h2 : ∀ i j, formInner (u i) (u j) = if i = j then -1 else 0 := fun i j => by
      rw [← neg_neg (formInner _ _), ← minkowskiForm_toMinkowski, h.orthonormal]
      split_ifs <;> simp
    exact ⟨h1, h2, eq_sub_sum_of_gram h1 h2⟩

end Published2.Links.HyperbolicFrame

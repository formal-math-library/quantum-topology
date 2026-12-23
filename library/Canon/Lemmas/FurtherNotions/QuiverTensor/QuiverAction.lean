/-
The action of the quantum group of a product of general linear groups on a quiver algebra.
-/
import Canon.Lemmas.FurtherNotions.QuantumQuiver.StandardGrading
import Canon.Lemmas.FurtherNotions.QuiverTensor.VertexCoefficients

/-!
# The action of the quantum group of `∏ GL_(d v)` on `D_q(Mat(Q, d))`

* `FurtherNotions.QuiverTensor.quiverAction q Q d`: the module algebra.
* `FurtherNotions.QuiverTensor.quiverAction_gen`: the matrix of an arrow from `r` to `c` transforms as
  the tensor product of the vector representation at `r` and the dual of that at `c`.
-/

noncomputable section

open Matrix QuantumGroup QuantumGroup.ReductiveDatum QuantumGroup.QuiverFrobenius
open SourceTargetQuiver FurtherNotions.QuantumQuiver WithConv

namespace FurtherNotions.QuiverTensor

/-- The values of a homomorphism that gauges a matrix are those of an action. -/
theorem gauged_one_mul {H A m n : Type*} [Ring H] [Bialgebra ℂ H] [Ring A] [Algebra ℂ A]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {ρ : H →ₐ[ℂ] Matrix m m ℂ}
    {σ : H →ₐ[ℂ] Matrix n n ℂ} {θ : A →ₐ[ℂ] WithConv (H →ₗ[ℂ] A)} {M : Matrix m n A}
    (hM : IsGaugedBy ρ σ θ M) (i : m) (j : n) : (θ (M i j)).ofConv 1 = M i j ∧
      ∀ g h, (θ (M i j)).ofConv (g * h) = (θ ((θ (M i j)).ofConv h)).ofConv g := by
  refine ⟨?_, fun g h => ?_⟩
  · rw [hM.apply, map_one, Fintype.sum_eq_single (i, j) fun x hx => by simp [hx]]
    simp
  · rw [hM.apply, hM.apply, map_sum, ofConv_sum, LinearMap.sum_apply]
    simp only [map_smul, ofConv_smul, LinearMap.smul_apply, hM.apply, map_mul,
      Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]

section Gauge

variable {q : ℂˣ} {Q : SourceTargetQuiver.{0, 0}} [Fintype Q.I₀] [DecidableEq Q.I₀]
  [LinearOrder Q.I₁] {d : Q.I₀ → ℕ} {A : Type*} [Ring A] [Algebra ℂ A]

/-- The coefficients of the representations gauge a family of constants. -/
theorem gauge_rowRep {G : Q.MatrixFamily d A} (h : IsQuiverFamily q G) :
    IsQuiverFamily q (gaugeFamily (fun v => rowCoeff A (rowRep d q v))
      (fun v => colCoeff A (colRep d q v))
      fun x => (G x).map (constHom (k := ℂ) (H := ProductUq d q))) :=
  (h.map (constHom (k := ℂ) (H := ProductUq d q) (A := A))).gauge (isExchangeFamily_rowRep d q A)
    fun x v i j a b => by
      rw [Matrix.map_apply]
      exact commute_constHom_rowCoeff _ _ a b

end Gauge

variable (q : ℂˣ) (Q : SourceTargetQuiver.{0, 0}) [Fintype Q.I₀] [DecidableEq Q.I₀]
  [LinearOrder Q.I₁] (d : Q.I₀ → ℕ)

/-- The homomorphism of `D_q(Mat(Q, d))` to the convolution algebra that gives its action. -/
def actionMap : QuantumQuiverAlgebra q Q d →ₐ[ℂ]
    WithConv (ProductUq d q →ₗ[ℂ] QuantumQuiverAlgebra q Q d) :=
  quiverLift _ (gauge_rowRep (isQuiverFamily_gen (q := q) (Q := Q) (d := d)))

/-- It gauges the matrices of generators. -/
theorem isGaugedBy_actionMap (x : Q.I₁ ⊕ Q.I₁) : IsGaugedBy (rowRep d q (Q.doubledSource x))
    (colRep d q (Q.doubledTarget x)) (actionMap q Q d) (QuantumQuiverAlgebra.gen q Q d x) :=
  Matrix.ext fun i j => quiverLift_gen _ (gauge_rowRep isQuiverFamily_gen) x i j

/-- The action of Lusztig's quantum group of `∏ GL_(d v)` on `D_q(Mat(Q, d))`. -/
def quiverAction : Bialgebra.ModuleAlgebra ℂ (ProductUq d q) (QuantumQuiverAlgebra q Q d) :=
  moduleAlgebraOfHom (actionMap q Q d)
    (Set.range (entry (QuantumQuiverAlgebra.gen q Q d))) adjoin_range_entry_gen
    (by rintro _ ⟨e, rfl⟩; exact (gauged_one_mul (isGaugedBy_actionMap q Q d e.1) _ _).1)
    (by rintro _ ⟨e, rfl⟩; exact (gauged_one_mul (isGaugedBy_actionMap q Q d e.1) _ _).2)

/-- **The action on the generators.** -/
theorem quiverAction_gen (u : ProductUq d q) (x : Q.I₁ ⊕ Q.I₁) (i : Fin (d (Q.doubledSource x)))
    (j : Fin (d (Q.doubledTarget x))) :
    (quiverAction q Q d).act u (QuantumQuiverAlgebra.gen q Q d x i j) =
      ∑ y, kronRep (rowRep d q _) (colRep d q _) u y (i, j) •
        QuantumQuiverAlgebra.gen q Q d x y.1 y.2 :=
  (isGaugedBy_actionMap q Q d x).apply i j u

end FurtherNotions.QuiverTensor

end

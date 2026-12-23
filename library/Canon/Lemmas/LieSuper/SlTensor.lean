/-
The structure tensor of `sl_n` in an orthonormal basis for the trace form.
-/
import Canon.Lemmas.Jacobi.TensorColours.Gaussian
import Canon.Lemmas.LieSuper.SlWeightSeriesMul

/-!
# The structure tensor of `sl_n`

In a basis of `sl_n` that is orthonormal for the trace form the numbers `-tr ([bᵢ, bⱼ] bₖ)` form a
structure tensor, every representation gives matrices with these commutators, and the weight
system of `sl_n` on a series of trivalent graphs is the weight system of the tensor, degree by
degree.

## Main definitions and results

* `Jacobi.slStructure b`
* `Jacobi.exists_orthonormal_basis_slTrace`
* `Jacobi.isStructureTensor_slStructure`, `Jacobi.isTensorFamily_slStructure`
* `Jacobi.coeff_slWeightSeries_eq_weight`, `Jacobi.coeff_slWeightSeries_gaussianIntegral`
-/

noncomputable section

namespace Jacobi

open Finset LieSuperalgebraB LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

/-- An orthonormal basis of `sl_n` for the trace form exists. -/
theorem exists_orthonormal_basis_slTrace (hn : n ≠ 0) :
    ∃ (N : ℕ) (b : Module.Basis (Fin N) ℂ (sl (Fin n) ℂ)),
      ∀ i j, slWeightSeries.form ℂ n (b i) (b j) = if i = j then 1 else 0 := by
  obtain ⟨o, ho⟩ := LinearMap.BilinForm.exists_orthonormal_basis
    (isMetrized_slTrace hn).nondegenerate
    ⟨fun x y : sl (Fin n) ℂ => Matrix.trace_mul_comm x.1 y.1⟩
  exact ⟨_, o, ho⟩

variable {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ (sl (Fin n) ℂ))

/-- The structure constants `-tr ([bᵢ, bⱼ] bₖ)` of `sl_n` in a basis. -/
def slStructure (i j k : ι) : ℂ :=
  -slWeightSeries.form ℂ n ⁅b i, b j⁆ (b k)

/-- The trace form is symmetric. -/
theorem slForm_comm (x y : sl (Fin n) ℂ) :
    slWeightSeries.form ℂ n x y = slWeightSeries.form ℂ n y x :=
  Matrix.trace_mul_comm x.1 y.1

/-- The trace form is invariant. -/
theorem slForm_lie_left (x y z : sl (Fin n) ℂ) :
    slWeightSeries.form ℂ n ⁅x, y⁆ z = slWeightSeries.form ℂ n x ⁅y, z⁆ := by
  change Matrix.trace ((x.1 * y.1 - y.1 * x.1) * z.1) =
    Matrix.trace (x.1 * (y.1 * z.1 - z.1 * y.1))
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.mul_assoc,
    ← Matrix.mul_assoc x.1 z.1 y.1, Matrix.trace_mul_cycle x.1 z.1 y.1]

variable [DecidableEq ι]
  (hb : ∀ i j, slWeightSeries.form ℂ n (b i) (b j) = if i = j then 1 else 0)

include hb in
/-- An element is the combination of the basis by its values under the form. -/
theorem sum_slForm_smul (x : sl (Fin n) ℂ) :
    ∑ e, slWeightSeries.form ℂ n (b e) x • b e = x := by
  have h : ∀ e, slWeightSeries.form ℂ n (b e) x = b.repr x e := fun e => by
    conv_lhs => rw [← b.sum_repr x, map_sum]
    simp [hb]
  simp only [h]
  exact b.sum_repr x

include hb in
/-- The sum over the basis of the products of the values under the form is the form. -/
theorem sum_slForm_mul (x y : sl (Fin n) ℂ) :
    ∑ e, slWeightSeries.form ℂ n (b e) x * slWeightSeries.form ℂ n (b e) y =
      slWeightSeries.form ℂ n x y := by
  conv_rhs => rw [← sum_slForm_smul b hb x]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]

include hb in
/-- **The structure constants of `sl_n` in an orthonormal basis form a structure tensor.** -/
theorem isStructureTensor_slStructure : IsStructureTensor (slStructure b) where
  swap12 a c e := by
    rw [slStructure, slStructure, ← lie_skew, map_neg, LinearMap.neg_apply]
  swap23 a c e := by
    rw [slStructure, slStructure, slForm_lie_left, ← lie_skew, map_neg, ← slForm_lie_left]
  jacobi a c i j := by
    simp only [slStructure, slForm_lie_left, neg_mul_neg, sum_slForm_mul b hb]
    rw [leibniz_lie (b c) (b i) (b j), map_add,
      show ⁅b j, ⁅b i, b c⁆⁆ = ⁅⁅b c, b i⁆, b j⁆ by
        rw [← lie_skew (b j), ← lie_skew (b i) (b c), neg_lie, neg_neg]]
    ring

include hb in
/-- **A representation gives a family for the structure constants.** -/
theorem isTensorFamily_slStructure {S : Type} {J : S → Type*} [∀ s, Fintype (J s)]
    [∀ s, DecidableEq (J s)] (ρ : ∀ s, sl (Fin n) ℂ →ₗ⁅ℂ⁆ Matrix (J s) (J s) ℂ) :
    IsTensorFamily (slStructure b) fun s i => ρ s (b i) := by
  intro s a c
  have h : ∀ e, slStructure b e c a = slWeightSeries.form ℂ n (b e) ⁅b a, b c⁆ := fun e => by
    rw [slStructure, slForm_lie_left, ← lie_skew (b a) (b c), map_neg]
  simp only [h, ← map_smul, ← map_sum, sum_slForm_smul b hb, LieHom.map_lie]
  rfl

include hb in
/-- The weight of a combination of trivalent graphs is its state sum. -/
theorem graphWeightSystem_slTrace_eq_weight (hn : n ≠ 0) (z : Space ℂ Empty) :
    (slWeightSeries.algebra ℂ n).graphWeightSystem ℂ (slWeightSeries.form ℂ n)
        (Space.relabelLegs ℂ (Equiv.equivOfIsEmpty Empty (Fin 0)) z) =
      Space.weight (slStructure b) (isStructureTensor_slStructure b hb).swap12
        (isStructureTensor_slStructure b hb).swap23 (isStructureTensor_slStructure b hb).jacobi
        Empty.elim z := by
  let o : (slWeightSeries.algebra ℂ n).HomogeneousBasis ι :=
    ⟨b, fun _ => 0, fun i => by simp [slWeightSeries.algebra]⟩
  induction z using Space.induction_on with
  | h0 => simp
  | hadd x y hx hy => simp [hx, hy]
  | hsmul r x hx => simp [hx]
  | hof p D =>
    rw [← Diagram.cls_fin, Space.weight_cls, Diagram.cls, Space.relabelLegs_of,
      graphWeightSystem_eq_tensorCoeff ℂ (isMetrized_slTrace hn) o _ Fin.elim0,
      tensorCoeff_eq_stateSum _ _ _ (fun _ => rfl) hb, Diagram.stateSum_relabelLegs,
      Diagram.stateSum_relabel]
    exact congrArg (Diagram.stateSum (slStructure b) D) (funext fun l => isEmptyElim l)

include hb in
/-- **The coefficients of the weight system of `sl_n`** are state sums of the structure tensor. -/
theorem coeff_slWeightSeries_eq_weight (hn : n ≠ 0) (x : Space.Completed ℂ) (d : ℕ) :
    PowerSeries.coeff d (slWeightSeries ℂ n x) =
      Space.weight (slStructure b) (isStructureTensor_slStructure b hb).swap12
        (isStructureTensor_slStructure b hb).swap23 (isStructureTensor_slStructure b hb).jacobi
        Empty.elim (GradedCompletion.component (Space.degreePart ℂ) d x) :=
  (PowerSeries.coeff_mk d fun e =>
    (slWeightSeries.algebra ℂ n).graphWeightSystem ℂ (slWeightSeries.form ℂ n)
      (Space.relabelLegs ℂ (Equiv.equivOfIsEmpty Empty (Fin 0))
        (GradedCompletion.component (Space.degreePart ℂ) e x))).trans
    (graphWeightSystem_slTrace_eq_weight b hb hn _)

include hb in
/-- **The weight system of `sl_n` on a formal Gaussian integral** is a sum of Wick pairings. -/
theorem coeff_slWeightSeries_gaussianIntegral (hn : n ≠ 0) {p : ℕ}
    (Λ : Matrix (Colour p) (Colour p) ℂ)
    (G : GradedCompletion (TangleSpace.degreePart ℂ (colourKinds p))) (hG : IsGaussian Λ G)
    (k : ℕ) :
    PowerSeries.coeff k (slWeightSeries ℂ n (gaussianIntegral Λ G)) =
      ∑ d ∈ Icc k (4 * k), MvPolynomial.wickPairing (formExtension ℂ p Λ⁻¹)
        (MvPolynomial.homogeneousComponent (2 * d - 2 * k)
          (tensorPolynomial ℂ p (isStructureTensor_slStructure b hb)
            (GradedCompletion.component _ d (gaussianPerturbation Λ G)))) := by
  rw [coeff_slWeightSeries_eq_weight b hb hn, weight_component_gaussianIntegral _ Λ G hG]

end Jacobi

end

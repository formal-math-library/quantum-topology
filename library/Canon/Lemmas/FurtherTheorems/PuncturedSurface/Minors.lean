/-
Determinants of matrix coefficients of the regular representation of a reductive group.
-/
import Canon.Lemmas.ShortProofs.GoodLocus.ClassicalCoordinates
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Derivation.Basic

/-!
# Minors of the regular representation

For functions `w j` on a connected reductive group `G` and functionals `ψ i` on `O(G)`, the function
`g ↦ det (ψ i (g w j))` is a matrix coefficient of an exterior power of the regular representation.
A vector of the Lie algebra that preserves the span of the `w j` multiplies it by a trace.

## Main definitions and results

* `FurtherTheorems.PuncturedSurface.regularCoeff`: the function `g ↦ ψ (g f)`.
* `FurtherTheorems.PuncturedSurface.regularMinor`: the function `g ↦ det (ψ i (g w j))`.
* `FurtherTheorems.PuncturedSurface.translate_regularMinor`: the Lie algebra acts on it by a trace.
-/

noncomputable section

-- the module structures of `O(G)` agree only after unfolding its ring structure
set_option backward.isDefEq.respectTransparency false

open TensorProduct QuantumGroup QuantumGroup.ReductiveDatum
  QuantumGroup.ReductiveDatum.envelopingAlgebra ChainFactorization ShortProofs.GoodLocus

open scoped DualNumber

namespace FurtherTheorems.PuncturedSurface

/-- The derivative of a determinant whose matrix has the derivative `M X`. -/
theorem derivation_det {R A n : Type*} [CommRing R] [CommRing A] [Algebra R A] [Fintype n]
    [DecidableEq n] (δ : Derivation R A A) {M X : Matrix n n A} (h : M.map δ = M * X) :
    δ M.det = X.trace * M.det := by
  let φ : A →+* A[ε] :=
    { toFun a := TrivSqZeroExt.inl a + TrivSqZeroExt.inr (δ a)
      map_one' := by ext <;> simp
      map_zero' := by ext <;> simp
      map_add' a b := by ext <;> simp
      map_mul' a b := by ext <;> simp [mul_comm] }
  have hM : φ.mapMatrix M = (TrivSqZeroExt.inlHom A A).mapMatrix M *
      (1 + (ε : A[ε]) • (TrivSqZeroExt.inlHom A A).mapMatrix X) := by
    have hX : (TrivSqZeroExt.inlHom A A).mapMatrix M * (TrivSqZeroExt.inlHom A A).mapMatrix X =
        (TrivSqZeroExt.inlHom A A).mapMatrix (M.map δ) := by rw [h, map_mul]
    rw [mul_add, mul_one, Matrix.mul_smul, hX]
    ext i j <;> simp [φ]
  have hdet := congrArg Matrix.det hM
  rw [Matrix.det_mul, ← RingHom.map_det, ← RingHom.map_det, Matrix.det_one_add_smul,
    RingHom.mapMatrix_apply, ← AddMonoidHom.map_trace] at hdet
  simpa [φ, mul_comm] using congrArg TrivSqZeroExt.snd hdet

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ}

/-- The matrix coefficient `g ↦ ψ (g f)` of the regular representation. -/
def regularCoeff (ψ : Module.Dual ℂ (ClassicalFunctions G)) :
    ClassicalFunctions G →ₗ[ℂ] ClassicalFunctions G :=
  (TensorProduct.lid ℂ _).toLinearMap ∘ₗ ψ.rTensor _ ∘ₗ Coalgebra.comul

variable (G) in
/-- The action of a functional on `O(G)`, such as a point of `G`, on the right. -/
abbrev rightAct (t : Module.Dual ℂ (ClassicalFunctions G)) : Module.End ℂ (ClassicalFunctions G) :=
  (RightComodule.self ℂ (ClassicalFunctions G)).reynolds t

/-- The value of a coefficient. -/
theorem apply_regularCoeff (t ψ : Module.Dual ℂ (ClassicalFunctions G))
    (f : ClassicalFunctions G) : t (regularCoeff ψ f) = ψ (rightAct G t f) := by
  rw [rightAct, RightComodule.reynolds_apply]
  change t (TensorProduct.lid ℂ _ (ψ.rTensor _ (Coalgebra.comul f))) =
    ψ (TensorProduct.rid ℂ _ (t.lTensor _ (Coalgebra.comul f)))
  generalize Coalgebra.comul (R := ℂ) f = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul u v => simp [mul_comm]

/-- The functional of a coefficient of the regular representation. -/
theorem functional_regularCoeff (ψ : Module.Dual ℂ (ClassicalFunctions G))
    (f : ClassicalFunctions G) (a : G.envelopingAlgebra ℂ) :
    functional G (regularCoeff ψ f) a = ψ (translate G a f) :=
  apply_regularCoeff (evalAt G a) ψ f

/-- The coefficients are linear in the linear form. -/
theorem regularCoeff_smul (c : ℂ) (ψ : Module.Dual ℂ (ClassicalFunctions G))
    (f : ClassicalFunctions G) : regularCoeff (c • ψ) f = c • regularCoeff ψ f :=
  functional_injective G <| LinearMap.ext fun a => by
    rw [functional_regularCoeff, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      functional_regularCoeff]

/-- Translations pass to the function in a coefficient of the regular representation. -/
theorem translate_regularCoeff (ψ : Module.Dual ℂ (ClassicalFunctions G))
    (f : ClassicalFunctions G) (a : G.envelopingAlgebra ℂ) :
    translate G a (regularCoeff ψ f) = regularCoeff ψ (translate G a f) :=
  functional_injective G <| LinearMap.ext fun b => by
    rw [functional_translate, functional_regularCoeff, functional_regularCoeff, map_mul,
      Module.End.mul_apply]

/-- The translation `g ↦ f (a g)` on the left of a coefficient. -/
theorem regularCoeff_evalAt (ψ : Module.Dual ℂ (ClassicalFunctions G))
    (f : ClassicalFunctions G) (a : G.envelopingAlgebra ℂ) :
    regularCoeff (evalAt G a) (regularCoeff ψ f) = regularCoeff (ψ ∘ₗ translate G a) f :=
  functional_injective G <| LinearMap.ext fun b => by
    rw [functional_regularCoeff, evalAt_apply, functional_translate, functional_regularCoeff,
      functional_regularCoeff, map_mul, Module.End.mul_apply, LinearMap.comp_apply]

/-- The translation on the right by a vector of the Lie algebra is a derivation. -/
def rightDerivation (y : G.lieAlgebra ℂ) :
    Derivation ℂ (ClassicalFunctions G) (ClassicalFunctions G) :=
  Derivation.mk' (translate G (ι G ℂ y)) fun f g =>
    functional_injective G <| LinearMap.ext fun b => by
      rw [smul_eq_mul, smul_eq_mul, mul_comm g, map_add, LinearMap.add_apply, functional_translate,
        functional_mul, functional_mul, functional_mul, Bialgebra.comul_mul, comul_ι]
      generalize Coalgebra.comul (R := ℂ) b = t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv =>
        simp only [add_mul u v, map_add] at hu hv ⊢
        rw [hu, hv]
        ring
      | tmul p q =>
        simp only [mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, map_add,
          TensorProduct.map_tmul, LinearMap.mul'_apply, functional_translate]
        ring

/-- The translation on the left by a vector of the Lie algebra is a derivation. -/
def leftDerivation (y : G.lieAlgebra ℂ) :
    Derivation ℂ (ClassicalFunctions G) (ClassicalFunctions G) :=
  Derivation.mk' (regularCoeff (evalAt G (ι G ℂ y))) fun f g =>
    functional_injective G <| LinearMap.ext fun b => by
      rw [smul_eq_mul, smul_eq_mul, mul_comm g, map_add, LinearMap.add_apply,
        functional_regularCoeff, evalAt_apply, functional_translate,
        functional_mul, functional_mul, functional_mul, Bialgebra.comul_mul, comul_ι]
      generalize Coalgebra.comul (R := ℂ) b = t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv =>
        simp only [mul_add _ u v, map_add] at hu hv ⊢
        rw [hu, hv]
        ring
      | tmul p q =>
        simp only [add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_add,
          TensorProduct.map_tmul, LinearMap.mul'_apply, functional_regularCoeff, evalAt_apply,
          functional_translate]
        ring

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The function `g ↦ det (ψ i (g w j))`. -/
def regularMinor (ψ : n → Module.Dual ℂ (ClassicalFunctions G)) (w : n → ClassicalFunctions G) :
    ClassicalFunctions G :=
  Matrix.det (Matrix.of fun i j => regularCoeff (ψ i) (w j))

/-- The value of a minor at a point of the group. -/
theorem apply_regularMinor (p : ClassicalFunctions G →ₐ[ℂ] ℂ)
    (ψ : n → Module.Dual ℂ (ClassicalFunctions G)) (w : n → ClassicalFunctions G) :
    p (regularMinor ψ w) =
      Matrix.det (Matrix.of fun i j => ψ i (rightAct G p.toLinearMap (w j))) := by
  rw [regularMinor, ← AlgHom.coe_toRingHom, RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => apply_regularCoeff p.toLinearMap (ψ i) (w j))

/-- A vector of the Lie algebra that preserves the span of the functions multiplies their minors by
its trace. -/
theorem translate_regularMinor (ψ : n → Module.Dual ℂ (ClassicalFunctions G))
    {w : n → ClassicalFunctions G} {y : G.lieAlgebra ℂ} {X : Matrix n n ℂ}
    (hX : ∀ j, translate G (ι G ℂ y) (w j) = ∑ k, X k j • w k) :
    translate G (ι G ℂ y) (regularMinor ψ w) = X.trace • regularMinor ψ w := by
  have h := derivation_det (rightDerivation y) (M := Matrix.of fun i j => regularCoeff (ψ i) (w j))
    (X := X.map (algebraMap ℂ (ClassicalFunctions G))) (Matrix.ext fun i j => by
      change translate G (ι G ℂ y) (regularCoeff (ψ i) (w j)) = _
      rw [translate_regularCoeff, hX, map_sum, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ => by
        rw [map_smul, Matrix.of_apply, Matrix.map_apply, mul_comm, Algebra.smul_def])
  refine h.trans ?_
  rw [← AddMonoidHom.map_trace, Algebra.smul_def]
  rfl

/-- The minors of weight vectors are weight vectors. -/
theorem regularMinor_mem_weightSpace (ψ : n → Module.Dual ℂ (ClassicalFunctions G))
    {w : n → ClassicalFunctions G} {x : n → Λ}
    (hw : ∀ j, w j ∈ weightSpace G ℂ (translate G) (x j)) :
    regularMinor ψ w ∈ weightSpace G ℂ (translate G) (∑ j, x j) := by
  refine mem_weightSpace.2 fun μ => ?_
  rw [translate_regularMinor ψ (X := Matrix.diagonal fun j => (μ (x j) : ℂ)) fun j => by
      rw [mem_weightSpace.1 (hw j) μ, Finset.sum_eq_single j
        (fun k _ hk => by rw [Matrix.diagonal_apply_ne _ hk, zero_smul]) (by simp),
        Matrix.diagonal_apply_eq],
    Matrix.trace_diagonal, map_sum, Int.cast_sum]

/-- A vector of the Lie algebra of nonzero weight that preserves the span of weight vectors kills
their minors. -/
theorem translate_regularMinor_eq_zero (ψ : n → Module.Dual ℂ (ClassicalFunctions G))
    {w : n → ClassicalFunctions G} {x : n → Λ} {θ : n → Module.Dual ℂ (ClassicalFunctions G)}
    (hw : ∀ j, w j ∈ weightSpace G ℂ (translate G) (x j))
    (hθ : ∀ i, ∀ y ≠ x i, ∀ f ∈ weightSpace G ℂ (translate G) y, θ i f = 0)
    {y : G.lieAlgebra ℂ} {β : Λ} (hβ : β ≠ 0)
    (hy : ∀ z, ∀ f ∈ weightSpace G ℂ (translate G) z,
      translate G (ι G ℂ y) f ∈ weightSpace G ℂ (translate G) (z + β))
    (hs : ∀ j, ∑ k, θ k (translate G (ι G ℂ y) (w j)) • w k = translate G (ι G ℂ y) (w j)) :
    translate G (ι G ℂ y) (regularMinor ψ w) = 0 := by
  rw [translate_regularMinor ψ (X := Matrix.of fun k j => θ k (translate G (ι G ℂ y) (w j)))
    fun j => (hs j).symm, Matrix.trace, Finset.sum_eq_zero, zero_smul]
  exact fun j _ => hθ j _ (fun h => hβ (add_eq_left.1 h)) _ (hy _ _ (hw j))

/-- The translation on the left of a minor for functionals that are eigenvectors. -/
theorem regularCoeff_regularMinor {ψ : n → Module.Dual ℂ (ClassicalFunctions G)}
    (w : n → ClassicalFunctions G) {y : G.lieAlgebra ℂ} {c : n → ℂ}
    (hc : ∀ i, ψ i ∘ₗ translate G (ι G ℂ y) = c i • ψ i) :
    regularCoeff (evalAt G (ι G ℂ y)) (regularMinor ψ w) = (∑ i, c i) • regularMinor ψ w := by
  have h := derivation_det (leftDerivation y)
    (M := (Matrix.of fun i j => regularCoeff (ψ i) (w j)).transpose)
    (X := Matrix.diagonal fun i => algebraMap ℂ (ClassicalFunctions G) (c i))
    (Matrix.ext fun j i => by
      change regularCoeff (evalAt G (ι G ℂ y)) (regularCoeff (ψ i) (w j)) = _
      rw [regularCoeff_evalAt, hc, Matrix.mul_diagonal, mul_comm, ← Algebra.smul_def,
        regularCoeff_smul]
      rfl)
  rw [Matrix.det_transpose, Matrix.trace_diagonal, ← map_sum, ← Algebra.smul_def] at h
  exact h

end FurtherTheorems.PuncturedSurface

end

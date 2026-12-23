/-
Scalings with given weights of generators.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.BracketGenerators
import Canon.FurtherTheorems.MooreTachikawa.Basic

/-!
# Weights of generators

A scaling of a Poisson algebra is given by the weights of generators, when the bracket has weight
`-2` on them.

## Main definitions

* `FurtherTheorems.MooreTachikawa.Scaling.weightSpace`: the functions of a given weight.
* `FurtherTheorems.MooreTachikawa.Scaling.ofWeights`: the scaling with given weights of generators.
-/

noncomputable section

open TensorProduct
open GarsideBaxter.MooreTachikawa (map_bracket_of_adjoin_eq_top)
open LaurentPolynomial (T)

namespace FurtherTheorems.MooreTachikawa.Scaling

variable {A ι : Type} [CommRing A] [Algebra ℂ A]

/-- The functions to which the algebra map `c` gives the weight `n`. -/
def weightSpace (c : A →ₐ[ℂ] A ⊗[ℂ] LaurentPolynomial ℂ) (n : ℤ) : Submodule ℂ A :=
  LinearMap.eqLocus c.toLinearMap ((TensorProduct.mk ℂ A _).flip (T n))

variable {P : PoissonAlgebra ℂ A} {x : ι → A} {w : ι → ℤ}
  {c : A →ₐ[ℂ] A ⊗[ℂ] LaurentPolynomial ℂ}

/-- The functions of weight `n`. -/
theorem mem_weightSpace {y : A} {n : ℤ} : y ∈ weightSpace c n ↔ c y = y ⊗ₜ T n :=
  Iff.rfl

/-- Weights add up in products. -/
theorem mul_mem_weightSpace {y z : A} {m n k : ℤ} (hy : y ∈ weightSpace c m)
    (hz : z ∈ weightSpace c n) (hk : m + n = k) : y * z ∈ weightSpace c k := by
  rw [mem_weightSpace] at *
  rw [map_mul, hy, hz, Algebra.TensorProduct.tmul_mul_tmul, ← LaurentPolynomial.T_add, hk]

/-- The comodule of an algebra map that gives weights to generators. -/
def weightComodule (hx : Algebra.adjoin ℂ (Set.range x) = ⊤)
    (hc : ∀ i, x i ∈ weightSpace c (w i)) : RightComodule ℂ (LaurentPolynomial ℂ) A :=
  .ofAlgHom c
    (LinearMap.ext fun a ↦ DFunLike.congr_fun (AlgHom.ext_of_adjoin_eq_top
      (φ₁ := (Algebra.TensorProduct.assoc ℂ ℂ ℂ A _ _).toAlgHom.comp
        ((Algebra.TensorProduct.map c (AlgHom.id ℂ _)).comp c))
      (φ₂ := (Algebra.TensorProduct.map (AlgHom.id ℂ _) (Bialgebra.comulAlgHom ℂ _)).comp c) hx (by
        rintro _ ⟨i, rfl⟩
        simp [mem_weightSpace.1 (hc i)])) a)
    (LinearMap.ext fun a ↦ DFunLike.congr_fun (AlgHom.ext_of_adjoin_eq_top
      (φ₁ := (Algebra.TensorProduct.rid ℂ ℂ A).toAlgHom.comp
        ((Algebra.TensorProduct.map (AlgHom.id ℂ _) (Bialgebra.counitAlgHom ℂ _)).comp c))
      (φ₂ := AlgHom.id ℂ A) hx (by
        rintro _ ⟨i, rfl⟩
        simp [mem_weightSpace.1 (hc i)])) a)

/-- A point acts on a function of weight `n` by the value of the monomial of degree `n`. -/
theorem formAction_weightComodule (hx : Algebra.adjoin ℂ (Set.range x) = ⊤)
    (hc : ∀ i, x i ∈ weightSpace c (w i)) (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) {y : A} {n : ℤ}
    (hy : y ∈ weightSpace c n) :
    (weightComodule hx hc).formAction t.toLinearMap y = t (T n) • y :=
  (congrArg (fun z ↦ TensorProduct.rid ℂ A (t.toLinearMap.lTensor A z)) hy).trans (by simp)

/-- The scaling with given weights of generators, of a bracket that has weight `-2` on them. -/
def ofWeights (hx : Algebra.adjoin ℂ (Set.range x) = ⊤) (hc : ∀ i, x i ∈ weightSpace c (w i))
    (hP : ∀ i j, P.bracket (x i) (x j) ∈ weightSpace c (w i + w j - 2)) : Scaling P where
  coaction := weightComodule hx hc
  coact_one := map_one c
  coact_mul := map_mul c
  scale_bracket t a b := by
    have hC : (weightComodule hx hc).IsAlgebraCoaction := ⟨map_one c, map_mul c⟩
    have hact : ∀ {y n}, y ∈ weightSpace c n → hC.point t y = t (T n) • y := fun h ↦
      (hC.point_apply t _).trans (formAction_weightComodule hx hc t h)
    let Q : PoissonAlgebra ℂ A :=
      { bracket := t (T 2) • P.bracket
        bracket_self := fun a ↦ by simp [P.bracket_self]
        jacobi := fun a b c ↦ by
          simp only [LinearMap.smul_apply, map_smul, P.jacobi a b c, smul_add]
        leibniz := fun a b c ↦ by simp [P.leibniz, smul_add] }
    refine (map_smul (hC.point t) _ _).symm.trans
      (map_bracket_of_adjoin_eq_top Q P (hC.point t) hx ?_ a b)
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    show hC.point t (t (T 2) • P.bracket (x i) (x j)) = _
    rw [map_smul, hact (hP i j), hact (hc i), hact (hc j), map_smul, map_smul,
      LinearMap.smul_apply, smul_smul, smul_smul, ← map_mul, ← map_mul, ← LaurentPolynomial.T_add,
      ← LaurentPolynomial.T_add, add_sub_cancel, add_comm (w j)]

/-- A point acts on a function of weight `n` by the value of the monomial of degree `n`. -/
theorem ofWeights_act (hx : Algebra.adjoin ℂ (Set.range x) = ⊤)
    (hc : ∀ i, x i ∈ weightSpace c (w i))
    (hP : ∀ i j, P.bracket (x i) (x j) ∈ weightSpace c (w i + w j - 2))
    (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) {y : A} {n : ℤ} (hy : y ∈ weightSpace c n) :
    (ofWeights hx hc hP).act t y = t (T n) • y :=
  (act_apply _ t y).trans (formAction_weightComodule hx hc t hy)

end FurtherTheorems.MooreTachikawa.Scaling

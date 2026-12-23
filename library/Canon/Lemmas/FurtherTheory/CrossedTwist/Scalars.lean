/-
The scalars of the translations of a crossed category with a twisted associativity constraint.
-/
import Canon.Lemmas.TensorCat.GroupTheoretical.ConjugateCochain
import Mathlib.Tactic.Group
import Mathlib.Tactic.Abel

/-!
# Scalars of a twisted crossed category

For a normalised 3-cocycle `ω`, multiplying associators by `ω` and keeping the crossed braiding
forces the tensor structure of the translation by `g` on degrees `h`, `l` to change by
`tensorScalar ω g h l` and the inverse composition of the translations by `g`, `h` on degree `l`
by `compScalar ω g h l`. These functions satisfy the identities that make the result a braided
crossed category again.
-/

namespace FurtherTheory.CrossedTwist

open groupCohomology

variable {G M : Type*} [Group G] [CommGroup M] (ω : G → G → G → M)

/-- The factor on the tensor structure of the translation by `g` at degrees `h`, `l`. -/
def tensorScalar (g h l : G) : M :=
  ω g h l * ω (g * h * g⁻¹) (g * l * g⁻¹) g * (ω (g * h * g⁻¹) g l)⁻¹

/-- The factor on the inverse of the composition of the translations by `g`, `h` at degree `l`. -/
def compScalar (g h l : G) : M :=
  ω g h l * ω (g * (h * l * h⁻¹) * g⁻¹) g h * (ω g (h * l * h⁻¹) h)⁻¹

variable {ω} (hω : IsNormalizedMulCocycle₃ ω)

include hω in
/-- The tensor factor is `1` when the first degree is `1`. -/
theorem tensorScalar_one_left (g l : G) : tensorScalar ω g 1 l = 1 := by
  simp [tensorScalar, hω.2, hω.map_one_fst]

include hω in
/-- The tensor factor is `1` when the second degree is `1`. -/
theorem tensorScalar_one_right (g h : G) : tensorScalar ω g h 1 = 1 := by
  simp [tensorScalar, hω.2, hω.map_one_thd]

include hω in
/-- The composition factor is `1` at degree `1`. -/
theorem compScalar_one (g h : G) : compScalar ω g h 1 = 1 := by
  simp [compScalar, hω.2, hω.map_one_thd, hω.map_one_fst]

include hω in
/-- The composition factor is `1` for two identity elements. -/
theorem compScalar_one_one (l : G) : compScalar ω 1 1 l = 1 := by
  simp [compScalar, hω.2, hω.map_one_thd]

/-- The defect of the cocycle equation, additively. -/
private def defect (ω : G → G → G → M) (p q r s : G) : Additive M :=
  Additive.ofMul (ω (p * q) r s) + Additive.ofMul (ω p q (r * s)) -
    (Additive.ofMul (ω p q r) + Additive.ofMul (ω p (q * r) s) + Additive.ofMul (ω q r s))

private theorem defect_eq_zero (h : IsMulCocycle₃B ω) (p q r s : G) : defect ω p q r s = 0 :=
  sub_eq_zero.2 (congrArg Additive.ofMul (h p q r s))

private theorem conj_mul_conj (g a b : G) :
    g * a * g⁻¹ * (g * b * g⁻¹) = g * (a * b) * g⁻¹ := by group

include hω in
/-- The tensor factors turn the cocycle into its conjugate: twisted associativity of a
translation. -/
theorem tensorScalar_assoc (g h l m : G) :
    tensorScalar ω g h l * tensorScalar ω g (h * l) m * ω h l m =
      ω (g * h * g⁻¹) (g * l * g⁻¹) (g * m * g⁻¹) *
        (tensorScalar ω g l m * tensorScalar ω g h (l * m)) := by
  let a := g * h * g⁻¹
  let b := g * l * g⁻¹
  let c := g * m * g⁻¹
  refine Additive.ofMul.injective (sub_eq_zero.1 ?_)
  calc _ = -defect ω g h l m + defect ω a g l m - defect ω a b g m + defect ω a b c g := by
        simp only [tensorScalar, defect, a, b, c, ofMul_mul, ofMul_inv, inv_mul_cancel_right,
          conj_mul_conj]
        abel
    _ = 0 := by simp [defect_eq_zero hω.1]

include hω in
/-- The composition factors correct the tensor factors of two translations to that of their
product. -/
theorem compScalar_tensor (g h a b : G) :
    tensorScalar ω g (h * a * h⁻¹) (h * b * h⁻¹) * tensorScalar ω h a b *
        (compScalar ω g h a * compScalar ω g h b) =
      tensorScalar ω (g * h) a b * compScalar ω g h (a * b) := by
  let u := h * a * h⁻¹
  let v := h * b * h⁻¹
  let U := g * u * g⁻¹
  let V := g * v * g⁻¹
  have e : ∀ x : G, g * h * x * (g * h)⁻¹ = g * (h * x * h⁻¹) * g⁻¹ := fun x => by group
  refine Additive.ofMul.injective (sub_eq_zero.1 ?_)
  calc _ = -defect ω g h a b + defect ω g u h b - defect ω g u v h - defect ω U g h b +
        defect ω U g v h - defect ω U V g h := by
        simp only [tensorScalar, compScalar, defect, u, v, U, V, ofMul_mul, ofMul_inv,
          inv_mul_cancel_right, conj_mul_conj, e]
        abel
    _ = 0 := by simp [defect_eq_zero hω.1]

include hω in
/-- The composition factors are associative. -/
theorem compScalar_assoc (g h l x : G) :
    compScalar ω g h (l * x * l⁻¹) * compScalar ω (g * h) l x =
      compScalar ω h l x * compScalar ω g (h * l) x := by
  let p := l * x * l⁻¹
  let q := h * p * h⁻¹
  let P := g * q * g⁻¹
  have e : ∀ y : G, g * h * y * (g * h)⁻¹ = g * (h * y * h⁻¹) * g⁻¹ := fun y => by group
  have e' : h * l * x * (h * l)⁻¹ = h * (l * x * l⁻¹) * h⁻¹ := by group
  refine Additive.ofMul.injective (sub_eq_zero.1 ?_)
  calc _ = -defect ω P g h l + defect ω g q h l - defect ω g h p l + defect ω g h l x := by
        simp only [compScalar, defect, p, q, P, ofMul_mul, ofMul_inv, inv_mul_cancel_right, e, e']
        abel
    _ = 0 := by simp [defect_eq_zero hω.1]

/-- The factors fit the compatibility of the crossed braiding with the action: this holds for
every function `ω`. -/
theorem scalar_action (g h l : G) :
    tensorScalar ω g (h * l * h⁻¹) h * compScalar ω g h l =
      tensorScalar ω g h l * compScalar ω (g * h * g⁻¹) g l := by
  have e : g * h * g⁻¹ * (g * l * g⁻¹) * (g * h * g⁻¹)⁻¹ = g * (h * l * h⁻¹) * g⁻¹ := by group
  simp only [tensorScalar, compScalar, e]
  refine Additive.ofMul.injective ?_
  simp only [ofMul_mul, ofMul_inv]
  abel

end FurtherTheory.CrossedTwist

/-
The value of a Heegaard diagram code for a Hopf algebra and for its dual.
-/
import Canon.Kuperberg.Invariant
import Canon.Lemmas.Kuperberg.Contraction
import Canon.Lemmas.Hopf.DualIntegral

/-!
# Kuperberg's rule and the dual Hopf algebra

Kuperberg's rule for a Hopf algebra `A` puts coproducts on the lower circles and products on the
upper circles of a Heegaard diagram. The dual Hopf algebra exchanges products and coproducts, so
its rule on the diagram turned upside down gives the same scalar.

## Main results

* `Kuperberg.codeValue_eq_of_basis`: the value of a valid code does not depend on the basis.
* `Kuperberg.codeValue_smul`: the effect of rescaling the element of the lower circles and the
  form of the upper circles.
* `Kuperberg.codeValue_dual`: the value of a code for the dual Hopf algebra, with lower and upper
  circles exchanged, is the value for the Hopf algebra.
-/

open WithConv Module

namespace Kuperberg

open IsValue (codeValue)

section Basis

variable {k H : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]
variable {ι ι' X : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype X]
  [DecidableEq X]

/-- The value of a code in which every crossing occurs exactly once on the lower and exactly once
on the upper circles does not depend on the basis. -/
theorem codeValue_eq_of_basis (b : Basis ι k H) (b' : Basis ι' k H) (Λ : H) (μ : H →ₗ[k] k)
    (lower upper : List (List X)) (ε : X → ℤˣ) (hl : ∀ x, lower.flatten.count x = 1)
    (hu : ∀ x, upper.flatten.count x = 1) :
    codeValue b Λ μ lower upper ε = codeValue b' Λ μ lower upper ε :=
  contraction_eq_of_basis b b' _ _ _
    (by simpa [List.map_map, Function.comp_def] using hl)
    (by simpa [List.map_map, Function.comp_def] using hu)

end Basis

section Smul

variable {k H : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]
variable {ι X : Type*} [Fintype ι] [Fintype X] [DecidableEq X]

/-- Multiplying a constant into every factor multiplies the product by a power. -/
theorem prod_map_const_mul {α : Type*} (c : k) (f : α → k) (l : List α) :
    (l.map fun x => c * f x).prod = c ^ l.length * (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.length_cons,
      pow_succ]
    ring

/-- Rescaling the element on the lower circles and the form on the upper circles multiplies the
value of a code by one factor for every circle. -/
theorem codeValue_smul (b : Basis ι k H) (c d : k) (Λ : H) (μ : H →ₗ[k] k)
    (lower upper : List (List X)) (ε : X → ℤˣ) :
    codeValue b (c • Λ) (d • μ) lower upper ε =
      c ^ lower.length * d ^ upper.length * codeValue b Λ μ lower upper ε := by
  unfold codeValue contraction circleWeight
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [List.map_map, List.map_map, List.map_map, List.map_map]
  have h1 : (lower.map ((fun p : H × List X =>
        ((p.2.map fun x => toConv (b.coord (a x))).prod) p.1) ∘ fun l => (c • Λ, l))) =
      lower.map fun l => c * ((l.map fun x => toConv (b.coord (a x))).prod) Λ := by
    refine List.map_congr_left fun l _ => ?_
    simp only [Function.comp_apply]
    rw [map_smul, smul_eq_mul]
  have h2 : (upper.map ((fun p : (H →ₗ[k] k) × List X =>
        p.1 ((p.2.map fun x => (if ε x = 1 then LinearMap.id else HopfAlgebra.antipode k)
          (b (a x))).prod)) ∘ fun l => (d • μ, l))) =
      upper.map fun l => d * μ ((l.map fun x =>
        (if ε x = 1 then LinearMap.id else HopfAlgebra.antipode k) (b (a x))).prod) := by
    refine List.map_congr_left fun l _ => ?_
    simp only [Function.comp_apply]
    rw [LinearMap.smul_apply, smul_eq_mul]
  rw [h1, h2, prod_map_const_mul, prod_map_const_mul]
  simp only [Function.comp_def]
  ring

end Smul

section Self

variable {k : Type*} [Field k] {X : Type*} [Fintype X] [DecidableEq X]

/-- For the field as a Hopf algebra over itself, with the unit on the lower circles and the
identity form on the upper circles, every code has the value `1`. -/
theorem codeValue_self (lower upper : List (List X)) (ε : X → ℤˣ) :
    codeValue (Basis.singleton (Fin 1) k) (1 : k) LinearMap.id lower upper ε = 1 := by
  unfold codeValue contraction circleWeight
  have hc : ∀ i, toConv ((Basis.singleton (Fin 1) k).coord i) = 1 := by
    intro i
    apply WithConv.ext
    ext
    simp [LinearMap.convOne_def]
  have h1 : ∀ l : List (List X), (l.map (1 : List X → k)).prod = 1 := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => simp [ih]
  have h2 : ((fun c : (k →ₗ[k] k) × List X => c.1 1) ∘ fun c => (LinearMap.id, c)) =
      (1 : List X → k) := by
    funext c
    simp
  simp [hc, h1, h2]

end Self

variable {k A : Type*} [CommSemiring k] [Semiring A] [HopfAlgebra k A] [Module.Free k A]
  [Module.Finite k A]
variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]

/-- **Duality for the value of a code.** The value of a code for the dual Hopf algebra, with the
lower and upper circles exchanged, the form `μ` as element of the dual and the evaluation at `Λ`
as form on the dual, is the value of the code for the Hopf algebra itself. -/
theorem codeValue_dual (b : Basis ι k A) (Λ : A) (μ : A →ₗ[k] k) (lower upper : List (List X))
    (ε : X → ℤˣ) (hl : ∀ x, lower.flatten.count x = 1) (hu : ∀ x, upper.flatten.count x = 1) :
    codeValue (H := Hopf.Dual k A) (b.dualBasis.map (WithConv.linearEquiv k (A →ₗ[k] k)).symm)
        (toConv μ) (Hopf.Dual.eval k A Λ) upper lower ε =
      codeValue b Λ μ lower upper ε := by
  unfold codeValue
  have h := contraction_dual (H' := Hopf.Dual k A) b (WithConv.linearEquiv k (A →ₗ[k] k))
    (fun _ _ => rfl) rfl (Hopf.Dual.toConv_eval_mul k A) (Hopf.Dual.toConv_eval_one k A)
    (lower.map fun c => (Λ, c)) (upper.map fun c => (μ, c))
    (fun x => if ε x = 1 then LinearMap.id else HopfAlgebra.antipode k)
    (fun x => if ε x = 1 then LinearMap.id else HopfAlgebra.antipode k)
    (fun x h' => by
      split_ifs
      · rfl
      · rfl)
    (by simpa [List.map_map, Function.comp_def] using hl)
    (by simpa [List.map_map, Function.comp_def] using hu)
  rw [← h]
  simp only [List.map_map, Function.comp_def]
  rfl

end Kuperberg

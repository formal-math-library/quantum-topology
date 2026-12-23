/-
Kuperberg's rule is multiplicative under the disjoint union of codes.
-/
import Canon.Lemmas.Kuperberg.Relabel

/-!
# The disjoint union of two codes

The connected sum of two Heegaard diagrams has the circles and the crossings of both diagrams,
and no crossing between a circle of one and a circle of the other: its code is the disjoint
union of the two codes. Kuperberg's contraction of the disjoint union of two decorated codes is
the product of the two contractions, since the sum over the basis indices at the crossings
splits into a sum for each code.

## Main results

* `Kuperberg.contraction_sum`: the contraction of the disjoint union of two decorated codes is
  the product of the contractions.
* `Kuperberg.codeValue_sum`: the value of the disjoint union of two codes is the product of the
  values.
-/

open WithConv

namespace Kuperberg

open IsValue (codeValue)

variable {k H : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]
variable {ι X Y : Type*}

/-- The weight of two families of circles put together is the product of the weights. -/
theorem circleWeight_append {A D : Type*} [Monoid A] (φ : D → A → k)
    (c₁ c₂ : List (D × List X)) (m : X → A) :
    circleWeight φ (c₁ ++ c₂) m = circleWeight φ c₁ m * circleWeight φ c₂ m := by
  simp [circleWeight]

variable [Fintype ι] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The contraction of the disjoint union of two decorated codes, with crossings `X` and `Y`,
is the product of the two contractions. -/
theorem contraction_sum (b : Module.Basis ι k H)
    (lower₁ : List (H × List X)) (upper₁ : List ((H →ₗ[k] k) × List X)) (f₁ : X → H →ₗ[k] H)
    (lower₂ : List (H × List Y)) (upper₂ : List ((H →ₗ[k] k) × List Y)) (f₂ : Y → H →ₗ[k] H) :
    contraction b
        ((lower₁.map fun c => (c.1, c.2.map Sum.inl)) ++
          lower₂.map fun c => (c.1, c.2.map Sum.inr))
        ((upper₁.map fun c => (c.1, c.2.map Sum.inl)) ++
          upper₂.map fun c => (c.1, c.2.map Sum.inr))
        (Sum.elim f₁ f₂) =
      contraction b lower₁ upper₁ f₁ * contraction b lower₂ upper₂ f₂ := by
  unfold contraction
  rw [← (Equiv.sumArrowEquivProdArrow X Y ι).symm.sum_comp, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
  rw [circleWeight_append, circleWeight_append, circleWeight_map, circleWeight_map,
    circleWeight_map, circleWeight_map]
  simp only [Function.comp_def, Equiv.sumArrowEquivProdArrow_symm_apply_inl,
    Equiv.sumArrowEquivProdArrow_symm_apply_inr, Sum.elim_inl, Sum.elim_inr]
  ring

/-- The value of the disjoint union of two codes, the code of the connected sum of two Heegaard
diagrams, is the product of the values of the two codes. -/
theorem codeValue_sum (b : Module.Basis ι k H) (Λ : H) (μ : H →ₗ[k] k)
    (lower₁ upper₁ : List (List X)) (ε₁ : X → ℤˣ) (lower₂ upper₂ : List (List Y))
    (ε₂ : Y → ℤˣ) :
    codeValue b Λ μ (lower₁.map (List.map Sum.inl) ++ lower₂.map (List.map Sum.inr))
        (upper₁.map (List.map Sum.inl) ++ upper₂.map (List.map Sum.inr)) (Sum.elim ε₁ ε₂) =
      codeValue b Λ μ lower₁ upper₁ ε₁ * codeValue b Λ μ lower₂ upper₂ ε₂ := by
  unfold codeValue
  have h := contraction_sum b (lower₁.map fun c => (Λ, c)) (upper₁.map fun c => (μ, c))
    (fun x => if ε₁ x = 1 then LinearMap.id else HopfAlgebra.antipode k)
    (lower₂.map fun c => (Λ, c)) (upper₂.map fun c => (μ, c))
    (fun y => if ε₂ y = 1 then LinearMap.id else HopfAlgebra.antipode k)
  simp only [List.map_map, Function.comp_def, List.map_append] at h ⊢
  rw [← h]
  congr 1
  funext z
  cases z <;> rfl

end Kuperberg

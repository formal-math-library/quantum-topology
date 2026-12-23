import Canon.Lemmas.Links2.Proofs.RootSystem.TypeAAlternant
import Canon.Other.Proofs.Lemmas.LinearAlgebra.Alternant

/-!
# Alternants on the torus and Weyl alternants of type `A`

The alternant `Canon.alternant γ x` is the determinant of the powers `x j ^ γ i` of `n + 1` numbers
on the unit circle.  When their product is `1`, so that they are a point of the maximal torus of
`SU(n + 1)`, they give a character `χ` of the weight lattice of type `A_n`, and the alternant is
the value at `χ` of the official Weyl alternant of the weight of `γ`.  Any point of the torus of
`U(n + 1)` is such a point times a number `c`, and then a power of `c` appears as a factor.

## Main results

* `alternant_eq_lift`: the alternant at a character of the weight lattice.
* `exists_character_iff`: the points that come from a character are those of product `1`.
* `exists_alternant_eq`: the formula at any point of the torus.
-/

open QuantumGroup QuantumGroup.CartanDatum

noncomputable section

namespace Published2.Links.TorusAlternant

variable {n : ℕ}

/-- The coordinates of a character of the weight lattice of type `A_n`: its values at the weights
of the unit vectors, a point of the torus. -/
def coordinates (χ : Multiplicative (Fin n → ℤ) →* Circle) (j : Fin (n + 1)) : Circle :=
  χ (.ofAdd (typeAWeight n (Pi.single j 1)))

/-- The value of a character at the weight of a vector, in its coordinates. -/
theorem apply_typeAWeight (χ : Multiplicative (Fin n → ℤ) →* Circle) (f : Fin (n + 1) → ℤ) :
    χ (.ofAdd (typeAWeight n f)) = ∏ j, coordinates χ j ^ f j := by
  have h : f = ∑ j, f j • (Pi.single j (1 : ℤ) : Fin (n + 1) → ℤ) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h, map_sum, ofAdd_sum, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_zsmul, ofAdd_zsmul, map_zpow]
  rfl

/-- **The alternant at a character of the weight lattice is the value of the official Weyl
alternant** of type `A_n`. -/
theorem alternant_eq_lift (χ : Multiplicative (Fin n → ℤ) →* Circle) (γ : Fin (n + 1) → ℤ) :
    Canon.alternant γ (coordinates χ) =
      AddMonoidAlgebra.lift ℤ ℂ (Fin n → ℤ) (Circle.coeHom.comp χ)
        ((typeA n).weylAlternant (typeAWeight n γ)) := by
  rw [TypeAAlternant.weylAlternant_typeAWeight, typeAAlternant, map_sum,
    Canon.alternant_eq_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hc : ∀ z : Circle, Circle.coeHom z = z := fun _ => rfl
  rw [AddMonoidAlgebra.lift_single, MonoidHom.comp_apply, apply_typeAWeight, map_prod]
  simp [hc]

/-- The points of the torus that come from a character of the weight lattice are those whose
coordinates have product `1`. -/
theorem exists_character_iff {x : Fin (n + 1) → Circle} :
    (∃ χ : Multiplicative (Fin n → ℤ) →* Circle, coordinates χ = x) ↔ ∏ j, x j = 1 := by
  constructor
  · rintro ⟨χ, rfl⟩
    have h := apply_typeAWeight χ fun _ => 1
    rw [show typeAWeight n (fun _ => 1) = 0 by ext i; simp, ofAdd_zero, map_one] at h
    simpa using h.symm
  · intro hx
    let g : (Fin (n + 1) → ℤ) →+ Additive Circle :=
      { toFun := fun f => .ofMul (∏ j, x j ^ f j)
        map_zero' := by simp
        map_add' := fun f f' => by simp [zpow_add, Finset.prod_mul_distrib] }
    have hg : (typeAWeight n).ker ≤ g.ker := fun f hf => by
      have h0 : ∀ j, f j = f 0 := fun j => by
        induction j using Fin.induction with
        | zero => rfl
        | succ i ih => exact (sub_eq_zero.1 (congrFun hf i)).symm.trans ih
      refine congrArg Additive.ofMul ?_
      rw [Finset.prod_congr rfl fun j _ => by rw [h0 j], Finset.prod_zpow, hx, one_zpow]
    refine ⟨AddMonoidHom.toMultiplicativeLeft ((typeAWeight n).liftOfSurjective
      (TypeAAlternant.typeAWeight_surjective n) ⟨g, hg⟩), funext fun j => ?_⟩
    refine (congrArg Additive.toMul
      (AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨g, hg⟩ (Pi.single j 1))).trans ?_
    refine (Finset.prod_eq_single j (fun i _ hi => ?_) fun h => absurd (Finset.mem_univ j) h).trans
      ?_
    · rw [Pi.single_eq_of_ne hi, zpow_zero]
    · rw [Pi.single_eq_same, zpow_one]

/-- A common factor of the coordinates comes out of the alternant. -/
theorem alternant_const_mul (c : Circle) (γ : Fin n → ℤ) (x : Fin n → Circle) :
    Canon.alternant γ (fun j => c * x j) = (c : ℂ) ^ (∑ i, γ i) * Canon.alternant γ x := by
  rw [Canon.alternant_eq_sum, Canon.alternant_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h : ∏ i, (c : ℂ) ^ γ (σ i) = (c : ℂ) ^ (∑ i, γ i) := by
    rw [← Equiv.sum_comp σ γ]
    induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
    | empty => simp
    | cons i s hi ih => rw [Finset.prod_cons, Finset.sum_cons, zpow_add₀ c.coe_ne_zero, ih]
  simp only [Circle.coe_mul, mul_zpow, Finset.prod_mul_distrib, h]
  ring

/-- **The alternant at any point of the torus.**  The point is a number `c` times a point that comes
from a character `χ` of the weight lattice, and the alternant is a power of `c` times the value at
`χ` of the official Weyl alternant of type `A_n`. -/
theorem exists_alternant_eq (x : Fin (n + 1) → Circle) :
    ∃ (c : Circle) (χ : Multiplicative (Fin n → ℤ) →* Circle), (∀ j, x j = c * coordinates χ j) ∧
      ∀ γ : Fin (n + 1) → ℤ, Canon.alternant γ x = (c : ℂ) ^ (∑ i, γ i) *
        AddMonoidAlgebra.lift ℤ ℂ (Fin n → ℤ) (Circle.coeHom.comp χ)
          ((typeA n).weylAlternant (typeAWeight n γ)) := by
  obtain ⟨c, hc⟩ : ∃ c : Circle, c ^ (n + 1) = ∏ j, x j := by
    obtain ⟨t, ht⟩ := Circle.exp_surjective (∏ j, x j)
    refine ⟨Circle.exp (t / (n + 1)), ?_⟩
    rw [← ht, ← Circle.exp_natCast_mul]
    congr 1
    push_cast
    field_simp
  obtain ⟨χ, hχ⟩ := exists_character_iff.2 (show ∏ j, c⁻¹ * x j = 1 by
    rw [Finset.prod_mul_distrib, ← hc]; simp)
  have hx : x = fun j => c * coordinates χ j := funext fun j => by simp [hχ]
  exact ⟨c, χ, congrFun hx, fun γ => by rw [← alternant_eq_lift, ← alternant_const_mul, ← hx]⟩

end Published2.Links.TorusAlternant

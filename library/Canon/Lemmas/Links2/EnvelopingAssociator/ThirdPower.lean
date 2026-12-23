import Canon.Lemmas.DrinfeldCategory.Constraint
import Canon.Lemmas.Lie.TripleCocycle

/-!
# The linearised pentagon and hexagon relations on elements of the third tensor power

* `pentagon_terms_legι`, `hexagon_terms_legι`: the homomorphisms from the third tensor power of
  `U(g)` that occur in the linearised pentagon and hexagon relations, on an element `x` of `g`
  placed in one of the three factors.
* `sq_tmul_sub_relations`: the element `x² ⊗ x ⊗ x - x ⊗ x ⊗ x²` satisfies the two relations and
  is sent to `0` by the counit in the middle factor.
-/

namespace UniversalEnvelopingAlgebra

open scoped TensorProduct

universe u v

section Terms

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]

/-- The five homomorphisms of the pentagon relation on `x` placed in one factor. -/
theorem pentagon_terms_legι (x : g) :
    (legs k g (Fin.succEmb 3) (legι k g 3 0 x) = legι k g 4 1 x ∧
      legs k g (Fin.succEmb 3) (legι k g 3 1 x) = legι k g 4 2 x ∧
      legs k g (Fin.succEmb 3) (legι k g 3 2 x) = legι k g 4 3 x) ∧
    (comulAt k g (0 : Fin 3) (legι k g 3 0 x) = legι k g 4 0 x + legι k g 4 1 x ∧
      comulAt k g (0 : Fin 3) (legι k g 3 1 x) = legι k g 4 2 x ∧
      comulAt k g (0 : Fin 3) (legι k g 3 2 x) = legι k g 4 3 x) ∧
    (comulAt k g (1 : Fin 3) (legι k g 3 0 x) = legι k g 4 0 x ∧
      comulAt k g (1 : Fin 3) (legι k g 3 1 x) = legι k g 4 1 x + legι k g 4 2 x ∧
      comulAt k g (1 : Fin 3) (legι k g 3 2 x) = legι k g 4 3 x) ∧
    (comulAt k g (2 : Fin 3) (legι k g 3 0 x) = legι k g 4 0 x ∧
      comulAt k g (2 : Fin 3) (legι k g 3 1 x) = legι k g 4 1 x ∧
      comulAt k g (2 : Fin 3) (legι k g 3 2 x) = legι k g 4 2 x + legι k g 4 3 x) ∧
    (legs k g Fin.castSuccEmb (legι k g 3 0 x) = legι k g 4 0 x ∧
      legs k g Fin.castSuccEmb (legι k g 3 1 x) = legι k g 4 1 x ∧
      legs k g Fin.castSuccEmb (legι k g 3 2 x) = legι k g 4 2 x) := by
  have h1 : ∀ (i j : Fin 3) (a : Fin 4),
      (Finset.univ.filter fun l : Fin 4 => some (i.predAbove l) = some j) = {a} →
      comulAt k g i (legι k g 3 j x) = legι k g 4 a x := fun i j a h => by
    rw [comulAt_legι_of_filter k g i j x {a} h, Finset.sum_singleton]
  have h2 : ∀ (i j : Fin 3) (a b : Fin 4), a ≠ b →
      (Finset.univ.filter fun l : Fin 4 => some (i.predAbove l) = some j) = {a, b} →
      comulAt k g i (legι k g 3 j x) = legι k g 4 a x + legι k g 4 b x := fun i j a b hab h => by
    rw [comulAt_legι_of_filter k g i j x {a, b} h, Finset.sum_pair hab]
  exact ⟨⟨legs_apply_legι k g _ 0 x, legs_apply_legι k g _ 1 x, legs_apply_legι k g _ 2 x⟩,
    ⟨h2 0 0 0 1 (by decide) (by decide), h1 0 1 2 (by decide), h1 0 2 3 (by decide)⟩,
    ⟨h1 1 0 0 (by decide), h2 1 1 1 2 (by decide) (by decide), h1 1 2 3 (by decide)⟩,
    ⟨h1 2 0 0 (by decide), h1 2 1 1 (by decide), h2 2 2 2 3 (by decide) (by decide)⟩,
    ⟨legs_apply_legι k g _ 0 x, legs_apply_legι k g _ 1 x, legs_apply_legι k g _ 2 x⟩⟩

/-- The permutations `ψ ↦ ψ³¹²` and `ψ ↦ ψ¹³²` of the factors on `x` placed in one factor. -/
theorem hexagon_terms_legι (x : g) :
    (legs k g (finRotate 3).symm.toEmbedding (legι k g 3 0 x) = legι k g 3 2 x ∧
      legs k g (finRotate 3).symm.toEmbedding (legι k g 3 1 x) = legι k g 3 0 x ∧
      legs k g (finRotate 3).symm.toEmbedding (legι k g 3 2 x) = legι k g 3 1 x) ∧
    (legs k g (Equiv.swap (1 : Fin 3) 2).toEmbedding (legι k g 3 0 x) = legι k g 3 0 x ∧
      legs k g (Equiv.swap (1 : Fin 3) 2).toEmbedding (legι k g 3 1 x) = legι k g 3 2 x ∧
      legs k g (Equiv.swap (1 : Fin 3) 2).toEmbedding (legι k g 3 2 x) = legι k g 3 1 x) := by
  have h : ∀ (e : Equiv.Perm (Fin 3)) (i j : Fin 3), e i = j →
      legs k g e.toEmbedding (legι k g 3 i x) = legι k g 3 j x := fun e i j h => by
    rw [legs_apply_legι, ← h]
    rfl
  exact ⟨⟨h _ _ _ (by decide), h _ _ _ (by decide), h _ _ _ (by decide)⟩,
    ⟨h _ _ _ (by decide), h _ _ _ (by decide), h _ _ _ (by decide)⟩⟩

end Terms

section Square

/-- Identities in a ring whose elements commute. -/
private theorem relations_of_mul_comm {A : Type*} [Ring A] (h : ∀ x y : A, x * y = y * x)
    (a b c d : A) :
    b ^ 2 * c * d - b * c * d ^ 2 - ((a + b) ^ 2 * c * d - (a + b) * c * d ^ 2) +
          (a ^ 2 * (b + c) * d - a * (b + c) * d ^ 2) -
        (a ^ 2 * b * (c + d) - a * b * (c + d) ^ 2) + (a ^ 2 * b * c - a * b * c ^ 2) = 0 ∧
      c ^ 2 * a * b - c * a * b ^ 2 - (a ^ 2 * c * b - a * c * b ^ 2) +
        (a ^ 2 * b * c - a * b * c ^ 2) = 0 := by
  let : CommRing A := { ‹Ring A› with mul_comm := h }
  constructor <;> ring

/-- Identities between four commuting elements of a ring. -/
private theorem relations_of_commute {A : Type*} [Ring A] (v : Fin 4 → A)
    (h : ∀ i j, Commute (v i) (v j)) :
    v 1 ^ 2 * v 2 * v 3 - v 1 * v 2 * v 3 ^ 2 -
            ((v 0 + v 1) ^ 2 * v 2 * v 3 - (v 0 + v 1) * v 2 * v 3 ^ 2) +
          (v 0 ^ 2 * (v 1 + v 2) * v 3 - v 0 * (v 1 + v 2) * v 3 ^ 2) -
        (v 0 ^ 2 * v 1 * (v 2 + v 3) - v 0 * v 1 * (v 2 + v 3) ^ 2) +
        (v 0 ^ 2 * v 1 * v 2 - v 0 * v 1 * v 2 ^ 2) = 0 ∧
      v 2 ^ 2 * v 0 * v 1 - v 2 * v 0 * v 1 ^ 2 - (v 0 ^ 2 * v 2 * v 1 - v 0 * v 2 * v 1 ^ 2) +
        (v 0 ^ 2 * v 1 * v 2 - v 0 * v 1 * v 2 ^ 2) = 0 := by
  have hc : IsMulCommutative (Algebra.adjoin ℤ (Set.range v)) :=
    Algebra.isMulCommutative_adjoin ℤ (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact (h i j).eq)
  have h1 := relations_of_mul_comm (fun x y => hc.is_comm.comm x y)
    ⟨v 0, Algebra.subset_adjoin ⟨0, rfl⟩⟩ ⟨v 1, Algebra.subset_adjoin ⟨1, rfl⟩⟩
    ⟨v 2, Algebra.subset_adjoin ⟨2, rfl⟩⟩ ⟨v 3, Algebra.subset_adjoin ⟨3, rfl⟩⟩
  exact ⟨congrArg Subtype.val h1.1, congrArg Subtype.val h1.2⟩

variable (k : Type u) [CommRing k] (g : Type u) [LieRing g] [LieAlgebra k g]

/-- For an element `x` of `g` the element `ψ = x² ⊗ x ⊗ x - x ⊗ x ⊗ x²` is sent to `0` by the counit
in the middle factor and satisfies the linearised pentagon and hexagon relations. -/
theorem sq_tmul_sub_relations (x : g) {ψ : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g}
    (hψ : ψ = legι k g 3 0 x ^ 2 * legι k g 3 1 x * legι k g 3 2 x -
      legι k g 3 0 x * legι k g 3 1 x * legι k g 3 2 x ^ 2) :
    counitAt k g (1 : Fin 3) ψ = 0 ∧
      legs k g (Fin.succEmb 3) ψ - comulAt k g (0 : Fin 3) ψ + comulAt k g (1 : Fin 3) ψ -
        comulAt k g (2 : Fin 3) ψ + legs k g Fin.castSuccEmb ψ = 0 ∧
      legs k g (finRotate 3).symm.toEmbedding ψ -
        legs k g (Equiv.swap (1 : Fin 3) 2).toEmbedding ψ + ψ = 0 := by
  have hc : ∀ {n : ℕ} (i j : Fin n), Commute (legι k g n i x) (legι k g n j x) := fun i j => by
    rcases eq_or_ne i j with rfl | hij
    · exact Commute.refl _
    · exact legι_commute k g _ hij x x
  rw [hψ]
  refine ⟨?_, ?_, ?_⟩
  · simp only [map_sub, map_mul, map_pow, counitAt_one_legι_one, mul_zero, zero_mul, sub_zero]
  · simp only [map_sub, map_mul, map_pow, pentagon_terms_legι k g]
    exact (relations_of_commute (fun i => legι k g 4 i x) hc).1
  · simp only [map_sub, map_mul, map_pow, hexagon_terms_legι k g]
    exact (relations_of_commute (fun i => legι k g 3 (![0, 1, 2, 0] i) x) fun i j => hc _ _).2

end Square

end UniversalEnvelopingAlgebra

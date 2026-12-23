import Canon.CharacterVariety.CharRing
import Canon.Lemmas.Links3.CharacterVariety.FieldExtension
import Canon.Published3.CharacterVariety.GenericPoint

/-!
# Generic representations and the universal representation ring

The relations of the `SL₂` representation variety of a group have integral coefficients, so the
ideal that they generate over a field `k` extends to the one that they generate over a larger field
`Ω`. If the universal representation ring over `Ω` has no zero divisors, then the representation
variety is irreducible, and a representation in `SL₂(Ω)` is generic over `k` exactly when it comes
from the universal one over `k` by an injective map.
-/

open scoped MatrixGroups

namespace Published3.CharacterVariety

open _root_.CharacterVariety (RepRing genericMatrix repRelations)

variable {k Ω Γ : Type*} [Field k] [Field Ω] [Algebra k Ω] [Group Γ]

/-- The relations of the representation variety over `k` generate the ideal of those over an
extension field `Ω`. -/
theorem map_span_repRelations : (Ideal.span (repRelations k Γ)).map
    (MvPolynomial.map (algebraMap k Ω)) = Ideal.span (repRelations Ω Γ) := by
  have h1 : ∀ γ : Γ, (genericMatrix k Γ γ).map (MvPolynomial.map (algebraMap k Ω)) =
      genericMatrix Ω Γ γ := fun γ => by
    ext1 i j
    simp [genericMatrix]
  have h2 : ∀ γ δ i j, MvPolynomial.map (algebraMap k Ω)
      ((genericMatrix k Γ γ * genericMatrix k Γ δ - genericMatrix k Γ (γ * δ)) i j) =
        (genericMatrix Ω Γ γ * genericMatrix Ω Γ δ - genericMatrix Ω Γ (γ * δ)) i j := by
    intro γ δ i j
    rw [← h1, ← h1, ← h1, ← Matrix.map_mul, Matrix.sub_apply, map_sub]
    rfl
  have h3 : ∀ γ, MvPolynomial.map (algebraMap k Ω) ((genericMatrix k Γ γ).det - 1) =
      (genericMatrix Ω Γ γ).det - 1 := by
    intro γ
    rw [← h1, map_sub, map_one, RingHom.map_det]
    rfl
  rw [Ideal.map_span, repRelations, repRelations, Set.image_union]
  congr 2
  · ext p
    constructor
    · rintro ⟨_, ⟨γ, δ, i, j, rfl⟩, rfl⟩
      exact ⟨γ, δ, i, j, h2 γ δ i j⟩
    · rintro ⟨γ, δ, i, j, rfl⟩
      exact ⟨_, ⟨γ, δ, i, j, rfl⟩, h2 γ δ i j⟩
  · ext p
    constructor
    · rintro ⟨_, ⟨γ, rfl⟩, rfl⟩
      exact ⟨γ, h3 γ⟩
    · rintro ⟨γ, rfl⟩
      exact ⟨_, ⟨γ, rfl⟩, h3 γ⟩

/-- If the universal representation ring over `Ω` has no zero divisors, then a representation in
`SL₂(Ω)` is generic over `k` exactly when the algebra map from the universal representation ring
over `k` that belongs to it is injective. -/
theorem isGenericRepresentation_iff_injective [IsDomain (RepRing Ω Γ)] (ρ : Γ →* SL(2, Ω)) :
    IsGenericRepresentation k ρ ↔ Function.Injective (RepRing.liftHom (k := k) ρ) := by
  have h1 : (Ideal.span (repRelations Ω Γ)).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).1 ‹_›
  have h2 : (Ideal.span (repRelations k Γ)).IsPrime := by
    rw [← comap_map_algebraMap (Ω := Ω) (Ideal.span (repRelations k Γ)), map_span_repRelations]
    exact Ideal.comap_isPrime _ _
  rw [IsGenericRepresentation, Ideal.minimalPrimes_eq_subsingleton_self]
  simp only [Set.mem_singleton_iff, exists_eq_left]
  rw [IsGenericPoint, map_span_repRelations, and_iff_right h1, injective_iff_map_eq_zero]
  refine ⟨fun h x hx => ?_, fun h f => ⟨fun hf => Ideal.Quotient.eq_zero_iff_mem.1
    (h (RepRing.mk k Γ f) hf), RepRing.evalPoly_eq_zero ρ f⟩⟩
  obtain ⟨f, rfl⟩ := RepRing.mk_surjective k Γ x
  exact Ideal.Quotient.eq_zero_iff_mem.2 ((h f).1 hx)

end Published3.CharacterVariety

import Canon.Lemmas.QuantumTorus.FractionField
import Canon.Lemmas.Skein.ChekhovFock
import Canon.Skein.BalancedChekhovFock
import Canon.Skein.ChekhovFock.Fraction

/-!
# The fractions of the balanced Chekhov–Fock algebra

The balanced Chekhov–Fock algebra lies in the Chekhov–Fock algebra, hence in its skew field of
fractions. This file extends the inclusion to the skew field of fractions of the balanced algebra
and shows that, when there are finitely many edges, the image consists of the fractions with a
balanced numerator and a denominator in the squares of the generators.

## Main definitions and results

* `Published2.ChekhovFock.liftFractions_mem`: the image lies in the balanced fraction algebra.
* `Published2.ChekhovFock.codRestrict_liftFractions_bijective`: it is the whole of it.
* `Published2.ChekhovFock.fractionEquiv`: the isomorphism of the skew field of fractions of the
  balanced algebra with the balanced fraction algebra.
-/

namespace Published2

namespace ChekhovFock

open Skein

variable {F E : Type*} [Fintype F] {R : Type*} [CommRing R] [IsDomain R]

omit [Fintype F] in
/-- The lattice of balanced weights has unique sums, as a subgroup of a product of copies of the
integers. So the balanced Chekhov–Fock algebra over a domain has a skew field of fractions. -/
theorem uniqueSums_balancedExponents (side : F → Fin 3 → E) :
    UniqueSums (Surface.balancedExponents side) :=
  UniqueSums.of_injective_addHom (Surface.balancedExponents side).subtype.toAddHom
    Subtype.val_injective inferInstance

attribute [local instance] uniqueSums_balancedExponents

/-- The embedding of the balanced Chekhov–Fock algebra in the skew field of fractions of the
Chekhov–Fock algebra: the monomial of a balanced weight goes to the monomial of the same weight. -/
noncomputable def balancedToFractions (ω : Rˣ) (side : F → Fin 3 → E) :
    BalancedChekhovFock R ω side →ₐ[R] QuantumTorus.FractionField R ω (Surface.edgeForm side) :=
  (QuantumTorus.toFractionField ω (Surface.edgeForm side)).comp
    ((ChekhovFock.balanced ω side).val.comp (ChekhovFock.balancedEquiv ω side).toAlgHom)

theorem balancedToFractions_injective (ω : Rˣ) (side : F → Fin 3 → E) :
    Function.Injective (balancedToFractions (R := R) ω side) := by
  intro x y h
  exact (ChekhovFock.balancedEquiv ω side).injective
    (Subtype.ext (QuantumTorus.toFractionField_injective h))

/-- The extension of the embedding to the skew field of fractions of the balanced Chekhov–Fock
algebra. -/
noncomputable def liftFractions (ω : Rˣ) (side : F → Fin 3 → E) :
    QuantumTorus.FractionField R ω (weilPeterssonForm side) →ₐ[R]
      QuantumTorus.FractionField R ω (Surface.edgeForm side) :=
  QuantumTorus.FractionField.lift (balancedToFractions ω side)
    (balancedToFractions_injective ω side)

/-- On the balanced Chekhov–Fock algebra the extension is the embedding. -/
@[simp]
theorem liftFractions_toFractionField (ω : Rˣ) (side : F → Fin 3 → E)
    (x : BalancedChekhovFock R ω side) :
    liftFractions ω side (QuantumTorus.toFractionField ω (weilPeterssonForm side) x) =
      balancedToFractions ω side x :=
  QuantumTorus.FractionField.lift_toFractionField _ _ x

/-- Every balanced element comes from the balanced Chekhov–Fock algebra. -/
theorem exists_balancedToFractions_eq (ω : Rˣ) (side : F → Fin 3 → E) {P : ChekhovFock R ω side}
    (hP : P ∈ ChekhovFock.balanced ω side) :
    ∃ x : BalancedChekhovFock R ω side, balancedToFractions ω side x =
      QuantumTorus.toFractionField ω (Surface.edgeForm side) P := by
  obtain ⟨x, hx⟩ := (ChekhovFock.balancedEquiv ω side).surjective ⟨P, hP⟩
  exact ⟨x, congrArg (QuantumTorus.toFractionField ω (Surface.edgeForm side))
    (congrArg Subtype.val hx)⟩

/-- The elements of the balanced Chekhov–Fock algebra are fractions with the denominator `1`. -/
theorem balancedToFractions_mem (ω : Rˣ) (side : F → Fin 3 → E)
    (x : BalancedChekhovFock R ω side) :
    balancedToFractions ω side x ∈ ChekhovFock.balancedFraction ω side := by
  refine ⟨_, (ChekhovFock.balancedEquiv ω side x).2, 1, one_mem _,
    one_ne_zero (α := QuantumTorus R ω (Surface.edgeForm side)), ?_⟩
  rw [map_one, inv_one, mul_one]
  rfl

/-- The fractions of the balanced Chekhov–Fock algebra go to fractions with a balanced numerator and
a denominator in the squares of the generators. -/
theorem liftFractions_mem [Finite E] (ω : Rˣ) (side : F → Fin 3 → E)
    (x : QuantumTorus.FractionField R ω (weilPeterssonForm side)) :
    liftFractions ω side x ∈ ChekhovFock.balancedFraction ω side := by
  obtain ⟨P, Q, -, rfl⟩ := QuantumTorus.FractionField.exists_eq_mul_inv x
  rw [map_mul, map_inv₀, liftFractions_toFractionField, liftFractions_toFractionField]
  exact mul_mem (balancedToFractions_mem ω side P)
    (ChekhovFock.fraction_inv_mem ω side _ QuantumTorus.toFractionField_injective
      (balancedToFractions_mem ω side Q))

/-- The extension is a bijection onto the balanced fraction algebra. -/
theorem codRestrict_liftFractions_bijective [Finite E] (ω : Rˣ) (side : F → Fin 3 → E) :
    Function.Bijective ((liftFractions (R := R) ω side).codRestrict
      (ChekhovFock.balancedFraction ω side) (liftFractions_mem ω side)) := by
  constructor
  · intro x y h
    exact QuantumTorus.FractionField.lift_injective _ (balancedToFractions_injective ω side)
      (congrArg Subtype.val h)
  · rintro ⟨_, P, hP, Q, hQ, -, rfl⟩
    obtain ⟨p, hp⟩ := exists_balancedToFractions_eq ω side hP
    obtain ⟨q, hq⟩ := exists_balancedToFractions_eq ω side
      (ChekhovFock.range_squareHom_le_balanced ω side hQ)
    refine ⟨QuantumTorus.toFractionField ω (weilPeterssonForm side) p *
      (QuantumTorus.toFractionField ω (weilPeterssonForm side) q)⁻¹, Subtype.ext ?_⟩
    change liftFractions ω side _ = _
    rw [map_mul, map_inv₀, liftFractions_toFractionField, liftFractions_toFractionField, hp, hq]

/-- When there are finitely many edges, the skew field of fractions of the balanced Chekhov–Fock
algebra is the balanced fraction algebra: the isomorphism sends a fraction `U * V⁻¹` to the fraction
`U * V⁻¹`. -/
noncomputable def fractionEquiv [Finite E] (ω : Rˣ) (side : F → Fin 3 → E) :
    QuantumTorus.FractionField R ω (weilPeterssonForm side) ≃ₐ[R]
      ChekhovFock.balancedFraction ω side :=
  AlgEquiv.ofBijective _ (codRestrict_liftFractions_bijective ω side)

end ChekhovFock

end Published2

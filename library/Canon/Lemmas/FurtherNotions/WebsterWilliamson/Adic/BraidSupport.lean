import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.PureSupportSums
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Smooth.SumWeights

/-!
# The sections of constant sheaves with support are pure

Every closed substack of the stack of a closed braid has an open part where the sections of the
constant sheaves on the closures of the strata with support in it are constant. So the sections of
sums of such sheaves are pure there.

## Main results

* `FurtherNotions.WebsterWilliamson.hasPureSupport_constant`: the constant sheaves.
* `FurtherNotions.WebsterWilliamson.hasPureSupport_toSystem`: their sums.
-/

open CategoryTheory DerivedCategory Limits WebsterWilliamson QuotientStack
open StatementNotions.WebsterWilliamson

attribute [local instance] Abelian.hasFiniteBiproducts

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E] {n : ℕ}
  {w : List (Fin (n - 1) × Bool)} {v : ℤ}

/-- The sections of the constant sheaf on the closure of a stratum with support in closed substacks
are pure. -/
theorem hasPureSupport_constant {Z : Finset (Fin w.length)} {u : (IntegerRing E)ˣ} {d : ℤ}
    (hu : IsWeilNumber (Nat.card k) (v - d)
      (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) u)) :
    HasPureSupport (braidStack w k) F E v ((toSystem _ F _).mapDerivedPlus.obj
      (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E))
        (scalarAut _ u) (braidStack.letter w k '' Z)))⟦d⟧)) := fun U hU ↦ by
  obtain ⟨V, J, r, Y, q, hV, hY, hq, h, -⟩ := exists_hasConstantSupport F E hU.1
  obtain ⟨h₁, h₂⟩ := h Z u d
  let T := toSystem (braidStack w k) F (IntegerRing E)
  let a := (J \ Z).card + r
  let X := ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf (S := braidStack w k) F
    (adicQuotients ℓ (IntegerRing E)) (scalarAut _ (q ^ a * u)) Y))⟦d - 2 * (a : ℤ)⟧
  have hX : Weil.latticeComplex (braidStack w k) F E (T.mapDerivedPlus.obj X) :=
    (Weil.inverseImage_latticeComplex (braidStack w k) F E).ge _
      ((Charts.constructibleComplex (braidStack w k) F (IntegerRing E) ℓ).le_shift _ _
        (isConstructible_quotients ℓ _ Y).constructibleComplex)
  have hu' : IsWeilNumber (Nat.card k) (v - d + 2 * a) (algebraMap (IntegerRing E)
      (AlgebraicClosure (FractionRing (IntegerRing E))) (q ^ a * u : (IntegerRing E)ˣ)) := by
    rw [Units.val_mul, Units.val_pow_eq_pow_val, hq, map_mul, map_pow, map_natCast]
    exact isWeilNumber_pow_mul Nat.card_pos hu _
  obtain ⟨s⟩ : Nonempty (Retract ((Charts.extension F _ V false).obj
      ((Charts.closedPart F _ U true).obj (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F
        (adicQuotients ℓ (IntegerRing E)) (scalarAut _ u) (braidStack.letter w k '' Z)))⟦d⟧)))
          ((Charts.extension F _ V false).obj X)) := by
    by_cases hZ : Z ⊆ J
    · exact (h₂ hZ).map .ofIso
    · exact ⟨⟨0, 0, (h₁ hZ).eq_of_src _ _⟩⟩
  obtain ⟨b, hb⟩ := exists_isLE hX
  obtain ⟨e⟩ := nonempty_extension_toSystem_iso F (IntegerRing E) V false
  have s' (j : ℤ) := ((Retract.ofIso (nonempty_extendedPart_toSystem_iso U V j _).some).trans
    (s.map (T.mapDerivedPlus ⋙ Plus.homologyFunctor _ j))).trans (Retract.ofIso
      ((Plus.homologyFunctor _ j).mapIso (e.app _) ≪≫ homologyExtensionIso F _ V _ j))
  refine ⟨V, hV, fun j ↦ ObjectProperty.prop_of_retract _ (s' j) (pureSystem_extendedPart
    ⟨cohomologyProperty_uniformSystem hX j, ?_, isNearlyAdic_homology hX j⟩ V), b,
      fun j hj ↦ .of_mono (s' j).i ?_⟩
  · have h := hasStalkWeights_constant (F := F) hY hu' (d - 2 * a) j
    rw [add_add_sub_cancel, sub_add_cancel] at h
    exact h
  · exact (extendedPart F _ V).map_isZero (Plus.isZero_homology_of_isLE _ b j hj)

/-- The sections of sums of such sheaves with support in closed substacks are pure. -/
theorem hasPureSupport_toSystem {m : ℕ} {Z : Fin m → Finset (Fin w.length)}
    {u : Fin m → (IntegerRing E)ˣ} {d : Fin m → ℤ} (hu : ∀ i, IsWeilNumber (Nat.card k) (v - d i)
      (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) (u i)))
    {K : Plus (Charts.WeilSheaf (braidStack w k) F (IntegerRing E))}
    (e : Nonempty (K ≅ ⨁ fun i ↦ ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F
      (adicQuotients ℓ _) (scalarAut _ (u i)) (braidStack.letter w k '' Z i)))⟦d i⟧)) :
    HasPureSupport (braidStack w k) F E v ((toSystem _ F _).mapDerivedPlus.obj K) :=
  (HasPureSupport _ F E v).prop_of_iso (((toSystem _ F _).mapDerivedPlus.mapIso e.some ≪≫
    (toSystem _ F _).mapDerivedPlus.mapBiproduct _).symm)
      (hasPureSupport_biproduct fun i ↦ hasPureSupport_constant (hu i))

end FurtherNotions.WebsterWilliamson

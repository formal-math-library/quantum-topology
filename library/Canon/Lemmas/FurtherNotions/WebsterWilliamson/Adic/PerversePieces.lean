import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.ClosedConstants
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.SpaceDegrees
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.SumWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.PurePieces

/-!
# The pieces of the complex of a closed braid as `ℓ`-adic complexes

The complex of a closed braid has a filtration whose pieces are sums of shifted constant sheaves on
the closures of the strata. These pieces are complexes of `ℓ`-adic systems. They are pure, and a
shift makes them perverse.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_lattice_of_isPureSum`
-/

open CategoryTheory DerivedCategory Limits WebsterWilliamson Charts QuotientStack braidStack
open StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime]
  [NeZero (ℓ : k)] {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
  [Module.Projective ℤ_[ℓ] O] [HasFrobeniusForm ℤ_[ℓ] O]

/-- The sums of constant sheaves that are pieces of the complex of a closed braid have the degrees
of perverse complexes after a shift. -/
theorem perverseDegrees_shift_sum {m : ℕ} {S : Fin m → Finset (Fin w.length)} {u : Fin m → Oˣ}
    {K : Plus (Charts.WeilSheaf (braidStack w k) F O)} (e : Nonempty (K ≅ ⨁ fun i ↦
      ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ O)
        (scalarAut _ (u i)) (letter w k '' S i)))⟦(w.length - (S i).card : ℤ)⟧)) :
    perverseDegrees ℓ (braidStack w k) F O (K⟦(w.length * (n + 1) + n : ℤ)⟧) := by
  obtain ⟨e⟩ := e
  obtain ⟨q, hq⟩ : ∃ q : Oˣ, (q : O) = Nat.card k :=
    ⟨Units.map (algebraMap ℤ_[ℓ] O).toMonoidHom (isUnit_natCard k ℓ).unit, by simp⟩
  refine (perverseDegrees ℓ (braidStack w k) F O).prop_of_iso ((shiftFunctor _ _).mapIso e ≪≫
    (shiftFunctor _ (w.length * (n + 1) + n : ℤ)).mapBiproduct _).symm
      (prop_biproduct_of_isTriangulatedClosed₂ _ fun i ↦ ?_)
  exact (perverseDegrees ℓ (braidStack w k) F O).prop_of_iso
    ((shiftFunctorAdd' _ _ _ _ (by ring)).app _) (perverseDegrees_constant hq (S i) (u i))

end

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  (r : SquareRoot E k)

/-- With half twists, the pieces of the complex of a closed braid come from `ℓ`-adic complexes that
are shifted perverse and pure. -/
theorem exists_lattice_of_isPureSum {v : ℤ} {K : WeilComplex (braidStack w k) F ℓ}
    (hK : IsPureSum v K) :
    ∃ L : (Adic.constructibleComplex (braidStack w k) F E).FullSubcategory,
      Nonempty ((adicι _ F E).mapDerivedPlus.obj L.obj ≅ (toSystem _ F _).mapDerivedPlus.obj
        ((twistedExtension _ F ℤ_[ℓ] (r.1 ^ (-w.length : ℤ))).mapDerivedPlus.obj K)) ∧
      Adic.IsPerverse (((Adic.ofLattice _ F E).obj L)⟦(w.length * (n + 1) + n : ℤ)⟧) ∧
      Adic.IsPure v ((Adic.ofLattice _ F E).obj L) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  obtain ⟨_, _⟩ := hasFrobeniusForm_padicInt ℓ (IntegerRing E)
  obtain ⟨m, S, u, hu, e⟩ := hK.exists_iso r.2
  obtain ⟨L, ⟨i⟩⟩ := exists_mapDerivedPlus_adicι_iso e
  refine ⟨L, ⟨i⟩, isPerverse_shift_ofLattice ⟨i⟩ (perverseDegrees_shift_sum e),
    isPure_ofLattice (fun j ↦ ?_) fun j ↦ (hasPointwiseWeights_dualHomology_sum hu e j).of_iso
      ((Weil.dualHomology _ F _ ℓ j).mapIso i.symm.op)⟩
  exact ((hasStalkWeights_sum j (fun i ↦ (Set.toFinite _ : (letter w k '' S i).Finite)) hu
    e).of_iso ((Plus.homologyFunctor _ j).mapIso i)).hasPointwiseWeights Set.self_mem_Iic

end FurtherNotions.WebsterWilliamson

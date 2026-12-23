import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ForgetfulWeights
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.LowerBounds
import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.IntegralSummands

/-!
# Lower bounds for weights and the forgetful functor

A complex on the quotient of a variety by a group has weights at least `v`, if and only if its
inverse image on the variety has. The other direction needs a lattice on the quotient, of which the
inverse image is a retract.

## Main results

* `WebsterWilliamson.Adic.hasWeightGE_forget_iff`
-/

open CategoryTheory DerivedCategory Idempotents Limits Opposite
open FurtherNotions.WebsterWilliamson StatementNotions.WebsterWilliamson

namespace WebsterWilliamson.Adic

open QuotientStack ScalarExtension

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E] {v : ℤ}

/-- The underlying complex of a lattice has weights at least `v`, if and only if the lattice has. -/
theorem hasWeightGE_forgetGroup_iff {L : (constructibleComplex S F E).FullSubcategory} :
    HasWeightGE v ((ofLattice _ F E).obj ((forgetGroup S F E).obj L)) ↔
      HasWeightGE v ((ofLattice S F E).obj L) := by
  rw [hasWeightGE_ofLattice_iff, hasWeightGE_ofLattice_iff]
  exact RefinedNotions.forall_hasPointwiseWeights_verdierDual_forgetGroup_iff L

/-- A complex on the quotient of a variety by a group has weights at least `v`, if and only if the
underlying complex on the variety has. -/
theorem hasWeightGE_forget_iff {K : RationalComplex S F E} :
    HasWeightGE v ((complexInverseImage F S.isSmooth_fromSpace E).obj K) ↔ HasWeightGE v K := by
  rw [hasWeightGE_iff, hasWeightGE_iff]
  refine ⟨fun ⟨_, ⟨X, hX, ⟨e⟩⟩, ⟨r⟩⟩ ↦ ?_, ?_⟩
  · let G := (constructibleComplex S.spaceStack F E).ι ⋙ (adicι S.spaceStack F E).mapDerivedPlus
    have h₁ V W (hV : Weil.HasChartWeights ℓ v (G.obj V)) (hW : Weil.HasChartWeights ℓ v (G.obj W)) :
        Weil.HasChartWeights ℓ v (G.obj (V ⊞ W)) := by
      refine .of_total (X := fun b : Bool ↦ G.obj (cond b V W))
        (Bool.rec (G.map biprod.snd) (G.map biprod.fst))
        (Bool.rec (G.map biprod.inr) (G.map biprod.inl)) ?_ (Bool.rec hW hV)
      rw [Fintype.sum_bool, ← G.map_comp, ← G.map_comp, ← G.map_add]
      exact (congrArg G.map biprod.total).trans (G.map_id _)
    have h₂ V (hV : Weil.HasChartWeights ℓ v (G.obj V)) :
        Weil.HasChartWeights ℓ v (G.obj (V⟦(1 : ℤ)⟧)) :=
      ((Weil.HasChartWeights ℓ (v + 1)).prop_of_iso ((G.commShiftIso (1 : ℤ)).symm.app V)
        (hV.shift 1)).mono (by lia)
    obtain ⟨L, W, hW, ⟨s⟩, ⟨t⟩⟩ := exists_lattice_of_commShift
      (latticeInverseImage F S.isSmooth_fromSpace E) h₁ h₂
        ((hasChartWeights_iff X.property).2 hX) (r.trans (.ofIso e.symm))
    obtain ⟨Y, hY, ⟨q⟩⟩ := hasWeightGE_iff.1 (hasWeightGE_forgetGroup_iff.1 (hasWeightGE_iff.2
      ⟨_, ⟨W, (hasChartWeights_iff W.property).1 hW, ⟨.refl _⟩⟩, ⟨t⟩⟩))
    exact ⟨Y, hY, ⟨s.trans q⟩⟩
  · apply hasLattice_inverseImage S.isSmooth_fromSpace
    intro L h B _ _ _ I x hx j
    exact (h B I _ (S.isSmooth_fromSpace hx) j).of_iso
      ((verdierDualMapIso S.isSmooth_fromSpace F E hx j).app (op L))

end WebsterWilliamson.Adic

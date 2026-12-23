/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.OblomkovRozansky.KnorrerFunctor
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.Induction
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.TwistAdjoints

/-!
# Twists pass through the functors of the crossings

Twists by characters commute with the inclusion functor and the Knörrer functor.

## Main results

* `FurtherTheory.nonempty_inclusion_twist`, `FurtherTheory.nonempty_knorrer_twist`
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky

namespace FurtherTheory

variable {a r n : ℕ}

/-- The inclusion functor commutes with twists. -/
theorem nonempty_inclusion_twist (h : a + r ≤ n) {χ : EquivGroup Unit r 2 →* ℂˣ} (hχ)
    {ψ : EquivGroup Unit n 2 →* ℂˣ} (hψ) (e : ∀ g, ψ g = χ (blockHom Unit 2 h g))
    (X : LargeHomotopyCategory (split := false) (reducedSpace r) fun z => -reducedPotential r z) :
    Nonempty ((inclusionFunctor h).obj ((characterTwistHomotopy χ hχ).obj X) ≅
      (characterTwistHomotopy ψ hψ).obj ((inclusionFunctor h).obj X)) := by
  obtain ⟨d⟩ := nonempty_twist_leftAdjoint (F := fun z => -reducedPotential n z) hψ
    (parabolicInclusion _ (monotone_blockLabel a r))
    (pushForwardAdjunction neg_reducedPotential_mem_span _)
  obtain ⟨f⟩ := nonempty_inclusionFunctor_iso h
  let t := (twistBlockPullback h hχ hψ e X.as).iso
  exact ⟨f.app _ ≪≫ (parabolicPushForward neg_reducedPotential_mem_span _).mapIso
    ((CategoryTheory.Quotient.functor _).mapIso t) ≪≫ d.app _ ≪≫
      (characterTwistHomotopy ψ hψ).mapIso (f.symm.app X)⟩

/-- On constant cochains the total operator of the pullback along the projection to the reduced
space is the pullback of the total operator. -/
theorem total_upperPullback (X : MixedFactorization (reducedSpace n) fun z =>
    -reducedPotential n z) (v : X.carrier) :
    (upperPullbackObj X).total (Forms.single ∅ fun _ => v) =
      (upperProjection n).pull (X.total (Forms.single ∅ fun _ => v)) := by
  have h := totalOp_upperProjection (E := X) (const_mem_cochains v)
  rw [upperProjection_pull X.diff, CopyMap.pull, Forms.reindex_single_empty] at h
  exact h

/-- The Knörrer functor commutes with twists. -/
theorem nonempty_knorrer_twist {χ : EquivGroup Unit n 2 →* ℂˣ} (hχ)
    {ψ : EquivGroup (GL (Fin n) ℂ) n 2 →* ℂˣ} (hψ) (e : ∀ g, ψ g = χ (1, g.2))
    (X : LargeHomotopyCategory (split := false) (reducedSpace n) fun z => -reducedPotential n z) :
    Nonempty ((knorrerFunctor n).obj ((characterTwistHomotopy χ hχ).obj X) ≅
      (characterTwistHomotopy ψ hψ).obj ((knorrerFunctor n).obj X)) := by
  obtain ⟨d⟩ := nonempty_twist_rightAdjoint hψ (upperInclusion n) (upperAdjunction n)
  let t : ConstantIso (upperPullbackObj ((characterTwist χ hχ).obj X.as))
      ((characterTwist ψ hψ).obj (upperPullbackObj X.as)) :=
    { toEquiv := LinearEquiv.refl ℂ X.as.carrier
      isConstant :=
        { map_rep := fun g v => congrArg (fun c : ℂˣ => (c : ℂ) • X.as.rep (1, g.2) v) (e g).symm
          map_sign := fun _ => rfl
          map_total := fun v T z => congrFun (congrFun ((total_upperPullback _ v).trans
            ((congrArg ((upperProjection n).pull (W := X.as.carrier))
              (EquivariantFactorization.twist_total (twistCharacter χ hχ) _)).trans
                ((total_upperPullback X.as v).symm.trans
                  (EquivariantFactorization.twist_total (twistCharacter ψ hψ) _).symm))) T) z } }
  exact ⟨(exists_upperPushForward n).choose.mapIso
    ((CategoryTheory.Quotient.functor _).mapIso t.iso) ≪≫ d.app _⟩

end FurtherTheory

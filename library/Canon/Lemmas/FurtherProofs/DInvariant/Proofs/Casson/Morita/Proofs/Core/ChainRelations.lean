import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FiniteTypeFoundations.MoritaCore.GenusThree
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FiniteTypeFoundations.MoritaCore.HandleTwist
import Canon.Surface.Wajnryb.Proofs.Words
import Mathlib.Algebra.Order.Ring.Star

/-!
# Relations of the chain

The chain of genus three satisfies the braid, chain and lantern relations exactly, and its
subchains of length two and four give the twists of the first one and two handles.

## Main results

* `FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore.chain_lantern`,
  `FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore.chain_chain`.
* `FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore.chain_handleTwist`: the powers that
  are the handle twists. -/

open Surface.Wajnryb (otherWord otherMover lanternWord shiftMover skipMover widenMover)

namespace FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore

open FurtherProofs.DInvariant

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer)

/-- The braid relations of the chain. -/
theorem chain_braid : (∀ i, 1 ≤ i → i ≤ 5 →
      chain i * chain (i + 1) * chain i = chain (i + 1) * chain i * chain (i + 1)) ∧
    chain 0 * chain 4 * chain 0 = chain 4 * chain 0 * chain 4 := by
  have key : ∀ i j : Fin 7, (i.val + 1 = j.val ∧ 1 ≤ i.val ∨ i = 0 ∧ j = 4) →
      ∀ a, FreeGroup.reduce ([(i, true), (j, true), (i, true)].map
          (fun p : Fin 7 × Bool => chainTable p.1 p.2) |>.foldl WordTable.comp WordTable.id <| a) =
        FreeGroup.reduce ([(j, true), (i, true), (j, true)].map
          (fun p : Fin 7 × Bool => chainTable p.1 p.2) |>.foldl WordTable.comp WordTable.id <| a) :=
            by
    decide +kernel
  have h : ∀ i j : Fin 7, (i.val + 1 = j.val ∧ 1 ≤ i.val ∨ i = 0 ∧ j = 4) →
      chain i * chain j * chain i = chain j * chain i * chain j := by
    intro i j hij
    refine Subtype.ext ?_
    simpa [chainLetter, chain, mul_assoc] using prod_chainLetter_eq (key i j hij)
  refine ⟨fun i h₁ h₂ => ?_, h 0 4 (Or.inr ⟨rfl, rfl⟩)⟩
  exact h ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (Or.inl ⟨rfl, h₁⟩)

/-- The letters of a mover and of the conjugate of the curve `0` by it. -/
def conjLetters (l : List (Fin 7 × Bool)) : List (Fin 7 × Bool) :=
  l ++ (0, true) :: (l.map fun p => (p.1, !p.2)).reverse

/-- Positive letters. -/
def positive (l : List (Fin 7)) : List (Fin 7 × Bool) := l.map fun i => (i, true)

/-- **The lantern relation.** -/
theorem chain_lantern : chain 0 * lanternWord chain 1 * lanternWord chain 0 =
    chain 1 * chain 3 * chain 5 * lanternWord chain 2 := by
  have h := prod_chainLetter_eq
    (l := (0, true) :: (conjLetters (positive [4, 5, 3, 4]) ++
      conjLetters (positive [2, 3, 1, 2, 4, 5, 3, 4])))
    (r := positive [1, 3, 5] ++ conjLetters
      (([6, 5, 4, 0, 3, 2, 4, 3, 5, 6, 4, 5] : List (Fin 7)).map (fun i => (i, false)) ++
        positive [1, 2, 3, 4]))
    (by decide +kernel)
  refine Subtype.ext ?_
  simpa [lanternWord, shiftMover, skipMover, widenMover, conjLetters, positive, chainLetter, chain,
    mul_assoc] using h

/-- **The chain relation.** -/
theorem chain_chain : (chain 1 * chain 2 * chain 3) ^ 4 = chain 0 * otherWord chain := by
  have h := prod_chainLetter_eq
    (l := positive [1, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 3])
    (r := (0, true) :: conjLetters (positive [4, 3, 2, 1, 1, 2, 3, 4]))
    (by decide +kernel)
  refine Subtype.ext ?_
  simpa [otherWord, otherMover, conjLetters, positive, chainLetter, chain, pow_succ, mul_assoc]
    using h

/-- The chain words of the twists of the first one and two handles. -/
def handleLetters : Fin 2 → List (Fin 7) :=
  ![(List.replicate 6 [1, 2]).flatten, (List.replicate 10 [1, 2, 3, 4]).flatten]

/-- The tables of those words are those of the inverse handle twists. -/
theorem checks_handleTwist :
    (∀ a, FreeGroup.mk (((positive (handleLetters 0)).map fun p => chainTable p.1 p.2).foldl
        WordTable.comp WordTable.id a) = addImages (n := 2) (relatorConj 1 : Aut 1)⁻¹ a) ∧
      ∀ a, FreeGroup.mk (((positive (handleLetters 1)).map fun p => chainTable p.1 p.2).foldl
        WordTable.comp WordTable.id a) = addImages (n := 1) (relatorConj 2 : Aut 2)⁻¹ a := by
  decide +kernel

/-- **The twists of the first handles in the chain.** -/
theorem chain_handleTwist :
    ((handleLetters 0).map fun i : Fin 7 => chain i).prod = (handleTwist 1 2)⁻¹ ∧
      ((handleLetters 1).map fun i : Fin 7 => chain i).prod = (handleTwist 2 1)⁻¹ := by
  have hp : ∀ l : List (Fin 7),
      (((l.map fun i : Fin 7 => chain i).prod : wordStabilizer 3) : Aut 3) =
      ((positive l).map chainLetter).prod := by
    intro l
    rw [SubmonoidClass.coe_list_prod, positive, List.map_map, List.map_map]
    congr 2
    funext i
    simp [chain, chainLetter]
  have he : ∀ (l : List (Fin 7)) (β : Aut 3),
      (∀ a, β (FreeGroup.of a) = FreeGroup.mk (((positive l).map fun p => chainTable p.1 p.2).foldl
        WordTable.comp WordTable.id a)) → ((positive l).map chainLetter).prod = β :=
    fun l β h => (represents_prod _ _ represents_chainLetter _).ext h fun _ => rfl
  constructor <;> refine Subtype.ext ((hp _).trans (he _ _ fun a => ?_))
  · rw [checks_handleTwist.1 a, ← addHandlesAut_of, map_inv]
    rfl
  · rw [checks_handleTwist.2 a, ← addHandlesAut_of, map_inv]
    rfl

end FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore

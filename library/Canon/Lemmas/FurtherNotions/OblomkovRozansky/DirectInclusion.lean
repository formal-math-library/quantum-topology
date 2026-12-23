/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.BalancedWords
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.NormalisedTwist
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.RightAdjointUnit
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.StraightInclusion

/-!
# The inclusion functor and the crossings by the direct image

The inclusion functor `F ↦ ind(C_∥ ⊠ F ⊠ C_∥)` is made with the push-forward from the points with
`g` in the parabolic subgroup of three blocks, which is left adjoint to the restriction.  The right
adjoint, the direct image of sheaves, gives the same functor, up to the product of the characters of
the entries of `g` below the blocks, and their number.  Without this character the straight strands
`C_∥` do not go to the unit `C_∥`.  So the crossings `Ind_{i,i+1}(C_±)` by the direct image are the
crossings `strandCrossing`.

For any other character and parity with which the straight strands go to the straight strands, the
crossings are the same, up to one character `a` of `B`, which acts through the first copy of `B`,
with its inverse on the second copy.  So are the products of the crossings for all words, and every
braid has the same complex on the free flag Hilbert scheme.

## Main definitions

* `FurtherNotions.OblomkovRozansky.directInd h push`: the inclusion functor by the direct image.
* `FurtherNotions.OblomkovRozansky.DirectInclusion i`: the same with any character.

## Main results

* `FurtherNotions.OblomkovRozansky.nonempty_inclusionFunctor_iso_directInd`: the two functors agree.
* `FurtherNotions.OblomkovRozansky.nonempty_strandCrossing_iso_directInd`: its crossings.
* `FurtherNotions.OblomkovRozansky.isEmpty_push_straight`: the character is necessary.
* `FurtherNotions.OblomkovRozansky.nonempty_directInclusion`: functors as in `DirectInclusion` exist.
* `FurtherNotions.OblomkovRozansky.exists_crossing_iso`, `exists_product_iso`: the crossings, and their
  products for words, for any character.
* `FurtherNotions.OblomkovRozansky.nonempty_braidSheafComplex_directInclusion`: the complex of a braid.
-/

noncomputable section

open Braid CategoryTheory MatrixFactorization
open EquivariantFactorization OblomkovRozansky FurtherTheory FurtherNotions.KnorrerMatrix

namespace FurtherNotions.OblomkovRozansky

variable {n : ℕ}

/-- The crossings of two strands among all, for a functor `J` that includes two strands. -/
def crossingOf (J : LargeHomotopyCategory (reducedSpace 2) (fun z => -reducedPotential 2 z)
      (split := false) ⥤
    LargeHomotopyCategory (reducedSpace n) (fun z => -reducedPotential n z) (split := false))
    (s : Bool) : MixedFactorization (configurationSpace n 2) (potential n) :=
  (degreeShift (n * (n - 1) + 1) 1).obj ((knorrerFunctor n).obj
    (J.obj ((Quotient.functor _).obj (reducedLetter s)))).as

theorem strandCrossing_eq (i : Fin (n - 1)) (s : Bool) :
    strandCrossing i s = crossingOf (inclusionFunctor (strands_le i)) s := rfl

section DirectImage

variable {a r : ℕ} (h : a + r ≤ n)
  {push : LargeHomotopyCategory (threeSpace a r n) (fun z => -reducedPotential n z.1)
      (split := false) ⥤
    LargeHomotopyCategory (reducedSpace n) (fun z => -reducedPotential n z) (split := false)}

variable (push) in
/-- The inclusion functor `Ind_{k…m}(F) = ind_{k,m}(C_∥ ⊠ F ⊠ C_∥)` by a direct image `push` from
the points with `g` in the parabolic subgroup of the three blocks.  It is twisted by the characters
of the entries of `g` below the blocks, with one shift of the parity for each. -/
def directInd :
    LargeHomotopyCategory (reducedSpace r) (fun z => -reducedPotential r z) (split := false) ⥤
      LargeHomotopyCategory (reducedSpace n) (fun z => -reducedPotential n z) (split := false) :=
  let A := outerRoots (n := n) (threeBlocks a r)
  strandProduct h ⋙ push ⋙ characterTwistHomotopy (outerCharacter _ A) (outerCharacter_mem A) ⋙
    shiftParityHomotopy A.card

variable (adj : (parabolicInclusion _ (monotone_threeBlocks a r)).pullbackHomotopy
  (F := fun z => -reducedPotential n z) ⊣ push)

include adj

/-- **The inclusion functor by the direct image.**  The inclusion functor is
`F ↦ ind_{k,m}(C_∥ ⊠ F ⊠ C_∥)`, where `ind_{k,m}` is the direct image, the right adjoint of the
restriction to the points with `g` in the parabolic subgroup of the three blocks. -/
theorem nonempty_inclusionFunctor_iso_directInd :
    Nonempty (inclusionFunctor h ≅ directInd h push) :=
  (nonempty_pushForward_iso (monotone_threeBlocks a r) adj).map (Functor.isoWhiskerLeft _)

end DirectImage

section Crossings

variable (i : Fin (n - 1))
  {push : LargeHomotopyCategory (threeSpace i 2 n) (fun z => -reducedPotential n z.1)
      (split := false) ⥤
    LargeHomotopyCategory (reducedSpace n) (fun z => -reducedPotential n z) (split := false)}
  (adj : (parabolicInclusion _ (monotone_threeBlocks i 2)).pullbackHomotopy
    (F := fun z => -reducedPotential n z) ⊣ push)

include adj

/-- **The crossings by the direct image.**  The crossings `C_±^(i) = Ind_{i,i+1}(C_±)`, for the
inclusion functor by the direct image, are the crossings `strandCrossing`. -/
theorem nonempty_strandCrossing_iso_directInd (s : Bool) :
    Nonempty ((homotopyClass n).obj (strandCrossing i s) ≅
      (homotopyClass n).obj (crossingOf (directInd (strands_le i) push) s)) := by
  obtain ⟨e⟩ := nonempty_inclusionFunctor_iso_directInd (strands_le i) adj
  have f := twistIso (-(n * (n - 1) + 1 : ℤ)) (-1) ((knorrerFunctor n).mapIso
    (e.app ((Quotient.functor _).obj (reducedLetter s))))
  rw [strandCrossing_eq]
  exact ⟨eqToIso (congrArg (homotopyClass n).obj (degreeShift_obj _ _ _)) ≪≫ f ≪≫
    eqToIso (congrArg (homotopyClass n).obj (degreeShift_obj _ _ _)).symm⟩

/-- The straight strands go to the straight strands, so `C_∥^(i)` is the unit. -/
theorem nonempty_directInd_straight :
    Nonempty ((knorrerFunctor n).obj ((directInd (strands_le i) push).obj
        ((Quotient.functor _).obj (reducedStrands 2))) ≅
      (homotopyClass n).obj (straightStrands n)) := by
  obtain ⟨e⟩ := nonempty_inclusionFunctor_iso_directInd (strands_le i) adj
  obtain ⟨u⟩ := nonempty_knorrer_inclusion_strands (strands_le i)
  obtain ⟨v⟩ := nonempty_straightStrands_iso n
  exact ⟨(knorrerFunctor n).mapIso (e.app _).symm ≪≫ u ≪≫ v.symm⟩

/-- **The character.**  If there are other strands, the direct image without the character does not
take the straight strands to the unit, in no degree of `T_sc` and with neither parity. -/
theorem isEmpty_push_straight (hn : 3 ≤ n)
    {φ : TwistCharacter (LinearAlgebraicGroup.regularFunctions (Fin n) ℂ) n 2}
    (hφ : ∀ g, g.2.2 = 1 → φ.char g = 1) (q : ℕ) :
    IsEmpty ((characterTwistHomotopy φ.char φ.regular ⋙ shiftParityHomotopy q).obj
        ((knorrerFunctor n).obj (push.obj ((strandProduct (strands_le i)).obj
          ((Quotient.functor _).obj (reducedStrands 2))))) ≅
      (homotopyClass n).obj (unitMatrixFactorization n)) := by
  obtain ⟨u⟩ := nonempty_knorrer_inclusion_strands (strands_le i)
  refine isEmpty_rightAdjoint_iso_unit adj ?_ u
    (fun g hg => by rw [scalingCharacter_char, hg]; simp) hφ q
  have hi := i.2
  by_cases h0 : (i : ℕ) = 0
  · exact ⟨⟨0, ⟨0, by omega⟩, ⟨2, hn⟩, Fin.mk_lt_mk.2 two_pos⟩,
      mem_outerRoots_threeBlocks.2 (by simp [h0])⟩
  · exact ⟨⟨0, ⟨0, by omega⟩, ⟨i, by omega⟩, Fin.mk_lt_mk.2 (by omega)⟩,
      mem_outerRoots_threeBlocks.2 (by simp [h0])⟩

end Crossings

/-- An inclusion functor `F ↦ ind(C_∥ ⊠ F ⊠ C_∥)` of the strands `i` and `i + 1` by the direct
image, twisted by any character and with any parity such that the straight strands go to the
straight strands. -/
structure DirectInclusion (i : Fin (n - 1)) where
  /-- The direct image from the points with `g` in the parabolic subgroup of the three blocks. -/
  push : LargeHomotopyCategory (threeSpace i 2 n) (fun z => -reducedPotential n z.1)
      (split := false) ⥤
    LargeHomotopyCategory (reducedSpace n) (fun z => -reducedPotential n z) (split := false)
  /-- It is right adjoint to the restriction. -/
  adj : (parabolicInclusion _ (monotone_threeBlocks i 2)).pullbackHomotopy
    (F := fun z => -reducedPotential n z) ⊣ push
  /-- The character of `B² × T_sc`. -/
  char : EquivGroup Unit n 2 →* ℂˣ
  regular : (fun g => (char g : ℂ)) ∈ equivGroupRing unitFunctions n 2
  /-- The number of shifts of the parity. -/
  parity : ℕ
  /-- The straight strands go to the straight strands. -/
  straight : Nonempty ((knorrerFunctor n).obj
      ((characterTwistHomotopy char regular ⋙ shiftParityHomotopy parity).obj (push.obj
        ((strandProduct (strands_le i)).obj ((Quotient.functor _).obj (reducedStrands 2))))) ≅
    (homotopyClass n).obj (straightStrands n))

namespace DirectInclusion

variable {i : Fin (n - 1)} (J : DirectInclusion i)

/-- The functor on the reduced spaces. -/
def functor :
    LargeHomotopyCategory (reducedSpace 2) (fun z => -reducedPotential 2 z) (split := false) ⥤
      LargeHomotopyCategory (reducedSpace n) (fun z => -reducedPotential n z) (split := false) :=
  strandProduct (strands_le i) ⋙ J.push ⋙ characterTwistHomotopy J.char J.regular ⋙
    shiftParityHomotopy J.parity

/-- The crossings of the strands, formed as `strandCrossing` with this functor. -/
abbrev crossing (s : Bool) : MixedFactorization (configurationSpace n 2) (potential n) :=
  crossingOf J.functor s

/-- Such a functor is the inclusion functor up to a character and the parity. -/
theorem exists_twist : ∃ (χ : EquivGroup Unit n 2 →* ℂˣ)
    (hχ : (fun g => (χ g : ℂ)) ∈ equivGroupRing unitFunctions n 2) (p : ℕ), ∀ M,
      Nonempty (J.functor.obj M ≅ (characterTwistHomotopy χ hχ ⋙ shiftParityHomotopy p).obj
        ((inclusionFunctor (strands_le i)).obj M)) := by
  let A := outerRoots (n := n) (threeBlocks i 2)
  have hω : (fun g => (outerCharacter Unit A g : ℂ)) ∈ equivGroupRing unitFunctions n 2 :=
    outerCharacter_mem A
  have hω' := inv_character_mem (S := reducedSpace n) hω
  let T := twistEquivalence (fun z => -reducedPotential n z) hω hω' A.card
  obtain ⟨u⟩ := nonempty_inclusionFunctor_iso_directInd (strands_le i) J.adj
  refine ⟨J.char * (outerCharacter Unit A)⁻¹, mul_character_mem J.regular hω', J.parity + A.card,
    fun M => ?_⟩
  obtain ⟨t⟩ := nonempty_twistShift J.regular hω' (mul_character_mem J.regular hω') rfl J.parity
    A.card ((inclusionFunctor (strands_le i)).obj M)
  exact ⟨(characterTwistHomotopy J.char J.regular ⋙ shiftParityHomotopy J.parity).mapIso
    (T.unitIso.app _ ≪≫ T.inverse.mapIso (u.app M).symm) ≪≫ t⟩

/-- Under the Knörrer functor the two functors differ by a character of one copy of `B` and its
inverse on the other copy. -/
theorem exists_balancedTwist : ∃ a : Fin n → ℤ, ∀ M,
    Nonempty ((knorrerFunctor n).obj (J.functor.obj M) ≅
      (twistHomotopyFunctor (balancedCharacter _ a 0 1)).obj
        ((knorrerFunctor n).obj ((inclusionFunctor (strands_le i)).obj M))) := by
  obtain ⟨χ, hχ, p, h⟩ := J.exists_twist
  let ψ := χ.comp (upperProjection n).groupHom
  have hψ : (fun g => (ψ g : ℂ)) ∈
      equivGroupRing (LinearAlgebraicGroup.regularFunctions (Fin n) ℂ) n 2 :=
    (upperProjection n).groupHom_regular hχ
  have h' M : Nonempty ((knorrerFunctor n).obj (J.functor.obj M) ≅
      (characterTwistHomotopy ψ hψ ⋙ shiftParityHomotopy p).obj
        ((knorrerFunctor n).obj ((inclusionFunctor (strands_le i)).obj M))) := by
    obtain ⟨e⟩ := h M
    obtain ⟨f⟩ := nonempty_knorrer_twistShift hχ hψ (fun _ => rfl) p
      ((inclusionFunctor (strands_le i)).obj M)
    exact ⟨(knorrerFunctor n).mapIso e ≪≫ f⟩
  obtain ⟨e⟩ := h' ((Quotient.functor _).obj (reducedStrands 2))
  obtain ⟨u⟩ := nonempty_knorrer_inclusion_strands (strands_le i)
  obtain ⟨v⟩ := nonempty_straightStrands_iso n
  obtain ⟨w⟩ := J.straight
  obtain ⟨a, ha⟩ := exists_balancedTwist_of_unit hχ hψ (fun _ => rfl)
    ((characterTwistHomotopy ψ hψ ⋙ shiftParityHomotopy p).mapIso u.symm ≪≫ e.symm ≪≫ w ≪≫ v)
  exact ⟨a, fun M => (h' M).elim fun e => (ha _).map (e ≪≫ ·)⟩

end DirectInclusion

/-- There is such a functor. -/
theorem nonempty_directInclusion (i : Fin (n - 1)) : Nonempty (DirectInclusion i) := by
  have hb := monotone_threeBlocks (n := n) i 2
  have := isLeftAdjoint_parabolicInclusion neg_reducedPotential_mem neg_reducedPotential_smul hb
  let adj := Adjunction.ofIsLeftAdjoint
    ((parabolicInclusion _ hb).pullbackHomotopy (F := fun z => -reducedPotential n z))
  exact ⟨⟨_, adj, _, outerCharacter_mem _, _, nonempty_directInd_straight i adj⟩⟩

/-- **Crossings.**  The crossings by such functors are the crossings `strandCrossing`, twisted by
`⟨a, -a⟩` for one character `a` of `B`. -/
theorem exists_crossing_iso (J : ∀ i : Fin (n - 1), DirectInclusion i) :
    ∃ a : Fin n → ℤ, ∀ i s, Nonempty ((homotopyClass n).obj ((J i).crossing s) ≅
      (homotopyClass n).obj ((strandCrossing i s).twist (balancedCharacter _ a 0 1))) := by
  choose b hb using fun i => (J i).exists_balancedTwist
  exact exists_common_balancedTwist fun i _ => hb i _

section Words

variable (J : ∀ i : Fin (n - 1), DirectInclusion i) (w : List (Fin (n - 1) × Bool))

/-- The product of these crossings in a word. -/
abbrev directProduct : MixedFactorization (configurationSpace n 2) (potential n) :=
  braidFactorization (unitMatrixFactorization n) (fun i => (J i).crossing true)
    (fun i => (J i).crossing false) w

/-- **Words.**  The products for all words are those of the crossings `strandCrossing`, twisted by
`⟨a, -a⟩` for one character `a` of `B`. -/
theorem exists_product_iso : ∃ a : Fin n → ℤ, ∀ w,
    Nonempty ((homotopyClass n).obj (directProduct J w) ≅
      (homotopyClass n).obj ((crossingProduct w).twist (balancedCharacter _ a 0 1))) :=
  (exists_crossing_iso J).imp fun _ h w =>
    nonempty_braidFactorization_balancedTwist (C := fun i => (J i).crossing) ⟨Iso.refl _⟩ h w

/-- **Braids.**  The complex of a braid on the free flag Hilbert scheme is that of the product of
these crossings in any word of the braid. -/
theorem nonempty_braidSheafComplex_directInclusion :
    Nonempty ((stableQuasiIsos n).Q.obj (braidSheafComplex (BraidGroup.mk n (FreeGroup.mk w))) ≅
      (closureFunctor n).obj ((homotopyClass n).obj ((directProduct J w).twist
        (scalingCharacter _ n 2 (n * (n - 1) + wordExponent w) (wordExponent w))))) :=
  let ⟨_, h⟩ := exists_crossing_iso J
  nonempty_braidSheafComplex_balancedTwist (C := fun i => (J i).crossing) ⟨Iso.refl _⟩ h w

end Words

end FurtherNotions.OblomkovRozansky

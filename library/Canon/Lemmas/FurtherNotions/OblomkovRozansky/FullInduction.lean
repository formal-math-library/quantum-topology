/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.DirectInclusion
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.FullAdjoints

/-!
# The inclusion functor of the full spaces

On the spaces `𝒳_2°` of all `(X, g, Y₁, Y₂)` the inclusion functor is `F ↦ ind(C_∥ ⊠ F ⊠ C_∥)`, with
the direct image of sheaves from the points with `X` and `g` block upper triangular.  The Knörrer
functors carry the inclusion functor of the reduced spaces to it, up to the product of the
characters of the entries of `g` below the blocks, and their number.  With this character the
straight strands `C_∥` go to the unit `C_∥`, and the crossings `Ind_{i,i+1}(C_±)` are the crossings
`strandCrossing`.

For any other character and parity with which `C_∥` goes to `C_∥`, the crossings are the same, up to
one character `a` of `B`, which acts through the first copy of `B`, with its inverse on the second
copy.  So every braid has the same complex on the free flag Hilbert scheme.

## Main definitions

* `FurtherNotions.OblomkovRozansky.fullInd h push`: the inclusion functor by the direct image.
* `FurtherNotions.OblomkovRozansky.FullInclusion h`: the same with any character.

## Main results

* `FurtherNotions.OblomkovRozansky.nonempty_sliceKnorrer_inclusion_iso_fullInd`: the Knörrer functors
  carry one functor to the other.
* `FurtherNotions.OblomkovRozansky.nonempty_strandCrossing_iso_fullInd`: its crossings.
* `FurtherNotions.OblomkovRozansky.exists_fullCrossing_iso`: the crossings for any character.
* `FurtherNotions.OblomkovRozansky.nonempty_braidSheafComplex_fullInclusion`: the complex of a braid.
-/

noncomputable section

open Braid CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace
open EquivariantFactorization OblomkovRozansky FurtherTheory FurtherNotions.KnorrerMatrix
open FurtherTheory.GSlice (comp_forgetG_mem forgetG sliceSpace slicePotential slicePotential_toSlice
  slicePullbackHomotopy)

namespace FurtherNotions.OblomkovRozansky

section Twist

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ} {Z S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} (i : Morphism Z S) {φ ψ χ : EquivGroup G n ℓ →* ℂˣ}
  (hφ : (fun h => (φ h : ℂ)) ∈ equivGroupRing R₀ n ℓ)
  (hψ : (fun h => (ψ h : ℂ)) ∈ equivGroupRing R₀ n ℓ)
  (hχ : (fun h => (χ h : ℂ)) ∈ equivGroupRing R₀ n ℓ)

/-- Twists and shifts before and after a pullback. -/
def twistPullbackTwist (e : ψ * φ = χ) {p q s : ℕ} (hs : (-1 : ℂ) ^ q * (-1 : ℂ) ^ p = (-1) ^ s) :
    (characterTwistHomotopy φ hφ ⋙ shiftParityHomotopy p) ⋙ i.pullbackHomotopy (F := F) ⋙
        characterTwistHomotopy ψ hψ ⋙ shiftParityHomotopy q ≅
      i.pullbackHomotopy ⋙ characterTwistHomotopy χ hχ ⋙ shiftParityHomotopy s :=
  CategoryTheory.Quotient.natIsoLift _ (homotopyNatIso
    (A := (characterTwist φ hφ ⋙ shiftParity p) ⋙ i.pullback ⋙ characterTwist ψ hψ ⋙ shiftParity q)
    (B := i.pullback ⋙ characterTwist χ hχ ⋙ shiftParity s)
    (fun X =>
      { toEquiv := LinearEquiv.refl ℂ X.carrier
        isConstant :=
          { map_rep := fun h v => by
              have e : (ψ h : ℂ) * φ (restrictHom G n i.copies h) = χ h := by
                rw [restrictHom_copies, ← e]
                rfl
              exact (smul_smul _ _ (X.rep (restrictHom G n i.copies h) v)).trans
                (congrArg (· • _) e)
            map_sign := fun v => (smul_smul _ _ (X.sign v)).trans (congrArg (· • _) hs)
            map_total := fun v T z => congrFun (congrFun ((total_twistShift _ _).trans
              ((total_pullbackObj i _ v).trans ((congrArg i.comap (total_twistShift X _)).trans
                ((total_pullbackObj i X v).symm.trans (total_twistShift _ _).symm)))) T) z } })
    fun f T z v => (rfl : i.comap f.field T z v = i.comap f.field T z v))

end Twist

variable {a r n : ℕ} (h : a + r ≤ n)

/-- The crossings of two strands among all, for a functor `J` that includes two strands. -/
def fullCrossingOf (J : LargeHomotopyCategory (sliceSpace 2 1) (slicePotential 2) (split := false) ⥤
      LargeHomotopyCategory (sliceSpace n 1) (slicePotential n) (split := false))
    (s : Bool) : MixedFactorization (configurationSpace n 2) (potential n) :=
  (degreeShift (n * (n - 1) + 1) 1).obj ((slicePullbackHomotopy slicePotential_toSlice).obj
    (J.obj ((sliceKnorrer 2).obj ((Quotient.functor _).obj (reducedLetter s))))).as

variable (a r n) in
/-- The restriction from the space `𝒳_2°` to its points with `X` and `g` block upper triangular for
the three blocks. -/
abbrev fullRestriction :
    LargeHomotopyCategory (sliceSpace n 1) (slicePotential n) (split := false) ⥤
      LargeHomotopyCategory (threeFullSpace a r n) (fun z => slicePotential n z.1)
        (split := false) :=
  ((sliceSpace n 1).inclusion (fullLocus _ (monotone_threeBlocks a r))).pullbackHomotopy

section DirectImage

variable {push : LargeHomotopyCategory (threeFullSpace a r n) (fun z => slicePotential n z.1)
      (split := false) ⥤
    LargeHomotopyCategory (sliceSpace n 1) (slicePotential n) (split := false)}

variable (push) in
/-- The inclusion functor `Ind_{k…m}(F) = ind_{k,m}(C_∥ ⊠ F ⊠ C_∥)` of the spaces `𝒳_2°` by a direct
image `push` from the points with `X` and `g` block upper triangular for the three blocks.  It is
twisted by the characters of the entries of `g` below the blocks, with one shift of the parity for
each. -/
def fullInd : LargeHomotopyCategory (sliceSpace r 1) (slicePotential r) (split := false) ⥤
    LargeHomotopyCategory (sliceSpace n 1) (slicePotential n) (split := false) :=
  let A := outerRoots (n := n) (threeBlocks a r)
  sideStrands h ⋙ push ⋙ characterTwistHomotopy (outerCharacter _ A) (outerCharacter_mem A) ⋙
    shiftParityHomotopy A.card

/-- **The inclusion functor of the full spaces.**  The Knörrer functors carry the inclusion functor
to `F ↦ ind_{k,m}(C_∥ ⊠ F ⊠ C_∥)`, where `ind_{k,m}` is the direct image, the right adjoint of the
restriction to the points with `X` and `g` block upper triangular for the three blocks. -/
theorem nonempty_sliceKnorrer_inclusion_iso_fullInd (adj : fullRestriction a r n ⊣ push) :
    Nonempty (inclusionFunctor h ⋙ sliceKnorrer n ≅ sliceKnorrer r ⋙ fullInd h push) := by
  let A := outerRoots (threeBlocks (n := n) a r)
  have hω := outerCharacter_mem (R₀ := unitFunctions) (G := Unit) A
  have hω' := inv_character_mem (S := sliceSpace n 1) hω
  let E := twistEquivalence (slicePotential n) hω hω' A.card
  have H : HasTwistedAdjoints ((sliceSpace n 1).inclusion (fullLocus _ (monotone_threeBlocks a r)))
      (outerCharacter Unit A * threeCharacter a r n) (A.card + A.card) :=
    hasTwistedAdjoints_fullLocus (monotone_threeBlocks (n := n) a r)
  obtain ⟨hχ, H⟩ := H
  obtain ⟨R, ⟨aR⟩, ⟨aL⟩⟩ := H (slicePotential n) slicePotential_mem slicePotential_smul
  have adj' : push ⋙ E.functor ⊣ threeRestriction a r n :=
    ((aL.ofNatIsoLeft (aR.rightAdjointUniq adj)).comp E.toAdjunction).ofNatIsoRight
      (twistPullbackTwist _ hω' hχ (threeCharacter_mem a r n)
        (MonoidHom.ext fun _ => mul_inv_cancel_comm _ _) (by
        rw [← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]))
  exact nonempty_inclusion_sliceKnorrer_iso h adj'

/-- **The crossings.**  The crossings `C_±^(i) = Ind_{i,i+1}(C_±)`, for the inclusion functor of the
full spaces, are the crossings `strandCrossing`. -/
theorem nonempty_strandCrossing_iso_fullInd (i : Fin (n - 1)) {push}
    (adj : fullRestriction i 2 n ⊣ push) (s : Bool) :
    Nonempty ((homotopyClass n).obj (strandCrossing i s) ≅
      (homotopyClass n).obj (fullCrossingOf (fullInd (strands_le i) push) s)) := by
  obtain ⟨e⟩ := nonempty_sliceKnorrer_inclusion_iso_fullInd (strands_le i) adj
  let p := slicePullbackHomotopy (slicePotential_toSlice (n := n))
  have f := twistIso (-(n * (n - 1) + 1 : ℤ)) (-1) ((p.asEquivalence.counitIso.app _).symm ≪≫
    p.mapIso (e.app ((Quotient.functor _).obj (reducedLetter s))))
  exact ⟨eqToIso (congrArg (homotopyClass n).obj (degreeShift_obj _ _ _)) ≪≫ f ≪≫
    eqToIso (congrArg (homotopyClass n).obj (degreeShift_obj _ _ _)).symm⟩

end DirectImage

open FurtherTheory.GSlice in
theorem total_inflateObj_apply (X : MixedFactorization (sliceSpace n 1) (slicePotential n))
    (v : X.carrier) (T z) : (GSlice.inflateObj X slicePotential_toSlice).total
      (Forms.single ∅ fun _ => v) T z = X.total (Forms.single ∅ fun _ => v) T (toSlice z) :=
  (congrFun (congrFun (total_inflateObj_const slicePotential_toSlice X v) T) z).trans <| by
    rw [extendForm_apply, inflateRep_frame, Module.End.one_apply]

open FurtherTheory.GSlice in
/-- The pullback from `𝒳_2°` to `𝒳_2` commutes with twists and shifts of the parity. -/
theorem nonempty_slicePullback_twistShift {χ : EquivGroup Unit n 2 →* ℂˣ} (hχ)
    {ψ : EquivGroup (GL (Fin n) ℂ) n 2 →* ℂˣ} (hψ) (e : ∀ g, ψ g = χ (1, g.2)) (p : ℕ)
    (X : LargeHomotopyCategory (sliceSpace n 1) (slicePotential n) (split := false)) :
    Nonempty ((slicePullbackHomotopy slicePotential_toSlice).obj
        ((characterTwistHomotopy χ hχ ⋙ shiftParityHomotopy p).obj X) ≅
      (characterTwistHomotopy ψ hψ ⋙ shiftParityHomotopy p).obj
        ((slicePullbackHomotopy slicePotential_toSlice).obj X)) := by
  let t : ConstantIso (GSlice.inflateObj ((shiftParity p).obj ((characterTwist χ hχ).obj X.as))
      slicePotential_toSlice) ((shiftParity p).obj ((characterTwist ψ hψ).obj
        (GSlice.inflateObj X.as slicePotential_toSlice))) :=
    { toEquiv := LinearEquiv.refl ℂ X.as.carrier
      isConstant :=
        { map_rep := fun g v => congrArg (fun c : ℂˣ => (c : ℂ) • X.as.rep (forgetG n 2 g) v)
            (e g).symm
          map_sign := fun v => rfl
          map_total := fun v T z => (total_inflateObj_apply _ v T z).trans
            ((congrFun (congrFun (total_twistShift X.as _) T) _).trans
              ((total_inflateObj_apply X.as v T z).symm.trans
                (congrFun (congrFun (total_twistShift _ _) T) z).symm)) } }
  exact ⟨(CategoryTheory.Quotient.functor _).mapIso t.iso⟩

/-- An inclusion functor `F ↦ ind_{k,m}(C_∥ ⊠ F ⊠ C_∥)` of the spaces `𝒳_2°` by the direct image,
twisted by any character and with any parity such that the straight strands go to the straight
strands. -/
structure FullInclusion where
  /-- The direct image from the points with `X` and `g` block upper triangular for the three
  blocks. -/
  push : LargeHomotopyCategory (threeFullSpace a r n) (fun z => slicePotential n z.1)
      (split := false) ⥤
    LargeHomotopyCategory (sliceSpace n 1) (slicePotential n) (split := false)
  /-- It is right adjoint to the restriction. -/
  adj : fullRestriction a r n ⊣ push
  /-- The character of `B² × T_sc`. -/
  char : EquivGroup Unit n 2 →* ℂˣ
  regular : (fun g => (char g : ℂ)) ∈ equivGroupRing unitFunctions n 2
  /-- The number of shifts of the parity. -/
  parity : ℕ
  /-- The straight strands go to the straight strands. -/
  straight : Nonempty ((characterTwistHomotopy char regular ⋙ shiftParityHomotopy parity).obj
    (push.obj ((sideStrands h).obj (sliceStrands r))) ≅ sliceStrands n)

namespace FullInclusion

variable {h} (J : FullInclusion h)

/-- The functor on the spaces `𝒳_2°`. -/
def functor : LargeHomotopyCategory (sliceSpace r 1) (slicePotential r) (split := false) ⥤
    LargeHomotopyCategory (sliceSpace n 1) (slicePotential n) (split := false) :=
  sideStrands h ⋙ J.push ⋙ characterTwistHomotopy J.char J.regular ⋙ shiftParityHomotopy J.parity

/-- The crossings of two strands, formed as `strandCrossing` with this functor. -/
abbrev crossing {i : Fin (n - 1)} (J : FullInclusion (strands_le i)) (s : Bool) :
    MixedFactorization (configurationSpace n 2) (potential n) :=
  fullCrossingOf J.functor s

/-- On the spaces `𝒳_2` such a functor and the inclusion functor differ by a character of one copy
of `B` and its inverse on the other copy. -/
theorem exists_balancedTwist : ∃ b : Fin n → ℤ, ∀ M,
    Nonempty ((slicePullbackHomotopy slicePotential_toSlice).obj
        (J.functor.obj ((sliceKnorrer r).obj M)) ≅
      (twistHomotopyFunctor (balancedCharacter _ b 0 1)).obj
        ((knorrerFunctor n).obj ((inclusionFunctor h).obj M))) := by
  let A := outerRoots (threeBlocks (n := n) a r)
  have hω := outerCharacter_mem (R₀ := unitFunctions) (G := Unit) A
  have hω' := inv_character_mem (S := sliceSpace n 1) hω
  let E := twistEquivalence (slicePotential n) hω hω' A.card
  let χ := J.char * (outerCharacter Unit A)⁻¹
  have hχ := mul_character_mem J.regular hω'
  let ψ := χ.comp (forgetG n 2)
  have hψ := comp_forgetG_mem hχ
  let p := slicePullbackHomotopy (slicePotential_toSlice (n := n))
  have key M : Nonempty (p.obj (J.functor.obj ((sliceKnorrer r).obj M)) ≅
      (characterTwistHomotopy ψ hψ ⋙ shiftParityHomotopy (J.parity + A.card)).obj
        ((knorrerFunctor n).obj ((inclusionFunctor h).obj M))) := by
    obtain ⟨e⟩ := nonempty_sliceKnorrer_inclusion_iso_fullInd h J.adj
    obtain ⟨t⟩ := nonempty_twistShift J.regular hω' hχ rfl J.parity A.card
      ((sliceKnorrer n).obj ((inclusionFunctor h).obj M))
    obtain ⟨u⟩ := nonempty_slicePullback_twistShift hχ (ψ := ψ) hψ (fun _ => rfl)
      (J.parity + A.card) ((sliceKnorrer n).obj ((inclusionFunctor h).obj M))
    exact ⟨p.mapIso ((characterTwistHomotopy J.char J.regular ⋙ shiftParityHomotopy J.parity).mapIso
      (E.unitIso.app _ ≪≫ E.inverse.mapIso (e.app M).symm) ≪≫ t) ≪≫ u ≪≫
        (characterTwistHomotopy ψ hψ ⋙ shiftParityHomotopy _).mapIso
          (p.asEquivalence.counitIso.app _)⟩
  obtain ⟨e⟩ := key ((Quotient.functor _).obj (reducedStrands r))
  obtain ⟨u⟩ := nonempty_knorrer_inclusion_strands h
  obtain ⟨v⟩ := nonempty_knorrer_borelLine n
  obtain ⟨w⟩ := J.straight
  obtain ⟨b, hb⟩ := exists_balancedTwist_of_unit hχ (ψ := ψ) hψ (fun _ => rfl)
    ((characterTwistHomotopy ψ hψ ⋙ shiftParityHomotopy _).mapIso u.symm ≪≫ e.symm ≪≫ p.mapIso w ≪≫
      p.asEquivalence.counitIso.app _ ≪≫ v)
  exact ⟨b, fun M => (key M).elim fun e => (hb _).map (e ≪≫ ·)⟩

end FullInclusion

/-- There is such a functor. -/
theorem nonempty_fullInclusion : Nonempty (FullInclusion h) := by
  have H : HasTwistedAdjoints ((sliceSpace n 1).inclusion (fullLocus _ (monotone_threeBlocks a r)))
      _ _ := hasTwistedAdjoints_fullLocus (monotone_threeBlocks (n := n) a r)
  obtain ⟨hχ, H⟩ := H
  obtain ⟨R, ⟨adj⟩, -⟩ := H (slicePotential n) slicePotential_mem slicePotential_smul
  obtain ⟨e⟩ := nonempty_sliceKnorrer_inclusion_iso_fullInd h adj
  obtain ⟨u⟩ := nonempty_knorrer_inclusion_strands h
  obtain ⟨v⟩ := nonempty_knorrer_borelLine n
  exact ⟨⟨R, adj, _, outerCharacter_mem _, _,
    ⟨(e.app _).symm ≪≫
      (slicePullbackHomotopy slicePotential_toSlice).inv.mapIso (u ≪≫ v.symm)⟩⟩⟩

section Crossings

variable (J : ∀ i : Fin (n - 1), FullInclusion (strands_le i))

/-- **Crossings.**  The crossings by such functors are the crossings `strandCrossing`, twisted by
`⟨a, -a⟩` for one character `a` of `B`. -/
theorem exists_fullCrossing_iso :
    ∃ a : Fin n → ℤ, ∀ i s, Nonempty ((homotopyClass n).obj ((J i).crossing s) ≅
      (homotopyClass n).obj ((strandCrossing i s).twist (balancedCharacter _ a 0 1))) := by
  choose b hb using fun i => (J i).exists_balancedTwist
  exact exists_common_balancedTwist fun i _ => hb i _

/-- The product of these crossings in a word. -/
abbrev fullProductOf (w : List (Fin (n - 1) × Bool)) :
    MixedFactorization (configurationSpace n 2) (potential n) :=
  braidFactorization (unitMatrixFactorization n) (fun i => (J i).crossing true)
    (fun i => (J i).crossing false) w

/-- **Braids.**  The complex of a braid on the free flag Hilbert scheme is that of the product of
these crossings in any word of the braid. -/
theorem nonempty_braidSheafComplex_fullInclusion (w : List (Fin (n - 1) × Bool)) :
    Nonempty ((stableQuasiIsos n).Q.obj (braidSheafComplex (BraidGroup.mk n (FreeGroup.mk w))) ≅
      (closureFunctor n).obj ((homotopyClass n).obj ((fullProductOf J w).twist
        (scalingCharacter _ n 2 (n * (n - 1) + wordExponent w) (wordExponent w))))) :=
  let ⟨_, h⟩ := exists_fullCrossing_iso J
  nonempty_braidSheafComplex_balancedTwist (C := fun i => (J i).crossing) ⟨Iso.refl _⟩ h w

end Crossings

end FurtherNotions.OblomkovRozansky

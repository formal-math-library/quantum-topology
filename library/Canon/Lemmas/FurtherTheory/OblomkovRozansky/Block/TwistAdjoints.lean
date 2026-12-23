/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.Adjoints

/-!
# Twists and adjoints

The twist by a character is an equivalence, which commutes with pullbacks.  So it commutes with the
adjoints of these, too.

## Main definitions

* `FurtherTheory.characterTwistEquivalence`: the twist as an equivalence.

## Main results

* `FurtherTheory.nonempty_twist_leftAdjoint`, `FurtherTheory.nonempty_twist_rightAdjoint`: twists
  commute with push-forwards.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky

namespace FurtherTheory

section Adjoints

variable {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
  (E : C ≌ C) (E' : D ≌ D)

include adj

/-- If a functor commutes with equivalences, then so does its left adjoint. -/
theorem nonempty_leftAdjoint_iso (e : E'.functor ⋙ R ≅ R ⋙ E.functor) :
    Nonempty (E.functor ⋙ L ≅ L ⋙ E'.functor) := by
  have a : E.functor ⋙ L ⋙ E'.inverse ⊣ R :=
    (E.toAdjunction.comp (adj.comp E'.symm.toAdjunction)).ofNatIsoRight
      (Functor.isoWhiskerRight e E.inverse ≪≫ Functor.isoWhiskerLeft R E.unitIso.symm)
  exact ⟨Functor.isoWhiskerLeft (E.functor ⋙ L) E'.counitIso.symm ≪≫
    Functor.isoWhiskerRight (a.leftAdjointUniq adj) E'.functor⟩

/-- If a functor commutes with equivalences, then so does its right adjoint. -/
theorem nonempty_rightAdjoint_iso (e : E.functor ⋙ L ≅ L ⋙ E'.functor) :
    Nonempty (E'.functor ⋙ R ≅ R ⋙ E.functor) := by
  have a : L ⊣ E'.functor ⋙ R ⋙ E.inverse :=
    (E.toAdjunction.comp (adj.comp E'.symm.toAdjunction)).ofNatIsoLeft
      (Functor.isoWhiskerRight e E'.inverse ≪≫ Functor.isoWhiskerLeft L E'.unitIso.symm)
  exact ⟨Functor.isoWhiskerLeft (E'.functor ⋙ R) E.counitIso.symm ≪≫
    Functor.isoWhiskerRight (a.rightAdjointUniq adj) E.functor⟩

end Adjoints

section Twist

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ} {Z S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {χ : EquivGroup G n ℓ →* ℂˣ} (hχ : (fun h => (χ h : ℂ)) ∈ equivGroupRing R₀ n ℓ)

include S hχ in
/-- The inverse of a regular character is regular. -/
theorem inv_character_mem : (fun h => (χ⁻¹ h : ℂ)) ∈ equivGroupRing R₀ n ℓ := by
  have h := MatrixFactorization.inv_mem_equivGroupRing S.regular_inv hχ
  simpa using h

/-- No shift of the parity. -/
def shiftParityZero : shiftParityHomotopy 0 ≅ 𝟭 (LargeHomotopyCategory S F (split := false)) :=
  CategoryTheory.Quotient.natIsoLift _ (homotopyNatIso (A := shiftParity 0) (B := 𝟭 _)
    (fun X =>
      { toEquiv := LinearEquiv.refl ℂ X.carrier
        isConstant := ⟨fun _ _ => rfl, fun v => one_smul ℂ (X.sign v),
          fun _ T z => congrFun (congrFun (congrFun (totalOp_pow_smul 0 X.diff) _) T) z⟩ })
    fun f => BorelSpace.Intertwines.refl f.field)

/-- The twist by a character is an equivalence. -/
def characterTwistEquivalence (F : S.Point → ℂ) :
    LargeHomotopyCategory S F (split := false) ≌ LargeHomotopyCategory S F (split := false) :=
  (twistEquivalence F hχ (inv_character_mem (S := S) hχ) 0).changeFunctor
    (Functor.isoWhiskerLeft _ shiftParityZero ≪≫ Functor.rightUnitor _)

/-- Twists commute with the pullback along a map of spaces. -/
def twistPullback (i : Morphism Z S) :
    characterTwistHomotopy χ hχ ⋙ i.pullbackHomotopy (F := F) ≅
      i.pullbackHomotopy ⋙ characterTwistHomotopy χ hχ :=
  CategoryTheory.Quotient.natIsoLift _ (homotopyNatIso (A := characterTwist χ hχ ⋙ i.pullback)
    (B := i.pullback ⋙ characterTwist χ hχ)
    (fun X =>
      { toEquiv := LinearEquiv.refl ℂ X.carrier
        isConstant :=
          { map_rep := fun h v => by
              show (χ (restrictHom G n i.copies h) : ℂ) • X.rep (restrictHom G n i.copies h) v =
                (χ h : ℂ) • X.rep (restrictHom G n i.copies h) v
              rw [restrictHom_copies]
            map_sign := fun _ => rfl
            map_total := fun v T z => congrFun (congrFun ((total_pullbackObj i
              ((characterTwist χ hχ).obj X) v).trans ((congrArg i.comap
                (EquivariantFactorization.twist_total (twistCharacter χ hχ) _)).trans
                  ((total_pullbackObj i X v).symm.trans
                    (EquivariantFactorization.twist_total (twistCharacter χ hχ) _).symm))) T) z } })
    fun f => BorelSpace.Intertwines.refl (i.comap f.field))

end Twist

section Block

variable {a r n : ℕ} (h : a + r ≤ n)

/-- On constant cochains the total operator of the pullback to the points with a block is the
pullback of the total operator. -/
theorem total_blockPullbackObj (X : MixedFactorization (reducedSpace r) fun z =>
    -reducedPotential r z) (v : X.carrier) :
    (blockPullbackObj h X).total (Forms.single ∅ fun _ => v) =
      (blockProjection h).comap (inflateForm h (X.total (Forms.single ∅ fun _ => v))) :=
  (total_pullbackObj (blockProjection h) (inflateObj h X) v).trans
    (congrArg (blockProjection h).comap
      ((congrArg (inflateObj h X).total (inflateForm_single_empty h v).symm).trans
        (totalOp_inflate h _ _ _)))

/-- Twists commute with the pullback along the projection to the block. -/
def twistBlockPullback {χ : EquivGroup Unit r 2 →* ℂˣ}
    (hχ : (fun g => (χ g : ℂ)) ∈ equivGroupRing unitFunctions r 2) {ψ : EquivGroup Unit n 2 →* ℂˣ}
    (hψ : (fun g => (ψ g : ℂ)) ∈ equivGroupRing unitFunctions n 2)
    (e : ∀ g, ψ g = χ (blockHom Unit 2 h g))
    (X : MixedFactorization (reducedSpace r) fun z => -reducedPotential r z) :
    ConstantIso (blockPullbackObj h ((characterTwist χ hχ).obj X))
      ((characterTwist ψ hψ).obj (blockPullbackObj h X)) where
  toEquiv := LinearEquiv.refl ℂ X.carrier
  isConstant :=
    { map_rep := fun g v =>
        congrArg (fun c : ℂˣ => (c : ℂ) • X.rep (blockHom Unit 2 h g) v) (e g).symm
      map_sign := fun _ => rfl
      map_total := fun v T z => congrFun (congrFun ((total_blockPullbackObj h _ v).trans
        ((congrArg (fun m => (blockProjection h).comap (inflateForm h m))
          (EquivariantFactorization.twist_total (twistCharacter χ hχ) _)).trans
          ((total_blockPullbackObj h X v).symm.trans
            (EquivariantFactorization.twist_total (twistCharacter ψ hψ) _).symm))) T) z }

end Block

section PushForward

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ} {Z S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {χ : EquivGroup G n ℓ →* ℂˣ} (hχ : (fun h => (χ h : ℂ)) ∈ equivGroupRing R₀ n ℓ)
  (i : Morphism Z S)

/-- Twists commute with push-forwards that are left adjoint to the pullback. -/
theorem nonempty_twist_leftAdjoint {L : LargeHomotopyCategory (split := false) Z
      (fun z => F (i.toFun z)) ⥤ LargeHomotopyCategory (split := false) S F}
    (adj : L ⊣ i.pullbackHomotopy) :
    Nonempty (characterTwistHomotopy χ hχ ⋙ L ≅ L ⋙ characterTwistHomotopy χ hχ) :=
  nonempty_leftAdjoint_iso adj (characterTwistEquivalence hχ _) (characterTwistEquivalence hχ F)
    (twistPullback hχ i)

/-- Twists commute with push-forwards that are right adjoint to the pullback. -/
theorem nonempty_twist_rightAdjoint {R : LargeHomotopyCategory (split := false) Z
      (fun z => F (i.toFun z)) ⥤ LargeHomotopyCategory (split := false) S F}
    (adj : i.pullbackHomotopy ⊣ R) :
    Nonempty (characterTwistHomotopy χ hχ ⋙ R ≅ R ⋙ characterTwistHomotopy χ hχ) :=
  nonempty_rightAdjoint_iso adj (characterTwistEquivalence hχ F) (characterTwistEquivalence hχ _)
    (twistPullback hχ i)

end PushForward

end FurtherTheory

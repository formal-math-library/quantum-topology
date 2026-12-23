import Canon.Lemmas.Links3.Proofs.CharacterVariety.Characters
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.PlanarDomainSpin
import Canon.Skein.CharacterVariety.Shadow

/-!
# Multiplying characters with signs

A homomorphism `u` from a group `G` to the signs multiplies the `SL₂(ℂ)`-characters of `G`, hence it
acts on the functions on characters.  The action `Canon.CharacterVariety.signTwistAlgHom` on the
coordinate ring of the set of characters comes from the official action
`Skein.signTwistCharacterRing` on the ring of invariants of the universal representation.

## Main results

* `Published3.Links.exists_surjective_signTwistAlgHom`: the two actions agree.
-/

noncomputable section

open CharacterVariety
open scoped MatrixGroups

namespace Published3.Links

variable {G : Type*} [Group G]

/-- The value of an invariant at the character of a representation. -/
theorem toCoordinateRing_apply (x : Skein.characterRing ℂ 2 G) (ρ : G →* SL(2, ℂ)) :
    (toCoordinateRing G x).1 (characterMapB ρ) = Skein.SLRepRing.lift ρ x.1 := by
  have h := congrArg (fun f : invariantRing G => f.1 ρ) (equiv_toCoordinateRing G x)
  refine (characterCoordinateRingEquivInvariantRing_apply _ ρ).symm.trans (h.trans ?_)
  have hx : Checks.UniversalRings.repRingEquiv ℂ G (invariantsEquiv G x).1 = x.1 :=
    congrArg Subtype.val ((invariantsEquiv G).symm_apply_apply x)
  have hρ : RepRing.liftHom ρ = (Skein.SLRepRing.lift (R := ℂ) ρ).comp
      (Checks.UniversalRings.repRingEquiv ℂ G).toAlgHom :=
    RepRing.algHom_ext_univMatrix ℂ G fun g => (RepRing.map_liftHom_univMatrix ρ g).trans
      (Matrix.ext fun i j => (Skein.SLRepRing.lift_entry_universalRep ρ g i j).symm)
  rw [← hx]
  exact DFunLike.congr_fun hρ _

/-- Multiplying characters with signs commutes with reading invariants as functions on
characters. -/
theorem signTwistAlgHom_toCoordinateRing (u : G →* ℤˣ) (x : Skein.characterRing ℂ 2 G) :
    Canon.CharacterVariety.signTwistAlgHom u (toCoordinateRing G x) =
      toCoordinateRing G (Skein.signTwistCharacterRing ℂ u x) := by
  refine Subtype.ext (funext fun χ => ?_)
  obtain ⟨_, ρ, rfl⟩ := χ
  have h : Canon.CharacterVariety.signTwistPoint u (characterMapB ρ) =
      characterMapB (Canon.CharacterVariety.signTwist_o u ρ) :=
    Subtype.ext (funext fun g => (Canon.CharacterVariety.character_signTwist u ρ g).symm)
  have hρ : Skein.SLRepRing.lift (R := ℂ) (Canon.CharacterVariety.signTwist_o u ρ) =
      (Skein.SLRepRing.lift ρ).comp (Skein.signTwistRepRing ℂ u) :=
    Ideal.Quotient.algHom_ext ℂ <| MvPolynomial.algHom_ext fun ⟨g, i, j⟩ => by
      refine (Skein.SLRepRing.lift_entry_universalRep _ g i j).trans (Eq.symm ?_)
      refine (congrArg (Skein.SLRepRing.lift ρ)
        (Skein.SLRepRing.lift_entry_universalRep _ g i j)).trans ?_
      show Skein.SLRepRing.lift ρ (((u g : ℤ) : Skein.SLRepRing ℂ 2 G) *
        (Skein.universalRep ℂ 2 G g).1 i j) = ((u g : ℤ) : ℂ) * (ρ g).1 i j
      rw [map_mul, map_intCast, Skein.SLRepRing.lift_entry_universalRep]
  exact (congrArg (toCoordinateRing G x).1 h).trans ((toCoordinateRing_apply x _).trans
    ((DFunLike.congr_fun hρ x.1).trans
      (toCoordinateRing_apply (Skein.signTwistCharacterRing ℂ u x) ρ).symm))

variable (G) in
/-- **Sign twists.**  The official ring of invariants of a group `G` maps onto the coordinate ring
of its set of characters, an invariant going to the function that takes at the character of `ρ` the
value of the invariant at `ρ`; for a finitely generated group only nilpotent invariants go to zero.
For every homomorphism `u` from `G` to the signs this map carries the official
`Skein.signTwistCharacterRing` to `Canon.CharacterVariety.signTwistAlgHom`. -/
theorem exists_surjective_signTwistAlgHom :
    ∃ π : Skein.characterRing ℂ 2 G →ₐ[ℂ] Canon.CharacterVariety.coordinateRing G,
      Function.Surjective π ∧
      (Group.FG G → RingHom.ker π = nilradical (Skein.characterRing ℂ 2 G)) ∧
      (∀ (x : Skein.characterRing ℂ 2 G) (ρ : G →* SL(2, ℂ)),
        (π x).1 (characterMapB ρ) = Skein.SLRepRing.lift ρ x.1) ∧
      ∀ (u : G →* ℤˣ) (x : Skein.characterRing ℂ 2 G),
        Canon.CharacterVariety.signTwistAlgHom u (π x) =
          π (Skein.signTwistCharacterRing ℂ u x) :=
  ⟨toCoordinateRing G, toCoordinateRing_surjective G, fun _ => ker_toCoordinateRing G,
    toCoordinateRing_apply, signTwistAlgHom_toCoordinateRing⟩

end Published3.Links

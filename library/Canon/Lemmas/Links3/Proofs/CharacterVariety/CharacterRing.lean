import Canon.Bridge.Proofs.CharacterVariety.CharRing
import Canon.Lemmas.CharacterVariety.CharRingTraces
import Canon.Lemmas.CharacterVariety.TraceCoordinates
import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterScheme
import Canon.Other.Proofs.Lemmas.CharacterVariety.TraceFunction

/-!
# The two universal character rings and their points

`Canon.CharacterVariety.characterRing G` and `Canon.CharacterVariety.characterPoint ρ` are second
versions of the universal character ring `CharacterVariety.CharRing ℂ G` and of the point
`CharacterVariety.Point.ofRep ρ` of the character variety.  This file proves that they agree.

## Main results

In the namespace `Published3.Links.CharacterRing`:

* `characterRing_eq_map_charRing`: the two rings correspond under the isomorphism of the two
  universal representation algebras that matches the universal matrices.
* `existsUnique_charRing_equiv`: there is exactly one isomorphism between the two rings that matches
  the traces of the universal matrices.
* `existsUnique_point_equiv_characterPoint`: there is exactly one bijection between the points of
  the character variety and the homomorphisms from the character ring to `ℂ` that matches the two
  points of each representation.
-/

noncomputable section

open Matrix
open scoped MatrixGroups

namespace Published3.Links.CharacterRing

open CharacterVariety

variable (G : Type*) [Group G]

/-- The universal character ring `Canon.CharacterVariety.characterRing G` is the image of
`CharacterVariety.CharRing ℂ G` under the isomorphism of the two universal representation algebras
that sends the entries of each universal matrix to the same entries. -/
theorem characterRing_eq_map_charRing :
    ∃ e : RepRing ℂ G ≃ₐ[ℂ] Canon.CharacterVariety.representationRing G,
      (∀ g i j, e (RepRing.univMatrix ℂ G g i j) =
        Canon.CharacterVariety.universalMatrix G g i j) ∧
      Canon.CharacterVariety.characterRing G = (CharRing ℂ G).map e.toAlgHom := by
  refine ⟨repRingEquiv G, fun g i j =>
    congrFun (congrFun (map_repRingEquiv_univMatrix G g) i) j, le_antisymm (fun x hx => ?_) ?_⟩
  · obtain ⟨y, rfl⟩ := (repRingEquiv G).surjective x
    exact ⟨y, (repRingEquiv_mem_characterRing_iff G y).1 hx, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (repRingEquiv_mem_characterRing_iff G y).2 hy

/-- There is exactly one isomorphism from `CharacterVariety.CharRing ℂ G` to
`Canon.CharacterVariety.characterRing G` that sends the trace of the universal matrix of each
group element to the trace of its universal matrix in the other ring. -/
theorem existsUnique_charRing_equiv :
    ∃! e : CharRing ℂ G ≃ₐ[ℂ] Canon.CharacterVariety.characterRing G,
      ∀ g, e (CharRing.tr ℂ G g) = Canon.CharacterVariety.traceElement G g := by
  have key : ∀ g, charRingEquiv G (CharRing.tr ℂ G g) =
      Canon.CharacterVariety.traceElement G g := fun g => by
    refine Subtype.ext ?_
    change repRingEquiv G (RepRing.univMatrix ℂ G g).trace =
      (Canon.CharacterVariety.universalMatrix G g).trace
    rw [← map_repRingEquiv_univMatrix]
    simp [Matrix.trace]
  refine ⟨charRingEquiv G, key, fun e he => AlgEquiv.ext fun x => ?_⟩
  have h : e.toAlgHom = (charRingEquiv G).toAlgHom := by
    refine AlgHom.ext_of_adjoin_eq_top (CharRing.adjoin_range_tr ℂ G) ?_
    rintro _ ⟨g, rfl⟩
    exact (he g).trans (key g).symm
  exact DFunLike.congr_fun h x

variable {G}

/-- Two representations give the same homomorphism from the character ring to `ℂ` exactly when they
give the same point of the character variety. -/
theorem characterPoint_eq_iff_ofRep_eq (ρ σ : G →* SL(2, ℂ)) :
    Canon.CharacterVariety.characterPoint ρ = Canon.CharacterVariety.characterPoint σ ↔
      Point.ofRep ρ = Point.ofRep σ := by
  rw [Canon.CharacterVariety.characterPoint_eq_iff, Point.ofRep_eq_ofRep_iff_character_eq]
  rfl

/-- Every homomorphism from the character ring of a group to `ℂ` is the one that a representation
gives; the group need not be finitely generated. -/
theorem characterPoint_surjective :
    Function.Surjective (Canon.CharacterVariety.characterPoint :
      (G →* SL(2, ℂ)) → (Canon.CharacterVariety.characterRing G →ₐ[ℂ] ℂ)) := by
  intro φ
  obtain ⟨e, he, -⟩ := existsUnique_charRing_equiv G
  obtain ⟨ρ, hρ⟩ := Canon.CharacterVariety.exists_specialLinearGroup_trace_eq
    (f := fun g => φ (e (CharRing.tr ℂ G g)))
    (by rw [CharRing.tr_one, map_ofNat, map_ofNat])
    (fun g h => by rw [← map_mul, ← map_mul, CharRing.tr_mul_tr, map_add, map_add])
  refine ⟨ρ, AlgHom.ext fun x => ?_⟩
  obtain ⟨y, rfl⟩ := e.surjective x
  have h : (Canon.CharacterVariety.characterPoint ρ).comp e.toAlgHom = φ.comp e.toAlgHom := by
    refine AlgHom.ext_of_adjoin_eq_top (CharRing.adjoin_range_tr ℂ G) ?_
    rintro _ ⟨g, rfl⟩
    refine Eq.trans ?_ (hρ g)
    change Canon.CharacterVariety.evalRepresentation ρ (e (CharRing.tr ℂ G g)).1 = _
    rw [he]
    exact Canon.CharacterVariety.evalRepresentation_trace ρ g
  exact DFunLike.congr_fun h y

variable (G)

/-- There is exactly one bijection from the points of the `SL₂(ℂ)`-character variety of a group to
the homomorphisms from its character ring to `ℂ` that sends the point `Point.ofRep ρ` of each
representation `ρ` to the homomorphism `Canon.CharacterVariety.characterPoint ρ`. -/
theorem existsUnique_point_equiv_characterPoint :
    ∃! e : Point G ≃ (Canon.CharacterVariety.characterRing G →ₐ[ℂ] ℂ),
      ∀ ρ : G →* SL(2, ℂ), e (Point.ofRep ρ) = Canon.CharacterVariety.characterPoint ρ := by
  let f : Point G → (Canon.CharacterVariety.characterRing G →ₐ[ℂ] ℂ) :=
    Quotient.lift Canon.CharacterVariety.characterPoint fun ρ σ h =>
      (characterPoint_eq_iff_ofRep_eq ρ σ).2 (Quotient.sound h)
  have hf : Function.Bijective f := by
    refine ⟨fun x y h => ?_, fun φ => ?_⟩
    · induction x, y using Quotient.inductionOn₂ with
      | _ ρ σ => exact (characterPoint_eq_iff_ofRep_eq ρ σ).1 h
    · obtain ⟨ρ, rfl⟩ := characterPoint_surjective φ
      exact ⟨Point.ofRep ρ, rfl⟩
  refine ⟨Equiv.ofBijective f hf, fun ρ => rfl, fun e he => Equiv.ext fun x => ?_⟩
  induction x using Quotient.inductionOn with
  | _ ρ => exact he ρ

end Published3.Links.CharacterRing

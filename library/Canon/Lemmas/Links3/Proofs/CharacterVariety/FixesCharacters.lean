import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterRigidity.FreeGroup
import Canon.Published3.CharacterVariety.FixesCharacters

/-!
# Endomorphisms of a group that fix its characters: two versions that agree

Some proofs in the library ask of an endomorphism `θ` of a group that it keep the trace of every
element at every representation in `SL₂(ℂ)`. The official notion says that composition with `θ`
changes no character.

## Main results

* `Published3.Links.FixesCharacters.fixesCharacters_iff`: the two notions agree.
-/

namespace Published3.Links.FixesCharacters

/-- **An endomorphism fixes the characters** in the sense of the proofs exactly when it does in the
official sense. -/
theorem fixesCharacters_iff {G : Type*} [Group G] (θ : G →* G) :
    Canon.CharacterVariety.CharacterRigidity.FixesCharacters θ ↔
      Published3.CharacterVariety.FixesCharacters θ :=
  forall_congr' fun _ => funext_iff.symm

end Published3.Links.FixesCharacters

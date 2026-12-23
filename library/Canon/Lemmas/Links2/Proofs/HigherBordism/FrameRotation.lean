/-
The action of the orthogonal group on bordisms with frames, in the proofs and officially.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.FrameAction

/-!
# The rotation of the frames of bordisms

Officially the orthogonal group acts on framed bordisms by rotating their framings
(`HigherBord.PBordFrGamma.mod`). In the proofs a framing may also be read as a field of frames, and
the orthogonal group changes these frames (`FusionFieldTheory.TwoDim.framesModObj`).

## Main results

* `Published2.Links.HigherBordism.exists_modHom_toFrames`: the reading of a framing as a field of
  frames, a weak equivalence, is a morphism between the two actions.
-/

open CategoryTheory Canon.Bordism HigherCat HigherBord CobordismLow
  FusionFieldTheory.TwoDim

namespace Published2.Links.HigherBordism

/-- **The orthogonal group rotates framings and frames alike**: at every index the map that reads
the framings of the official bordisms as fields of frames is a weak equivalence, and it carries the
official rotation of the framings to the change of frames in the proofs. -/
theorem exists_modHom_toFrames {n : ℕ} (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) :
    ∃ f : ((PBordFrGamma.mod n n).obj d.1).obj d.2 ⟶
        { X := (Opens.fieldBord (frameType n n)).obj d, mod := framesModObj d },
      f.hom = (toFrames n).app d ∧ IsWeakEquivalence f.hom :=
  let _ := framesModObj d
  ⟨{ hom := (toFrames n).app d, isModHom := isModHom_toFrames n d }, rfl,
    (isWeakEquivalence_toContinuousBord_app n d).comp (isWeakEquivalence_of_isIso _)⟩

end Published2.Links.HigherBordism

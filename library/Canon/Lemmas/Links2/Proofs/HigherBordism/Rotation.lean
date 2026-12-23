/-
The rotation of the framings of bordisms, in the proofs and officially.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Rotation.ContinuousAction

/-!
# The rotation of the framings of bordisms

Officially the orthogonal group acts on the framed bordisms that vary smoothly over the extended
simplices (`HigherBord.PBordFrGamma.mod`). In the proofs it also acts on those that vary
continuously over the topological simplices
(`FusionFieldTheory.Rotation.continuousModObj`). The natural map `CobordismLow.toContinuousBord`
restricts the former families to the latter.

## Main results

* `Published2.Links.HigherBordism.exists_modHom_toContinuousBord`: the natural map, a weak
  equivalence, is a morphism between the two actions.
-/

open CategoryTheory HigherCat HigherBord CobordismLow

namespace Published2.Links.HigherBordism

/-- **The actions of the orthogonal group correspond**: at every index the natural map from the
official framed bordisms to the continuous ones of the proofs is a weak equivalence that carries
the official rotation of the framings to the one of the proofs. -/
theorem exists_modHom_toContinuousBord {n : ℕ} (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) :
    ∃ f : ((PBordFrGamma.mod n n).obj d.1).obj d.2 ⟶
        { X := (Functor.uncurry.obj (continuousBord n)).obj d
          mod := FusionFieldTheory.Rotation.continuousModObj d },
      f.hom = (toContinuousBord n).app d ∧ IsWeakEquivalence f.hom :=
  let _ := FusionFieldTheory.Rotation.continuousModObj d
  have h := FusionFieldTheory.Rotation.isModHom_toContinuousBord_app d
  ⟨{ hom := (toContinuousBord n).app d, isModHom := h }, rfl,
    isWeakEquivalence_toContinuousBord_app n d⟩

end Published2.Links.HigherBordism

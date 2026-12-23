import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.CurveAction

/-!
# The rotations of the plane on framed bordisms and their field theories

Officially the orthogonal group acts on the framed bordisms by changing the framings
(`HigherBord.PBordFrGamma.mod`), and a group with a homomorphism to it acts on the space of framed
field theories (`HigherBord.PBordFrGamma.symmMonoidalFunModObj.compHom`).  In the proofs the group
of rotations of the plane acts on the two-dimensional bordisms with a frame as field, and on the
theories of these.  The comparisons of the two models are weak equivalences, equivariant for the
inclusion of the rotations in the orthogonal group.

## Main results

* `Published2.Links.HigherBordism.exists_modHom_toFrames_plane`: the two actions on bordisms.
* `Published2.Links.HigherBordism.exists_modHom_fromFieldModel_plane`: the two actions on theories.
-/

open CategoryTheory HigherCat HigherBord PBordFrGamma

namespace Published2.Links.HigherBordism

/-- **The rotations of the plane on framed bordisms**: at every index the comparison of the official
framed bordisms of dimension two with the bordisms with a frame as field is a weak equivalence.  It
carries the official action of the orthogonal group, restricted to the rotations, to the action of
the rotations in the proofs. -/
theorem exists_modHom_toFrames_plane (d : SegalGamma × (Fin 2 → SimplexCategory)ᵒᵖ) :
    ∃ f : ({ X := ((PBordFrGamma 2 2).obj d.1).obj d.2
             mod := extSing.compHom (Matrix.rotationGroup.inclusion 2) _ } : Mod _ _) ⟶
        { X := (CobordismLow.Opens.fieldBord (Canon.Bordism.frameType 2 2)).obj d
          mod := FusionFieldTheory.TwoDim.planeFramesModObj d },
      f.hom = (FusionFieldTheory.TwoDim.toFrames 2).app d ∧ IsWeakEquivalence f.hom := by
  let _ : ModObj (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 2))
      (((PBordFrGamma 2 2).obj d.1).obj d.2) := extSing.compHom (Matrix.rotationGroup.inclusion 2) _
  let _ := FusionFieldTheory.TwoDim.planeFramesModObj d
  let _ := CobordismLow.framedBordModObj d
  let _ := FusionFieldTheory.TwoDim.framesModObj d
  refine ⟨{ hom := (FusionFieldTheory.TwoDim.toFrames 2).app d, isModHom := ?_ }, rfl, ?_⟩
  · refine (isModHom_iff_smulApp _ _ _ _).2 fun L g x ↦ ?_
    exact (isModHom_iff_smulApp _ _ _ _).1 (FusionFieldTheory.TwoDim.isModHom_toFrames 2 d) L
      ((extSing.map (Matrix.rotationGroup.inclusion 2 :
        C(Matrix.rotationGroup 2, Matrix.orthogonalGroup (Fin 2) ℝ))).app L g) x
  · exact (CobordismLow.isWeakEquivalence_toContinuousBord_app 2 d).comp
      (isWeakEquivalence_of_isIso _)

/-- **The rotations of the plane on framed field theories**: for a symmetric monoidal complete
target the comparison of the two spaces of framed field theories of dimension two is a weak
equivalence that carries the action of the proofs to the official one. -/
theorem exists_modHom_fromFieldModel_plane {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (hC : IsSymmetricMonoidalComplete C) :
    ∃ f : ({ X := coherentNat (CobordismLow.Opens.fieldBord (Canon.Bordism.frameType 2 2))
               (Functor.uncurry.obj C)
             mod := FusionFieldTheory.TwoDim.planeTheoryModObj C } : Mod _ _) ⟶
        { X := (symmMonoidalFun (PBordFrGamma 2 2) C).core
          mod := symmMonoidalFunModObj.compHom 2 C (Matrix.rotationGroup.inclusion 2) },
      f.hom = FusionFieldTheory.TwoDim.fromFieldModel C ∧ IsWeakEquivalence f.hom := by
  let _ := FusionFieldTheory.TwoDim.planeTheoryModObj C
  let _ := symmMonoidalFunModObj.compHom 2 C (Matrix.rotationGroup.inclusion 2)
  exact ⟨{ hom := FusionFieldTheory.TwoDim.fromFieldModel C
           isModHom := FusionFieldTheory.TwoDim.isModHom_fromFieldModel_plane C }, rfl,
    FusionFieldTheory.TwoDim.isWeakEquivalence_fromFieldModel C hC⟩

end Published2.Links.HigherBordism

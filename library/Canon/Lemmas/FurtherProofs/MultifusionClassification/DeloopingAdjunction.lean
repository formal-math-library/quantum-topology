import Canon.Lemmas.FurtherNotions.PositiveDelooping

/-!
# The one-object delooping is a left adjoint

The universal property that fixes the one-object delooping of a braided fusion category with Müger
centre `sVect` says that it is left adjoint to taking the endomorphisms of the unit.

## Main definition

* `FurtherProofs.MultifusionClassification.deloopingAdjunction`
-/

universe u

open CategoryTheory HigherFusion ShortProofs.HigherFusion.WittVertices

namespace FurtherProofs.MultifusionClassification

/-- The one-object delooping is left adjoint to taking the endomorphisms of the unit. -/
noncomputable def deloopingAdjunction (k : Type u) [Field k] :
    positiveDelooping k ⊣ WittContext.endUnitFunctor :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A X => Equiv.ofBijective (compPositive A X) bijective_compPositive
      homEquiv_naturality_left_symm := fun {A' A X} f g => by
        refine (Equiv.symm_apply_eq _).2 (Eq.symm ?_)
        let e := Equiv.ofBijective (compPositive A X) bijective_compPositive
        refine (compPositive_comp _ _).trans ?_
        refine (congrArg (· ≫ _) (compPositive_positiveExtendHom (f ≫ toPositiveUnit A))).trans ?_
        exact (Category.assoc _ _ _).trans (congrArg (f ≫ ·) (e.apply_symm_apply g))
      homEquiv_naturality_right := fun Φ Ψ => compPositive_comp Φ Ψ }

end FurtherProofs.MultifusionClassification

import Canon.Lemmas.ShortProofs.WittVertices.Comparison

/-!
# The one-object delooping of a braided fusion category is functorial

A compatible braided equivalence `A ⟶ B` extends to a weak equivalence between the one-object
deloopings on positive words.  The extension respects identities and composites and is natural for
weak equivalences of contexts, so the deloopings are the values of a functor that is left adjoint
to taking endomorphisms of the unit, with the words of one letter as unit.

## Main definitions

* `ShortProofs.HigherFusion.WittVertices.positiveDelooping k`: the functor.
* `ShortProofs.HigherFusion.WittVertices.positiveUnit k`: the words of one letter.
* `ShortProofs.HigherFusion.WittVertices.fromPositive η`: the deloopings map to all contexts with
  the given endomorphisms of the unit.

## Main results

* `ShortProofs.HigherFusion.WittVertices.positiveExtendHom_toPositiveUnit`: identities.
* `ShortProofs.HigherFusion.WittVertices.positiveExtendHom_comp`: composites.
* `ShortProofs.HigherFusion.WittVertices.compPositive_comp`: naturality in the context.
* `ShortProofs.HigherFusion.WittVertices.positiveDelooping_map_parity`: the parity goes to the
  parity.
-/

universe u

open CategoryTheory HigherFusion

namespace ShortProofs.HigherFusion.WittVertices

variable {k : Type u} [Field k] {A B : SVectNondegenerate k} {X Y : WittContext.{u, u} k 0}

/-- Restricting to words of one letter is natural in the context. -/
theorem compPositive_comp (Φ : positiveContext A ⟶ X) (Ψ : X ⟶ Y) :
    compPositive A Y (Φ ≫ Ψ) = compPositive A X Φ ≫ WittContext.endUnitFunctor.map Ψ :=
  (congrArg (toPositiveUnit A ≫ ·) (WittContext.endUnitFunctor.map_comp Φ Ψ)).trans
    (Category.assoc _ _ _).symm

variable (A) in
/-- The identity of the delooping restricts to the words of one letter. -/
theorem compPositive_id : compPositive A _ (𝟙 (positiveContext A)) = toPositiveUnit A :=
  (congrArg (toPositiveUnit A ≫ ·) (WittContext.endUnitFunctor.map_id _)).trans
    (Category.comp_id _)

variable (A) in
/-- The words of one letter extend to the identity of the delooping. -/
theorem positiveExtendHom_toPositiveUnit :
    positiveExtendHom (toPositiveUnit A) = 𝟙 (positiveContext A) :=
  compPositive_injective ((compPositive_positiveExtendHom _).trans (compPositive_id A).symm)

/-- The extension of a composite is the composite of the extensions. -/
theorem positiveExtendHom_comp (f : A ⟶ B) (g : B ⟶ WittContext.endUnit X) :
    positiveExtendHom (f ≫ g) =
      positiveExtendHom (f ≫ toPositiveUnit B) ≫ positiveExtendHom g := by
  refine compPositive_injective ((compPositive_positiveExtendHom _).trans ?_)
  refine Eq.trans ?_ ((compPositive_comp _ _).trans
    (congrArg (· ≫ _) (compPositive_positiveExtendHom (f ≫ toPositiveUnit B)))).symm
  exact (congrArg (f ≫ ·) (compPositive_positiveExtendHom g).symm).trans
    (Category.assoc _ _ _).symm

variable (k) in
/-- The one-object deloopings on positive words, as a functor. -/
noncomputable def positiveDelooping : SVectNondegenerate k ⥤ WittContext.{u, u} k 0 where
  obj := positiveContext
  map {_ B} f := positiveExtendHom (f ≫ toPositiveUnit B)
  map_id _ := (congrArg positiveExtendHom (Category.id_comp _)).trans
    (positiveExtendHom_toPositiveUnit _)
  map_comp _ _ := (congrArg positiveExtendHom (Category.assoc _ _ _)).trans
    (positiveExtendHom_comp _ _)

variable (k) in
/-- The words of one letter, as a natural map to the endomorphisms of the unit. -/
noncomputable def positiveUnit :
    𝟭 (SVectNondegenerate k) ⟶ positiveDelooping k ⋙ WittContext.endUnitFunctor where
  app := toPositiveUnit
  naturality _ _ _ := (compPositive_positiveExtendHom _).symm

/-- The deloopings map to all functorial contexts with the given endomorphisms of the unit. -/
noncomputable def fromPositive {F : SVectNondegenerate k ⥤ WittContext.{u, u} k 0}
    (η : 𝟭 (SVectNondegenerate k) ⟶ F ⋙ WittContext.endUnitFunctor) : positiveDelooping k ⟶ F where
  app A := positiveExtendHom (η.app A)
  naturality A B f := by
    refine (positiveExtendHom_comp f (η.app B)).symm.trans ?_
    refine (congrArg positiveExtendHom (η.naturality f)).trans (compPositive_injective ?_)
    refine (compPositive_positiveExtendHom _).trans ((compPositive_comp _ _).trans ?_).symm
    exact congrArg (· ≫ _) (compPositive_positiveExtendHom (η.app A))

/-- The delooping carries the parity to the parity. -/
theorem positiveDelooping_map_parity (A : SVectNondegenerate k) :
    (positiveDelooping k).map (SVectNondegenerate.parityAction.app A) =
      (WittContext.parityAction 0).app ((positiveDelooping k).obj A) := by
  have h (X : WittContext.{u, u} k 0) :
      WittContext.endUnitFunctor.map ((WittContext.parityAction 0).app X) =
        SVectNondegenerate.parityAction.app (WittContext.endUnitFunctor.obj X) :=
    SVectNondegenerate.Hom.ext' rfl HEq.rfl (fun _ _ => HEq.rfl) fun _ => HEq.rfl
  exact compPositive_injective (((positiveUnit k).naturality _).symm.trans
    ((SVectNondegenerate.parityAction.naturality (toPositiveUnit A)).symm.trans
      (congrArg (toPositiveUnit A ≫ ·) (h _).symm)))

end ShortProofs.HigherFusion.WittVertices

import Canon.Lemmas.FurtherProofs.MultifusionClassification.Kan.StrictModels
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Detection
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Enlarged
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.FlagsEquivalence
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.FreePoint
import Canon.Lemmas.FurtherProofs.MultifusionClassification.StrictMaps
import Canon.Lemmas.FurtherProofs.MultifusionClassification.StrictMaps.Free

/-!
# Families compute maps of spaces

Let `V` be a category with sections of the diagrams on contractible small categories. Then functors
from a small category to `V` are the same as maps of their nerves, up to homotopy. Here both
categories have an involution, and functors and maps are equivariant.

## Main results

* `isWeakEquivalence_familyValue`: the nerve of the category of equivariant functors is the space of
  strictly equivariant maps, if the involution of the source is free.
-/

universe u v w

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherFusion

namespace FurtherProofs.MultifusionClassification

variable {Q V : Type w} [Category.{v} Q] [Category.{v} V] {τ : IdInvolution Q}
  {θ : IdInvolution V}

/-- The space of flags is equivalent to the approximation of its functors. -/
theorem isEquivariantWeakEquivalence_probeMap_flagElement (S : Sections.{u} θ)
    (S' : SmallSections.{u, v, w, 0} θ) :
    IsEquivariantWeakEquivalence (probeMap (simplicesFunctors θ ⦋0⦌) (flagElement S')) := by
  refine (isEquivariantWeakEquivalence_toFlagSuperspace S).of_comp_left ?_
  refine (FreePoint.isWeakEquivalence_nerveEval θ).of_comp_left ?_
  rw [FreePoint.nerveEval_comp_probeMap, ← Category.assoc]
  have : IsIso FreePoint.toCylinder.{v, w} := NatIso.isIso_of_isIso_app _
  let i := Functor.isoWhiskerRight (NatIso.op (asIso FreePoint.toCylinder.{v, w}))
    (simplicesFunctors θ ⦋0⦌)
  exact (isWeakEquivalence_familyValue_comp_flagElement S S' fun _ _ f =>
    FreePoint.comp_app_ne f).comp (@isWeakEquivalence_of_isIso _ _ i.hom i.isIso_hom)

/-- Equivariant functors are the strictly equivariant maps to the space of flags. -/
theorem isWeakEquivalence_familyValue_toFlagSuperspace [Small.{u} Q] [LocallySmall.{u} Q]
    (S : Sections.{u} θ) (hτ : ∀ ⦃x y : Q⦄ (f : x ⟶ y), f ≫ τ.app y ≠ f) :
    IsWeakEquivalence (familyValue (τ := τ) (toFlagSuperspace θ)) := by
  obtain ⟨S'⟩ := nonempty_smallSections.{u, v, w, 0} S
  have : SSet.KanComplex (flagSuperspace θ).X := kanComplex_flagSpace S
  exact isWeakEquivalence_of_pullElement _ (isLevelwiseFree_superspace hτ) (flagElement S')
    (isEquivariantWeakEquivalence_probeMap_flagElement S S') _
    (isWeakEquivalence_familyValue_comp_flagElement S S' hτ)

/-- **Families compute maps of spaces.** Let `V` have sections over contractible small categories,
and let `Q` be small, with a free involution. The nerve of the category of equivariant functors from
`Q` to `V` is the space of strictly equivariant maps of the nerves, with values in a Kan complex. -/
theorem isWeakEquivalence_familyValue [Small.{u} Q] [LocallySmall.{u} Q] (S : Sections.{u} θ)
    (hτ : ∀ ⦃x y : Q⦄ (f : x ⟶ y), f ≫ τ.app y ≠ f) {Y : Superspace.{max w v}}
    [SSet.KanComplex Y.X] (e : θ.superspace ⟶ Y) (he : IsEquivariantWeakEquivalence e) :
    IsWeakEquivalence (familyValue (τ := τ) e) := by
  obtain ⟨R, η, hR, hη'⟩ := ActionSimplex.exists_functor_mod_anodyneExtensions BZTwo.{max w v}.X
  have hη (X) : IsEquivariantWeakEquivalence (η.app X) := .of_anodyneExtensions (hη' X)
  have : SSet.KanComplex (flagSuperspace θ).X := kanComplex_flagSpace S
  have := hR θ.superspace
  have := hR (flagSuperspace θ)
  have := hR Y
  have hp {W W' : Superspace.{max w v}} [SSet.KanComplex W.X] [SSet.KanComplex W'.X] {g : W ⟶ W'}
      (hg : IsEquivariantWeakEquivalence g) :
      IsWeakEquivalence (strictMapsPost τ.superspace g) :=
    CobordismLow.isWeakEquivalence_equivariantPostcomp (isLevelwiseFree_superspace hτ) g.hom hg
  have h {W : Superspace.{max w v}} (f : θ.superspace ⟶ W) :
      familyValue (τ := τ) f ≫ strictMapsPost τ.superspace (η.app W) =
        familyValue (η.app θ.superspace) ≫ strictMapsPost τ.superspace (R.map f) :=
    congrArg familyValue (η.naturality f)
  refine (hp (W := Y) (hη Y)).of_comp_right ?_
  rw [h]
  refine IsWeakEquivalence.comp ((hp (isEquivariantWeakEquivalence_map hη
    (isEquivariantWeakEquivalence_toFlagSuperspace S))).of_comp_right ?_)
      (hp (isEquivariantWeakEquivalence_map hη he))
  rw [← h]
  exact (isWeakEquivalence_familyValue_toFlagSuperspace S hτ).comp
    (hp (W := flagSuperspace θ) (hη _))

end FurtherProofs.MultifusionClassification

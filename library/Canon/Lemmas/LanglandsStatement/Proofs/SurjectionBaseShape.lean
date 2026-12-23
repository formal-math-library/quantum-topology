import Canon.Bridge.Proofs.InfinityCat.ToNerveEquivalence
import Canon.LanglandsStatement.SpectralLocalisation
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.Proofs.CofinalShapes
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.SSet.NerveOppositeCategory

/-!
# The base of the families over surjections is an essentially small shape

Every non-empty finite set is in bijection with one of the sets `{0, …, n}`, so the surjections
between these form a category with small sets of objects and morphisms equivalent to all non-empty
finite sets and surjections.  The nerve of its opposite has small sets of simplices and maps to
the base of the families over surjections by an equivalence that is cofinal.  So the base behaves
as a small shape: colimits of its diagrams exist in presentable infinity-categories and are kept
by the maps that keep small colimits.

See more: Lurie, *Higher topos theory*, Propositions 4.1.1.8 and 5.4.1.2.

## Main results

* `LanglandsStatement.small_nerve_standardSurjections`: the small model is small.
* `LanglandsStatement.isEquivalence_toSurjectionBase`,
  `LanglandsStatement.isCofinal_toSurjectionBase`: it models the base.
* `LanglandsStatement.hasColimitsOfShape_surjectionBase`,
  `LanglandsStatement.preservesColimitsOfShape_surjectionBase`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry

noncomputable section

namespace LanglandsStatement

/-- The set `{0, …, n}` among the non-empty finite sets. -/
def standardSet (n : ULift.{u + 1} ℕ) : SurjectionIndex.{u} :=
  AsSmall.up.obj ⟨ULift.{u} (Fin (n.down + 1))⟩

/-- The sets `{0, …, n}` and their surjections. -/
abbrev StandardSurjections : Type (u + 1) :=
  InducedCategory SurjectionIndex.{u} standardSet.{u}

/-- The inclusion of the standard finite sets is an equivalence of categories. -/
instance isEquivalence_inducedFunctor_standardSet :
    (inducedFunctor standardSet.{u}).IsEquivalence where
  essSurj := ⟨fun I ↦ by
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (ULift.down I).carrier
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero fun h ↦ by
      subst h
      exact isEmptyElim (e (Classical.arbitrary (ULift.down I).carrier))
    let i : (⟨ULift.{u} (Fin (m + 1))⟩ : FiniteSurjections.{u}) ≅ ULift.down I :=
      { hom := ⟨fun x ↦ e.symm x.down, e.symm.surjective.comp ULift.down_surjective⟩
        inv := ⟨fun x ↦ ⟨e x⟩, ULift.up_surjective.comp e.surjective⟩
        hom_inv_id := FiniteSurjections.Hom.ext (funext fun x ↦ by
          exact ULift.ext _ _ (e.apply_symm_apply x.down))
        inv_hom_id := FiniteSurjections.Hom.ext (funext fun x ↦ e.symm_apply_apply x) }
    exact ⟨(⟨m⟩ : ULift.{u + 1} ℕ), ⟨AsSmall.up.mapIso i⟩⟩⟩

/-- The surjections between two standard finite sets form a small set. -/
theorem small_standardSurjections_hom (a b : StandardSurjections.{u}ᵒᵖ) : Small.{u} (a ⟶ b) :=
  small_of_injective
    (f := fun g : a ⟶ b ↦ (ULift.down g.unop.hom : ULift.down (standardSet b.unop) ⟶
      ULift.down (standardSet a.unop)))
    fun _ _ h ↦ Quiver.Hom.unop_inj (InducedCategory.hom_ext (ULift.ext _ _ h))

/-- The nerve of the opposite of the standard surjections has small sets of simplices. -/
theorem small_nerve_standardSurjections (n : SimplexCategoryᵒᵖ) :
    Small.{u} ((nerve StandardSurjections.{u}ᵒᵖ).obj n) :=
  have : Small.{u} StandardSurjections.{u}ᵒᵖ :=
    small_of_injective (f := fun a : StandardSurjections.{u}ᵒᵖ ↦ (a.unop : ULift.{u + 1} ℕ).down)
      fun _ _ h ↦ Opposite.unop_injective (ULift.ext _ _ h)
  have := small_standardSurjections_hom.{u}
  small_of_injective
    (f := fun F : ComposableArrows StandardSurjections.{u}ᵒᵖ n.unop.len ↦
      (⟨F.obj, fun _ _ g => F.map g⟩ :
        Σ o : Fin (n.unop.len + 1) → StandardSurjections.{u}ᵒᵖ,
          ∀ i j : Fin (n.unop.len + 1), (i ⟶ j) → (o i ⟶ o j)))
    (by
      rintro ⟨o, m, _, _⟩ ⟨o', m', _, _⟩ hFF
      obtain ⟨rfl, hm⟩ := Sigma.mk.inj_iff.1 hFF
      obtain rfl : @m = @m' := by
        funext i j g
        exact congrFun (congrFun (congrFun (eq_of_heq hm) i) j) g
      rfl)

/-- The map from the nerve of the opposite of the standard surjections to the base of the
families over surjections. -/
def toSurjectionBase : nerve StandardSurjections.{u}ᵒᵖ ⟶ surjectionBase.{u} :=
  nerveMap (inducedFunctor standardSet.{u}).op ≫
    (SSet.nerveOppositeIso SurjectionIndex.{u}).hom

/-- The small model maps to the base by an equivalence. -/
theorem isEquivalence_toSurjectionBase : InfinityCat.IsEquivalence toSurjectionBase.{u} := by
  have h := (isEquivalence_nerveMap_functor
    (inducedFunctor standardSet.{u}).op).iso_comp_iso (Iso.refl _)
      (SSet.nerveOppositeIso SurjectionIndex.{u})
  simpa [toSurjectionBase] using h

/-- The small model maps cofinally to the base. -/
theorem isCofinal_toSurjectionBase : InfinityCat.IsCofinal toSurjectionBase.{u} :=
  isCofinal_nerveMap_comp_iso_of_adjunction
    (inducedFunctor standardSet.{u}).op.asEquivalence.symm.toAdjunction
    (SSet.nerveOppositeIso SurjectionIndex.{u})

variable {E E' : SSet.{u + 1}} [Quasicategory E]

/-- A presentable infinity-category has colimits indexed by the base. -/
theorem hasColimitsOfShape_surjectionBase (hE : InfinityCat.IsPresentable.{u} E) :
    HasColimitsOfShape surjectionBase.{u} E :=
  isCofinal_toSurjectionBase.hasColimitsOfShape
    (hE.hasColimitsOfShape small_nerve_standardSurjections)

/-- A map that preserves small colimits preserves colimits indexed by the base. -/
theorem preservesColimitsOfShape_surjectionBase [Quasicategory E'] {F : E ⟶ E'}
    (hF : SSet.PreservesSmallColimits.{u} F) :
    PreservesColimitsOfShape surjectionBase.{u} F :=
  isCofinal_toSurjectionBase.preservesColimitsOfShape
    ((preservesSmallColimits_iff F).1 hF _ small_nerve_standardSurjections)

end LanglandsStatement

end

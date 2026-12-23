import Canon.Lemmas.HigherFusion.FusionTwo.DeloopingInvertible
import Canon.Lemmas.ShortProofs.HigherFusion.WittStrings

/-!
# Deloopings are Witt contexts on one object

The delooping of a braided fusion category whose Müger centre is identified with `sVect`, with
`sVect` acting through the unit, is a Witt context on one object: the linear Gray monoid of free
modules.

## Main definitions

* `HigherFusion.Delooping.wittContext`: deloopings as Witt contexts.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory MonoidalCategory DouglasReutter TensorCat

namespace HigherFusion.Delooping

variable {k : Type w} [Field k] {C : Type u} [Category.{u} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]

/-- The delooping of a braided fusion category whose transparent words are identified with `sVect`
is a Witt context on one object. -/
noncomputable abbrev wittContext [RightRigidCategory C] {j : (SuperVec k).1 ⥤ SignedWord C}
    [j.Braided] [j.Additive] [j.Linear k] [j.Full] [j.Faithful]
    (hj : j.essImage = mugerCenter (SignedWord C))
    (hj' : ∀ x, mugerCenter (SignedWord C) (j.obj x)) : WittContext.{w, u} k 0 :=
  (invertibleContext hj hj').toWittContext fun x => not_isZero x

omit [Preadditive C] [Linear k C] [IsFusion k C] in
/-- A functor onto the Müger centre is onto the transparent words. -/
theorem essImage_comp_toWord [RightRigidCategory C] {E : Type u₁} [Category.{v₁} E] {e : E ⥤ C}
    (he : e.essImage = mugerCenter C) :
    (e ⋙ toWord C).essImage = mugerCenter (SignedWord C) := by
  ext z
  constructor
  · rintro ⟨x, ⟨i⟩⟩
    exact ObjectProperty.prop_of_iso _ i
      (mugerCenter_map_of_essSurj (toWord C) ((congrFun he _).mp ⟨x, ⟨Iso.refl _⟩⟩))
  · intro hz
    obtain ⟨x, ⟨i⟩⟩ := (congrFun he _).mpr (mugerCenter_map_of_essSurj (SignedWord.forget C) hz)
    exact ⟨x, ⟨(toWord C).mapIso i ≪≫ (SignedWord.forget C).asEquivalence.unitIso.symm.app z⟩⟩

/-- A braided fusion category whose Müger centre is identified with `sVect` is, with its functor
from `sVect`, the endomorphisms of the unit of a Witt context on one object. -/
theorem exists_wittContext {e : (SuperVec k).1 ⥤ C} [e.Braided] (h : IsNondegenerateOver k e) :
    ∃ (X : WittContext.{w, u} k 0) (F : C ⥤ X.1.toGrayCat.EndUnit 0),
      Nonempty F.Braided ∧ F.IsEquivalence ∧ e ⋙ F = X.1.central.fn 0 := by
  let _ := (inferInstance : IsFusion k C).rigid.some.toRightRigidCategory
  have := h.linear.1
  have := h.linear.2
  have := h.fullyFaithful.1
  have := h.fullyFaithful.2
  have he := essImage_comp_toWord h.essImage_eq
  exact ⟨wittContext he fun x => (congrFun he _).mp ⟨x, ⟨Iso.refl _⟩⟩, toWord C ⋙ toEndUnit k C 0,
    ⟨(inferInstance : (toWord C ⋙ toEndUnit k C 0).Braided)⟩,
    inferInstanceAs (toWord C ⋙ 𝟭 _).IsEquivalence, rfl⟩

end HigherFusion.Delooping

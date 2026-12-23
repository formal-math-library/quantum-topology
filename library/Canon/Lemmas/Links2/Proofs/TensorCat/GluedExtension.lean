import Canon.Lemmas.TensorCat.GradedExtension.Classify.Based
import Canon.Lemmas.TensorCat.GradedExtension.Classify.FromData
import Canon.Lemmas.TensorCat.GradedExtension.Classify.Uniqueness
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ClassifyFrame
import Canon.TensorCat.BimoduleEquivalent

/-!
# Glued extensions

`TensorCat.GluingData.extension` builds an extension of a fusion category `C` by a finite group `G`
from bimodule categories `M g` with products and associativity isomorphisms that satisfy the
pentagon.  The result is an extension in the sense of `TensorCat.GradedExtension` with the
categories `M g` as its components, and up to equivalence every extension arises in this way.

## Main results

* `Published2.Links.GluedExtension.isEquivalent_component`: the components of a glued extension.
* `Published2.Links.GluedExtension.exists_isEquivalent_extension`: every extension is glued.
-/

universe w

open CategoryTheory MonoidalCategory TensorCat

namespace Published2.Links.GluedExtension

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G]
  [Finite G]

/-- The component of degree `g` of the extension glued from bimodule categories `M g` is equivalent
to `M g`, as a bimodule category. -/
theorem isEquivalent_component {M : G → FinBimodCat k C C} (Γ : GluingData M)
    (hC : IsFusion k C.carrier) (g : G) :
    (M g).IsEquivalent ((Γ.extension hC).component g) :=
  ⟨GradedExtension.componentLift (Γ.singleBimod hC g) fun x =>
      (GluingData.grading_component_iff g _).2 (Functor.obj_mem_essImage _ x),
    GradedExtension.isEquivalence_componentLift _ _ fun x =>
      (GluingData.grading_component_iff g x).1⟩

/-- Based data on the category of a finite group are gluing data, and they chart the extension
glued from them. -/
theorem exists_chart_extension {D : (brauerPicardClass k C).NerveData (Loop G)}
    (hD : D.IsBasedAt (SingleObj.star _)) (hC : IsFusion k C.carrier) :
    ∃ Γ : GluingData D.category, Nonempty ((Γ.extension hC).Chart Loop.degree D) := by
  obtain ⟨Γ, hprod, hassoc⟩ := BimodClass.NerveData.exists_gluingData D hD
  obtain ⟨prod, assoc, pentagon, unit, hunit⟩ := Γ
  obtain rfl : @prod = fun {g h m : G} (p : g * h = m) => D.comp (Loop.loop_comp p) := by
    funext g h m p
    exact hprod p
  let Γ : GluingData D.category := ⟨_, assoc, pentagon, unit, hunit⟩
  exact ⟨Γ, ⟨
    { map := fun {a b} f => Γ.singleBimod hC (Loop.degree f)
      full := fun f => inferInstanceAs (Γ.single (Loop.degree f)).Full
      faithful := fun f => inferInstanceAs (Γ.single (Loop.degree f)).Faithful
      essImage := fun f X => GluingData.grading_component_iff (Loop.degree f) X
      cmp := fun p => Γ.singleComparison hC (congrArg Loop.degree p)
      assoc_eq := fun p q p' q' => (Γ.assocIso_singleComparison hC _ _ _ _).trans
        (eq_of_heq (hassoc (congrArg Loop.degree p) (congrArg Loop.degree q)
          (congrArg Loop.degree p') (congrArg Loop.degree q'))) }⟩⟩

/-- Every extension of a fusion category by a finite group, in the sense of
`TensorCat.GradedExtension`, is equivalent to one glued by `TensorCat.GluingData.extension`. -/
theorem exists_isEquivalent_extension (hC : IsFusion k C.carrier) (E : GradedExtension C G) :
    ∃ (M : G → FinBimodCat k C C) (Γ : GluingData M), E.IsEquivalent (Γ.extension hC) := by
  obtain ⟨D, hD, ⟨K⟩⟩ := E.exists_chart (J := Loop G) Loop.degree Loop.degree_comp
  obtain ⟨Γ, ⟨K'⟩⟩ := exists_chart_extension (hD _) hC
  exact ⟨_, Γ, GradedExtension.isEquivalent_of_charts (hD _) K K'⟩

end Published2.Links.GluedExtension

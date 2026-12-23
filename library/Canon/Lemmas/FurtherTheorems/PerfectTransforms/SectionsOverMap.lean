import Canon.Lemmas.InfinityCat.PointwiseAdjoint.StableSquares
import Canon.Lemmas.InfinityCat.StableSections.SectionCylinders
import Canon.Lemmas.IntegralTransform.BaseChange.Sections

/-!
# The map of coCartesian sections induced by a map of fibrations

A map `U` over `K` between two fibrations that preserves coCartesian edges acts on the coCartesian
sections over every `w : L ⟶ K`, compatibly with restriction and with values at vertices.  An
arrow from a section to the image of a section is *universal at* a vertex when its value there is a
universal arrow to the map of fibres.

## Main definitions and results

* `FurtherTheorems.PerfectTransforms.sectionsOverMap`, with `restriction_comp_sectionsOverMap` and
  `sectionsOverMap_comp_sectionsOverValue`.
* `FurtherTheorems.PerfectTransforms.IsUniversalAt`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.MarkedPair

noncomputable section

namespace FurtherTheorems.PerfectTransforms

variable {M N K L L' : SSet.{u}} {p : M ⟶ K} {q : N ⟶ K} {U : M ⟶ N} (hp' : U ≫ q = p)
  (hU : MapsCoCartesianEdges p q U) (w : L ⟶ K)

/-- The map of coCartesian sections over `w` induced by a map of fibrations. -/
def sectionsOverMap : sectionsOver p w ⟶ sectionsOver q w :=
  fibreMap (sectionsMap (g := fst L Δ[0] ≫ w) hp' hU) (sectionsMap_base hp' hU) _

/-- The family of the image of sections is their family followed by the map. -/
theorem whiskerLeft_sectionsOverMap :
    L ◁ sectionsOverMap hp' hU w ≫ InfinityCat.sectionsAt.family q _ _ =
      InfinityCat.sectionsAt.family p _ _ ≫ U := by
  rw [InfinityCat.sectionsAt.family, ← MonoidalCategory.whiskerLeft_comp_assoc, sectionsOverMap,
    fibreMap, Subcomplex.lift_ι, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    whiskerLeft_sectionsMap, Category.assoc]

variable {w} in
/-- The induced maps commute with restriction. -/
theorem restriction_comp_sectionsOverMap {w' : L' ⟶ K} (r : L' ⟶ L) (h : r ≫ w = w') :
    restriction p r h ≫ sectionsOverMap hp' hU w' =
      sectionsOverMap hp' hU w ≫ restriction q r h := by
  have hr : ∀ {E : SSet.{u}} (e : E ⟶ K), L' ◁ restriction e r h ≫
      InfinityCat.sectionsAt.family e (fst L' Δ[0] ≫ w') (stdSimplex.obj₀Equiv.symm 0) =
        r ▷ _ ≫ InfinityCat.sectionsAt.family e (fst L Δ[0] ≫ w) (stdSimplex.obj₀Equiv.symm 0) :=
    fun e => by
      simp only [InfinityCat.sectionsAt.family, InfinityCat.sectionFamily,
        ← MonoidalClosed.uncurry_natural_left]
      exact restriction_family r h
  refine InfinityCat.sectionsAt.hom_ext ?_
  have h₁ := congrArg (L' ◁ restriction p r h ≫ ·) (whiskerLeft_sectionsOverMap hp' hU w')
  have h₂ := congrArg (r ▷ _ ≫ ·) (whiskerLeft_sectionsOverMap hp' hU w)
  have h₃ := congrArg (L' ◁ sectionsOverMap hp' hU w ≫ ·) (hr q)
  refine ((congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_comp L' _ _)).trans
    (Category.assoc _ _ _)).trans (h₁.trans ?_)
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ U) (hr p))).trans ?_
  refine (Category.assoc _ _ _).trans (h₂.symm.trans ?_)
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (whisker_exchange _ _).symm)).trans ?_
  refine (Category.assoc _ _ _).trans (h₃.symm.trans ?_)
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_comp L' _ _).symm)

/-- The value of the image of a section is the image of its value. -/
theorem sectionsOverMap_comp_sectionsOverValue (l : L _⦋0⦌) :
    sectionsOverMap hp' hU w ≫ sectionsOverValue q w l =
      sectionsOverValue p w l ≫ fibreMap U hp' (w.app _ l) := by
  refine (cancel_mono (fibre q (w.app _ l)).ι).1 ?_
  rw [Category.assoc, Category.assoc, fibreMap, Subcomplex.lift_ι, sectionsOverValue,
    Subcomplex.lift_ι, sectionsOverValue, Subcomplex.lift_ι_assoc, Category.assoc]
  refine Eq.trans ?_ (congrArg (lift (SSet.const l) (𝟙 _) ≫ ·)
    (whiskerLeft_sectionsOverMap hp' hU w))
  refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ _) ?_) (Category.assoc _ _ _))
  rw [comp_lift, comp_const, lift_whiskerLeft, Category.id_comp, Category.comp_id]

/-- An arrow from a section to the image of a section is *universal at* a vertex: its value there is
a universal arrow to the map of fibres. -/
abbrev IsUniversalAt (l : L _⦋0⦌) {F : (sectionsOver q w) _⦋0⦌} {A : (sectionsOver p w) _⦋0⦌}
    (e : Edge F ((sectionsOverMap hp' hU w).app _ A)) : Prop :=
  IsUniversalAlong (sectionsOverValue p w l) (sectionsOverValue q w l) (fibreMap U hp' _) e

end FurtherTheorems.PerfectTransforms

import Canon.Lemmas.FurtherNotions.CoherentComparison
import Canon.Lemmas.FurtherNotions.CollarGaps
import Canon.Lemmas.FurtherNotions.CoverBar

/-!
# The parts of a collar gluing and its bar construction

Let `f` be a continuous function on a space `X` with values in `[-1, 1]` and a product structure
over `(-1, 1)`. The parts of `X` over the disc-like open subsets of `[-1, 1]` that contain both end
points form a diagram over `X`. Up to homotopy equivalence it is pulled back, along the count of
gaps, from the simplicial space of the cover of `X` by the two open parts `{-1 < f}` and `{f < 1}`
(`FurtherNotions.CoverBar.choicesFunctor`), whose colimit is `X`.

## Main results

* `FurtherNotions.CollarDeformation.areNaturallyEquivalent_bar`
-/

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat Limits Set Topology
open FactorizationHomology.IntervalOp

noncomputable section

namespace FurtherNotions.CollarDeformation

variable {X F : Type} [TopologicalSpace X] [TopologicalSpace F] {f : X → ℝ}
  {e : f ⁻¹' Ioo (-1 : ℝ) 1 ≃ₜ Ioo (-1 : ℝ) 1 × F} (he : ∀ p, ((e p).1 : ℝ) = f p.1)
  (hf : Continuous f) (hf' : ∀ x, f x ∈ Icc (-1 : ℝ) 1) {U : Fin 2 → Set X}
  (hU₀ : U 0 = {x | -1 < f x}) (hU₁ : U 1 = {x | f x < 1})
  {D : Disc.{0} (Icc (-1 : ℝ) 1) ⥤ TopCat.{0}} (ι : D ⟶ (Functor.const _).obj (TopCat.of X))
  (hι : ∀ V, IsEmbedding (ι.app V)) (hr : ∀ V, range (ι.app V) = f ⁻¹' V.down.1)

include he hf hf' hU₀ hU₁ hι hr in
/-- The part over a subset that contains both end points, with the sides of its gaps. -/
theorem exists_toChoices (V : Disc.containsEnds.{0}.FullSubcategory) :
    ∃ g : D.obj V.obj ⟶ (CoverBar.choicesFunctor U).obj (op ⦋gapDegree V.obj.down.1⦌),
      g.hom.IsHomotopyEquiv ∧
        ∀ x, (g x).1 = (choice V (f (ι.app V.obj x)), ι.app V.obj x) := by
  obtain ⟨E, hE⟩ := exists_homotopyEquiv_choices he hf hf' hU₀ hU₁ V
  let h : D.obj V.obj ≃ₜ f ⁻¹' V.obj.down.1 :=
    (hι V.obj).toHomeomorph.trans (Homeomorph.setCongr (hr V.obj))
  let E' := h.toHomotopyEquiv.trans E
  exact ⟨TopCat.ofHom E'.toFun, ⟨E'.invFun, E'.left_inv, E'.right_inv⟩, fun x => hE (h x)⟩

include he hf hf' hU₀ hU₁ hι hr in
/-- **The parts of a collar gluing over the subsets that contain both end points are the bar
construction of its two open parts**, after any map that inverts homotopy equivalences. -/
theorem areNaturallyEquivalent_bar {Y : SSet.{1}} (Φ : nerve TopCat.{0} ⟶ Y)
    (hΦ : ∀ {A B : TopCat.{0}} (g : A ⟶ B), g.hom.IsHomotopyEquiv →
      IsInvertibleEdge (Edge.mk' (Φ.app (op ⦋1⦌) (ComposableArrows.mk₁ g)))) :
    AreNaturallyEquivalent (nerveMap Disc.containsEnds.ι ▷ Δ[1] ≫ nerveCocone ⟨_, ι⟩ ≫ Φ)
      (Disc.gapsMap ▷ Δ[1] ≫
        nerveCocone ((CoverBar.choicesCocone U).whisker CoverBar.ofDelta) ≫ Φ) := by
  choose g hg hgx using exists_toChoices he hf hf' hU₀ hU₁ ι hι hr
  let α : Disc.containsEnds.ι ⋙ D ⟶ (Disc.gaps ⋙ CoverBar.ofDelta) ⋙ CoverBar.choicesFunctor U :=
    { app := g
      naturality := fun V V' a => by
        refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
        have hx : ι.app V'.obj (D.map a.hom x) = ι.app V.obj x :=
          ConcreteCategory.congr_hom (ι.naturality a.hom) x
        refine (hgx V' _).trans (Prod.ext ?_ (hx.trans (congrArg Prod.snd (hgx V x)).symm))
        have hV : f (ι.app V.obj x) ∈ V.obj.down.1 := (hr V.obj).subset ⟨x, rfl⟩
        refine (congrArg (fun y => choice V' (f y)) hx).trans ?_
        refine (choice_gapMap a.hom.down.down hV).symm.trans ?_
        exact congrArg (fun z => z.1 ∘ gapMap a.hom.down.down) (hgx V x).symm }
  refine cast (congrArg₂ AreNaturallyEquivalent ?_ ?_) (areNaturallyEquivalent_nerveCocone
    (c := (Cocone.mk _ ι).whisker Disc.containsEnds.ι)
    (c' := (CoverBar.choicesCocone U).whisker (Disc.gaps ⋙ CoverBar.ofDelta)) α (𝟙 _)
    (fun V => ConcreteCategory.hom_ext _ _ fun x => (congrArg Prod.snd (hgx V x)).symm)
    Φ (fun V => hΦ _ (hg V)) (hΦ _ ⟨.id _, .refl _, .refl _⟩))
  · exact congrArg (· ≫ Φ) (whiskerRight_nerveMap_comp_nerveHomotopy _ _).symm
  · exact congrArg (· ≫ Φ) (whiskerRight_nerveMap_comp_nerveHomotopy Disc.gaps
      ((CoverBar.choicesCocone U).whisker CoverBar.ofDelta).ι).symm

end FurtherNotions.CollarDeformation

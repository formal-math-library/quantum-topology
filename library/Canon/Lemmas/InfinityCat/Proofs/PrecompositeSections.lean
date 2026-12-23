import Canon.Lemmas.InfinityCat.PointwiseAdjoint.LeftPairsClasses
import Canon.Lemmas.InfinityCat.Proofs.TowerModelCriterion

/-!
# Composites with a section of arrows into a restricted section

Let `F` restrict coCartesian sections along `z : Z ⟶ K` and let `ε : o ⟶ F a` be a morphism.  As
a section of arrows into `z ≫ a` it has composites with the arrows of pairs, and if composition
with them is a weak equivalence at every vertex, `f ↦ ε ≫ F f` is bijective in the homotopy
categories.

## Main results

* `InfinityCat.sectionsAt.exists_precomposite_sections`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat.sectionsAt

variable {K Z B E T : SSet.{u}} {q : E ⟶ B} {G : K ⊗ T ⟶ B} {G' : Z ⊗ T ⟶ B} {t : T _⦋0⦌}
  {z : Z ⟶ K} {F : (sectionsAt q G t : SSet.{u}) ⟶ (sectionsAt q G' t : SSet.{u})}
  {a b : (sectionsAt q G t : SSet.{u}) _⦋0⦌} {o : (sectionsAt q G' t : SSet.{u}) _⦋0⦌}
  [Quasicategory (sectionsAt q G t : SSet.{u})]
  [Quasicategory (sectionsAt q G' t : SSet.{u})]

/-- **The criterion with the map into the restricted section as a section of arrows.** -/
theorem exists_precomposite_sections [Quasicategory K] [InnerFibration q]
    (hF : Z ◁ F ≫ family q G' t = z ▷ _ ≫ family q G t) (ε : Edge o (F.app _ a)) :
    ∃ (εs : Z ⟶ sectionArrows q (value q G' t o) (z ≫ value q G t a))
      (c : pullback (sectionArrows.proj q (value q G t a) (value q G t b)) z ⟶
        sectionArrows q (value q G' t o) (z ≫ value q G t b))
      (hc : c ≫ sectionArrows.proj q _ _ = pullback.snd _ z),
      εs ≫ sectionArrows.proj q _ _ = 𝟙 Z ∧ sectionArrows.cylinder εs = cylinder ε ∧
      sectionArrows.IsComposite (pullback.snd _ _ ≫ εs)
        (sectionArrows.restrictPairs (value q G t a) (value q G t b) z) c ∧
      ((∀ y : K _⦋0⦌, HigherCat.IsWeakEquivalence
          (pairsPush c hc (outArrows (SSet.const y : Δ[0] ⟶ K)))) →
        Function.Bijective (fun f : Truncated.HomotopyCategory.mk
            (V := (truncation 2).obj (sectionsAt q G t : SSet.{u})) a ⟶
              Truncated.HomotopyCategory.mk b =>
          Truncated.HomotopyCategory.homMk ε.toTruncated ≫
            (Truncated.mapHomotopyCategory ((truncation 2).map F)).map f)) := by
  obtain ⟨c, P, hc, hPq, hP₂, hP₀, hP₁⟩ := exists_precomposite hF ε b
  have hbij := bijective_comp_map hF hc hPq hP₂ hP₀ hP₁
  revert c
  rw [value_app hF b]
  intro c hc hP₁ hbij
  obtain ⟨εs, hεs, hεs'⟩ := sectionArrows.exists_lift_cylinder (q := q) (a := value q G' t o)
    (b := z ≫ value q G t a) (𝟙 Z) (cylinder ε)
    ((ι₀_cylinder ε).trans (Category.id_comp _).symm)
    ((ι₁_cylinder ε).trans ((value_app hF a).trans (Category.id_comp _).symm))
    (by rw [cylinder_comp, Category.id_comp, value_comp])
  refine ⟨εs, c, hc, hεs, hεs', ⟨?_, ?_, P, ?_, ?_, ?_, ?_⟩, hbij⟩
  · rw [sectionArrows.restrictPairs, sectionArrows.reindex_proj, Category.assoc, hεs,
      Category.comp_id]
  · rw [hc, Category.assoc, hεs, Category.comp_id]
  · rw [hPq, Category.assoc, reassoc_of% hεs, value_comp]
  · rw [hP₂, sectionArrows.cylinder_comp, hεs']
  · rw [sectionArrows.restrictPairs, sectionArrows.cylinder_reindex]
    exact hP₀
  · exact hP₁

end InfinityCat.sectionsAt

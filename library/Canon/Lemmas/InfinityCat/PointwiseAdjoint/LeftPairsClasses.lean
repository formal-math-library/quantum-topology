import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ArrowsFromSection
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.PairsClasses
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.UniversalPairs
import Canon.Lemmas.InfinityCat.VerticalPrecomposition

/-!
# The pointwise criterion for a left adjoint on morphisms of coCartesian sections

Let `F` restrict coCartesian sections along `z : Z ⟶ K` and let `ε : o ⟶ F a` be a morphism.  The
composites of `ε` with the arrows out of values of `a` give a map out of pairs.  If composition
with it is a weak equivalence on the arrows out of every vertex of `K`, then `f ↦ ε ≫ F f` is a
bijection from morphisms `a ⟶ b` to morphisms `o ⟶ F b` of the homotopy categories: the pointwise
formula shows that `a` is the value at `o` of the left adjoint of `F`.

## Main results

* `InfinityCat.sectionsAt.bijective_comp_map`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat.sectionsAt

variable {K Z B E T : SSet.{u}} {q : E ⟶ B} {G : K ⊗ T ⟶ B} {G' : Z ⊗ T ⟶ B} {t : T _⦋0⦌}
  {z : Z ⟶ K} {F : (sectionsAt q G t : SSet.{u}) ⟶ (sectionsAt q G' t : SSet.{u})}
  {a b : (sectionsAt q G t : SSet.{u}) _⦋0⦌} {o : (sectionsAt q G' t : SSet.{u}) _⦋0⦌}

/-- The composite of `ε` with the image of a section is the composite in the homotopy category. -/
theorem homMk_comp_map (hF : Z ◁ F ≫ family q G' t = z ▷ _ ≫ family q G t)
    {ε : Edge o (F.app _ a)}
    {c : arrowPoints a b z ⟶ sectionArrows q (value q G' t o) (value q G' t (F.app _ b))}
    {P : arrowPoints a b z ⊗ Δ[2] ⟶ E} (hPq : P ≫ q = fst _ _ ≫ pullback.snd _ z ≫ base G' t)
    (hP₂ : (_ ◁ stdSimplex.δ 2) ≫ P = pullback.snd _ z ▷ Δ[1] ≫ cylinder ε)
    (hP₀ : (_ ◁ stdSimplex.δ 0) ≫ P =
      (β_ _ Δ[1]).hom ≫ sectionArrows.arrow (pullback.fst _ z))
    (hP₁ : (_ ◁ stdSimplex.δ 1) ≫ P = (β_ _ Δ[1]).hom ≫ sectionArrows.arrow c)
    {e : Edge a b} {m : K ⟶ sectionArrows q (value q G t a) (value q G t b)}
    (hm : IsSectionOf m e) {d : Edge o (F.app _ b)} (w : Z ⟶ arrowPoints a b z)
    (hw₁ : w ≫ pullback.fst _ z = z ≫ m) (hw₂ : w ≫ pullback.snd _ z = 𝟙 Z)
    (hd : IsSectionOf (w ≫ c) d) :
    Truncated.HomotopyCategory.homMk ε.toTruncated ≫
        Truncated.HomotopyCategory.homMk (e.map F).toTruncated =
      Truncated.HomotopyCategory.homMk d.toTruncated := by
  refine homMk_comp_of_prism ε (e.map F) d (w ▷ Δ[2] ≫ P)
    (by rw [Category.assoc, hPq, whiskerRight_fst_assoc, reassoc_of% hw₂]) ?_ ?_ ?_
  · rw [whisker_exchange_assoc, hP₂, ← comp_whiskerRight_assoc, hw₂, id_whiskerRight,
      Category.id_comp]
  · rw [whisker_exchange_assoc, hP₀, cylinder_map hF, ← (cancel_epi (β_ Δ[1] Z).hom)]
    rw [BraidedCategory.braiding_naturality_left_assoc,
      SymmetricCategory.symmetry_assoc, ← sectionArrows.arrow_comp, hw₁, sectionArrows.arrow_comp,
      hm.2, BraidedCategory.braiding_naturality_right_assoc]
  · rw [whisker_exchange_assoc, hP₁, ← (cancel_epi (β_ Δ[1] Z).hom)]
    rw [BraidedCategory.braiding_naturality_left_assoc, SymmetricCategory.symmetry_assoc,
      ← sectionArrows.arrow_comp, hd.2]

variable [Quasicategory (sectionsAt q G t : SSet.{u})]
  [Quasicategory (sectionsAt q G' t : SSet.{u})]

/-- **The pointwise criterion for a left adjoint in homotopy categories.** -/
theorem bijective_comp_map [Quasicategory K] [InnerFibration q]
    (hF : Z ◁ F ≫ family q G' t = z ▷ _ ≫ family q G t) {ε : Edge o (F.app _ a)}
    {c : arrowPoints a b z ⟶ sectionArrows q (value q G' t o) (value q G' t (F.app _ b))}
    {P : arrowPoints a b z ⊗ Δ[2] ⟶ E} (hc : c ≫ sectionArrows.proj q _ _ = pullback.snd _ z)
    (hPq : P ≫ q = fst _ _ ≫ pullback.snd _ z ≫ base G' t)
    (hP₂ : (_ ◁ stdSimplex.δ 2) ≫ P = pullback.snd _ z ▷ Δ[1] ≫ cylinder ε)
    (hP₀ : (_ ◁ stdSimplex.δ 0) ≫ P =
      (β_ _ Δ[1]).hom ≫ sectionArrows.arrow (pullback.fst _ z))
    (hP₁ : (_ ◁ stdSimplex.δ 1) ≫ P = (β_ _ Δ[1]).hom ≫ sectionArrows.arrow c)
    (h : ∀ y : K _⦋0⦌, HigherCat.IsWeakEquivalence
      (pairsPush c hc (outArrows (SSet.const y : Δ[0] ⟶ K)))) :
    Function.Bijective (fun f : Truncated.HomotopyCategory.mk
        (V := (truncation 2).obj (sectionsAt q G t : SSet.{u})) a ⟶
          Truncated.HomotopyCategory.mk b =>
      Truncated.HomotopyCategory.homMk ε.toTruncated ≫
        (Truncated.mapHomotopyCategory ((truncation 2).map F)).map f) :=
  bijective_of_image
    (sectionArrows.leftFibrations_proj_of_source (by rw [value_comp, value_comp])
      (isCoCartesianEdge_value a))
    (sectionArrows.leftFibrations_proj_of_source (by rw [value_comp, value_comp])
      (isCoCartesianEdge_value o)) c hc h _
    fun {_ _} hm {_} w hw₁ hw₂ hd => homMk_comp_map hF hPq hP₂ hP₀ hP₁ hm w hw₁ hw₂ hd

end InfinityCat.sectionsAt

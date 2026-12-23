import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.UniversalMapFactor
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.SectionsAdjunct

/-!
# The sections of a restricted map are the values of its map of pairs at the ends

Let a map out of `Q` into the maps from `N` to `W` be restricted along `θ : T ⟶ Q`, and let points
of `Q` and of `N` run along the two families of arrows, out of `θ` and out of the generating
diagram.  Then the sections are homotopic, over the common ends, to the map of pairs at the end
points.

## Main results

* `LanglandsSpectral.areNaturallyEquivalentOver_sectionsAdjunct_comp`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet.ArrowRetraction InfinityCat InfinityCat.mappingFibration

noncomputable section

namespace LanglandsSpectral

variable {S : SSet.{u}} [SSet.Quasicategory S] {N W K T Q : Over S}
  (ρ : arrowTriples N.hom (𝟙 S) ⟶ N.left) (hρ : ρ ≫ N.hom = arrowTriples.hom N.hom (𝟙 S))
  (u : K ⟶ N) (α β : T.left ⊗ K.left ⟶ (ihom (Δ[1] : SSet.{u})).obj S)
  (hα : α ≫ arrowSource S = fst T.left K.left ≫ T.hom)
  (hβ : β ≫ arrowSource S = snd T.left K.left ≫ K.hom)
  (hαβ : β ≫ arrowTarget S = α ≫ arrowTarget S)

/-- **The sections of a restricted map are the values of its pairs at the ends of the arrows**,
along paths of points over the two arrows. -/
theorem areNaturallyEquivalentOver_sectionsAdjunct_comp (hW : SSet.leftFibrations W.hom)
    (hρc : constTriple N.hom (𝟙 S) ≫ ρ = pullback.fst N.hom (𝟙 S))
    (θ : T ⟶ Q) (e : Q ⟶ mappingFibration N W)
    (x : (T.left ⊗ K.left) ⊗ Δ[1] ⟶ Q.left) (hx₀ : SSet.ι₀ ≫ x = fst _ _ ≫ θ.left)
    (hx : x ≫ Q.hom = toHomotopy α)
    (y : (T.left ⊗ K.left) ⊗ Δ[1] ⟶ N.left) (hy₀ : SSet.ι₀ ≫ y = snd _ _ ≫ u.left)
    (hy : y ≫ N.hom = toHomotopy β)
    (h : (SSet.ι₁ ≫ x) ≫ Q.hom = (SSet.ι₁ ≫ y) ≫ N.hom) :
    AreNaturallyEquivalentOver W.hom (sectionsAdjunct ρ hρ u α β hα hβ hαβ (θ ≫ e))
      (pullback.lift (SSet.ι₁ ≫ x) (SSet.ι₁ ≫ y) h ≫ (uncurry e).left) := by
  let m := movedPoint ρ u α β hβ hαβ
  have hm : m ≫ N.hom = α ≫ target S := movedPoint_hom ρ hρ u α β hβ hαβ
  have hx₁ : (SSet.ι₁ ≫ x) ≫ Q.hom = α ≫ target S := by rw [Category.assoc, hx, comp_target]
  have hy₁ : (SSet.ι₁ ≫ y) ≫ N.hom = α ≫ target S := h.symm.trans hx₁
  let T₁ := Over.mk (α ≫ target S)
  -- shrinking the arrow out of `Q`
  let P : (T.left ⊗ K.left) ⊗ Δ[1] ⟶ arrowTriples Q.hom N.hom :=
    triplesLift Q.hom N.hom x (shrink α) (fst _ _ ≫ m) (by rw [shrink_source, hx])
      (by rw [shrink_target, Category.assoc, hm])
  have hP₀ : SSet.ι₀ ≫ P =
      sectionsTriple ρ hρ u α β hα hβ hαβ ≫ arrowTriplesMap θ.left (Over.w θ) N.hom := by
    refine triples_ext ?_ ?_ ?_
    · simp only [P, sectionsTriple, arrowTriplesMap, Category.assoc, triplesLift_point,
        triplesLift_point_assoc, hx₀]
    · simp only [P, sectionsTriple, arrowTriplesMap, Category.assoc, triplesLift_arrow, ι₀_shrink]
    · simp only [P, sectionsTriple, arrowTriplesMap, Category.assoc, triplesLift_end,
        SSet.ι₀_fst_assoc, m]
  have hP₁ : SSet.ι₁ ≫ P =
      pullback.lift (SSet.ι₁ ≫ x) m (hx₁.trans hm.symm) ≫ constTriple Q.hom N.hom := by
    refine triples_ext ?_ ?_ ?_
    · simp only [P, Category.assoc, triplesLift_point, constTriple_point, pullback.lift_fst]
    · rw [Category.assoc, triplesLift_arrow, ι₁_shrink, Category.assoc (pullback.lift _ _ _),
        constTriple_arrow, pullback.lift_fst_assoc]
      rw [← Category.assoc (SSet.ι₁ ≫ x), hx₁]
    · simp only [P, Category.assoc, triplesLift_end, constTriple_end, pullback.lift_snd,
        SSet.ι₁_fst_assoc]
  -- shrinking the arrow out of `N`
  let P' : (T.left ⊗ K.left) ⊗ Δ[1] ⟶ arrowTriples N.hom (𝟙 S) :=
    triplesLift N.hom (𝟙 S) y (shrink β) (fst _ _ ≫ α ≫ target S) (by rw [shrink_source, hy])
      (by rw [shrink_target, Category.comp_id]; exact congrArg (fst _ _ ≫ ·) hαβ)
  have hP' : (P' ≫ ρ) ≫ N.hom = fst _ _ ≫ α ≫ target S := by
    rw [Category.assoc, hρ]
    exact (triplesLift_end_assoc _ _ _ _ _ _ _ _).trans (Category.comp_id _)
  have hP'₀ : SSet.ι₀ ≫ P' ≫ ρ = m := by
    rw [← Category.assoc]
    refine congrArg (· ≫ ρ) (triples_ext ?_ ?_ ?_)
    · simp only [P', Category.assoc, triplesLift_point, hy₀]
    · simp only [P', Category.assoc, triplesLift_arrow, ι₀_shrink]
    · simp only [P', Category.assoc, triplesLift_end, SSet.ι₀_fst_assoc]
  have hP'₁ : SSet.ι₁ ≫ P' ≫ ρ = SSet.ι₁ ≫ y := by
    have e' : SSet.ι₁ ≫ P' = pullback.lift (SSet.ι₁ ≫ y) (α ≫ target S)
        (by rw [Category.comp_id]; exact hy₁) ≫ constTriple N.hom (𝟙 S) := by
      refine triples_ext ?_ ?_ ?_
      · simp only [P', Category.assoc, triplesLift_point, constTriple_point, pullback.lift_fst]
      · rw [Category.assoc, triplesLift_arrow, ι₁_shrink, Category.assoc (pullback.lift _ _ _),
          constTriple_arrow, pullback.lift_fst_assoc, ← Category.assoc (SSet.ι₁ ≫ y), hy₁]
        exact congrArg (· ≫ constArrow S) hαβ
      · simp only [P', Category.assoc, triplesLift_end, constTriple_end, pullback.lift_snd,
          SSet.ι₁_fst_assoc]
    rw [← Category.assoc, e', Category.assoc, hρc, pullback.lift_fst]
  have hu : (uncurry e).left ≫ W.hom = pullback.snd Q.hom N.hom ≫ N.hom := Over.w (uncurry e)
  have e₁ : AreNaturallyEquivalentOver W.hom (sectionsAdjunct ρ hρ u α β hα hβ hαβ (θ ≫ e))
      (pullback.lift (SSet.ι₁ ≫ x) m (hx₁.trans hm.symm) ≫ (uncurry e).left) := by
    refine SSet.areNaturallyEquivalentOver_of_overHomotopy (T := T₁) hW (P ≫ adjunctMap e) ?_ ?_ ?_
    · rw [sectionsAdjunct, adjunctMap_comp, ← Category.assoc, hP₀]
      exact Category.assoc _ _ _
    · rw [← Category.assoc, hP₁, Category.assoc, constTriple_adjunctMap]
    · rw [Category.assoc, adjunctMap_hom]
      exact (triplesLift_end_assoc _ _ _ _ _ _ _ _).trans ((Category.assoc _ _ _).trans
        (congrArg (fst _ _ ≫ ·) hm))
  refine CatTransfer.areNaturallyEquivalentOver_trans
    (SSet.leftFibrations.isCoCartesianFibration hW) e₁ ?_
  refine SSet.areNaturallyEquivalentOver_of_overHomotopy (T := T₁) hW
    (pullback.lift (fst _ _ ≫ SSet.ι₁ ≫ x) (P' ≫ ρ)
      ((Category.assoc _ _ _).trans ((congrArg (fst _ _ ≫ ·) hx₁).trans hP'.symm)) ≫
          (uncurry e).left) ?_ ?_ ?_
  · rw [← Category.assoc]
    refine congrArg (· ≫ (uncurry e).left) (pullback.hom_ext ?_ ?_)
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, SSet.ι₀_fst_assoc]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hP'₀]
  · rw [← Category.assoc]
    refine congrArg (· ≫ (uncurry e).left) (pullback.hom_ext ?_ ?_)
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, SSet.ι₁_fst_assoc]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hP'₁]
  · rw [Category.assoc, hu, pullback.lift_snd_assoc]
    exact hP'

end LanglandsSpectral

import Canon.Lemmas.InfinityCat.Generation.FullColimitClosed
import Canon.Lemmas.InfinityCat.IndCompletionIso

/-!
# Full faithfulness and full inclusions

Full inclusions give isomorphisms of mapping spaces, so composing with one on either side keeps
and reflects full faithfulness.

## Main results

* `InfinityCat.isFullyFaithful_of_comp_fullInclusion`
* `InfinityCat.isFullyFaithful_fullInclusion_comp`
* `InfinityCat.isFullyFaithful_comp_fullInclusion`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite

namespace InfinityCat

variable {C C' D D' : SSet.{u}} [C.Quasicategory] [D.Quasicategory]

/-- A functor whose composite with a full inclusion is fully faithful is fully faithful. -/
theorem isFullyFaithful_of_comp_fullInclusion [D'.Quasicategory] {f : C ⟶ D} {i : D ⟶ D'}
    (hi : IsFullInclusion i) (hf : SSet.Quasicategory.IsFullyFaithful (f ≫ i)) :
    SSet.Quasicategory.IsFullyFaithful f := by
  intro x y
  obtain ⟨g, ⟨H₀⟩, ⟨H₁⟩⟩ := hf x y
  let M := homSpaceCongrHom f x y
  let B := homSpaceCongrHom i (f.app _ x) (f.app _ y)
  let iB := @asIso _ _ _ _ B (hi.isIso_homSpaceCongrHom _ _)
  have e : SSet.Quasicategory.mapHomSpace (f ≫ i) x y = M ≫ B :=
    (mapHomSpace_eq_homSpaceCongrHom _ _ _).trans (homSpaceCongrHom_comp f i x y)
  refine ⟨B ≫ g, ⟨?_⟩, ⟨?_⟩⟩
  · exact
      { h := H₀.h
        h₀ := by
          rw [H₀.h₀, mapHomSpace_eq_homSpaceCongrHom f, e]
          exact Category.assoc _ _ _
        h₁ := H₀.h₁
        rel := by
          ext n z
          exact z.1.2.elim }
  · exact
      { h := B ▷ Δ[1] ≫ H₁.h ≫ iB.inv
        h₀ := by
          refine (ι₀_comp_assoc _ _).trans (Eq.trans (congrArg (B ≫ ·)
            ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ iB.inv)
              (H₁.h₀.trans (congrArg (g ≫ ·) e))))) ?_)
          change B ≫ (g ≫ M ≫ B) ≫ iB.inv = (B ≫ g) ≫ M
          exact congrArg (fun t => B ≫ g ≫ t)
            ((congrArg (M ≫ ·) iB.hom_inv_id).trans (Category.comp_id M))
        h₁ := by
          refine (ι₁_comp_assoc _ _).trans (Eq.trans (congrArg (B ≫ ·)
            ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ iB.inv) H₁.h₁))) ?_)
          exact (congrArg (B ≫ ·) (Category.id_comp _)).trans iB.hom_inv_id
        rel := by
          ext n z
          exact z.1.2.elim }

/-- A fully faithful functor restricted along a full inclusion is fully faithful. -/
theorem isFullyFaithful_fullInclusion_comp [C'.Quasicategory] {i : C' ⟶ C} {f : C ⟶ D}
    (hi : IsFullInclusion i) (hf : SSet.Quasicategory.IsFullyFaithful f) :
    SSet.Quasicategory.IsFullyFaithful (i ≫ f) := by
  intro x y
  obtain ⟨g, ⟨H₀⟩, ⟨H₁⟩⟩ := hf (i.app _ x) (i.app _ y)
  let M := homSpaceCongrHom f (i.app _ x) (i.app _ y)
  let A := homSpaceCongrHom i x y
  let iA := @asIso _ _ _ _ A (hi.isIso_homSpaceCongrHom _ _)
  rw [mapHomSpace_eq_homSpaceCongrHom, homSpaceCongrHom_comp]
  refine ⟨g ≫ iA.inv, ⟨?_⟩, ⟨?_⟩⟩
  · exact
      { h := A ▷ Δ[1] ≫ H₀.h ≫ iA.inv
        h₀ := by
          rw [ι₀_comp_assoc, H₀.h₀_assoc, mapHomSpace_eq_homSpaceCongrHom]
          change A ≫ (M ≫ g) ≫ iA.inv = (A ≫ M) ≫ g ≫ iA.inv
          simp only [Category.assoc]
        h₁ := by
          rw [ι₁_comp_assoc, H₀.h₁_assoc]
          exact iA.hom_inv_id
        rel := by
          ext n z
          exact z.1.2.elim }
  · exact
      { h := H₁.h
        h₀ := by
          refine H₁.h₀.trans ?_
          change g ≫ M = (g ≫ iA.inv) ≫ A ≫ M
          exact ((Category.assoc _ _ _).trans (congrArg (g ≫ ·) (iA.inv_hom_id_assoc M))).symm
        h₁ := H₁.h₁
        rel := by
          ext n z
          exact z.1.2.elim }

/-- A fully faithful functor followed by a full inclusion is fully faithful. -/
theorem isFullyFaithful_comp_fullInclusion [D'.Quasicategory] {f : C ⟶ D} {i : D ⟶ D'}
    (hf : SSet.Quasicategory.IsFullyFaithful f) (hi : IsFullInclusion i) :
    SSet.Quasicategory.IsFullyFaithful (f ≫ i) := by
  intro x y
  obtain ⟨g, ⟨H₀⟩, ⟨H₁⟩⟩ := hf x y
  let M := homSpaceCongrHom f x y
  let B := homSpaceCongrHom i (f.app _ x) (f.app _ y)
  let iB := @asIso _ _ _ _ B (hi.isIso_homSpaceCongrHom _ _)
  rw [mapHomSpace_eq_homSpaceCongrHom, homSpaceCongrHom_comp]
  refine ⟨iB.inv ≫ g, ⟨?_⟩, ⟨?_⟩⟩
  · exact
      { h := H₀.h
        h₀ := by
          refine H₀.h₀.trans ?_
          change M ≫ g = (M ≫ B) ≫ iB.inv ≫ g
          exact ((Category.assoc _ _ _).trans (congrArg (M ≫ ·) (iB.hom_inv_id_assoc g))).symm
        h₁ := H₀.h₁
        rel := by
          ext n z
          exact z.1.2.elim }
  · exact
      { h := iB.inv ▷ Δ[1] ≫ H₁.h ≫ B
        h₀ := by
          change ι₀ ≫ iB.inv ▷ Δ[1] ≫ H₁.h ≫ B = _
          rw [ι₀_comp_assoc, H₁.h₀_assoc, mapHomSpace_eq_homSpaceCongrHom]
          change iB.inv ≫ (g ≫ M) ≫ B = (iB.inv ≫ g) ≫ M ≫ B
          simp only [Category.assoc]
        h₁ := by
          change ι₁ ≫ iB.inv ▷ Δ[1] ≫ H₁.h ≫ B = _
          rw [ι₁_comp_assoc, H₁.h₁_assoc]
          exact iB.inv_hom_id
        rel := by
          ext n z
          exact z.1.2.elim }

end InfinityCat

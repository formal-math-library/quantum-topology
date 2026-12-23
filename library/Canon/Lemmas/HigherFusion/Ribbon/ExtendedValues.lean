import Canon.HigherFusion.Ribbon.Calculus
import Canon.Lemmas.HigherCat.CoherentFibration
import Canon.Lemmas.HigherCat.TargetInvariance
import Canon.Lemmas.HigherFusion.Ribbon.CoherentInverse
import Canon.Lemmas.Supplements.HigherCat.CoherentEquivalence

/-!
# Homotopy right Kan extensions that extend the values on cells

A diagram of Kan complexes on framed pictures is an extension of the values of a triple simplicial
space in the sense of `HigherFusion.FramedPictureKanExtension` exactly when a levelwise weak
equivalence exhibits it as the homotopy right Kan extension of a diagram that is levelwise weakly
equivalent to these values.

## Main results

* `HigherFusion.FramedPictureKanExtension.exists_eq_iff`
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace HigherFusion.FramedPictureKanExtension

variable {Y : NUpleSimplicialSpace.{0} 3} {G : FramedPictureCellᵒᵖ ⥤ SSet.{0}}

/-- Let `Y` and `G` be diagrams of Kan complexes.  Then `G` is a homotopy right Kan extension of
the values of `Y` that extends them if and only if a levelwise weak equivalence `η` exhibits `G` as
the homotopy right Kan extension of a diagram `F` to which the values of `Y` have a levelwise weak
equivalence. -/
theorem exists_eq_iff (hY : ∀ k, SSet.KanComplex (Y.obj k)) (hG : ∀ J, SSet.KanComplex (G.obj J)) :
    (∃ Γ : FramedPictureKanExtension Y, Γ.G = G) ↔
      ∃ (F : BoxCellᵒᵖ ⥤ SSet.{0}) (w : BoxCell.toIndex.op ⋙ Y ⟶ F)
        (η : BoxCell.toFramed.op ⋙ G ⟶ F), (∀ J, IsWeakEquivalence (w.app J)) ∧
          (∀ J, IsWeakEquivalence (η.app J)) ∧
            IsHomotopyRightKanExtension BoxCell.toFramed η := by
  constructor
  · rintro ⟨Γ, rfl⟩
    have hη (J) : IsWeakEquivalence ((cobar.transpose Γ.comparison).app J) :=
      (cobar.isWeakEquivalence_eval _ J).of_comp_right
        ((Supplements.transpose_eval Γ.comparison J).symm ▸ Γ.isWeakEquivalence_comparison J)
    have hF (J) : SSet.KanComplex ((cobar (BoxCell.toIndex.op ⋙ Y)).obj J) :=
      coherentNat.kanComplex_of_kanComplex fun _ => hY _
    obtain ⟨F', w', hF', hw', h⟩ := Γ.isRightKanExtension
    refine ⟨_, cobar.unit _, cobar.transpose Γ.comparison, cobar.isWeakEquivalence_unit_app _, hη,
      _, 𝟙 _, hF, fun _ => isWeakEquivalence_id _, fun K => ?_⟩
    rw [Category.comp_id]
    refine IsWeakEquivalence.comp ((coherentNat.isWeakEquivalence_postcomp _ (𝟙 _ ≫ w')
      (fun J => ?_) (fun _ => hG _) hF').of_comp_right (h K))
      (coherentNat.isWeakEquivalence_postcomp _ _ hη (fun _ => hG _) hF)
    rw [Category.id_comp]
    exact hw' J
  · rintro ⟨F, w, η, hw, hη, F', w', hF', hw', h⟩
    obtain ⟨c, hc⟩ := (coherentNat.isWeakEquivalence_postcomp (BoxCell.toFramed.op ⋙ G) (w ≫ w')
      (fun J => (hw J).comp (hw' J)) (fun _ => hY _) hF').bijective_mapπ₀.2
        (SSet.π₀.mk (coherentNat.ofNatTrans (η ≫ w')))
    obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective c
    rw [SSet.mapπ₀_mk] at hc
    refine ⟨⟨G, hG, v, fun J => ((hw J).comp (hw' J)).of_comp_right ?_, _, η ≫ w', hF',
      fun J => (hη J).comp (hw' J), ?_⟩, rfl⟩
    · have h1 := coherentNat.homotopyClass_component_eq hc.symm J
      rw [coherentNat.component_ofNatTrans] at h1
      exact ((hη J).comp (hw' J)).of_homotopyClass_eq h1
    · simpa only [Category.id_comp] using h

end HigherFusion.FramedPictureKanExtension

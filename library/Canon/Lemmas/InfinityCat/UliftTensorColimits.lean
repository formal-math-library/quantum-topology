import Canon.Lemmas.InfinityCat.TensorColimitsComm
import Canon.Lemmas.InfinityCat.UliftSymmetricMonoidal

/-!
# Tensor products and colimits in a larger universe

If the tensor product preserves colimits of a shape in each variable in a larger universe, it does
so.

## Main results

* `InfinityCat.hasColimitsOfShape_of_ulift`, `InfinityCat.preservesColimitsOfShape_of_ulift`
* `InfinityCat.IsCompatibleWithColimitsOfShape.of_ulift`
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite

namespace InfinityCat

variable {K C D X : SSet.{u}}

/-- Colimits of a shape exist if they do in a larger universe. -/
theorem hasColimitsOfShape_of_ulift
    (h : HasColimitsOfShape (uliftFunctor.{v}.obj K) (uliftFunctor.{v}.obj C)) :
    HasColimitsOfShape K C := fun p => by
  obtain ⟨H, ⟨x⟩, h₀, hc⟩ := h (uliftFunctor.{v}.map p)
  obtain ⟨H, rfl⟩ := exists_uliftCylinder_eq H
  rw [ι₀_uliftCylinder] at h₀
  exact ⟨H, x, Ulift.fullyFaithful.{v}.map_injective h₀, (isColimitCocone_ulift_iff H x).1 hc⟩

/-- Colimits of a shape are preserved if they are in a larger universe. -/
theorem preservesColimitsOfShape_of_ulift {F : C ⟶ D}
    (h : PreservesColimitsOfShape (uliftFunctor.{v}.obj K) (uliftFunctor.{v}.map F)) :
    PreservesColimitsOfShape K F := fun H x hc => by
  have := h _ _ ((isColimitCocone_ulift_iff.{v} H x).2 hc)
  rw [← uliftCylinder_comp] at this
  exact (isColimitCocone_ulift_iff (H ≫ F) (F.app _ x)).1 this

/-- The edge that sends all points to one in a larger universe. -/
theorem NFin.fold_edge_ulift (n : ℕ) : (NFin.fold.{max u v} n).edge =
    NFin.uliftIso.{v, u}.hom.app (op ⦋1⦌) ⟨(NFin.fold.{u} n).edge⟩ :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- **The tensor product preserves colimits in each variable if it does in a larger universe.** -/
theorem IsCompatibleWithColimitsOfShape.of_ulift {q : X ⟶ NFin.{u}}
    (h : IsCompatibleWithColimitsOfShape (uliftFunctor.{v}.obj K) (𝟙 _)
      (uliftFunctor.{v}.map q ≫ NFin.uliftIso.{v, u}.hom)) :
    IsCompatibleWithColimitsOfShape K (𝟙 _) q := by
  rw [isCompatibleWithColimitsOfShape_id_iff] at h ⊢
  let φ (m : ℕ) : uliftFunctor.{v}.obj (fibre q (NFin.pt m) : SSet.{u}) ≅
      (fibre (uliftFunctor.{v}.map q ≫ NFin.uliftIso.{v, u}.hom) (NFin.pt m) : SSet.{max u v}) :=
    fibreUliftIso q NFin.uliftIso.{v, u} (NFin.pt m)
  refine ⟨hasColimitsOfShape_of_ulift.{v} (h.1.of_iso (φ 1).symm), fun n i V G hG => ?_⟩
  obtain ⟨F, T, L, hF, hT, rfl, hLi, hLj⟩ := hG
  have key := h.2 n i (fun j => (φ 1).hom.app _ ⟨V j⟩)
    ((φ 1).inv ≫ uliftFunctor.{v}.map (L ≫ T) ≫ (φ 1).hom)
    ⟨fun j => (φ n).inv ≫ uliftFunctor.{v}.map (F j) ≫ (φ 1).hom,
      (φ n).inv ≫ uliftFunctor.{v}.map T ≫ (φ 1).hom,
      (φ 1).inv ≫ uliftFunctor.{v}.map L ≫ (φ n).hom,
      fun j => (hF j).ulift NFin.uliftIso.{v, u} (NFin.rho_edge_ulift n j),
      hT.ulift NFin.uliftIso.{v, u} (NFin.fold_edge_ulift n), by simp, ?_, fun j => ?_⟩
  · exact preservesColimitsOfShape_of_ulift.{v} (by
      simpa using key.iso_comp_iso (φ 1) (φ 1).symm)
  · simpa using ((Ulift.areNaturallyEquivalent_map.{v} hLi).comp_right (φ 1).hom).comp_left
      (φ 1).inv
  · have e := ((Ulift.areNaturallyEquivalent_map.{v} (hLj j)).comp_right (φ 1).hom).comp_left
      (φ 1).inv
    have hc : (φ 1).inv ≫ uliftFunctor.{v}.map (SSet.const (V j)) ≫ (φ 1).hom =
        SSet.const ((φ 1).hom.app _ ⟨V j⟩) := rfl
    rw [hc] at e
    simpa using e

end InfinityCat

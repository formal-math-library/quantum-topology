import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Segal
import Canon.Lemmas.InfinityCat.ModuleCategory.TransportArrows
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.LanglandsTheory.Family.RestrictionPieces

/-!
# Left actions from coCartesian fibrations over a cylinder

Let `P : E ⟶ N(Δᵒᵖ) × Δ¹` be a coCartesian fibration whose last part is a monoidal
infinity-category, and such that for every `n` transport along `{[n]} × Δ¹` and along the
inclusion of the last vertex are jointly an equivalence from the fibre over `([n], 0)`.  Then the
map that `P` amounts to is an infinity-category left tensored over the last part (Lurie, *Higher
algebra*, Definition 4.2.2.2 and Notation 4.2.2.17).

## Main results

* `InfinityCat.isLeftTensored_target`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

open coCartesianArrowsOver

variable {E : SSet.{u}} {P : E ⟶ NDelta.{u} 1 ⊗ Δ[1]}

/-- **A coCartesian fibration over the cylinder with the Segal conditions is a left action.** -/
theorem isLeftTensored_target (hP : IsCoCartesianFibration P)
    (hT : IsDeltaMonoidal 1 (lastPart.proj P))
    (hseg : ∀ n : ℕ, ∃ G H,
      IsAssociatedFunctor P (edgeAt (cylinderArrows _) (NDelta.pt fun _ => ⦋n⦌)) G ∧
      IsAssociatedFunctor P ((NDelta.lastVertexEdge n).map (cylinderArrows _ ≫ arrowEnd _ 0)) H ∧
      IsEquivalence (lift G H)) :
    IsLeftTensored (lastPart.proj P) (transportArrows.target P) := by
  have := quasicategory_nDelta_one.{u}
  have := quasicategory_cylinder (NDelta.{u} 1)
  have hM := isCoCartesianFibration_proj (g := cylinderArrows _) hP
  have := hT.isCoCartesianFibration.1
  refine ⟨hT, transportArrows.isIsofibration_target hP, ?_, fun e he => ?_, fun n => ?_⟩
  · rwa [transportArrows.target_proj]
  · rw [transportArrows.target_proj] at he
    exact transportArrows.isCoCartesianEdge_target hP he
  suffices key : ∀ (π : transportArrows P ⟶ NDelta.{u} 1)
      (h : transportArrows.target P ≫ lastPart.proj P = π),
      ∃ F : (fibre π (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶ fibre π (NDelta.pt fun _ => ⦋0⦌),
        IsAssociatedFunctor π (NDelta.lastVertexEdge n) F ∧ IsEquivalence
          (lift (fibreMap (transportArrows.target P) h (NDelta.pt fun _ : Fin 1 => ⦋n⦌)) F) from
    key _ rfl
  intro π h
  obtain rfl : π = transportArrows.proj P := h.symm.trans (transportArrows.target_proj P)
  obtain ⟨G, H, hG, hH, hE⟩ := hseg n
  obtain ⟨F, hF, hFE⟩ :=
    exists_isEquivalence_lift_finishAt hP (NDelta.lastVertexEdge n) hG hH hE
  let Φ := fibreIsoOfIsPullback (isPullback_lastPart P) (NDelta.pt fun _ : Fin 1 => ⦋n⦌)
  have hΦ : fibreMap (transportArrows.target P) h (NDelta.pt fun _ : Fin 1 => ⦋n⦌) ≫ Φ.hom =
      finishAt P (cylinderArrows _) (NDelta.pt fun _ => ⦋n⦌) := by
    rw [← cancel_mono (fibre P _).ι, Category.assoc, fibreIsoOfIsPullback_hom_ι, fibreMap,
      Subcomplex.lift_ι_assoc, Category.assoc, transportArrows.target_ι]
    exact (Subcomplex.lift_ι _ _).symm
  have h' := hFE.iso_comp_iso (Iso.refl _) (Φ.symm ⊗ᵢ Iso.refl _)
  rw [tensorIso_hom, Iso.refl_hom, Category.id_comp, Iso.refl_hom, lift_map, Category.comp_id,
    Iso.symm_hom, ← hΦ, Category.assoc, Iso.hom_inv_id, Category.comp_id] at h'
  exact ⟨F, hF, h'⟩

end InfinityCat

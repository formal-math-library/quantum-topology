/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.MarkedDescent.Legs
import Canon.Lemmas.FurtherNotions.AssociatedMap.Arrows

/-!
# Segal conditions over the last end of a cylinder

Let `P` be a coCartesian fibration over `N(Δᵒᵖ) × Δ¹` whose part over the last end is monoidal.
The elementary intervals of `[n]`, as edges of the last end, then split the fibre of `P` over
`([n], 1)`.

## Main results

* `InfinityCat.SplitsFibreOver.map_of_isPullback`: edges that split a fibre of a base change of a
  coCartesian fibration have images that split a fibre of that fibration.
* `InfinityCat.LMLinear.splitsFibreOver_lastPart`: the case of the last end of `N(Δᵒᵖ) × Δ¹`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits

namespace InfinityCat

variable {X' X S' S : SSet.{u}} {t : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {g : S' ⟶ S}

/-- Splitting a fibre does not depend on how the edges are indexed. -/
theorem SplitsFibreOver.reindex {I J : Type} {s : S _⦋0⦌} {c : I → S _⦋0⦌} {e : ∀ i, Edge s (c i)}
    (h : SplitsFibreOver p e) (σ : J ≃ I) : SplitsFibreOver p fun j => e (σ j) := by
  obtain ⟨F, hF, hE⟩ := h
  refine ⟨fun j => F (σ j), fun j => hF _, ?_⟩
  have key : (Pi.lift fun j => F (σ j)) =
      (Iso.refl _).hom ≫ Pi.lift F ≫ (Pi.reindex σ fun i => (fibre p (c i) : SSet.{u})).inv := by
    refine Pi.hom_ext _ _ fun j => ?_
    rw [Pi.lift_π, Iso.refl_hom, Category.id_comp, Category.assoc]
    erw [Pi.reindex_inv_π, Pi.lift_π]
  rw [key]
  exact hE.iso_comp_iso _ (Pi.reindex σ fun i => (fibre p (c i) : SSet.{u})).symm

/-- Edges that split a fibre of a base change of a coCartesian fibration have images that split a
fibre of that fibration. -/
theorem SplitsFibreOver.map_of_isPullback {I : Type} {s : S' _⦋0⦌} {c : I → S' _⦋0⦌}
    {e : ∀ i, Edge s (c i)} (h : SplitsFibreOver p' e) (sq : IsPullback t p' p g)
    (hp : IsCoCartesianFibration p) : SplitsFibreOver p fun i => (e i).map g := by
  obtain ⟨F, hF, hE⟩ := h
  refine ⟨fun i => (fibreIsoOfIsPullback sq s).inv ≫ F i ≫ (fibreIsoOfIsPullback sq (c i)).hom,
    fun i => (hF i).of_isPullback_of_forall sq
      (fun x => (Straightening.isCoCartesianEdge_app_iff_of_isPullback hp sq x).2) _, ?_⟩
  have key : (Pi.lift fun i =>
      (fibreIsoOfIsPullback sq s).inv ≫ F i ≫ (fibreIsoOfIsPullback sq (c i)).hom) =
      (fibreIsoOfIsPullback sq s).symm.hom ≫ Pi.lift F ≫
        (Pi.mapIso fun i => fibreIsoOfIsPullback sq (c i)).hom := by
    refine Pi.hom_ext _ _ fun i => ?_
    simp
  rw [key]
  exact hE.iso_comp_iso _ _

/-- **The Segal condition over the last end.**  If the part of a coCartesian fibration over
`N(Δᵒᵖ) × Δ¹` over the last end is monoidal, the elementary intervals of `[n]` split the fibre over
`([n], 1)`. -/
theorem LMLinear.splitsFibreOver_lastPart {E : SSet.{u}} {P : E ⟶ NDelta.{u} 1 ⊗ Δ[1]}
    (hP : IsCoCartesianFibration P) (h : IsDeltaMonoidal 1 (lastPart.proj P)) (n : ℕ) :
    SplitsFibreOver P fun j : Fin n =>
      ((NDelta.cellEdge (fun _ : Fin 1 => ⦋n⦌) fun _ => j).map ι₁) :=
  SplitsFibreOver.map_of_isPullback
    (SplitsFibreOver.reindex (h.segal fun _ => ⦋n⦌) (Equiv.funUnique (Fin 1) (Fin n)).symm)
    (FurtherNotions.AssociatedMap.isPullback_lastPart P) hP

end InfinityCat

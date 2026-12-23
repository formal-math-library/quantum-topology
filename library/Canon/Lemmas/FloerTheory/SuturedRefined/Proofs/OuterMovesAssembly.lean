/-
The moves of balanced diagrams keep outer groups and classes of crossings.
-/
import Canon.Lemmas.FloerTheory.SuturedRefined.FieldIndependence.Proofs.SameCurves
import Canon.Lemmas.FloerTheory.SuturedRefined.Moves.Proofs.Carried
import Canon.Lemmas.FloerTheory.SuturedRefined.Nodes.Proofs.OuterSmallMoves
import Canon.Lemmas.FloerTheory.SuturedRefined.Proofs.DiffeomorphicField
import Canon.Lemmas.FloerTheory.SuturedRefined.Slide.Proofs.LowerClasses
import Canon.Lemmas.FloerTheory.SuturedRefined.Slide.Proofs.ThinClasses
import Canon.Lemmas.FloerTheory.SuturedRefined.SmallIsotopy.Proofs.Bands
import Canon.Lemmas.FloerTheory.SuturedRefined.Stabilisation.Proofs.SplitBend

/-!
# The moves keep outer groups

Isotopies and handleslides carry the outer groups of cappings when the relation of inner pairs on
outer generators does not change under small moves and thin slides.  Bends are split
stabilisations that keep classes of crossings.  In a balanced manifold classes depend on the
curves only, so small waves in bands and thin slides keep outer generators, and the moves of a
balanced manifold keep outer groups.

## Main results

* `FarFloer.Sutured.hasOuterMoves_of_invariant`: the properties of the moves.
* `FarFloer.Sutured.hasOuterMoves`: every surface in a balanced manifold has them.
-/

open scoped Manifold ContDiff
open Set Sutured Sutured.Moves Sutured.EndFlow FarFloer.Sutured.Nodes

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {S : DecomposingSurface γ}

/-- **The properties of the moves** from the invariance of the relation of inner pairs under
small moves and thin slides, when classes of crossings depend on the curves only. -/
theorem hasOuterMoves_of_invariant
    (hfield : ∀ {A B : BalancedDiagram γ}, A.SameCurves B → ∀ {P : Set M} {s : γ.Spinc},
      A.HasClassAt P s → B.HasClassAt P s)
    (htr : ∀ {E : BalancedDiagram γ} {L : Set E.Surface} (C : E.Capping L) (hs : 0 < E.size),
      IsInnerTranslateInvariant C.map.targetᶜ (OuterRelated S (C := C) (hs := hs)))
    (hfi : ∀ {E : BalancedDiagram γ} {L : Set E.Surface} (C : E.Capping L) (hs : 0 < E.size),
      IsInnerFingerInvariant C.map.targetᶜ (OuterRelated S (C := C) (hs := hs)))
    (htr' : ∀ {E : BalancedDiagram γ} {L : Set E.Surface} (C : E.Capping L) (hs : 0 < E.size),
      IsInnerTranslateInvariant C.map.targetᶜ (swapRel (OuterRelated S (C := C) (hs := hs))))
    (hfi' : ∀ {E : BalancedDiagram γ} {L : Set E.Surface} (C : E.Capping L) (hs : 0 < E.size),
      IsInnerFingerInvariant C.map.targetᶜ (swapRel (OuterRelated S (C := C) (hs := hs))))
    (hthin : ∀ {E : BalancedDiagram γ} {L : Set E.Surface} (C : E.Capping L) (hs : 0 < E.size),
      IsInnerThinSlideInvariant C.map.targetᶜ (OuterRelated S (C := C) (hs := hs)))
    (hthin' : ∀ {E : BalancedDiagram γ} {L : Set E.Surface} (C : E.Capping L) (hs : 0 < E.size),
      IsInnerThinSlideInvariant C.map.targetᶜ (swapRel (OuterRelated S (C := C) (hs := hs)))) :
    HasOuterMoves S :=
  hasOuterMoves_of_move_bend hfield
    (fun _ _ hD hD' h _ =>
      carriesOuterGroups_of_move hfield htr hfi htr' hfi' hthin hthin' h hD hD')
    fun hι X hX _ h => exists_split_of_bend hι X hX (fun _ _ he _ _ hs => hfield he hs) h

/-- **The properties of the moves in a balanced manifold.** -/
theorem hasOuterMoves (hγ : γ.IsBalanced) (S : DecomposingSurface γ) : HasOuterMoves S := by
  have hfield : ∀ {A B : BalancedDiagram γ}, A.SameCurves B → ∀ {P : Set M} {s : γ.Spinc},
      A.HasClassAt P s → B.HasClassAt P s :=
    fun he _ _ hs => (hasClassAt_iff_of_sameCurves hγ he).1 hs
  have h : HasLowerThinSlideClasses γ := hasLowerThinSlideClasses hfield
  have h' : HasLowerThinSlideClasses γ.reversed := hasLowerThinSlideClasses
    fun he => hasClassAt_congr_reversal γ.isReversal_reversed hfield he
  refine hasOuterMoves_of_invariant hfield (fun C hs => ?_) (fun C hs => ?_) (fun C hs => ?_)
    (fun C hs => ?_) (fun C hs => (isInnerThinSlideInvariant_of_classes hfield h h').1)
    fun C hs => (isInnerThinSlideInvariant_of_classes hfield h h').2
  · exact isInnerTranslateInvariant_outerRelated (fun hp => isClassClosed_pairOuter hfield hp)
      (fun a G hG => (exists_realised_iff_bandCurve hG subset_rfl).imp fun e he =>
        ⟨he.1, fun v v' hv hv' hp hq => (he.2 v v' hv hv' hp hq).1⟩)
      fun a G hp hG => exists_nhds_pairOuter_translate hfield hG subset_rfl hp
  · exact isInnerFingerInvariant_outerRelated (fun hp => isClassClosed_pairOuter hfield hp)
      (fun a G hG => (exists_realised_iff_bandCurve hG subset_rfl).imp fun e he =>
        ⟨he.1, fun v v' hv hv' hp hq => (he.2 v v' hv hv' hp hq).1⟩)
      fun a G s i₀ u₀ q ρ _ hG W => exists_delta_pairOuter_finger hfield hG subset_rfl W
  · exact isInnerTranslateInvariant_swapRel_outerRelated
      (fun hp => isClassClosed_pairOuter hfield hp)
      (fun a G hG => (exists_realised_iff_bandCurve_swap hG subset_rfl).imp fun e he =>
        ⟨he.1, fun v v' hv hv' hp hq => (he.2 v v' hv hv' hp hq).1⟩)
      fun a G hp hG => exists_nhds_pairOuter_translate_swap hfield hG subset_rfl hp
  · exact isInnerFingerInvariant_swapRel_outerRelated
      (fun hp => isClassClosed_pairOuter hfield hp)
      (fun a G hG => (exists_realised_iff_bandCurve_swap hG subset_rfl).imp fun e he =>
        ⟨he.1, fun v v' hv hv' hp hq => (he.2 v v' hv hv' hp hq).1⟩)
      fun a G s i₀ u₀ q ρ _ hG W => exists_delta_pairOuter_finger_swap hfield hG subset_rfl W

end FarFloer.Sutured

end

/-
Jacobi diagrams placed side by side.
-/
import Canon.Lemmas.SharedLemmasB.JacobiReading.Legs
import Canon.Lemmas.FiniteTypeFoundations.Join.SideBySide
import Canon.Lemmas.Jacobi.Wheeling.SiteRestrict

/-!
# Diagrams side by side

The proofs place two diagrams on disjoint sets of components side by side.  On skeletons this is the
official pairing for the concatenation in which nothing is joined; on series of open diagrams it is
the official product of series of diagrams with coloured legs.

## Main results

* `Published2.Links.SideBySide.besideClosed_eq_compose`
* `Published2.Links.SideBySide.eq_sideSeries_iff`
-/

noncomputable section

open Jacobi FiniteTypeFoundations

namespace Published2.Links.SideBySide

variable {Y Z : Type}

/-- The disjoint union of two skeletons is a concatenation in which nothing is joined. -/
theorem isConcatenation_singleton (closedY : Y → Bool) (closedZ : Z → Bool) :
    IsConcatenation (skeletonKinds closedY) (skeletonKinds closedZ)
      (skeletonKinds (Sum.elim closedY closedZ)) fun s => [s] := by
  have h : skeletonKinds (Sum.elim closedY closedZ) =
      Sum.elim (skeletonKinds closedY) (skeletonKinds closedZ) :=
    funext fun s => by rcases s with s | s <;> rfl
  rw [h]
  exact isConcatenation_disjointUnion
    (fun s => by cases hs : closedY s <;> simp [skeletonKinds, hs])
    fun s => by cases hs : closedZ s <;> simp [skeletonKinds, hs]

/-- **Two diagrams on skeletons side by side.**  For two skeletons of intervals and circles, placing
the diagrams side by side, as the proofs do, is the official pairing of the two skeletons with
values in the diagrams on their disjoint union, each component of which is a single piece. -/
theorem besideClosed_eq_compose [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    (closedY : Y → Bool) (closedZ : Z → Bool) :
    besideClosed closedY closedZ = TangleSpace.compose ℚ (skeletonKinds closedY)
      (skeletonKinds closedZ) (skeletonKinds (Sum.elim closedY closedZ)) (fun s => [s])
      (isConcatenation_singleton closedY closedZ) :=
  TangleSpace.hom_ext fun D => TangleSpace.hom_ext fun E => by
    rw [besideClosed, LinearMap.compr₂_apply, TangleSpace.beside_of_of, TangleSpace.closeStrands_of,
      TangleSpace.compose_of_of]
    exact (TangleSpace.of_iso (TangleDiagram.Iso.of_same rfl (fun t => List.flatMap_singleton ..)
      _ _ _ _ _ _ _ _)).symm

/-- The colours are the places for legs on no skeleton. -/
theorem isPartialInv_inr (X : Type) :
    Function.IsPartialInv (Sum.inr : X → Empty ⊕ X) Sum.getRight? := by
  rintro x (y | y)
  exacts [y.elim, by simp [eq_comm]]

/-- Open diagrams are read injectively among the diagrams with coloured legs. -/
theorem injective_ofOpenSpace (X : Type) : Function.Injective (ofOpenSpace X) := by
  let e : TangleSpace ℚ (fun _ : X => SiteKind.asterisk) →ₗ[ℚ]
      TangleSpace ℚ (BasedSpace.basedKinds Empty.elim X) :=
    TangleSpace.embedSites ℚ _ _ (isPartialInv_inr X) fun _ => rfl
  let f : TangleSpace ℚ (fun _ : X => SiteKind.asterisk) →ₗ[ℚ] DiagramSpace ℚ X :=
    BasedSpace.ofTangle ℚ Empty.elim X ∘ₗ e
  have hf : ofOpenSpace X = f := TangleSpace.hom_ext fun D => by
    refine (ofOpenSpace_of D).trans (Eq.trans (congrArg (DiagramSpace.of ℚ D.graph)
      (funext fun l => ?_)) ((DiagramSpace.basedOf_eq _).symm.trans
        ((BasedSpace.ofTangle_of ..).symm.trans (congrArg (BasedSpace.ofTangle ℚ Empty.elim X)
          (TangleSpace.embedSites_of ..).symm))))
    exact (DiagramSpace.colour_eq_of_mem (D.mem_legs_site l)).symm
  rw [hf]
  exact (SharedLemmasB.JacobiReading.ofTangle_injective ℚ _).comp
    (TangleSpace.embedSites_injective ..)

/-- Series of open diagrams are read injectively among the series of diagrams with coloured legs. -/
theorem injective_ofOpenSeries (X : Type) : Function.Injective (ofOpenSeries X) := fun G H h =>
  Subtype.ext (funext fun d => injective_ofOpenSpace X (by
    rw [← component_ofOpenSeries, h, component_ofOpenSeries]))

/-- **Two series of open diagrams side by side.**  The series `sideSeries G H` of the proofs is the
one which the official algebra of series of diagrams with coloured legs reads as the product of `G`
and `H`, with their colours kept apart. -/
theorem eq_sideSeries_iff [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    (G : GradedCompletion.space (TangleSpace.degreePart ℚ (fun _ : Y => SiteKind.asterisk)))
    (H : GradedCompletion.space (TangleSpace.degreePart ℚ (fun _ : Z => SiteKind.asterisk)))
    (S : GradedCompletion.space (TangleSpace.degreePart ℚ (fun _ : Y ⊕ Z => SiteKind.asterisk))) :
    S = sideSeries G H ↔ ofOpenSeries (Y ⊕ Z) S =
      JacobiSeries.recolour ℚ Sum.inl (ofOpenSeries Y G) *
        JacobiSeries.recolour ℚ Sum.inr (ofOpenSeries Z H) := by
  rw [← ofOpenSeries_sideSeries, (injective_ofOpenSeries _).eq_iff]

end Published2.Links.SideBySide

end

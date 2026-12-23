/-
Sequences of moves which change the number of cuts.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Basic
import Canon.Lemmas.Skein.AnnulusStandard
import Canon.Surface.GraphMarking.Support

/-!
# Sequences of moves which change the number of cuts

A sequence of moves between markings which changes the number of cuts contains a move which is not a
Z-move.

## Main results

* `FurtherTheorems.MaximalMarkings.exists_move`: the first such move.
* `FurtherTheorems.MaximalMarkings.not_isOfType_of_isAdapted`: no part of a connected surface with
  boundary is a closed sphere.
-/

open scoped Manifold ContDiff
open Set FurtherTheory
open Surface hiding Marking MarkingClass

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {M N : Marking X}

omit [IsManifold I ∞ S] in
/-- The pieces of the image curves under a homeomorphism which fixes the boundary are the images of
the pieces. -/
theorem exists_piece_of_fixing (h : Homeomorph.fixing (I.boundary S)) {D : Set (Set S)} {U : Set S}
    (hU : IsCutComponent I ((fun c => (h : S ≃ₜ S) '' c) '' D) U) :
    ∃ V, IsCutComponent I D V ∧ (h : S ≃ₜ S) '' V = U := by
  have himg : (h : S ≃ₜ S) '' (I.boundary S ∪ ⋃₀ D)ᶜ =
      (I.boundary S ∪ ⋃₀ ((fun c => (h : S ≃ₜ S) '' c) '' D))ᶜ := by
    rw [(h : S ≃ₜ S).image_compl, image_union, image_sUnion,
      (image_congr fun x hx => h.2 x hx).trans (image_id' _)]
  obtain ⟨x, hx, rfl⟩ := hU
  rw [← himg] at hx ⊢
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨_, ⟨y, hy, rfl⟩, (h : S ≃ₜ S).image_connectedComponentIn hy⟩

/-- A sequence of moves of two kinds which changes the number of cuts contains one of the first
kind, if those of the second kind keep the cuts.  The first such move starts at a marking whose cuts
are, up to isotopy, those at the beginning. -/
theorem exists_move {F Z : Marking X → Marking X → Prop} (hZ : ∀ P Q, Z P Q → P.curves = Q.curves)
    (h : Relation.ReflTransGen (Relation.Map (fun P Q => F P Q ∨ Z P Q) (⟦·⟧) (⟦·⟧))
      (⟦M⟧ : MarkingClass X) ⟦N⟧) (hMN : M.curves.ncard ≠ N.curves.ncard) :
    ∃ P Q, F P Q ∧ ∃ h : Homeomorph.fixing (I.boundary S),
      P.curves = (fun c => (h : S ≃ₜ S) '' c) '' M.curves := by
  by_contra hn
  have key : ∀ {y : MarkingClass X}, Relation.ReflTransGen
      (Relation.Map (fun P Q => F P Q ∨ Z P Q) (⟦·⟧) (⟦·⟧)) ⟦M⟧ y → ∀ N, ⟦N⟧ = y →
        ∃ h : Homeomorph.fixing (I.boundary S),
          N.curves = (fun c => (h : S ≃ₜ S) '' c) '' M.curves := by
    intro y h
    induction h with
    | refl =>
      intro N hN
      obtain ⟨h, -, hc, -⟩ := Quotient.exact hN.symm
      exact ⟨h, hc⟩
    | tail _ h ih =>
      obtain ⟨P, Q, h, hP, rfl⟩ := h
      intro N hN
      obtain ⟨k, hk⟩ := ih P hP
      obtain ⟨l, -, hl, -⟩ := Quotient.exact hN.symm
      refine ⟨l * k, ?_⟩
      rw [hl, ← hZ P Q (h.resolve_left fun h => hn ⟨P, Q, h, k, hk⟩), hk, image_image]
      exact image_congr fun c _ => (image_comp (l : S ≃ₜ S) (k : S ≃ₜ S) c).symm
  obtain ⟨h, hc⟩ := key h N rfl
  exact hMN (hc ▸ (ncard_image_of_injective _ (image_injective.2 (h : S ≃ₜ S).injective)).symm)

/-- **No part of a connected surface with boundary is a closed sphere.** -/
theorem not_isOfType_of_isAdapted {g n : ℕ} (hS : IsOfType S g (n + 1) 0) {U : Set S}
    (hU : M.IsAdapted U) : ¬ IsOfType U 0 0 0 := by
  intro h
  have := X.t2Space
  have := hS.connectedSpace
  obtain ⟨D, hD, hU⟩ := hU
  have hne := (BordismPresentation.Markings.isConnected_of_isCutComponent hU).nonempty
  have e := IsClopen.eq_univ ⟨(isCompact_iff_compactSpace.2 h.compactSpace).isClosed,
    (isCutSystem M).isOpen_piece hD hU⟩ hne
  rw [e] at h
  simpa using hS.boundaryCount_unique (h.of_homeomorph (Homeomorph.Set.univ S))

end FurtherTheorems.MaximalMarkings

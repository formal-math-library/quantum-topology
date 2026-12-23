/-
The piece of a marking without cuts.
-/
import Canon.Lemmas.BordismPresentation.Markings.HoledSphere
import Canon.Lemmas.FurtherTheory.GraphMarking.WithoutCuts

/-!
# The piece of a marking without cuts

A marking without cuts of a connected surface has a single piece, the interior of the surface.  For
a surface of genus zero with boundary one chart covers it.

## Main results

* `FurtherTheorems.MaximalMarkings.isCutComponent_empty_iff`: the piece is the interior.
* `FurtherTheorems.MaximalMarkings.exists_holedSphere`: a disc with holes has a marking without cuts.
* `FurtherTheorems.MaximalMarkings.exists_isPieceChart`: the chart which covers the surface.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Surface.Planar BordismPresentation FurtherTheory
open Surface hiding Marking

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- Without cuts, the only piece of a sphere with `n` holes is its interior. -/
theorem isCutComponent_empty_iff (X : ESurface I S) {n : ℕ} (hS : IsOfType S 0 n 0) {U : Set S} :
    IsCutComponent I ∅ U ↔ U = I.interior S := by
  have : ConnectedSpace (I.interior S) := (hS.interior I X.finrank_eq_two).connectedSpace
  have hc := isConnected_iff_connectedSpace.2 this
  simp only [IsCutComponent, sUnion_empty, union_empty, ModelWithCorners.compl_boundary]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hc.isPreconnected.connectedComponentIn hx
  · rintro rfl
    obtain ⟨x, hx⟩ := hc.nonempty
    exact ⟨x, hx, (hc.isPreconnected.connectedComponentIn hx).symm⟩

/-- This piece is a sphere with `n` punctures. -/
theorem isOfType_interior (X : ESurface I S) {n : ℕ} (hS : IsOfType S 0 n 0) :
    IsOfType (I.interior S) 0 0 n := by
  simpa using hS.interior I X.finrank_eq_two

/-- A disc with holes has a marking without cuts. -/
theorem exists_holedSphere (k : ℕ) [NeZero k] : ∃ M : Marking (HoledSphere.eSurface k),
    M.curves = ∅ ∧ ∀ U, IsCutComponent (𝓡∂ 2) M.curves U → IsOfType U 0 0 (k + 1) := by
  have hS := HoledSphere.isOfType k
  obtain ⟨M, hM, -⟩ := Marking.exists_curves_eq_empty (HoledSphere.eSurface k) hS
  refine ⟨M, hM, fun U hU => ?_⟩
  obtain rfl := (isCutComponent_empty_iff (HoledSphere.eSurface k) hS).1 (hM ▸ hU)
  exact isOfType_interior (HoledSphere.eSurface k) hS

/-- A surface of genus zero with as many boundary circles as a disc with symmetric holes has is the
image of this disc under a chart. -/
theorem exists_isPieceChart [FiniteDimensional ℝ E] (X : ESurface I S) {R : ℝ} {a : Finset ℂ}
    (hR : 0 < R) (hin : ∀ z ∈ a, ‖z‖ + 1 / 2 < R) (hdisj : ∀ z ∈ a, ∀ w ∈ a, z ≠ w → 1 < ‖z - w‖)
    (hsymm : ∀ z ∈ a, -conj z ∈ a) (hS : IsOfType S 0 (a.card + 1) 0) :
    ∃ ψ : ℂ → S, IsPieceChart X ∅ X.markedPoints R a ψ ∧ BijOn ψ (holedDisc R a) univ ∧
      ψ '' openHoledDisc R a = I.interior S := by
  have := X.t2Space
  obtain ⟨ψ, hc, hb, hbd, hC, hv, ho⟩ := exists_planarModel X hR hin hdisj hsymm hS
  have hsub := openHoledDisc_subset R a
  have hint : ψ '' openHoledDisc R a = I.interior S := by
    rw [← ModelWithCorners.compl_boundary]
    ext x
    obtain ⟨z, hz, rfl⟩ := hb.surjOn (mem_univ x)
    rw [mem_compl_iff, hbd z hz, not_not]
    exact ⟨fun ⟨w, hw, e⟩ => hb.injOn (hsub hw) hz e ▸ hw, mem_image_of_mem ψ⟩
  exact ⟨ψ, ⟨hc, hb.injOn.mono hsub, (isCutComponent_empty_iff X hS).2 hint, ho,
    fun C h => ⟨hb.injOn.mono (Marking.circle_subset_holedDisc hin hdisj h), Or.inr (hC C h)⟩, hv⟩,
    hb, hint⟩

end FurtherTheorems.MaximalMarkings

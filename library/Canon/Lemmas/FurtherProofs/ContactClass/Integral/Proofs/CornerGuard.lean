/-
Lemmas only: points off the circles are put into a guard.
-/
import Canon.Lemmas.FloerTheory.HFInvariance.Isotopy.Proofs.Guard
import Canon.Lemmas.FurtherProofs.ContactClass.Tether.Frame

/-!
# Guards with more points

Points off the circles may be put into a guard.  The corners of the windows of a frame lie off the
circles that follow the frame and off those that avoid its tether.

## Main definitions

* `FurtherProofs.ContactClass.corners Ψ`: the corners.

## Main results

* `FurtherProofs.ContactClass.isGuard_union`: the guard with more points.
-/

open Set Canon HeegaardFloer FloerAnalysis FloerAnalysis.MOV FloerTheory
open Manifold3 (circleSet)
open scoped Manifold

noncomputable section

namespace FurtherProofs.ContactClass

section Corners

variable {S : Type*} [TopologicalSpace S] {κ : Type*}

/-- The corners of the windows. -/
def corners (Ψ : κ → OpenPartialHomeomorph S ℂ) : Set S :=
  {p | ∃ j, ∃ ε : ℂ, ε ^ 4 = 1 ∧ corner (Ψ j) ε = p}

theorem finite_corners [Finite κ] (Ψ : κ → OpenPartialHomeomorph S ℂ) : (corners Ψ).Finite := by
  refine ((finite_univ (α := κ)).image2 (fun j ε => corner (Ψ j) ε)
    (toFinite ({1, -1, Complex.I, -Complex.I} : Set ℂ))).subset ?_
  rintro _ ⟨j, ε, hε, rfl⟩
  exact ⟨j, trivial, ε, eq_of_pow_four_eq_one hε, rfl⟩

/-- The corners lie on the tether. -/
theorem corners_subset_tether (Z : Set S) (Ψ : κ → OpenPartialHomeomorph S ℂ) {ω : ℂ}
    (hω : ω ^ 4 = 1) : corners Ψ ⊆ tether Z Ψ ω := by
  rintro _ ⟨j, ε, hε, rfl⟩
  exact corner_mem_tether Z Ψ hω hε j

/-- The corners lie off the curves that follow the frame. -/
theorem disjoint_corners {Z C : Set S} {Ψ : κ → OpenPartialHomeomorph S ℂ} {ω : ℂ}
    (h : Follows Z Ψ ω C) (hω : ω ^ 4 = 1) : Disjoint (corners Ψ) C := by
  refine disjoint_left.2 ?_
  rintro _ ⟨j, ε, hε, rfl⟩
  obtain ⟨r, g, hr, -, hg⟩ := h.exists_isGraphOn j
  exact hg.corner_notMem hω hε hr.le

end Corners

variable {M : Canon.ClosedOrientedManifold 3} {A : Stage M}
  {o : _root_.Manifold.Orientation (𝓡 3) M.carrier} {f : Flavour}
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}
  {a b : Fin A.diagram.d → Circle → A.diagram.Surface} {Q : Set A.diagram.Surface}

/-- **A guard with more points** off the circles. -/
theorem isGuard_union {C : Set A.diagram.Surface} (h : IsGuard o f s A a b Q)
    (ha : Disjoint C (circleSet a)) (hb : Disjoint C (circleSet b)) :
    IsGuard o f s A a b (Q ∪ C) := by
  obtain ⟨hd, F, G, k, hF, hG, hk, hw⟩ := h
  refine ⟨disjoint_union_left.2 ⟨hd, disjoint_union_right.2 ⟨ha, hb⟩⟩, F, G, k, hF, hG, hk,
    fun v u L hL hv => ?_⟩
  obtain ⟨h1, h2⟩ := hw v u L hL hv
  exact ⟨fun hf m hm => (h1 hf m hm).imp fun _ h => ⟨.inl h.1, h.2⟩, fun hf h0 =>
    ⟨(h2 hf h0).1.imp fun _ h => ⟨.inl h.1, h.2⟩, (h2 hf h0).2.imp fun _ h => ⟨.inl h.1, h.2⟩⟩⟩

end FurtherProofs.ContactClass

end

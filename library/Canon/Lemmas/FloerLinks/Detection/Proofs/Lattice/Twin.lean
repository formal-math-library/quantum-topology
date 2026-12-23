/-
Lemmas only: pieces with the height and the three signs of another.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.EdgeSutures
import Canon.Bridge.Proofs.Sutured.Hierarchy.Induction

/-!
# Twins of a piece

A twin of a piece has its height, its filled sutures and, on the edge, its three signs.  It has
its tautness and its sutures on the components of the edge, and it is a child wherever the piece
is.

## Main results

* `FloerLinks.Lattice.IsTwin.isChildOfWidth`
-/

noncomputable section

open Set Canon.Sutured
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

/-- The second piece has the height, the filled sutures and the three signs on the edge of the
first. -/
def IsTwin (P P₁ : Piece SphereThree) : Prop :=
  P₁.height = P.height ∧ P₁.filled = P.filled ∧
    ∀ x ∈ P.edge, (0 < P₁.sign x ↔ 0 < P.sign x) ∧ (P₁.sign x = 0 ↔ P.sign x = 0)

variable {P P₁ : Piece SphereThree}

/-- Every piece is its own twin. -/
theorem IsTwin.refl (P : Piece SphereThree) : IsTwin P P :=
  ⟨rfl, rfl, fun _ _ => ⟨Iff.rfl, Iff.rfl⟩⟩

namespace IsTwin

variable (h : IsTwin P P₁)
include h

/-- Twins have one edge. -/
theorem edge_eq : P₁.edge = P.edge := by simp only [Piece.edge, h.1]

/-- Twins have one side. -/
theorem side_eq : P₁.side = P.side := by simp only [Piece.side, h.1]

/-- Twins have the same sutures. -/
theorem sutures_eq : P₁.sutures = P.sutures := by
  ext x
  simp only [Piece.sutures, h.1, mem_ofPred_eq]
  exact and_congr_right fun hx => (h.2.2 x hx).2

/-- Twins have one positive part. -/
theorem rPlus_eq : P₁.rPlus = P.rPlus := by
  ext x
  simp only [Piece.rPlus, h.1, mem_ofPred_eq]
  refine and_congr_right fun hx => ?_
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, eq_comm, eq_comm (a := (0 : ℝ))]
  exact or_congr (h.2.2 x hx).1 (h.2.2 x hx).2

/-- Twins have one negative part. -/
theorem rMinus_eq : P₁.rMinus = P.rMinus := by
  ext x
  simp only [Piece.rMinus, h.1, mem_ofPred_eq]
  refine and_congr_right fun hx => ?_
  rw [← not_lt, ← not_lt, (h.2.2 x hx).1]

/-- A twin of a taut piece is taut. -/
theorem isTaut (ht : P.IsTaut) : P₁.IsTaut where
  spheresBoundBalls := by rw [h.1]; exact ht.spheresBoundBalls
  balanced := by rw [h.rPlus_eq, h.rMinus_eq]; exact ht.balanced
  chi_le g hg := by
    have hside := h.side_eq
    rw [hside, h.rPlus_eq]
    refine ht.chi_le g ⟨hg.contMDiff, fun x hx => hg.regular x (by rwa [h.1]),
      fun x hx hgx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · have := hg.transverse x (by rwa [h.1]) hgx
      rwa [h.1] at this
    · rw [hg.zero_iff x (by rwa [h.1]), (h.2.2 x hx).2]
    · rw [hg.pos_iff x (by rwa [h.1]), (h.2.2 x hx).1]
    · have := hg.not_sphere x (by rwa [hside])
      rwa [hside] at this

/-- A twin has sutures on every component of the edge if the piece has. -/
theorem hasEdgeSutures (hE : P.HasEdgeSutures) : P₁.HasEdgeSutures := by
  unfold Piece.HasEdgeSutures at hE ⊢
  rwa [h.edge_eq, h.sutures_eq]

/-- **A twin is a child wherever the piece is.** -/
theorem isChildOfWidth {Q : Piece SphereThree} {φ : SphereThree → ℂ} {ε : ℝ}
    (hP : Q.IsChildOfWidth φ ε P) : Q.IsChildOfWidth φ ε P₁ := by
  obtain ⟨ha, hside, hU, hsign, hfill⟩ := hP
  refine ⟨ha, ?_, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rwa [h.side_eq]
  · rwa [h.side_eq, h.1]
  · rw [h.edge_eq] at hx
    exact ⟨(h.2.2 x hx).1.trans (hsign x hx).1, (h.2.2 x hx).2.trans (hsign x hx).2⟩
  · rw [h.sutures_eq] at hx
    rw [h.2.1]
    exact hfill x hx

end IsTwin

/-- A child of a piece with nothing to fill has nothing to fill. -/
theorem filled_eq_empty_of_isChildOfWidth {Q P' : Piece SphereThree} {φ : SphereThree → ℂ} {ε : ℝ}
    (hf : Q.filled = ∅) (hc : Q.IsChildOfWidth φ ε P') : P'.filled = ∅ :=
  eq_empty_of_forall_notMem fun x hx => by
    obtain ⟨y, -, hy | ⟨-, c, -, -, -, -, hfill, -⟩⟩ :=
      (hc.2.2.2.2 x (P'.filled_subset hx)).1 hx
    · simp [hf] at hy
    · simpa [hf] using hfill 1

end FloerLinks.Lattice

end

/-
Drawings of one link have one comparison.
-/
import Canon.Lemmas.FloerLinks.SameLink.Proofs.Assembly
import Canon.Lemmas.FloerLinks.TraceMatching.Proofs.Unique

/-!
# Comparisons exist

A chain of isotopy maps along which a link rests is a comparison, and any two drawings of one link
are joined by such chains, so they have exactly one comparison.

## Main results

* `FloerLinks.TraceMatching.exists_comparison_of_isJoined`: a chain gives a comparison.
* `FloerLinks.TraceMatching.hasComparisons`: **one comparison**.
-/

noncomputable section

open Set GlFoam FoamCat CategoryTheory FloerLinks.LocalMaps
open scoped Manifold

namespace FloerLinks.TraceMatching

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {L : Canon.Link}

/-- A drawing of a link as a diagram drawn on it read with period `2π`. -/
abbrev toDrawing (A : Drawn L) : SameLink.Drawing (Knot.Link.ofPeriodOne L (Equiv.refl _)) :=
  ⟨A.diagram, A.chart, A.uncoloured, A.apart, A.draws⟩

/-- A diagram drawn on a link read with period `2π` as a drawing of the link. -/
abbrev ofDrawing (a : SameLink.Drawing (Knot.Link.ofPeriodOne L (Equiv.refl _))) : Drawn L :=
  ⟨a.diagram, a.uncoloured, a.apart, a.chart, a.draws⟩

/-- **A chain gives a comparison.** -/
theorem exists_comparison_of_isJoined {A B : Drawn L}
    (h : SameLink.Drawing.IsJoined N (toDrawing A) (toDrawing B)) :
    ∃ φ : A.kom N ⟶ B.kom N, IsComparison A B φ := by
  suffices key : ∀ b, Relation.ReflTransGen (SameLink.Drawing.Step N) (toDrawing A) b →
      ∃ φ : A.kom N ⟶ (ofDrawing b).kom N, IsComparison A (ofDrawing b) φ from key _ h.1
  intro b hb
  induction hb with
  | refl => exact ⟨_, .refl A⟩
  | tail _ hs ih =>
    obtain ⟨φ, hφ⟩ := ih
    obtain ⟨ψ, σ, F, H, hF, hH, hdraw, h₀, h₁⟩ := hs
    exact ⟨_, hφ.trans (.step (A := ofDrawing _) (B := ofDrawing _) H hF hH hdraw h₀ h₁)⟩

variable (N) in
/-- **Drawings of one link have one comparison.** -/
theorem hasComparisons : HasComparisons N :=
  ⟨fun _ A B => exists_comparison_of_isJoined (SameLink.isJoined N (toDrawing A) (toDrawing B)),
    fun _ => comparison_unique⟩

end FloerLinks.TraceMatching

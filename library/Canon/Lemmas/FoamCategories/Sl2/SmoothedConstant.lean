/-
Functions that are constant along the circles of a smoothed sliced link diagram.
-/
import Canon.Diagram.StripTangle
import Canon.Lemmas.FoamCategories.Sl2.SmoothedWord

/-!
# Functions constant along a smoothed word

Let a function on the points of the lines of a sliced link diagram take equal values at two
points whenever a smoothed piece joins them.  Then it has one value on each circle of the state.
It is how the dots at the points of a resolved diagram become variables of its circles.

## Main results

* `FoamCat.IsArcAt.eq_of_constant`: one value on each circle.
* `FoamCat.isConstantAlong_of_pad`: the hypothesis for a row with one piece among vertical strands.
-/

namespace FoamCat

open Diagram Sliced

variable {α : Type*} {w : List (List Elementary)} {D : PD} {s : D.State}

/-- The point of a line at an end of a piece, the line `j` lying over the row `j`. -/
def linePoint (g : ℕ × Bool × ℕ) : ℕ × ℕ :=
  (g.1 + if g.2.1 then 0 else 1, g.2.2)

/-- The two sides of a line are one point. -/
theorem linePoint_cross (hw : IsSliced w 0 0) {g : ℕ × Bool × ℕ} (hg : IsEnd w g) :
    linePoint (Sliced.cross g) = linePoint g := by
  have ho := hg.isOuter hw
  obtain ⟨j, b, a⟩ := g
  cases b
  · simp [linePoint, Sliced.cross]
  · simp only [isOuter, if_true, decide_eq_false_iff_not] at ho
    simp [linePoint, Sliced.cross, show j - 1 + 1 = j by omega]

/-- The function `F` on the points of the lines has equal values at the two ends of each piece
of the word smoothed by `σ`. -/
def IsConstantAlong (w : List (List Elementary)) (σ : ℕ → Bool) (F : ℕ × ℕ → α) : Prop :=
  ∀ j s₁ e s₂, w[j]? = some (s₁ ++ e :: s₂) → ∀ side, ∀ loc < e.ends side,
    F (linePoint (j, (smoothThrough (σ (crossingsBefore w j s₁)) e (side, loc)).1,
        simpleEnds s₁ (smoothThrough (σ (crossingsBefore w j s₁)) e (side, loc)).1 +
          (smoothThrough (σ (crossingsBefore w j s₁)) e (side, loc)).2)) =
      F (linePoint (j, side, simpleEnds s₁ side + loc))

/-- **A function constant along the smoothed pieces has one value on each circle.** -/
theorem IsArcAt.eq_of_constant (hw : IsSliced w 0 0) (hD : toPD w = D) {F : ℕ × ℕ → α}
    (hF : IsConstantAlong w (stateBit s) F) {g g' : ℕ × Bool × ℕ} (hg : IsEnd w g)
    (hg' : IsEnd w g') {e e' : D.Edge} (he : IsArcAt w g e) (he' : IsArcAt w g' e')
    (h : D.circleOf s e = D.circleOf s e') : F (linePoint g) = F (linePoint g') := by
  classical
  obtain ⟨β, hβ, -⟩ := exists_isFlipping (s := s) hw hD fun _ => false
  let P : ℕ × Bool × ℕ → Bool := fun x => decide (F (linePoint x) = F (linePoint g))
  have hβ' : IsFlipping w (stateBit s) fun x => xor (β x) (P x) := by
    refine ⟨fun x hx => ?_, fun j s₁ p s₂ hrow side loc hloc => ?_⟩
    · simp only [P]
      rw [linePoint_cross hw hx, hβ.cross _ hx, Bool.not_xor]
    · simp only [P]
      rw [hF j s₁ p s₂ hrow side loc hloc, hβ.piece j s₁ p s₂ hrow side loc hloc, Bool.not_xor]
  have hx : ∀ a b : Bool, xor a (xor a b) = b := by decide
  have h₁ := he.xor_circle hw hD hg hβ hβ'
  have h₂ := he'.xor_circle hw hD hg' hβ hβ'
  simp only [hx] at h₁ h₂
  rw [h, ← h₂] at h₁
  exact (of_decide_eq_true (h₁.symm.trans (decide_eq_true rfl))).symm

/-- A row with one piece among vertical strands: equal values along the strands and at the
smoothed ends of the piece. -/
theorem isConstantAlong_of_pad {σ : ℕ → Bool} {F : ℕ × ℕ → α}
    (h : ∀ j < w.length, ∃ p q e, w[j]? = some (pad p q [e]) ∧
      (∀ a < p, F (j, a) = F (j + 1, a)) ∧
      (∀ a < q, F (j, p + e.ends true + a) = F (j + 1, p + e.ends false + a)) ∧
      ∀ x : Bool × ℕ, x.2 < e.ends x.1 →
        F (linePoint (j, (smoothThrough (σ (crossingsBefore w j [])) e x).1,
            p + (smoothThrough (σ (crossingsBefore w j [])) e x).2)) =
          F (linePoint (j, x.1, p + x.2))) :
    IsConstantAlong w σ F := by
  intro j s₁ e' s₂ hrow side loc hloc
  obtain ⟨p, q, e, hpad, hleft, hright, hmid⟩ := h j (List.getElem?_eq_some_iff.1 hrow).1
  rw [hpad, Option.some_inj, pad, List.append_assoc] at hrow
  have hid : ∀ n b, simpleEnds (List.replicate n Elementary.id) b = n := fun n b => by
    simp [simpleEnds, Elementary.ends]
  have hcount : ∀ n, (List.replicate n Elementary.id).countP Elementary.isCross = 0 := fun n => by
    simp [List.countP_replicate, Elementary.isCross]
  rcases Nat.lt_trichotomy s₁.length p with hlt | heq | hgt
  · -- a strand on the left
    obtain ⟨hs₁, he'⟩ : s₁ = List.replicate s₁.length .id ∧ e' = .id := by
      have h₁ := congrArg (List.take s₁.length) hrow
      have h₂ := congrArg (fun l => l[s₁.length]?) hrow
      simp [List.take_append_of_le_length, hlt.le, List.getElem?_append_left, hlt] at h₁ h₂
      exact ⟨h₁.symm, h₂.symm⟩
    subst he'
    rw [hs₁]
    simp only [Elementary.ends] at hloc
    obtain rfl : loc = 0 := by omega
    cases side <;>
      simp [linePoint, smoothThrough, Elementary.through, hid, hleft _ hlt]
  · -- the piece
    obtain ⟨hs₁, rest⟩ := List.append_inj hrow.symm (by simpa using heq)
    obtain ⟨rfl, -⟩ : e' = e ∧ s₂ = List.replicate q .id := by simpa using rest
    subst hs₁
    simpa [crossingsBefore, hcount, hid] using hmid (side, loc) hloc
  · -- a strand on the right
    obtain ⟨n, hn⟩ : ∃ n, s₁.length = p + 1 + n := ⟨_, (Nat.add_sub_cancel' hgt).symm⟩
    have hlen := congrArg List.length hrow
    simp at hlen
    have hnq : n < q := by omega
    have h₁ := congrArg (List.take s₁.length) hrow
    have h₂ := congrArg (fun l => l[s₁.length]?) hrow
    simp [hn, List.take_append, List.getElem?_append, show ¬ p + 1 + n < p by omega,
      show p + 1 + n - p = n + 1 by omega, hnq, Nat.min_eq_left hnq.le] at h₁ h₂
    rw [← hn, Nat.min_eq_right hgt.le] at h₁
    subst h₂
    simp only [Elementary.ends] at hloc
    obtain rfl : loc = 0 := by omega
    rw [← h₁]
    cases side <;> simp [linePoint, smoothThrough, Elementary.through, simpleEnds_append_cons,
      hid, hright _ hnq]

end FoamCat

/-
Colourings at the corners of a triangle that are read off its legs.
-/
import Canon.Lemmas.FloerLinks.Sweep.DotSlide
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdMiddleColours

/-!
# Colourings read off the legs of a triangle

Three crossings of a braid-like triangle have six legs.  A colouring of a resolution is known
from its pigments on the legs and away from the triangle when the middle crossing is a thick edge
and either the first is smoothed, or it is a thick edge too and at the middle one each strand keeps
its pigment.  The signs of the crossings play no part.

* `FurtherProofs.LasagnaBraid.AgreeAway`: equal pigments at the legs and away from the triangle.
* `FurtherProofs.LasagnaBraid.AgreeAway.eq_of_smooth_first`,
  `FurtherProofs.LasagnaBraid.AgreeAway.eq_of_keep`: the two cases.
-/

open GlFoam GlFoam.DrawnDiagram FloerLinks.Sweep

noncomputable section

namespace FurtherProofs.LasagnaBraid

set_option maxSynthPendingDepth 3

variable {N : ℕ} {D : DrawnDiagram}

/-- Two pairs of pigments are one in the order given by one inequality. -/
theorem eq_of_pair {p q r s : Fin N} (h : ({p} : Finset (Fin N)) ∪ {q} = {r} ∪ {s}) (hrq : r ≠ q) :
    p = r ∧ q = s := by
  simp only [Finset.ext_iff, Finset.mem_union, Finset.mem_singleton] at h
  have := h r
  have := h q
  grind

section Crossing

variable (hD : D.IsUncoloured) (x : Coloured N D) (d : Fin D.numCrossings) (b : Bool)
include hD

/-- Each end of a crossing carries one pigment. -/
theorem exists_pigment_ends : (∃ p, pigments x (D.entryPiece (d, b)) = {p}) ∧
    ∃ p, pigments x (D.exitPiece (d, b)) = {p} := by
  cases b
  exacts [⟨exists_pigment_end hD x d (k := 1) (by decide),
      exists_pigment_end hD x d (k := 7) (by decide)⟩,
    ⟨exists_pigment_end hD x d (k := 0) (by decide),
      exists_pigment_end hD x d (k := 6) (by decide)⟩]

/-- At a smoothed crossing what comes in on one side leaves on the other. -/
theorem ends_of_smooth (h : (x.1 d : ℕ) = 0) :
    pigments x (D.entryPiece (d, b)) = pigments x (D.exitPiece (d, !b)) :=
  (isPieceColouring_pigments x).entry_eq_exit (by simp [pieceThickness_smooth hD h])
    (by simp [pieceThickness_smooth hD h]) b

/-- At a thick edge two different pigments come in and the same two leave. -/
theorem ends_of_thick (h : (x.1 d : ℕ) = 1) :
    pigments x (D.entryPiece (d, b)) ∪ pigments x (D.entryPiece (d, !b)) =
        pigments x (D.exitPiece (d, b)) ∪ pigments x (D.exitPiece (d, !b)) ∧
      Disjoint (pigments x (D.entryPiece (d, b))) (pigments x (D.entryPiece (d, !b))) ∧
      Disjoint (pigments x (D.exitPiece (d, b))) (pigments x (D.exitPiece (d, !b))) := by
  obtain ⟨d₁, d₂, -, -, h₂, h₂'⟩ := (isPieceColouring_pigments x).disjoint (c := d)
    (by simp [pieceThickness_crossing hD h])
  cases b
  · exact ⟨by
      simpa [entryPiece, exitPiece, Finset.union_comm] using h₂.symm.trans h₂', d₁.symm, d₂.symm⟩
  · exact ⟨h₂.symm.trans h₂', d₁, d₂⟩

/-- Where the weight vanishes each strand keeps its pigment. -/
theorem ends_of_weight (h : slideWeight d x = 0) :
    pigments x (D.entryPiece (d, b)) = pigments x (D.exitPiece (d, b)) := by
  rw [slideWeight_eq_zero_iff hD] at h
  cases b
  · rcases pigments_union hD x d with ⟨h₁, h₀⟩ | ⟨h₁, -⟩
    · exact h₁.trans (h.symm.trans h₀)
    · exact h₁
  · exact h

end Crossing

/-- The ends of a crossing determine the pigments on all its pieces. -/
theorem pigments_eq_of_ends (hD : D.IsUncoloured) {x y : Coloured N D} (hs : x.1 = y.1)
    (d : Fin D.numCrossings)
    (h : ∀ b, pigments x (D.entryPiece (d, b)) = pigments y (D.entryPiece (d, b)) ∧
      pigments x (D.exitPiece (d, b)) = pigments y (D.exitPiece (d, b))) (k : Fin 8) :
    pigments x (.inr (d, k)) = pigments y (.inr (d, k)) := by
  classical
  have e₀ : pigments x (.inr (d, 0)) = pigments y (.inr (d, 0)) := (h true).1
  have e₁ : pigments x (.inr (d, 1)) = pigments y (.inr (d, 1)) := (h false).1
  have e₆ : pigments x (.inr (d, 6)) = pigments y (.inr (d, 6)) := (h true).2
  have e₇ : pigments x (.inr (d, 7)) = pigments y (.inr (d, 7)) := (h false).2
  have hx := isPieceColouring_pigments x
  have hy := isPieceColouring_pigments y
  have hempty : ∀ j, D.pieceThickness x.1 (.inr (d, j)) = 0 →
      pigments x (.inr (d, j)) = pigments y (.inr (d, j)) := fun j hj => by
    rw [hx.eq_empty hj, hy.eq_empty (hs ▸ hj)]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (choice_le_one hD x.1 d) with hd | hd
  · have hd' : (y.1 d : ℕ) = 0 := by rw [← hs]; exact hd
    have z : ∀ r : D.State, (r d : ℕ) = 0 → D.pieceThickness r (.inr (d, 4)) = 0 ∧
        D.pieceThickness r (.inr (d, 5)) = 0 := fun r hr => by simp [pieceThickness_smooth hD hr]
    obtain ⟨-, -, p₂, p₃⟩ := hx.straight (z _ hd).1 (z _ hd).2
    obtain ⟨-, -, q₂, q₃⟩ := hy.straight (z _ hd').1 (z _ hd').2
    fin_cases k
    exacts [e₀, e₁, p₂.trans (e₀.trans q₂.symm), p₃.trans (e₁.trans q₃.symm),
      hempty 4 (z _ hd).1, hempty 5 (z _ hd).2, e₆, e₇]
  · have hd' : (y.1 d : ℕ) = 1 := by rw [← hs]; exact hd
    have z : ∀ r : D.State, (r d : ℕ) = 1 → D.pieceThickness r (.inr (d, 3)) = 0 := fun r hr => by
      simp [pieceThickness_crossing hD hr]
    obtain ⟨-, -, p₄, p₅, p₂, -⟩ := hx.disjoint (z _ hd)
    obtain ⟨-, -, q₄, q₅, q₂, -⟩ := hy.disjoint (z _ hd')
    fin_cases k
    exacts [e₀, e₁, p₂.trans ((congrArg₂ (· ∪ ·) e₀ e₁).trans q₂.symm), hempty 3 (z _ hd),
      p₄.trans (e₁.trans q₄.symm), p₅.trans (e₆.trans q₅.symm), e₆, e₇]

variable {l : Bool} {c : Fin 3 → Fin D.numCrossings} {x y : Coloured N D}

/-- Equal pigments on the six legs of a triangle and away from it, in one resolution. -/
structure AgreeAway (D : DrawnDiagram) (l : Bool) (c : Fin 3 → Fin D.numCrossings)
    (x y : Coloured N D) : Prop where
  /-- The resolution is one. -/
  state : x.1 = y.1
  /-- The pieces off the three crossings, once what leaves these is known. -/
  away : (∀ i b, pigments x (D.exitPiece (c i, b)) = pigments y (D.exitPiece (c i, b))) →
    ∀ p : D.Piece, (∀ i k, p ≠ .inr (c i, k)) → pigments x p = pigments y p
  /-- The legs that come into the first crossing. -/
  entry_first : ∀ b, pigments x (D.entryPiece (c 0, b)) = pigments y (D.entryPiece (c 0, b))
  /-- The leg that comes into the second. -/
  entry_second : pigments x (D.entryPiece (c 1, !l)) = pigments y (D.entryPiece (c 1, !l))
  /-- The leg that leaves the second. -/
  exit_second : pigments x (D.exitPiece (c 1, l)) = pigments y (D.exitPiece (c 1, l))
  /-- The legs that leave the last. -/
  exit_last : ∀ b, pigments x (D.exitPiece (c 2, b)) = pigments y (D.exitPiece (c 2, b))

namespace AgreeAway

variable (h : D.IsBraidTriangle l c) (hD : D.IsUncoloured) (ha : AgreeAway D l c x y)
include h

/-- The arcs inside the triangle. -/
theorem arcs (z : Coloured N D) :
    pigments z (D.entryPiece (c 1, l)) = pigments z (D.exitPiece (c 0, l)) ∧
      pigments z (D.entryPiece (c 2, !l)) = pigments z (D.exitPiece (c 1, !l)) ∧
      pigments z (D.entryPiece (c 2, l)) = pigments z (D.exitPiece (c 0, !l)) := by
  have hκ := isPieceColouring_pigments z
  have hg := D.isThinning_pieceThickness z.1
  exact ⟨h.arc₀₁ ▸ hκ.entryPiece_arcEnd hg (c 0, l), h.arc₁₂ ▸ hκ.entryPiece_arcEnd hg (c 1, !l),
    h.arc₀₂ ▸ hκ.entryPiece_arcEnd hg (c 0, !l)⟩

include hD ha

/-- **The inner arcs tell the colourings apart.** -/
theorem eq_of_exits (h₁ : pigments x (D.exitPiece (c 0, l)) = pigments y (D.exitPiece (c 0, l)))
    (h₂ : pigments x (D.exitPiece (c 0, !l)) = pigments y (D.exitPiece (c 0, !l)))
    (h₃ : pigments x (D.exitPiece (c 1, !l)) = pigments y (D.exitPiece (c 1, !l))) : x = y := by
  classical
  obtain ⟨x₁, x₂, x₃⟩ := arcs h x
  obtain ⟨y₁, y₂, y₃⟩ := arcs h y
  obtain ⟨-, hout, hin₀, hin₁, hout₁, hout₂⟩ := id ha
  have both : ∀ {φ : Bool → Prop}, φ l → φ (!l) → ∀ b, φ b := fun hl hl' b => by
    rcases Bool.eq_or_eq_not b l with rfl | rfl <;> assumption
  have ends : ∀ i b, pigments x (D.entryPiece (c i, b)) = pigments y (D.entryPiece (c i, b)) ∧
      pigments x (D.exitPiece (c i, b)) = pigments y (D.exitPiece (c i, b)) := by
    intro i
    fin_cases i
    exacts [both ⟨hin₀ l, h₁⟩ ⟨hin₀ (!l), h₂⟩,
      both ⟨x₁.trans (h₁.trans y₁.symm), hout₁⟩ ⟨hin₁, h₃⟩,
      both ⟨x₃.trans (h₂.trans y₃.symm), hout₂ l⟩ ⟨x₂.trans (h₃.trans y₂.symm), hout₂ (!l)⟩]
  refine coloured_ext ha.state (funext fun p => ?_)
  by_cases hp : ∃ i k, p = .inr (c i, k)
  · obtain ⟨i, k, rfl⟩ := hp
    exact pigments_eq_of_ends hD ha.state (c i) (ends i) k
  · simp only [not_exists] at hp
    exact hout (fun i b => (ends i b).2) p hp

/-- **The first crossing smoothed and the second a thick edge.** -/
theorem eq_of_smooth_first (h₀ : (x.1 (c 0) : ℕ) = 0) (h₁ : (x.1 (c 1) : ℕ) = 1) : x = y := by
  have hy₀ : (y.1 (c 0) : ℕ) = 0 := by rw [← ha.state]; exact h₀
  have hy₁ : (y.1 (c 1) : ℕ) = 1 := by rw [← ha.state]; exact h₁
  have e : ∀ b, pigments x (D.exitPiece (c 0, !b)) = pigments y (D.exitPiece (c 0, !b)) := fun b =>
    (ends_of_smooth hD x _ b h₀).symm.trans
      ((ha.entry_first b).trans (ends_of_smooth hD y _ b hy₀))
  have el : pigments x (D.exitPiece (c 0, l)) = pigments y (D.exitPiece (c 0, l)) := by
    simpa using e (!l)
  obtain ⟨ux, -, dx⟩ := ends_of_thick hD x (c 1) l h₁
  obtain ⟨uy, -, dy⟩ := ends_of_thick hD y (c 1) l hy₁
  refine ha.eq_of_exits h hD el (e l) ?_
  rw [← Finset.union_sdiff_cancel_left dx, ← Finset.union_sdiff_cancel_left dy, ← ux, ← uy,
    (arcs h x).1, (arcs h y).1, el, ha.entry_second, ha.exit_second]

/-- **Two thick edges, the strands straight at the second.** -/
theorem eq_of_keep (h₀ : (x.1 (c 0) : ℕ) = 1) (h₁ : (x.1 (c 1) : ℕ) = 1)
    (w₁ : slideWeight (c 1) y = 0) : x = y := by
  have hy₀ : (y.1 (c 0) : ℕ) = 1 := by rw [← ha.state]; exact h₀
  have hy₁ : (y.1 (c 1) : ℕ) = 1 := by rw [← ha.state]; exact h₁
  obtain ⟨u, hu⟩ := (exists_pigment_ends hD x (c 0) l).2
  obtain ⟨s, hs⟩ := (exists_pigment_ends hD x (c 1) (!l)).2
  obtain ⟨q, hq⟩ := (exists_pigment_ends hD y (c 1) (!l)).1
  obtain ⟨r, hr⟩ := (exists_pigment_ends hD y (c 0) l).2
  have y₁ := (arcs h y).1
  obtain ⟨ux, -, -⟩ := ends_of_thick hD x (c 1) l h₁
  obtain ⟨-, dy, -⟩ := ends_of_thick hD y (c 1) l hy₁
  rw [(arcs h x).1, ha.entry_second, hq, hu, hs, ha.exit_second,
    ← ends_of_weight hD y _ l w₁, y₁, hr] at ux
  rw [y₁, hr, hq, Finset.disjoint_singleton] at dy
  obtain ⟨rfl, rfl⟩ := eq_of_pair ux dy
  have el : pigments x (D.exitPiece (c 0, l)) = pigments y (D.exitPiece (c 0, l)) :=
    hu.trans hr.symm
  refine ha.eq_of_exits h hD el ?_ (hs.trans (hq.symm.trans (ends_of_weight hD y _ _ w₁)))
  obtain ⟨u₀, -, d₀⟩ := ends_of_thick hD x (c 0) l h₀
  obtain ⟨v₀, -, d₀'⟩ := ends_of_thick hD y (c 0) l hy₀
  rw [← Finset.union_sdiff_cancel_left d₀, ← Finset.union_sdiff_cancel_left d₀', ← u₀, ← v₀, el,
    ha.entry_first, ha.entry_first]

end AgreeAway

end FurtherProofs.LasagnaBraid

end

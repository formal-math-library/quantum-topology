/-
Diagrams redrawn around a model.
-/
import Canon.Lemmas.FloerLinks.MoveStep.Placement.TightChains
import Canon.Lemmas.FoamCategories.Lasagna.Insertion

/-!
# Redrawn diagrams

A redrawing of a diagram keeps what is outside a disc and has inside it a tangle in a smaller
disc with connectors between the two circles.

## Main definitions and results

* `FloerLinks.MovePlacement.IsRedrawing`: such diagrams.
* `FloerLinks.MovePlacement.IsRedrawing.crossingsApart`: their crossings are drawn apart.
* `FloerLinks.MovePlacement.IsRedrawing.insertion`: the other side of a redrawn move.
-/

noncomputable section

open Set GlFoam FoamCat

namespace FloerLinks.MovePlacement

/-- The ends of the `s`-th segment of the `i`-th connector, run inwards for `false` and outwards
for `true`. -/
def connectorEnds (v : ℕ → ℕ → ℝ × ℝ) (b : Bool) (i s : ℕ) : (ℝ × ℝ) × ℝ × ℝ :=
  if b then (v i (s + 1), v i s) else (v i s, v i (s + 1))

/-- Outside of the disc of radius `r` the diagram `E` has what `D` has outside that of radius `R`
and the `K` segments of the `n` connectors `v`, and inside what `S` has there. -/
structure IsRedrawing (E D S : DrawnDiagram) (c : ℝ × ℝ) (R r : ℝ) (m : ℕ) {n : ℕ} (K : ℕ)
    (side : Fin n → Bool) (v : ℕ → ℕ → ℝ × ℝ) : Prop where
  outside : {x | ∃ e, ¬InDisc E (roundDisc c r) e ∧ x = (E.tail e, E.head e)} =
    {x | ∃ e, ¬InDisc D (roundDisc c R) e ∧ x = (D.tail e, D.head e)} ∪
      {x | ∃ i : Fin n, ∃ s < K, x = connectorEnds v (side i) i s}
  inside : SameInside S E (roundDisc c r) 0 m
  fits : FitsDisc E (roundDisc c r) m
  corner : ∀ (x : Fin E.numCrossings) (y : Fin D.numCrossings), (x : ℕ) = y → (x : ℕ) < m →
    E.tail (E.overEdge x) = D.tail (D.overEdge y) ∧
      E.head (E.overEdge x) = D.head (D.overEdge y) ∧
      E.tail (E.underEdge x) = D.tail (D.underEdge y) ∧
      E.head (E.underEdge x) = D.head (D.underEdge y)

namespace IsRedrawing

variable {E E' D D' S S' : DrawnDiagram} {c : ℝ × ℝ} {R r : ℝ} {m n K : ℕ}
  {side : Fin n → Bool} {v : ℕ → ℕ → ℝ × ℝ}

/-- Where the tangle is changed for another, the outside changed likewise, the diagram is a
redrawing again. -/
theorem insertion (h : IsRedrawing E D S c R r m K side v)
    (hE : AgreeOutside E E' (roundDisc c r) m) (hS : SameInside S' E' (roundDisc c r) 0 m)
    (hD : AgreeOutside D D' (roundDisc c R) m) : IsRedrawing E' D' S' c R r m K side v where
  outside := by
    rw [← hE.2.2.2.2.2.2.2.1, ← hD.2.2.2.2.2.2.2.1, h.outside]
  inside := hS
  fits := hE.2.2.2.2.2.2.1
  corner x' y' he hlt := by
    obtain ⟨x, hx⟩ : ∃ x : Fin E.numCrossings, (x : ℕ) = x' :=
      ⟨⟨x', hlt.trans_le h.fits.1⟩, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y : Fin D.numCrossings, (y : ℕ) = y' :=
      ⟨⟨y', (he ▸ hlt).trans_le hD.2.2.2.2.2.1.1⟩, rfl⟩
    obtain ⟨a₁, a₂, a₃, a₄⟩ := h.corner x y (by omega) (by omega)
    obtain ⟨b₁, b₂, b₃, b₄⟩ := hE.2.2.2.2.2.2.2.2 x x' hx (by omega)
    obtain ⟨d₁, d₂, d₃, d₄⟩ := hD.2.2.2.2.2.2.2.2 y y' hy (by omega)
    exact ⟨b₁.symm.trans (a₁.trans d₁), b₂.symm.trans (a₂.trans d₂), b₃.symm.trans (a₃.trans d₃),
      b₄.symm.trans (a₄.trans d₄)⟩

/-- A segment of a crossing is one of a crossing outside or one of a crossing of the tangle. -/
theorem of_not_isPlain (h : IsRedrawing E D S c R r m K side v) (hR : 0 < R)
    (hD : FitsDisc D (roundDisc c R) m) {e : Fin E.numEdges} (he : ¬E.IsPlain e) :
    (∃ d, ¬InDisc D (roundDisc c R) d ∧ ¬D.IsPlain d ∧ D.tail d = E.tail e ∧
      D.head d = E.head e) ∨
      ∃ f, InDisc S (roundDisc c r) f ∧ ¬S.IsPlain f ∧ InDisc E (roundDisc c r) e ∧
        S.tail f = E.tail e ∧ S.head f = E.head e := by
  simp only [DrawnDiagram.IsPlain, not_forall, not_and_or, not_not] at he
  obtain ⟨x, hx⟩ := he
  by_cases hlt : (x : ℕ) < m
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := h.corner x ⟨x, hlt.trans_le hD.1⟩ rfl hlt
    obtain ⟨ho, hu⟩ := not_inDisc_of_outer (strictConvex_roundDisc c R).convex
      ⟨c, lt_mem_interior (by simp; positivity)⟩ hD (c := ⟨x, hlt.trans_le hD.1⟩) hlt
    rcases hx with rfl | rfl
    exacts [.inl ⟨_, ho, fun q => (q _).1 rfl, h₁.symm, h₂.symm⟩,
      .inl ⟨_, hu, fun q => (q _).2 rfl, h₃.symm, h₄.symm⟩]
  · obtain ⟨hin₁, hin₂⟩ := h.fits.2.2.2 x (not_lt.1 hlt)
    obtain ⟨-, hcard, hcr⟩ := h.inside
    have hxlt := x.isLt
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hcr ⟨x - m, by omega⟩ x (Nat.zero_le _) (by simp; omega)
    rcases hx with rfl | rfl
    exacts [.inr ⟨_, ⟨h₁ ▸ hin₁.1, h₂ ▸ hin₁.2⟩, fun q => (q _).1 rfl, hin₁, h₁, h₂⟩,
      .inr ⟨_, ⟨h₃ ▸ hin₂.1, h₄ ▸ hin₂.2⟩, fun q => (q _).2 rfl, hin₂, h₃, h₄⟩]

/-- The crossings of a redrawing are apart if those of the two diagrams are. -/
theorem crossingsApart (h : IsRedrawing E D S c R r m K side v) (hr : 0 < r) (hrR : r < R)
    (hD : FitsDisc D (roundDisc c R) m) (aD : CrossingsApart D) (aS : CrossingsApart S) :
    CrossingsApart E := by
  have hR := hr.trans hrR
  have hfar : ∀ d, ¬InDisc D (roundDisc c R) d → D.tail d ∉ roundDisc c r ∧
      D.head d ∉ roundDisc c r := fun d hd => by
    constructor <;> intro hin <;> rw [mem_roundDisc_iff hr.le] at hin <;>
      refine notMem_interior_of_not_inDisc hD hd ?_
        ((mem_interior_roundDisc_iff hR).2 (hin.trans_lt hrR))
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  intro e e' hnext
  by_contra! hne
  rcases h.of_not_isPlain hR hD hne.1 with ⟨d, hd, pd, td, ed⟩ | ⟨f, -, pf, fin, tf, ef⟩ <;>
    rcases h.of_not_isPlain hR hD hne.2 with ⟨d', hd', pd', td', ed'⟩ | ⟨f', -, pf', fin', tf', ef'⟩
  · exact (aD d d' (td'.trans (hnext.trans ed.symm))).elim pd pd'
  · exact (hfar d hd).2 (ed ▸ hnext ▸ fin'.1)
  · exact (hfar d' hd').1 (td' ▸ hnext.symm ▸ fin.2)
  · exact (aS f f' (tf'.trans (hnext.trans ef.symm))).elim pf pf'

end IsRedrawing

end FloerLinks.MovePlacement

end

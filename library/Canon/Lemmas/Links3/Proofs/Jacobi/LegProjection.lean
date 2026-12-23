import Canon.Lemmas.Jacobi.DegreeOnePart
import Canon.Lemmas.Jacobi.Forest.LegPart
import Canon.Published3.Jacobi.OpenGrading

/-!
# The grading by the number of legs

The proofs project the space of open Jacobi diagrams onto the parts on which a number attached to
the diagrams has a given value. For the number of legs these are the projections of the official
grading.
-/

namespace Published3.Links.LegProjection

open Jacobi

variable {k : Type*} [CommRing k] {S : Type}

/-- The projection onto the diagrams with `q` legs is the identity on the official parts of the
diagrams with `q` legs and vanishes on the other parts. -/
theorem legPart_apply {n q r : ℕ} {x : TangleSpace k fun _ : S => SiteKind.asterisk}
    (hx : x ∈ openPart k S n r) : TangleSpace.legPart k q x = if r = q then x else 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, h, -, rfl⟩ := hx
    rw [TangleSpace.countPart_of, h]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy]; split_ifs <;> simp
  | smul r x _ hx => rw [map_smul, hx]; split_ifs <;> simp

/-- **The projection onto the diagrams with `q` legs** is the one of the official grading. -/
theorem eq_legPart_iff {q : ℕ} {p : Module.End k (TangleSpace k fun _ : S => SiteKind.asterisk)} :
    p = TangleSpace.legPart k q ↔
      ∀ n r, ∀ x ∈ openPart k S n r, p x = if r = q then x else 0 := by
  refine ⟨fun h n r x hx => h ▸ legPart_apply hx, fun h => TangleSpace.hom_ext fun D => ?_⟩
  rw [TangleSpace.countPart_of]
  refine h D.degree _ _ (Submodule.subset_span ⟨D, rfl, ?_, rfl⟩)
  obtain ⟨r, hr⟩ := D.even_card_halfEdge
  unfold TangleDiagram.degree
  omega

end Published3.Links.LegProjection

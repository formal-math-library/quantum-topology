/-
The relation of the turn at a side of a triangle.
-/
import Canon.Lemmas.FurtherTheory.TriangleFrame.Turn.Pictures

/-!
# The turn at a side

In the stated skein algebra of a triangulated surface without glued sides, an arc that passes from
the side `a` of a triangle to the side `a + 2` is moved to the side `a + 1` between them.  There it
is cut into an arc that ends on this side and an arc that begins there, summed over the states.

## Main results

* `FurtherTheory.TriangleFrame.turn`: the relation between the classes of simple arcs.
-/

open scoped Manifold ContDiff
open Surface Skein

namespace FurtherTheory.TriangleFrame

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ V H} {D : Type*} [TopologicalSpace D]
  [ChartedSpace H D] [IsManifold I ∞ D] {F E : Type*} {R : Type*} [CommRing R] {n : ℕ}
  {o : Manifold.Orientation I D} {τ : IdealTriangulation D F E}

/-- **The turn at a side**: let `x k l s t` be the class of the arcs of the face `f` from the side
`k` to the side `l` with the states `s` and `t`.  The arcs from `a` to `a + 2` are sums of products
of arcs from `a` to `a + 1` and from `a + 1` to `a + 2`. -/
theorem turn (hτ : τ.IsSmooth I o) (hinj : Function.Injective fun p : F × Fin 3 => τ.side p.1 p.2)
    (f : F) {v : Rˣ} {x : Fin 3 → Fin 3 → Fin n → Fin n → StatedSLnSkein n o R v}
    (hx : ∀ k l, k ≠ l → ∀ s t,
      (∃ W : FramedWeb I D n, W.IsSimpleArc (τ.edgeSet (τ.side f k)) (τ.edgeSet (τ.side f l)) s t) ∧
        ∀ W : FramedWeb I D n, W.IsSimpleArc (τ.edgeSet (τ.side f k)) (τ.edgeSet (τ.side f l)) s t →
          StatedSLnSkein.mk o R v W = x k l s t)
    (a : Fin 3) (s t : Fin n) :
    x a (a + 2) s t = ∑ r : Fin n, (↑(SLnSkein.wallConst v r)⁻¹ : R) •
      (x a (a + 1) s r * x (a + 1) (a + 2) r.rev t) := by
  obtain ⟨g, h, hg⟩ := exists_isFaceChart hτ hinj f
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a + 1, (by decide : ∀ a : Fin 3, a = a + 1 + 2) a⟩
  obtain ⟨e1, e2⟩ := (by decide : ∀ b : Fin 3, b + 2 + 1 = b ∧ b + 2 + 2 = b + 1) b
  obtain ⟨n1, n2, n3⟩ := (by decide : ∀ b : Fin 3, b + 2 ≠ b + 1 ∧ b + 2 ≠ b ∧ b ≠ b + 1) b
  rw [e1, e2, ← (hx _ _ n1 s t).2 _ (isSimpleArc_turnWeb hg b s t), mk_turnWeb hg v b s t,
    ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨U, W, hU, hW, e⟩ := (isLegs_legPath b).exists_mk_eq_mul (o := o) hg v contDiffOn_legRise
    legRise_lt ![fun e => bif e then k else s, fun e => bif e then t else k.rev]
  rw [Fin.revPerm_apply, legsWeb, Fin.rev_rev, e, (hx _ _ n2 _ _).2 U hU, (hx _ _ n3 _ _).2 W hW]
  rfl

end FurtherTheory.TriangleFrame

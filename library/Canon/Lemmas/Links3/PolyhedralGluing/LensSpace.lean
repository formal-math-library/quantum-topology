import Canon.Lemmas.Links3.PolyhedralGluing.Decide
import Canon.Lemmas.Links3.PolyhedralGluing.Examples

/-!
# Some spheres in the lens space `L(3, 1)`

* `Published3.PolyhedralGluing.lensSpheres`: three parallel spheres around the vertex, and a small
  sphere around the middle of the edge.
-/

namespace Published3.PolyhedralGluing

/-- The side on which the arc at the crossing `i` of the side `d` ends. The crossings `3` and `4`
belong to the small sphere. -/
def lensArcSide (d : ZMod 3 × Bool) (i : Fin 8) : ZMod 3 × Bool :=
  (if i = 3 ∨ i = 4 then d.1 else if d.2 = decide (i < 3) then d.1 - 1 else d.1 + 1, d.2)

/-- Three parallel spheres around the vertex, which cross every side near both of its ends, and a
small sphere around the middle of the edge. -/
def lensSpheres : (lens 3 1).Surface where
  count _ := 8
  arc p := ⟨lensArcSide p.1 p.2, p.2.rev⟩
  count_flip _ := rfl
  arc_arc := by decide
  arc_ne := by decide
  sameCycle_arc p := by
    have key : ∀ d e : ZMod 3 × Bool, e.2 = d.2 → ∃ n : Fin 3, ((lens 3 1).next ^ n.1) d = e := by
      decide
    obtain ⟨n, hn⟩ := key p.1 (lensArcSide p.1 p.2) rfl
    exact ⟨n.1, by simpa using hn⟩
  passes_arc p q := by
    have h : Nat.card (Place fun _ : ZMod 3 × Bool => 8) ≤ 54 := by simp [Nat.card_eq_fintype_card]
    rw [passes_iff_passesIn _ h, passes_iff_passesIn _ h]
    revert p q
    decide +kernel
  count_glue _ := rfl
  arc_glue := by decide

end Published3.PolyhedralGluing

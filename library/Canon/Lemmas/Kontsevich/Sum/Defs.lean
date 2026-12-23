/-
The picture of a connected sum of two Morse knots, one stacked above the other.
-/
import Canon.Lemmas.Kontsevich.Invariance.Picture

/-!
# Pictures of a sum

Let an upper Morse knot hang above a level `h` except for one cup, a minimum with its two edges,
and let a lower Morse knot lie below `h` except for one cap, a maximum with its two edges.  Their
connected sum along the cup and the cap is the knot that follows the upper knot above `h` and the
lower knot below `h`.  Number the edges of the upper knot so that the edges `p` and `p + 1` of
its `p + 2` edges are the two edges of the cup, the edges of the lower knot so that the edges
`q + 1` and `0` of its `q + 2` edges are the two edges of the cap.  The sum then has the
`p + q + 2` edges

* `0, …, p - 1`: the edges of the upper knot with these numbers;
* `p`: the edge that runs down into the cup, continued below `h` by the edge `0` of the lower
  knot, which runs down from the cap;
* `p + 1, …, p + q`: the edges `1, …, q` of the lower knot;
* `p + q + 1`: the edge `q + 1` of the lower knot, which runs up to the cap, continued above `h`
  by the edge `p + 1` of the upper knot.

`Picture.IsSum` states this relation for three pictures.
-/

namespace Kontsevich

namespace Invariance

/-- The number, among the `p + q + 2` edges of a sum, of the edge that carries the edge number
`i` of the upper picture: `i` itself up to the edge `p`, and the last edge for the edge
`p + 1`. -/
def upperEdge (p q i : ℕ) : ℕ := if i ≤ p then i else i + q

/-- The picture `M` is the sum, along the level `h`, of the upper picture `U` with `p + 2` edges
and the lower picture `L` with `q + 2` edges.  The edge `i` of `U` lies on the edge
`upperEdge p q i` of `M`, the edge `j` of `L` on the edge `p + j` of `M`, with the same
directions; above `h` the edges of `M` are those of `U`, below `h` they are those of `L`; the
edges of `U` other than the last two, which form its cup, do not reach below `h`, and the edges
of `L` other than the first and the last one, which form its cap, do not reach above `h`. -/
structure Picture.IsSum (M U L : Picture) (p q : ℕ) (h : ℝ) : Prop where
  /-- The upper picture has `p + 2` edges. -/
  c_upper : U.c = p + 2
  /-- The lower picture has `q + 2` edges. -/
  c_lower : L.c = q + 2
  /-- The sum has `p + q + 2` edges. -/
  c_sum : M.c = p + q + 2
  /-- The directions of the edges of the sum are those of the upper picture. -/
  up_upper : ∀ (i : Fin U.c) (e : Fin M.c), (e : ℕ) = upperEdge p q i → M.up e = U.up i
  /-- The directions of the edges of the sum are those of the lower picture. -/
  up_lower : ∀ (j : Fin L.c) (e : Fin M.c), (e : ℕ) = p + j → M.up e = L.up j
  /-- The edge `p` of the upper picture runs down, into the cup. -/
  up_cup : ∀ i : Fin U.c, (i : ℕ) = p → U.up i = false
  /-- Above the level, the heights of the edges of the sum are those of the upper picture. -/
  alive_upper : ∀ (i : Fin U.c) (e : Fin M.c), (e : ℕ) = upperEdge p q i → ∀ t, h < t →
    (M.Alive e t ↔ U.Alive i t)
  /-- Above the level, the positions of the edges of the sum are those of the upper picture. -/
  pos_upper : ∀ (i : Fin U.c) (e : Fin M.c), (e : ℕ) = upperEdge p q i → ∀ t, h < t →
    U.Alive i t → M.pos e t = U.pos i t
  /-- The edges of the sum that carry no edge of the upper picture do not reach above the
  level. -/
  dead_above : ∀ e : Fin M.c, p < (e : ℕ) → (e : ℕ) < p + q + 1 → ∀ t, h < t → ¬ M.Alive e t
  /-- Below the level, the heights of the edges of the sum are those of the lower picture. -/
  alive_lower : ∀ (j : Fin L.c) (e : Fin M.c), (e : ℕ) = p + j → ∀ t, t < h →
    (M.Alive e t ↔ L.Alive j t)
  /-- Below the level, the positions of the edges of the sum are those of the lower picture. -/
  pos_lower : ∀ (j : Fin L.c) (e : Fin M.c), (e : ℕ) = p + j → ∀ t, t < h →
    L.Alive j t → M.pos e t = L.pos j t
  /-- The edges of the sum that carry no edge of the lower picture do not reach below the
  level. -/
  dead_below : ∀ e : Fin M.c, (e : ℕ) < p → ∀ t, t < h → ¬ M.Alive e t
  /-- Below the level the upper picture is a cup: only its last two edges reach there. -/
  cup : ∀ i : Fin U.c, (i : ℕ) < p → ∀ t, t < h → ¬ U.Alive i t
  /-- Above the level the lower picture is a cap: only its first and its last edge reach
  there. -/
  cap : ∀ j : Fin L.c, 0 < (j : ℕ) → (j : ℕ) < q + 1 → ∀ t, h < t → ¬ L.Alive j t

end Invariance

end Kontsevich

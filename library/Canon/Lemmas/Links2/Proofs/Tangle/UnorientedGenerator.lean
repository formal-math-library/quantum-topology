import Canon.Other.Proofs.Knot.Tangle.UnorientedSliced
import Canon.Topology.Knot.Tangle.Category

/-!
# Elementary unoriented tangles and their end points

The proofs have a type `Canon.UnorientedGenerator` of elementary unoriented tangles: two crossings,
a minimum and a maximum. It is the type `TangleGenerator` of elementary tangles without the
vertical strand, which the proofs put into the slices instead. The numbers of end points on the top
line agree, and so do those on the bottom line.

## Main results

* `Published2.Links.UnorientedGenerator.equiv`: the elementary tangles of the proofs are the
  official ones other than the vertical strand.
* `Published2.Links.UnorientedGenerator.top_equiv`: the two numbers of end points on the top line
  agree, for every elementary tangle.
* `Published2.Links.UnorientedGenerator.tgt_eq_sum_top`: the number of upper ends of a slice is the
  total number of upper end points in the official word of elementary tangles of that slice.
-/

open Canon

namespace Published2.Links.UnorientedGenerator

/-- The official elementary tangle with the same picture. A crossing with the flag `true`, in which
the strand from the lower left is on top, is `TangleGenerator.pos`. -/
def toTangleGenerator : UnorientedGenerator → TangleGenerator
  | .crossing true => .pos
  | .crossing false => .neg
  | .cup => .min
  | .cap => .max

/-- The elementary tangles of the proofs are the official elementary tangles other than the vertical
strand. -/
def equiv : UnorientedGenerator ≃ {g : TangleGenerator // g ≠ .id} where
  toFun g := ⟨toTangleGenerator g, by rcases g with (_ | _) | _ | _ <;> simp [toTangleGenerator]⟩
  invFun
    | ⟨.id, h⟩ => (h rfl).elim
    | ⟨.pos, _⟩ => .crossing true
    | ⟨.neg, _⟩ => .crossing false
    | ⟨.max, _⟩ => .cap
    | ⟨.min, _⟩ => .cup
  left_inv := by rintro ((_ | _) | _ | _) <;> rfl
  right_inv := by
    rintro ⟨_ | _ | _ | _ | _, h⟩
    · exact (h rfl).elim
    all_goals rfl

/-- The number of ends on the top line of an elementary tangle of the proofs is the official number
of end points on the top face. -/
theorem top_equiv (g : UnorientedGenerator) : (equiv g).1.top = g.tgt := by
  rcases g with (_ | _) | _ | _ <;> rfl

/-- The number of ends on the bottom line of an elementary tangle of the proofs is the official
number of end points on the bottom face. -/
theorem bottom_equiv (g : UnorientedGenerator) : (equiv g).1.bottom = g.src := by
  rcases g with (_ | _) | _ | _ <;> rfl

/-- The official word of a slice: its elementary tangle between vertical strands. -/
def word (x : UnorientedSlice) : List TangleGenerator :=
  TangleGenerator.idPow x.left ++ (equiv x.gen).1 :: TangleGenerator.idPow x.right

/-- The number of upper ends of a slice is the total number of upper end points in its official
word. -/
theorem tgt_eq_sum_top (x : UnorientedSlice) :
    x.tgt = ((word x).map TangleGenerator.top).sum := by
  have h : TangleGenerator.id.top = 1 := rfl
  simp [word, UnorientedSlice.tgt, TangleGenerator.idPow, top_equiv, h]

/-- The number of lower ends of a slice is the total number of lower end points in its official
word. -/
theorem src_eq_sum_bottom (x : UnorientedSlice) :
    x.src = ((word x).map TangleGenerator.bottom).sum := by
  have h : TangleGenerator.id.bottom = 1 := rfl
  simp [word, UnorientedSlice.src, TangleGenerator.idPow, bottom_equiv, h]

end Published2.Links.UnorientedGenerator

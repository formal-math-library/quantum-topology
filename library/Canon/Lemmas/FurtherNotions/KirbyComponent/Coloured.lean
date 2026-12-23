/-
Kirby diagrams some of whose components are marked.
-/
import Canon.Kirby.TangleCategory

/-!
# Diagrams with a marked component

The strands of a Kirby diagram are coloured: each component is plain or marked.  A coloured diagram
is an expression in the same elementary pieces as `Kirby.KirbyDiagram`, with coloured ends.  Its
marked components may be knotted and linked in any way, and replaced by any number of parallels.

## Main definitions

* `FurtherNotions.KirbyComponent.Ends`: a row of plain and marked ends.
* `FurtherNotions.KirbyComponent.Coloured`: coloured diagrams.
* `FurtherNotions.KirbyComponent.Coloured.realize`: the Kirby diagram with `k` parallels of each marked
  component.
* `FurtherNotions.KirbyComponent.Coloured.IsConnected`: at most one component is marked.
-/

namespace FurtherNotions.KirbyComponent

open Kirby

/-- A row of ends: plain ends, a single end that may be marked, or two rows side by side. -/
inductive Ends : Type
  | plain (a : ℕ)
  | single (marked : Bool)
  | append (u v : Ends)

namespace Ends

/-- The number of ends when each marked end is replaced by `k` parallels. -/
def width (k : ℕ) : Ends → ℕ
  | plain a => a
  | single c => cond c k 1
  | append u v => u.width k + v.width k

/-- The colours of the ends from left to right, `true` for a marked end. -/
def colours : Ends → List Bool
  | plain a => List.replicate a false
  | single c => [c]
  | append u v => u.colours ++ v.colours

/-- The number of marked ends. -/
def marks : Ends → ℕ
  | plain _ => 0
  | single c => c.toNat
  | append u v => u.marks + v.marks

/-- The same row with fewer marked ends. -/
inductive Le : Ends → Ends → Prop
  | plain (a : ℕ) : Le (plain a) (plain a)
  | single {c c' : Bool} : c ≤ c' → Le (single c) (single c')
  | append {u u' v v' : Ends} : Le u u' → Le v v' → Le (append u v) (append u' v')

/-- The width of a row is the sum of the widths of its ends. -/
theorem width_eq_sum (k : ℕ) (u : Ends) : u.width k = (u.colours.map (cond · k 1)).sum := by
  induction u with
  | plain a => simp [width, colours]
  | single c => simp [width, colours]
  | append u v hu hv => simp [width, colours, hu, hv]

/-- Rows with the same colours have the same number of ends. -/
theorem width_eq_of_colours {u v : Ends} (h : u.colours = v.colours) (k : ℕ) :
    u.width k = v.width k := by
  rw [width_eq_sum, h, width_eq_sum]

end Ends

open Ends

/-- Kirby diagrams with coloured ends, made of the same pieces as `Kirby.KirbyDiagram`.  The two
ends of a strand have the same colour, and `strands` are parallel strands between two rows with the
same colours. -/
inductive Coloured : Ends → Ends → Type
  | strands {u v : Ends} (h : u.colours = v.colours) : Coloured u v
  | comp {u v w : Ends} (f : Coloured u v) (g : Coloured v w) : Coloured u w
  | tensor {u v u' v' : Ends} (f : Coloured u v) (g : Coloured u' v') :
      Coloured (u.append u') (v.append v')
  | crossing (u v : Ends) : Coloured (u.append v) (v.append u)
  | crossingInv (u v : Ends) : Coloured (v.append u) (u.append v)
  | cup (c : Bool) : Coloured (plain 0) ((single c).append (single c))
  | cap (c : Bool) : Coloured ((single c).append (single c)) (plain 0)
  | ring (u : Ends) : Coloured u u

namespace Coloured

/-- The Kirby diagram in which each marked component is replaced by `k` blackboard parallels. -/
def realize (k : ℕ) : {u v : Ends} → Coloured u v → KirbyDiagram (u.width k) (v.width k)
  | _, _, strands h => KirbyDiagram.strands (width_eq_of_colours h k)
  | _, _, comp f g => (f.realize k).comp (g.realize k)
  | _, _, tensor f g => (f.realize k).tensor (g.realize k)
  | _, _, crossing u v => KirbyDiagram.crossing (u.width k) (v.width k)
  | _, _, crossingInv u v => KirbyDiagram.crossingInv (u.width k) (v.width k)
  | _, _, cup c => KirbyDiagram.nestedCup (cond c k 1)
  | _, _, cap c => KirbyDiagram.nestedCap (cond c k 1)
  | _, _, ring u => KirbyDiagram.ring (u.width k)

/-- The number of marked ends, each elementary piece having ends of its own. -/
def marks : {u v : Ends} → Coloured u v → ℕ
  | _, _, comp f g => f.marks + g.marks
  | _, _, tensor f g => f.marks + g.marks
  | u, v, _ => u.marks + v.marks

/-- The same diagram with fewer marked components. -/
inductive Le : {u v u' v' : Ends} → Coloured u v → Coloured u' v' → Prop
  | strands {u v u' v' : Ends} (h : u.colours = v.colours) (h' : u'.colours = v'.colours) :
      u.Le u' → v.Le v' → Le (strands h) (strands h')
  | comp {u v w u' v' w' : Ends} {f : Coloured u v} {g : Coloured v w} {f' : Coloured u' v'}
      {g' : Coloured v' w'} : Le f f' → Le g g' → Le (comp f g) (comp f' g')
  | tensor {u v w x u' v' w' x' : Ends} {f : Coloured u v} {g : Coloured w x} {f' : Coloured u' v'}
      {g' : Coloured w' x'} : Le f f' → Le g g' → Le (tensor f g) (tensor f' g')
  | crossing {u v u' v' : Ends} : u.Le u' → v.Le v' → Le (crossing u v) (crossing u' v')
  | crossingInv {u v u' v' : Ends} : u.Le u' → v.Le v' → Le (crossingInv u v) (crossingInv u' v')
  | cup {c c' : Bool} : c ≤ c' → Le (cup c) (cup c')
  | cap {c c' : Bool} : c ≤ c' → Le (cap c) (cap c')
  | ring {u u' : Ends} : u.Le u' → Le (ring u) (ring u')

/-- At most one component is marked: when some of the marked components become plain, all or none
of the marked strands do. -/
def IsConnected {u v : Ends} (D : Coloured u v) : Prop :=
  ∀ ⦃u' v' : Ends⦄ (E : Coloured u' v'), E.Le D → E.marks = 0 ∨ E.marks = D.marks

end Coloured

end FurtherNotions.KirbyComponent

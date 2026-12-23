/-
The local moves of Kirby tangles and the braided category that they present.
-/
import Canon.CategoryTheory.Monoidal.Presented
import Canon.Kirby.TangleCategory

/-!
# Local moves of Kirby tangles

The 2-deformations of Kirby tangles contain births of cancelling pairs and slides along arbitrary
marked strands.  The local moves below take place in one standard picture each: besides the
isotopies and the pushes through a dotted unknot there are four of them.

* `erase n`: a small circle that runs through a dotted unknot together with `n` straight strands is
  removed, and the dotted unknot with it.
* `pass n`: a strand in front of a bundle which fills a dotted unknot goes behind it.
* `turn b n`: a full twist of a bundle which fills a dotted unknot disappears.
* `slideOff m n`: a dotted unknot around `m + n` strands slides off the last `n` of them, when these
  fill a dotted unknot of their own.

## Main definitions

* `FurtherNotions.KirbyLocal.LocalMove`: the local moves.
* `FurtherNotions.KirbyLocal.Local`: the braided monoidal category that they present, with the class
  `FurtherNotions.KirbyLocal.Local.classOf` of a diagram.
-/

open CategoryTheory MonoidalCategory

namespace FurtherNotions.KirbyLocal

open Kirby

/-- A small circle on the left of `n` strands, with a dotted unknot around its right half and these
strands. -/
def smallCircle (n : ℕ) : KirbyDiagram (0 + n) (0 + n) :=
  (KirbyDiagram.cup.tensor (.id n)).comp
    ((KirbyDiagram.strands (show 2 + n = 1 + (1 + n) by omega)).comp
      (((KirbyDiagram.id 1).tensor (.ring (1 + n))).comp
        ((KirbyDiagram.strands (show 1 + (1 + n) = 2 + n by omega)).comp
          (KirbyDiagram.cap.tensor (.id n)))))

open KirbyDiagram in
/-- The local moves of Kirby tangles. -/
inductive LocalMove : {a b : ℕ} → KirbyDiagram a b → KirbyDiagram a b → Prop
  | zigzag_left :
      LocalMove ((cup.tensor (KirbyDiagram.id 1)).comp ((KirbyDiagram.id 1).tensor cap))
        (KirbyDiagram.id 1)
  | zigzag_right :
      LocalMove (((KirbyDiagram.id 1).tensor cup).comp (cap.tensor (KirbyDiagram.id 1)))
        (KirbyDiagram.id 1)
  | kink_side : LocalMove (bundleKink true 1) kinkLeft
  | ring_crossing (a b : ℕ) :
      LocalMove
        ((ring (a + 2 + b)).comp
          (((KirbyDiagram.id a).tensor (crossing 1 1)).tensor (KirbyDiagram.id b)))
        ((((KirbyDiagram.id a).tensor (crossing 1 1)).tensor (KirbyDiagram.id b)).comp
          (ring (a + 2 + b)))
  | ring_turn (n : ℕ) :
      LocalMove (((ring n).tensor (KirbyDiagram.id n)).comp (nestedCap n))
        (((KirbyDiagram.id n).tensor (ring n)).comp (nestedCap n))
  | ring_push_cap (a b : ℕ) :
      LocalMove
        ((ring (a + 2 + b)).comp (((KirbyDiagram.id a).tensor cap).tensor (KirbyDiagram.id b)))
        ((((KirbyDiagram.id a).tensor cap).tensor (KirbyDiagram.id b)).comp (ring (a + b)))
  | ring_push_cup (a b : ℕ) :
      LocalMove
        ((((KirbyDiagram.id a).tensor cup).tensor (KirbyDiagram.id b)).comp (ring (a + 2 + b)))
        ((ring (a + b)).comp (((KirbyDiagram.id a).tensor cup).tensor (KirbyDiagram.id b)))
  | erase (n : ℕ) : LocalMove (smallCircle n) (KirbyDiagram.id (0 + n))
  | pass (n : ℕ) :
      LocalMove (((KirbyDiagram.id 1).tensor (ring n)).comp (crossing 1 n))
        (((KirbyDiagram.id 1).tensor (ring n)).comp (crossingInv n 1))
  | turn (b : Bool) (n : ℕ) : LocalMove ((ring n).comp (bundleKink b n)) (ring n)
  | slideOff (m n : ℕ) :
      LocalMove (((KirbyDiagram.id m).tensor (ring n)).comp (ring (m + n)))
        ((ring m).tensor (ring n))

/-- The elementary diagrams other than strands and crossings. -/
inductive Piece : ℕ → ℕ → Type
  | cup : Piece 0 2
  | cap : Piece 2 0
  | ring (n : ℕ) : Piece n n

/-- A diagram as a word in its elementary pieces. -/
def word : {a b : ℕ} → KirbyDiagram a b → PROB.Word Piece a b
  | _, _, .id a => .id a
  | _, _, .comp f g => (word f).comp (word g)
  | _, _, .tensor f g => (word f).tensor (word g)
  | _, _, .crossing a b => .braid a b
  | _, _, .crossingInv a b => .braidInv a b
  | _, _, .cup => .op .cup
  | _, _, .cap => .op .cap
  | _, _, .ring n => .op (.ring n)

/-- The local moves as relations between words. -/
inductive Relation : (a b : ℕ) → PROB.Word Piece a b → PROB.Word Piece a b → Prop
  | of {a b : ℕ} {f g : KirbyDiagram a b} : LocalMove f g → Relation a b (word f) (word g)

/-- The braided monoidal category presented by the elementary pieces and the local moves. -/
abbrev Local : Type :=
  PROB.Presented Relation

namespace Local

/-- The class of a diagram up to local moves. -/
def classOf {a b : ℕ} (f : KirbyDiagram a b) :
    (PROB.Presented.mk a : Local) ⟶ PROB.Presented.mk b :=
  PROB.Presented.homMk (word f)

end Local

end FurtherNotions.KirbyLocal

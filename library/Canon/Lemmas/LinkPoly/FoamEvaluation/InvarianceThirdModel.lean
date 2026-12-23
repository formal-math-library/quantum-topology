/-
The local model of two braid-like triangles with a common side, by computation.
-/
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.Basic

/-!
# A finite model of two adjacent triangles

Four crossings form the word `1 2 1 2`.  Their inner points are the nodes `0, …, 15`, four at each
crossing, the edges `0, …, 15` are the pieces inside the crossings, `16, …, 20` the arcs between
them and `21, …, 26` the legs.  Three local pigments are named by the bits of a mask.  Colourings
of a chain of steps round walks, the Euler characteristics of their surfaces and the classes of
their arcs are computed.

* `GlFoam.BraidModel.Step`: a step.
* `GlFoam.BraidModel.colourings`, `GlFoam.BraidModel.histories`: coloured chains of steps.
* `GlFoam.BraidModel.classes`: the classes of the points joined by arcs.
* `GlFoam.BraidModel.chainFits`: the walks of a chain give steps between webs.
* `GlFoam.BraidModel.agree`: the comparison of two chains.
-/

namespace GlFoam.BraidModel

/-- The ends of the edges, `16` standing for the outside. -/
def endTable : List (ℕ × ℕ) :=
  [(0, 3), (1, 2), (1, 0), (3, 2), (4, 7), (5, 6), (5, 4), (7, 6), (8, 11), (9, 10), (9, 8),
    (11, 10), (12, 15), (13, 14), (13, 12), (15, 14), (2, 4), (3, 8), (7, 9), (6, 13), (10, 12),
    (16, 0), (16, 1), (16, 5), (11, 16), (15, 16), (14, 16)]

/-- Where an edge starts. -/
def source (k : ℕ) : ℕ :=
  (endTable.getD k (16, 16)).1

/-- Where an edge ends. -/
def target (k : ℕ) : ℕ :=
  (endTable.getD k (16, 16)).2

/-- The edges at a node, turning left. -/
def nodeTable : List (List ℕ) :=
  [[0, 21, 2], [1, 2, 22], [16, 3, 1], [3, 17, 0], [4, 16, 6], [5, 6, 23], [19, 7, 5], [7, 18, 4],
    [8, 17, 10], [9, 10, 18], [20, 11, 9], [11, 24, 8], [12, 20, 14], [13, 14, 19], [26, 15, 13],
    [15, 25, 12]]

/-- The edges at a node. -/
def edgesAt (v : ℕ) : List ℕ :=
  nodeTable.getD v []

/-- Whether a pigment is in a mask. -/
def hasBit (s a : ℕ) : Bool :=
  s.testBit a

/-- The number of local pigments of a mask. -/
def size (s : ℕ) : ℕ :=
  ((List.range 3).filter (hasBit s)).length

/-- Every local pigment that comes to a node leaves it. -/
def conserved (μ : List ℕ) (v : ℕ) : Bool :=
  (List.range 3).all fun a =>
    ((edgesAt v).filter fun k => target k == v && hasBit (μ.getD k 0) a).length ==
      ((edgesAt v).filter fun k => source k == v && hasBit (μ.getD k 0) a).length

/-- The edges in an order along the strands, with the nodes all of whose edges have then come. -/
def order : List (ℕ × List ℕ) :=
  [(21, []), (22, []), (23, []), (2, []), (1, [1]), (0, [0]), (3, []), (16, [2]), (17, [3]),
    (6, []), (5, [5]), (4, [4]), (7, []), (18, [7]), (19, [6]), (10, []), (9, [9]), (8, [8]),
    (11, []), (20, [10]), (24, [11]), (14, []), (13, [13]), (12, [12]), (15, []), (25, [15]),
    (26, [14])]

/-- The masks allowed on an edge, the pigments being named in the order of the lower legs. -/
def choices (k t : ℕ) : List ℕ :=
  (if k = 21 then [1] else if k = 22 then [1, 2] else if k = 23 then [1, 2, 4] else
    List.range 8).filter fun s => size s == t

/-- Extend partial colourings by one edge. -/
def extendBy (g : List ℕ) (x : ℕ × List ℕ) (ps : List (List ℕ)) : List (List ℕ) :=
  ps.flatMap fun p => (choices x.1 (g.getD x.1 0)).filterMap fun s =>
    if x.2.all (conserved (p.set x.1 s)) then some (p.set x.1 s) else none

/-- The colourings of a web on the edges. -/
def colourings (g : List ℕ) : List (List ℕ) :=
  order.foldl (fun ps x => extendBy g x ps) [List.replicate 27 0]

/-- A step round a walk along the edges. -/
structure Step where
  /-- The edges, `true` when the walk follows them. -/
  walk : List (ℕ × Bool)
  /-- The thickness of the membrane. -/
  m : ℕ
  /-- Whether the walk bounds on its left. -/
  left : Bool

/-- The pigments that a walk adds to an edge or takes from it. -/
def movedMask (w : List (ℕ × Bool)) (S : ℕ) (μ : List ℕ) (k : ℕ) : ℕ :=
  if w.contains (k, true) then μ.getD k 0 ||| S
  else if w.contains (k, false) then μ.getD k 0 ^^^ S else μ.getD k 0

/-- The pigments can be moved round the walk. -/
def canMove (w : List (ℕ × Bool)) (S : ℕ) (μ : List ℕ) : Bool :=
  w.all fun x => if x.2 then μ.getD x.1 0 &&& S == 0 else μ.getD x.1 0 &&& S == S

/-- The thicknesses after a step. -/
def Step.web (s : Step) (g : List ℕ) : List ℕ :=
  (List.range 27).map fun k =>
    if s.walk.contains (k, true) then g.getD k 0 + s.m
    else if s.walk.contains (k, false) then g.getD k 0 - s.m else g.getD k 0

/-- The thicknesses of the edges in the resolution with thick edges at the crossings whose bits
are in `s`. -/
def stateWeb (s : ℕ) : List ℕ :=
  (List.range 27).map fun k =>
    if k < 16 then
      if hasBit s (k / 4) then [2, 0, 1, 1].getD (k % 4) 0 else [1, 1, 0, 0].getD (k % 4) 0
    else 1

/-- As much comes to every node as leaves it. -/
def balanced (g : List ℕ) : Bool :=
  (List.range 16).all fun v =>
    (((edgesAt v).filter (target · == v)).map (g.getD · 0)).sum ==
      (((edgesAt v).filter (source · == v)).map (g.getD · 0)).sum

/-- A web inside a resolution: conserved, with thin legs. -/
def isWeb (g : List ℕ) : Bool :=
  g.length == 27 && balanced g && ((List.range 6).all fun i => g.getD (21 + i) 0 == 1) &&
    (List.range 16).any fun s => (List.range 27).all fun k =>
      g.getD k 0 == 0 || (stateWeb s).getD k 0 != 0

/-- The node to which a step of a walk leads. -/
def stepTo (x : ℕ × Bool) : ℕ :=
  if x.2 then target x.1 else source x.1

/-- The node from which a step of a walk starts. -/
def stepFrom (x : ℕ × Bool) : ℕ :=
  if x.2 then source x.1 else target x.1

/-- Turning left at a node the edge `b` comes next after `a`. -/
def follows (v a b : ℕ) : Bool :=
  ((edgesAt v).zip ((edgesAt v).tail ++ (edgesAt v).take 1)).contains (a, b)

/-- A third edge at the corner between two steps of a walk lies outside. -/
def cornerFits (g g' : List ℕ) (left : Bool) (x x' : ℕ × Bool) : Bool :=
  stepTo x == stepFrom x' && stepTo x < 16 && x.1 != x'.1 &&
    (((edgesAt (stepTo x)).all fun k =>
        k == x.1 || k == x'.1 || (g.getD k 0 == 0 && g'.getD k 0 == 0)) ||
      if left then follows (stepTo x) x'.1 x.1 else follows (stepTo x) x.1 x'.1)

/-- A step goes round a closed walk with clear corners between two webs. -/
def Step.fits (s : Step) (g : List ℕ) : Bool :=
  !s.walk.isEmpty && decide (0 < s.m) && decide ((s.walk.map Prod.fst).Nodup) &&
    (s.walk.all fun x => decide (x.1 < 21) && (x.2 || decide (s.m ≤ g.getD x.1 0))) &&
    ((s.walk ++ s.walk.take 1).zip (s.walk ++ s.walk.take 1).tail).all (fun p =>
      cornerFits g (s.web g) s.left p.1 p.2) && isWeb (s.web g)

/-- A chain of steps fits a web. -/
def chainFits : List Step → List ℕ → Bool
  | [], g => isWeb g
  | s :: l, g => isWeb g && s.fits g && chainFits l (s.web g)

/-- The web at the end of a chain. -/
def lastWeb : List Step → List ℕ → List ℕ
  | [], g => g
  | s :: l, g => lastWeb l (s.web g)

/-- The coloured chains of steps from a colouring: the membranes and the colourings they lead to. -/
def histories : List Step → List ℕ → List (List (ℕ × List ℕ))
  | [], _ => [[]]
  | s :: l, μ => (List.range 8).flatMap fun S =>
      if size S == s.m && canMove s.walk S μ then
        let μ' := (List.range 27).map (movedMask s.walk S μ)
        (histories l μ').map ((S, μ') :: ·)
      else []

/-- Two pigments part among some masks. -/
def parted (L : List ℕ) (a b : ℕ) : Bool :=
  L.any (fun s => hasBit s a && !hasBit s b) && L.any fun s => hasBit s b && !hasBit s a

/-- Two pigments part at a node. -/
def partedAt (μ : List ℕ) (v a b : ℕ) : Bool :=
  parted ((edgesAt v).map (μ.getD · 0)) a b

/-- The arcs of two pigments in a coloured chain, the node `v` at the level `n` being the place
`16 * n + v`. -/
def arcs (a b : ℕ) : List Step → List ℕ → List (ℕ × List ℕ) → ℕ → List (ℕ × ℕ)
  | s :: l, μ, (S, μ') :: hs, n =>
    ((List.range 16).filter fun v => partedAt μ v a b).map (fun v =>
        (16 * n + v, 16 * (n + 1) + v)) ++
      (((List.range 16).filter fun v => partedAt μ' v a b).map fun v =>
        (16 * (n + 1) + v, 16 * (n + 2) + v)) ++
      ((s.walk.filter fun x => parted [μ.getD x.1 0, μ'.getD x.1 0, S] a b).map fun x =>
        (16 * (n + 1) + source x.1, 16 * (n + 1) + target x.1)) ++
      arcs a b l μ' hs (n + 2)
  | _, _, _, _ => []

/-- Join two places. -/
def join (cs : List ℕ) (e : ℕ × ℕ) : List ℕ :=
  let p := cs.partition fun c => c &&& (1 <<< e.1 ||| 1 <<< e.2) != 0
  p.1.foldl (· ||| ·) (1 <<< e.1 ||| 1 <<< e.2) :: p.2

/-- The classes of the places joined by arcs. -/
def classes (E : List (ℕ × ℕ)) : List ℕ :=
  E.foldl join []

/-- The places of a class in the two planes of a chain of `L` steps. -/
def outsidePart (L c : ℕ) : ℕ :=
  (c &&& 65535) ||| (c >>> (32 * L) <<< 16)

/-- Where the first pigment is in a mask and the second is not, or the other way round. -/
def separates (a b s : ℕ) : Bool :=
  hasBit s a != hasBit s b

/-- The Euler characteristic of the selected surface in a step. -/
def stepEuler (sel : ℕ → Bool) (s : Step) (μ : List ℕ) (S : ℕ) : ℤ :=
  if sel S then
    1 + (s.walk.filter fun x => sel (μ.getD x.1 0)).length -
      (s.walk.filter fun x => (edgesAt (if x.2 then source x.1 else target x.1)).any fun k =>
        sel (μ.getD k 0)).length
  else 0

/-- The Euler characteristic of the selected surface in a chain. -/
def euler (sel : ℕ → Bool) : List Step → List ℕ → List (ℕ × List ℕ) → ℤ
  | s :: l, μ, (S, μ') :: hs => stepEuler sel s μ S + euler sel l μ' hs
  | _, _, _ => 0

/-- The colouring at the top of a chain. -/
def top (μ : List ℕ) (h : List (ℕ × List ℕ)) : List ℕ :=
  h.getLast?.elim μ Prod.snd

/-- Two coloured chains have the same surfaces and pair the places in the planes alike. -/
def sameData (P P' : List Step) (μ : List ℕ) (h h' : List (ℕ × List ℕ)) : Bool :=
  (List.range 4).all fun a =>
    euler (hasBit · a) P μ h == euler (hasBit · a) P' μ h' &&
    (List.range 4).all fun b =>
      euler (separates a b) P μ h == euler (separates a b) P' μ h' &&
      let C := (classes (arcs a b P μ h 0)).map (outsidePart P.length)
      let C' := (classes (arcs a b P' μ h' 0)).map (outsidePart P'.length)
      C.all (fun c => c != 0 && C'.contains c) && C'.all fun c => c != 0 && C.contains c

/-- The coloured chains of two programs correspond with the same data. -/
def agree (g : List ℕ) (P P' : List Step) : Bool :=
  (colourings g).all fun μ =>
    let H := histories P μ
    let H' := histories P' μ
    H.all (fun h => (H'.filter fun h' => top μ h' == top μ h).length == 1) &&
      H'.all (fun h' => (H.filter fun h => top μ h == top μ h').length == 1) &&
      H.all fun h => (H'.filter fun h' => top μ h' == top μ h).all fun h' => sameData P P' μ h h'

end GlFoam.BraidModel

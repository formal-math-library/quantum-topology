/-
Plat data: the strands, caps and cups of a link in plat position, and the link picture they give.
-/
import Canon.Lemmas.Kontsevich.Link.Family
import Canon.Lemmas.Kontsevich.Plat.CapProfile
import Canon.Lemmas.StrandChord.PlatBase
import Mathlib.Analysis.Convex.Segment
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Plat data and their pictures

A link in plat position consists of `2n` strands between the heights `-1` and `1`, closed by `n`
cups below and `n` caps above.  The strands start at the places `0, …, 2n - 1` of a standard
configuration `x` of `2n` points of the plane and end at the places of the same configuration;
the places `2s` and `2s + 1` form the pair `s`, closed by the cup number `s` below, with its
tip at the height `-H s`, and by the cap number `s` above, with its tip at the height `H s`.
Strands at even places are ascending, strands at odd places descending.

A `Datum` records the configuration, the tip heights, the strands and the permutation of the
places that they induce; `Datum.picture` is the link picture of the plat (`2n` edges, the edge
`e` being the strand that starts at the bottom place `e`, continued by the legs of its cup and of
its cap), and `DatumFamily.picture` is the family of link pictures of a family of data.  The
cups and caps have the fixed profile `Kontsevich.Plat.capProfile`.

The pairs of places, the map of the pairs along a plat and the lists of the edges of its closed
curves are those of the plat closure of the chord algebra, `StrandChord.Plat.slot`, `even`,
`odd`, `partner`, `isUp`, `rho`, `edgeSucc`, `edgeOrder` of `Canon.Lemmas.StrandChord.PlatBase`;
strands at even places are ascending.

## Main definitions

* `Kontsevich.Plat.slotPerm`: the permutation of the pairs along the plat.
* `Kontsevich.Plat.Datum`, `Datum.IsPlat`, `Datum.pos`, `Datum.picture`, `Datum.slotPerm`,
  `Datum.period`.
* `Kontsevich.Plat.DatumFamily`, `DatumFamily.datum`, `DatumFamily.picture`.
* `Kontsevich.Plat.IsBase`: base pairs and the component map of a plat.
-/

open scoped ContDiff

noncomputable section

namespace Kontsevich

namespace Plat

open LinkInvariance StrandChord.Plat

variable {n k : ℕ}

open Classical in
/-- The permutation of the pairs along a plat: the map `StrandChord.Plat.rho τ` of the pairs (up
the strand from the even place of a pair, over the cap, down the strand that arrives at the odd
place of that cap, to the pair of its bottom place) when `τ` preserves the parity of the places,
in which case this map is bijective; the identity if it is not bijective. -/
def slotPerm (τ : Equiv.Perm (Fin (2 * n))) : Equiv.Perm (Fin n) :=
  if h : Function.Bijective (rho τ) then Equiv.ofBijective (rho τ) h else 1

/-- The base pairs `f` and the component map `g` of a plat with `k` components: the pair `s`
lies on the component `i` exactly if it lies in the cycle of the base pair `f i` under the
permutation of the pairs along the plat. -/
def IsBase (τ : Equiv.Perm (Fin (2 * n))) (f : Fin k → Fin n) (g : Fin n → Fin k) : Prop :=
  ∀ s i, g s = i ↔ (slotPerm τ).SameCycle (f i) s

/-- The position of a leg of a cap or a cup at the distance `s` from the level of its tip, for
the leg that is vertical over the place `p` away from the tip: the point of the segment from the
midpoint of the pair of `p` to `x p` at the fraction `capProfile s`. -/
def legPos (x : Fin (2 * n) → ℂ) (p : Fin (2 * n)) (s : ℝ) : ℂ :=
  (x p + x (partner p)) / 2 + (capProfile s : ℂ) * ((x p - x (partner p)) / 2)

/-- A plat datum on `2n` strands: the standard configuration `x` of the places, the heights
`H s` of the tips of the caps (the cups have their tips at the heights `-H s`), the positions
`Z j t` at the height `t` of the strand that starts at the bottom place `j`, and the permutation
`τ` carrying the bottom place of a strand to its top place.  The record carries no condition. -/
structure Datum (n : ℕ) where
  /-- The standard configuration of the places. -/
  x : Fin (2 * n) → ℂ
  /-- The heights of the tips of the caps. -/
  H : Fin n → ℝ
  /-- The positions of the strands. -/
  Z : Fin (2 * n) → ℝ → ℂ
  /-- The top place of the strand from a bottom place. -/
  τ : Equiv.Perm (Fin (2 * n))

namespace Datum

variable (D : Datum n)

/-- The permutation of the pairs along the plat of a datum. -/
abbrev slotPerm : Equiv.Perm (Fin n) :=
  Plat.slotPerm D.τ

/-- The number of pairs on the component of the base pair `f i`; the component has twice as
many edges, half of them ascending. -/
abbrev period (f : Fin k → Fin n) (i : Fin k) : ℕ :=
  Function.minimalPeriod D.slotPerm (f i)

/-- The position at the height `t` of the edge `e` of a plat: the strand from the bottom place
`e`, continued below the height `-1` by a leg of the cup of its pair and above the height `1` by
a leg of the cap of the pair of its top place. -/
def pos (e : Fin (2 * n)) (t : ℝ) : ℂ :=
  D.Z e t + ((capProfile (t + D.H (slot e)) : ℂ) - 1) * ((D.x e - D.x (partner e)) / 2) +
    ((capProfile (D.H (slot (D.τ e)) - t) : ℂ) - 1) *
      ((D.x (D.τ e) - D.x (partner (D.τ e))) / 2)

/-- The conditions on a plat datum.  The tips lie at heights at least `2`, so that caps and cups
are vertical between the heights `-1` and `1`; the strands are smooth, stand at the places of
the standard configuration below the height `-1` and above the height `1`, and are at pairwise
different positions at every height; the permutation preserves the parity of the places; and the
legs of two different caps never meet: at every height from `1` up to the lower of their tips,
tips included, a leg of the one and a leg of the other are at different positions. -/
structure IsPlat : Prop where
  /-- The tips are at heights at least `2`. -/
  two_le_H : ∀ s, 2 ≤ D.H s
  /-- The strands are smooth. -/
  smooth : ∀ j, ContDiff ℝ ∞ (D.Z j)
  /-- Below the height `-1` the strands stand at their bottom places. -/
  bot : ∀ j t, t ≤ -1 → D.Z j t = D.x j
  /-- Above the height `1` the strands stand at their top places. -/
  top : ∀ j t, 1 ≤ t → D.Z j t = D.x (D.τ j)
  /-- Different strands are at different positions at every height. -/
  injective : ∀ t, Function.Injective fun j => D.Z j t
  /-- The permutation preserves the parity of the places. -/
  parity : ∀ j, ((D.τ j : Fin (2 * n)) : ℕ) % 2 = (j : ℕ) % 2
  /-- Legs of different caps are at different positions. -/
  cap_ne : ∀ p q, slot p ≠ slot q → ∀ t, 1 ≤ t → t ≤ D.H (slot p) → t ≤ D.H (slot q) →
    legPos D.x p (D.H (slot p) - t) ≠ legPos D.x q (D.H (slot q) - t)

/-- The link picture of a plat datum, for base pairs `f` and a component map `g`: `2n` edges;
the edge `e` is ascending exactly if `e` is even, lives between the tip of the cup of its pair
and the tip of the cap of the pair of its top place, at the positions `D.pos e`; it lies on the
component `g (slot e)`, and the component `i` runs through the edges `edgeOrder D.τ f i`: from
the ascending strand of its base pair `f i`, twice as many edges as the cycle of the base pair
has pairs. -/
def picture (f : Fin k → Fin n) (g : Fin n → Fin k) : LinkPicture k where
  c := 2 * n
  up := isUp
  lo := fun e => -D.H (slot e)
  hi := fun e => D.H (slot (D.τ e))
  pos := D.pos
  comp := fun e => g (slot e)
  order := edgeOrder D.τ f

end Datum

/-- A family of plat data on `2n` strands with one permutation: the configuration, the tip
heights and the strands depend on the time, their first real argument.  The record carries no
condition. -/
structure DatumFamily (n : ℕ) where
  /-- The standard configuration of the places at a time. -/
  x : Fin (2 * n) → ℝ → ℂ
  /-- The heights of the tips of the caps at a time. -/
  H : Fin n → ℝ → ℝ
  /-- The positions of the strands at a time and a height. -/
  Z : Fin (2 * n) → ℝ → ℝ → ℂ
  /-- The top place of the strand from a bottom place. -/
  τ : Equiv.Perm (Fin (2 * n))

namespace DatumFamily

variable (F : DatumFamily n)

/-- The plat datum at the time `u`. -/
def datum (u : ℝ) : Datum n where
  x := fun j => F.x j u
  H := fun s => F.H s u
  Z := fun j => F.Z j u
  τ := F.τ

/-- The family of link pictures of a family of plat data. -/
def picture (f : Fin k → Fin n) (g : Fin n → Fin k) : LinkPictureFamily k where
  c := 2 * n
  up := isUp
  lo := fun e u => -F.H (slot e) u
  hi := fun e u => F.H (slot (F.τ e)) u
  pos := fun e u => (F.datum u).pos e
  comp := fun e => g (slot e)
  order := edgeOrder F.τ f

end DatumFamily

/-- The constant family of a plat datum. -/
def Datum.const (D : Datum n) : DatumFamily n where
  x := fun j _ => D.x j
  H := fun s _ => D.H s
  Z := fun j _ => D.Z j
  τ := D.τ

end Plat

end Kontsevich

end

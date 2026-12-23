/-
Configurations of chords and marks on a string picture, and the Kontsevich integral with marks.
-/
import Canon.Lemmas.Kontsevich.Milnor.Hierarchy.Keyed
import Canon.Lemmas.Kontsevich.Milnor.WordFeet

/-!
# The Kontsevich integral of a string picture with marks

A *configuration* on a string picture `N` with `m` strings consists of a word `w` of `d` chords
between the edges of `N`, the heights `τ` of these chords, and a family `μ` of marks, each a
point of an edge given by the edge and a height.  Its diagram lives on the `m` strands and one
extra strand `*`: every chord of the word joins the points of its two edges at its height, and
every mark carries a chord from the mark to `*`; the chords of the marks end on `*` in the order
of the marks.  Along a strand the feet are met edge after edge, and on an edge from the top to
the bottom if the edge descends, from the bottom to the top if it ascends.

The *marked value* `N.markedFn ℓ d μ` of a linear functional `ℓ` on the space of diagrams is
the Kontsevich integral with marks, seen through `ℓ`: the sum over the words `w` of `d` pairs
`e < f` of edges of the sign of `w` times the integral, over the decreasing heights, of the
integrand of the word times the value of `ℓ` on the class of the configuration, divided by
`(2πi) ^ d`.

## Main definitions

* `StringPicture.cfgSite`, `StringPicture.cfgKey`: the strand and the place of each foot of a
  configuration.
* `StringPicture.cfgClass`: the class of the diagram of a configuration.
* `StringPicture.markedFn`, `StringPicture.markedValue`: the Kontsevich integral with marks, seen
  through a functional, for a family and for a list of marks.
* `StringPicture.IsCutOff`: the properties of a string picture used by the hierarchy.
-/

noncomputable section

namespace Kontsevich

namespace Milnor

open Invariance Jacobi Jacobi.Forest

namespace StringPicture

variable {m d n : ℕ} (N : StringPicture m)

/-- The strand of a foot of a configuration: the chords of the word have both feet on the
strands of their edges, the chord of a mark has its first foot at the mark and its second foot
on the extra strand `*`. -/
def cfgSite (w : Fin d → Fin N.c × Fin N.c) (μ : Fin n → Fin N.c × ℝ) :
    (Fin d ⊕ Fin n) × Bool → Fin m ⊕ Unit
  | (Sum.inl j, b) => Sum.inl (N.strand (N.footEdge w (j, b)))
  | (Sum.inr a, false) => Sum.inl (N.strand (μ a).1)
  | (Sum.inr _, true) => Sum.inr ()

/-- The place along the strings of the point of the edge `e` at the height `t`: the edges are
met in the order of their numbers, a descending edge from the top to the bottom, an ascending
edge from the bottom to the top.  The last entry `r` orders the feet that stand at one point. -/
def edgeKey (e : Fin N.c) (t : ℝ) (r : ℕ) : ℕ ×ₗ ℝ ×ₗ ℕ :=
  toLex ((e : ℕ), toLex (if N.up e then t else -t, r))

/-- The place of a foot of a configuration: the feet of the chords of the word stand at the
points of their edges at the height of the chord, the first foot of the chord of the mark `a`
stands at the mark, after the feet of the word and of the marks before `a` at the same point,
and the second feet of the chords of the marks stand on `*` in the order of the marks. -/
def cfgKey (w : Fin d → Fin N.c × Fin N.c) (τ : Fin d → ℝ) (μ : Fin n → Fin N.c × ℝ) :
    (Fin d ⊕ Fin n) × Bool → ℕ ×ₗ ℝ ×ₗ ℕ
  | (Sum.inl j, b) => N.edgeKey (N.footEdge w (j, b)) (τ j) 0
  | (Sum.inr a, false) => N.edgeKey (μ a).1 (μ a).2 ((a : ℕ) + 1)
  | (Sum.inr a, true) => toLex (2 * (a : ℕ) + 1, toLex ((0 : ℝ), 0))

/-- The class of the diagram of a configuration of chords and marks on a string picture, on the
strands and the extra strand `*`. -/
def cfgClass (w : Fin d → Fin N.c × Fin N.c) (τ : Fin d → ℝ) (μ : Fin n → Fin N.c × ℝ) :
    TangleSpace ℂ (starKinds m) :=
  keyedClass ℂ (starKinds m) (N.cfgSite w μ) (N.cfgKey w τ μ)

/-- The Kontsevich integral of a string picture with `d` chords and with a family `μ` of marks,
seen through the linear functional `ℓ`: the sum over the words `w` of `d` pairs `e < f` of edges
of the sign of `w` times the integral over the decreasing heights of the integrand of `w` times
the value of `ℓ` on the class of the configuration, divided by `(2πi) ^ d`. -/
def markedFn (ℓ : TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ) (d : ℕ) (μ : Fin n → Fin N.c × ℝ) : ℂ :=
  ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ d *
    ∑ w : Fin d → Fin N.c × Fin N.c,
      if ∀ j, (w j).1 < (w j).2 then
        ((wordSign N.up w : ℤ) : ℂ) *
          ∫ τ in {τ : Fin d → ℝ | StrictAnti τ}, N.wordIntegrand w τ * ℓ (N.cfgClass w τ μ)
      else 0

/-- The Kontsevich integral of a string picture with `d` chords and with the marks of the list
`μ`, seen through the linear functional `ℓ`; the chords of the marks end on `*` in the order of
the list. -/
def markedValue (ℓ : TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ) (d : ℕ) (μ : List (Fin N.c × ℝ)) : ℂ :=
  N.markedFn ℓ d μ.get

open Classical in
/-- The properties of a string picture that the hierarchy of the Kontsevich integral with marks
uses: the edges are numbered string after string, every edge has heights, directions alternate
along a string and the two edges at a critical point end on its level, the first and the last
edge of a string descend, and the form of every pair of distinct edges is integrable over their
common heights. -/
structure IsCutOff : Prop where
  /-- The edges are numbered string after string. -/
  strand_mono : Monotone N.strand
  /-- Each edge has heights. -/
  lo_le_hi : ∀ e, N.lo e ≤ N.hi e
  /-- Directions alternate along a string. -/
  up_next : ∀ e, N.IsTip e → N.up (N.next e) = !N.up e
  /-- The two edges at a maximum have the same upper end. -/
  hi_next : ∀ e, N.IsTip e → N.up e = true → N.hi (N.next e) = N.hi e
  /-- The two edges at a minimum have the same lower end. -/
  lo_next : ∀ e, N.IsTip e → N.up e = false → N.lo (N.next e) = N.lo e
  /-- The first edge of a string descends. -/
  first : ∀ e, N.IsFirst e → N.up e = false
  /-- The last edge of a string descends. -/
  last : ∀ e, ¬ N.IsTip e → N.up e = false
  /-- The forms of the pairs of distinct edges are integrable over their common heights. -/
  integrable_form : ∀ e f, e ≠ f → MeasureTheory.Integrable
    (fun s : ℝ => if N.Alive e s ∧ N.Alive f s then N.form (e, f) s else 0)

end StringPicture

end Milnor

end Kontsevich

end

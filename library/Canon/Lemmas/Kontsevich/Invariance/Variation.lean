/-
The variation of the integral of a family of cut-off pictures: definitions.
-/
import Canon.Lemmas.Kontsevich.Invariance.Family

/-!
# The variation of the integral along a family of pictures

A family of pictures is *regular* when the positions of its edges are smooth up to the ends of
their intervals of heights and distinct edges stay apart up to the ends: the families of cut-off
pictures of Morse knots are of this kind.  Along a regular family on which the order of the end
levels does not change, the integral of a word of pairs of edges has a derivative in the
parameter, and after the sum over the words with their chord diagrams only the terms in which
one chord sits at an end of the common interval of heights of its two edges remain.  This file
defines these terms.

## Main definitions

* `PictureFamily.IsRegularOn`, `PictureFamily.HasConstantOrderOn`: regular families and families
  whose end levels keep their order.
* `PictureFamily.pairLo`, `PictureFamily.pairHi`, `PictureFamily.endCoeff`: the ends of the
  common interval of heights of a pair of edges, and the derivative in the parameter of
  `log (ζ_e - ζ_f)` along a level that depends on the parameter.
* `wordBefore`, `wordAfter`, `Picture.cutIntegral`: the integral of a word with the height of one
  chord fixed.
* `PictureFamily.wordVariation`, `PictureFamily.termVariation`: the boundary terms of the
  derivative of the integral of a word, and of the part of degree `m` of the integral.
* `PictureFamily.trunc`, `Picture.truncFamily`: the cut-off of a family, and the family of the
  cut-offs of a picture.
-/

open scoped ContDiff
open ChordDiagram

noncomputable section

namespace Kontsevich

namespace Invariance

/-- The letters of a word before its letter number `k`. -/
def wordBefore {α : Type*} {m : ℕ} (w : Fin m → α) (k : Fin m) : Fin k → α :=
  fun i => w (Fin.castLE k.is_lt.le i)

/-- The letters of a word after its letter number `k`. -/
def wordAfter {α : Type*} {m : ℕ} (w : Fin m → α) (k : Fin m) : Fin (m - (k + 1)) → α :=
  fun i => w ⟨k + 1 + i, by omega⟩

/-- The integral of a word with the height of its letter number `k` fixed at `a`: the integral
of the letters before it over the heights above `a` times the integral of the letters after it
over the heights below `a`. -/
def Picture.cutIntegral (M : Picture) {m : ℕ} (w : Fin m → Fin M.c × Fin M.c) (k : Fin m)
    (a : ℝ) : ℂ :=
  (M.clipBelow a).wordIntegral (wordBefore w k) * (M.clipAbove a).wordIntegral (wordAfter w k)

namespace PictureFamily

variable (Q : PictureFamily)

/-- The family of pictures is regular over the set `U` of parameters: every edge has heights,
the ends of its interval of heights are smooth in the parameter, its position is jointly smooth
in the parameter and the height on an open set that contains the interval of heights with its
two ends, and distinct edges are at distinct positions on every common height, the ends
included. -/
structure IsRegularOn (U : Set ℝ) : Prop where
  /-- Each edge has heights. -/
  lo_lt_hi : ∀ ξ ∈ U, ∀ e, Q.lo e ξ < Q.hi e ξ
  /-- The lower ends move smoothly. -/
  smooth_lo : ∀ e, ContDiffOn ℝ ∞ (Q.lo e) U
  /-- The upper ends move smoothly. -/
  smooth_hi : ∀ e, ContDiffOn ℝ ∞ (Q.hi e) U
  /-- Positions are jointly smooth near the closed intervals of heights. -/
  smooth : ∀ e, ∃ V : Set (ℝ × ℝ), IsOpen V ∧
    {p : ℝ × ℝ | p.1 ∈ U ∧ Q.lo e p.1 ≤ p.2 ∧ p.2 ≤ Q.hi e p.1} ⊆ V ∧
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Q.pos e p.1 p.2) V
  /-- Different edges are at different positions on a common height, the ends included. -/
  pos_ne : ∀ ξ ∈ U, ∀ e f t, e ≠ f → t ∈ Set.Icc (Q.lo e ξ) (Q.hi e ξ) →
    t ∈ Set.Icc (Q.lo f ξ) (Q.hi f ξ) → Q.pos e ξ t ≠ Q.pos f ξ t

/-- The end levels of the edges keep their order over the set `U` of parameters: any two of them
are equal at all parameters of `U`, or strictly ordered in the same way at all of them. -/
def HasConstantOrderOn (U : Set ℝ) : Prop :=
  ∀ e f,
    ((∀ ξ ∈ U, Q.hi e ξ = Q.hi f ξ) ∨ (∀ ξ ∈ U, Q.hi e ξ < Q.hi f ξ) ∨
      (∀ ξ ∈ U, Q.hi f ξ < Q.hi e ξ)) ∧
    ((∀ ξ ∈ U, Q.lo e ξ = Q.lo f ξ) ∨ (∀ ξ ∈ U, Q.lo e ξ < Q.lo f ξ) ∨
      (∀ ξ ∈ U, Q.lo f ξ < Q.lo e ξ)) ∧
    ((∀ ξ ∈ U, Q.lo e ξ = Q.hi f ξ) ∨ (∀ ξ ∈ U, Q.lo e ξ < Q.hi f ξ) ∨
      (∀ ξ ∈ U, Q.hi f ξ < Q.lo e ξ))

/-- The lower end of the common heights of the two edges of a pair. -/
def pairLo (q : Fin Q.c × Fin Q.c) (ξ : ℝ) : ℝ := max (Q.lo q.1 ξ) (Q.lo q.2 ξ)

/-- The upper end of the common heights of the two edges of a pair. -/
def pairHi (q : Fin Q.c × Fin Q.c) (ξ : ℝ) : ℝ := min (Q.hi q.1 ξ) (Q.hi q.2 ξ)

/-- The derivative in the parameter of `log (ζ_e - ζ_f)` for the pair `q = (e, f)` along the
level `a`, which depends on the parameter. -/
def endCoeff (q : Fin Q.c × Fin Q.c) (a : ℝ → ℝ) (ξ : ℝ) : ℂ :=
  deriv (fun x => Q.pos q.1 x (a x) - Q.pos q.2 x (a x)) ξ /
    (Q.pos q.1 ξ (a ξ) - Q.pos q.2 ξ (a ξ))

/-- The boundary terms of the derivative in the parameter of the integral of a word: for each
letter whose two edges have common heights, the term in which its height is at the upper end of
the common heights minus the term in which it is at the lower end. -/
def wordVariation {m : ℕ} (w : Fin m → Fin Q.c × Fin Q.c) (ξ : ℝ) : ℂ :=
  ∑ k : Fin m,
    if Q.pairLo (w k) ξ < Q.pairHi (w k) ξ then
      Q.endCoeff (w k) (Q.pairHi (w k)) ξ * (Q.pic ξ).cutIntegral w k (Q.pairHi (w k) ξ) -
        Q.endCoeff (w k) (Q.pairLo (w k)) ξ * (Q.pic ξ).cutIntegral w k (Q.pairLo (w k) ξ)
    else 0

/-- The boundary terms of the derivative in the parameter of the part of degree `m` of the
integral of the pictures of a family. -/
def termVariation (m : ℕ) (ξ : ℝ) : ReducedSpace ℂ 1 :=
  ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m •
    ∑ w : Fin m → Fin Q.c × Fin Q.c,
      if ∀ j, (w j).1 < (w j).2 then
        (((wordSign Q.up w : ℤ) : ℂ) * Q.wordVariation w ξ) •
          ReducedSpace.of ℂ (wordDiagram Q.up w)
      else 0

/-- The family cut off near its critical points: every edge loses the heights at distance at
most `η` from its two ends. -/
def trunc (η : ℝ) : PictureFamily :=
  { Q with
    lo := fun e u => Q.lo e u + η
    hi := fun e u => Q.hi e u - η }

end PictureFamily

/-- The family of the cut-offs of a picture, the parameter being the size `η` of the cut. -/
def Picture.truncFamily (M : Picture) : PictureFamily :=
  { c := M.c
    up := M.up
    lo := fun e η => M.lo e + η
    hi := fun e η => M.hi e - η
    pos := fun e _ => M.pos e }

end Invariance

end Kontsevich

end

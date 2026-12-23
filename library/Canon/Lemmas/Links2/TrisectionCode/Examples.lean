/-
Small trisection data.
-/
import Canon.Published2.TrisectionCode.Crossings

/-!
# Examples of trisection data

Small trisection data for the moves of `Canon.Published2.TrisectionCode.Moves`: pairs of curves on a
torus, and systems of curves on a surface of genus three before and after one of the `α`-curves has
been laid along another one.

## Main definitions

* `Published2.TrisectionCode.once`, `Published2.TrisectionCode.thrice`,
  `Published2.TrisectionCode.fourTimes`: two curves on a torus.
* `Published2.TrisectionCode.towards`, `Published2.TrisectionCode.beside`: before and after a slide,
  on either side of the curve `α₁`.
* `Published2.TrisectionCode.across`, `Published2.TrisectionCode.along`: before and after a slide,
  in either direction of the curve `α₁`.
* `Published2.TrisectionCode.slidStabilising`: the stabilising datum after a slide.
-/

open Trisection

namespace Published2.TrisectionCode

attribute [local instance] lawfulBEq_sum

/-- Two curves on a torus that cross once. -/
def once : Code 1 where
  numAB := 1
  numBC := 0
  numCA := 0
  curveA := ![[.inl 0]]
  curveB := ![[.inl 0]]
  curveC := ![[]]
  signAB := ![1]
  signBC := ![]
  signCA := ![]
  curveA_once := ⟨by decide, by decide⟩
  curveB_once := ⟨by decide, by decide⟩
  curveC_once := ⟨by decide, by decide⟩

/-- The same curves after a part of one of them has been pushed over the other one. -/
def thrice : Code 1 where
  numAB := 3
  numBC := 0
  numCA := 0
  curveA := ![[.inl 0, .inl 1, .inl 2]]
  curveB := ![[.inl 0, .inl 1, .inl 2]]
  curveC := ![[]]
  signAB := ![1, -1, 1]
  signBC := ![]
  signCA := ![]
  curveA_once := ⟨by decide, by decide⟩
  curveB_once := ⟨by decide, by decide⟩
  curveC_once := ⟨by decide, by decide⟩

/-- Two curves that cross four times, in different orders. -/
def fourTimes : Code 1 where
  numAB := 4
  numBC := 0
  numCA := 0
  curveA := ![[.inl 0, .inl 1, .inl 2, .inl 3]]
  curveB := ![[.inl 0, .inl 2, .inl 1, .inl 3]]
  curveC := ![[]]
  signAB := ![1, -1, 1, -1]
  signBC := ![]
  signCA := ![]
  curveA_once := ⟨by decide, by decide⟩
  curveB_once := ⟨by decide, by decide⟩
  curveC_once := ⟨by decide, by decide⟩

/-- Two `β`-curves and a `κ`-curve that cross the curve `α₂` and then the curve `α₁`; only the curve
`β₁` crosses `α₁` from its left to its right. -/
def towards : Code 3 where
  numAB := 4
  numBC := 0
  numCA := 2
  curveA := ![[], [.inl 1, .inl 3, .inr 1], [.inl 0, .inl 2, .inr 0]]
  curveB := ![[.inl 0, .inl 1], [.inl 2, .inl 3], []]
  curveC := ![[.inr 0, .inr 1], [], []]
  signAB := ![1, 1, 1, -1]
  signBC := ![]
  signCA := ![-1, -1]
  curveA_once := ⟨by decide, by decide⟩
  curveB_once := ⟨by decide, by decide⟩
  curveC_once := ⟨by decide, by decide⟩

/-- The curve `α₀`, which has no crossing in the datum `towards`, runs beside the curve `α₁`. The
curve `β₀` meets `α₁` first and then `α₀`. The curves `β₁` and `κ₀` do so if `s` and `t` are true,
respectively, and otherwise they meet `α₀` first. -/
def beside (s t : Bool) : Code 3 where
  numAB := 6
  numBC := 0
  numCA := 3
  curveA := ![[.inl 4, .inl 5, .inr 2], [.inl 1, .inl 3, .inr 1], [.inl 0, .inl 2, .inr 0]]
  curveB := ![[.inl 0, .inl 1, .inl 4], .inl 2 :: if s then [.inl 3, .inl 5] else [.inl 5, .inl 3],
    []]
  curveC := ![.inr 0 :: if t then [.inr 1, .inr 2] else [.inr 2, .inr 1], [], []]
  signAB := ![1, 1, 1, -1, 1, -1]
  signBC := ![]
  signCA := ![-1, -1, -1]
  curveA_once := ⟨by decide, by decide⟩
  curveB_once := by revert s; decide
  curveC_once := by revert t; decide

/-- Three `β`-curves that cross the curve `α₁` from its right to its left. -/
def across : Code 3 where
  numAB := 3
  numBC := 0
  numCA := 0
  curveA := ![[], [.inl 0, .inl 1, .inl 2], []]
  curveB := ![[.inl 0], [.inl 1], [.inl 2]]
  curveC := ![[], [], []]
  signAB := ![1, 1, 1]
  signBC := ![]
  signCA := ![]
  curveA_once := ⟨by decide, by decide⟩
  curveB_once := ⟨by decide, by decide⟩
  curveC_once := ⟨by decide, by decide⟩

/-- The curve `α₀`, which has no crossing in the datum `across`, runs along the curve `α₁`. It meets
the `β`-curves in the opposite order if `s` is true, and from the other side if `t` is true. -/
def along (s t : Bool) : Code 3 where
  numAB := 6
  numBC := 0
  numCA := 0
  curveA := ![if s then [.inl 5, .inl 4, .inl 3] else [.inl 3, .inl 4, .inl 5],
    [.inl 0, .inl 1, .inl 2], []]
  curveB := ![[.inl 0, .inl 3], [.inl 1, .inl 4], [.inl 2, .inl 5]]
  curveC := ![[], [], []]
  signAB := ![1, 1, 1, if t then -1 else 1, if t then -1 else 1, if t then -1 else 1]
  signBC := ![]
  signCA := ![]
  curveA_once := by revert s; decide
  curveB_once := ⟨by decide, by decide⟩
  curveC_once := ⟨by decide, by decide⟩

/-- The standard stabilising datum after the curve `α₀` has been slid over the curve `α₁`. -/
def slidStabilising : Code 3 where
  numAB := 3
  numBC := 2
  numCA := 2
  curveA := ![[.inl 0, .inr 0, .inl 2], [.inl 1], [.inr 1]]
  curveB := ![[.inl 0], [.inl 1, .inl 2, .inr 0], [.inr 1]]
  curveC := ![[.inr 0], [.inl 0], [.inl 1, .inr 1]]
  signAB := ![1, -1, -1]
  signBC := ![1, -1]
  signCA := ![-1, 1]
  curveA_once := ⟨by decide, by decide⟩
  curveB_once := ⟨by decide, by decide⟩
  curveC_once := ⟨by decide, by decide⟩

end Published2.TrisectionCode

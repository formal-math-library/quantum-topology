/-
Sums of shifts of webs, by composites of elementary foams in space.
-/
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.Values
import Canon.Lemmas.FoamCategories.Sl2.Webs.Strips

/-!
# Webs that are sums of shifts of another one

Foams in a strip are made of membranes at bricks and of dots.  They can be drawn in every closed web
in which the web in the strip is seen.  Two combinations of them are equal if they evaluate equally
in all these webs, however they are closed off.

* `FoamCat.Sl2.IsComposite`: the surfaces of composites of elementary foams.
* `FoamCat.Sl2.compositeValues`: combinations of them with the values of their closures.
* `FoamCat.Sl2.IsSumOfShifts`: a web in a strip that is the direct sum of shifts of another one.
-/

open PresentedBicategory GlFoam GlFoam.Brick
open Finsupp (single)
open scoped Polynomial

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ}

/-- An elementary foam between webs given by heights. -/
inductive Move : Type
  /-- A membrane at the brick `p`, where the height changes by `c`. -/
  | membrane (p : ℤ × ℤ) (c : ℤ)
  /-- A dot on a segment between two bricks. -/
  | dot (s : Segment)

/-- The surfaces of composites of elementary foams at the bricks in `R`, with their degrees, as ways
to continue foams into the web of `H₀` to foams into another web. -/
inductive IsComposite (R : Set (ℤ × ℤ)) {H₀ : ℤ × ℤ →₀ ℤ} :
    List Move → ∀ {H : ℤ × ℤ →₀ ℤ}, Continuation H₀ H → ℤ → Prop
  /-- Nothing happens. -/
  | nil : IsComposite R [] (H := H₀) (fun _ X => X) 0
  /-- A membrane labelled `1` or `2`. -/
  | membrane {l : List Move} {H H' : ℤ × ℤ →₀ ℤ} {T : Continuation H₀ H} {d : ℤ}
      {S : FoamBetween (web H) (web H')} {p : ℤ × ℤ} {c : ℤ} (h : IsComposite R l T d) (hp : p ∈ R)
      (hc : |c| = 1 ∨ |c| = 2) (hH' : H' = H + single p c) (hS : IsMembrane S) :
      IsComposite R (l ++ [.membrane p c]) (fun Γ X => (T Γ X).stack S)
        (d + if |c| = 1 then thinDegree H p else 0)
  /-- A dot. -/
  | dot {l : List Move} {H : ℤ × ℤ →₀ ℤ} {T : Continuation H₀ H} {d : ℤ}
      (h : IsComposite R l T d) (e : Fin (web H).numEdges) (hl : leftBrick (segmentOf H e) ∈ R)
      (hr : rightBrick (segmentOf H e) ∈ R) :
      IsComposite R (l ++ [.dot (segmentOf H e)]) (fun Γ X => (T Γ X).withTopDot e) (d + 2)

/-- Combinations of degree `d` of composites of elementary foams at the bricks in `R`, from the web
of `H₀` to that of `H`, with the values of their closures. The coefficients are values of closed
foams. -/
def compositeValues (R : Set (ℤ × ℤ)) (H₀ H : ℤ × ℤ →₀ ℤ) (d : ℤ) :
    Submodule ℤ (FreeAlgebra (SymPoly 2 ℤ) Move ×
      (FoamBetween PlaneWeb.empty (web H₀) → FoamBetween (web H) PlaneWeb.empty → ℤ[X])) :=
  Submodule.span ℤ {x | ∃ (l : List Move) (T : Continuation H₀ H) (e : ℤ) (s : SymPoly 2 ℤ) (k : ℕ),
    IsComposite R l T e ∧ s.1.IsHomogeneous k ∧ e + 2 * k = d ∧
      x = (s • (l.map (FreeAlgebra.ι (SymPoly 2 ℤ))).prod, fun A B =>
        oppositeValue (s * ((T _ A).stack B).toDecoratedFoam.polynomialValue 2 ℤ))}

/-- The combination `c` of degree `d` of foams from a web to itself is `n` times the identity: it
evaluates so, however it is closed off. -/
def IsScalar (R : Set (ℤ × ℤ)) (H : ℤ × ℤ →₀ ℤ) (d : ℤ) (c : FreeAlgebra (SymPoly 2 ℤ) Move)
    (n : ℤ) : Prop :=
  (c, fun A B => n • oppositeValue ((A.stack B).toDecoratedFoam.polynomialValue 2 ℤ)) ∈
    compositeValues R H H d

/-- **The web `W` is the direct sum of the shifts of the web `V`** by the integers `t i`: there are
combinations `F i` of foams from `W` to `V` and `G i` of foams back, of opposite degrees `t i` and
`-t i`, in a square outside which the webs are the same. In all closed webs in which `W` is seen,
and however the foams are closed off, the composites of the `F i` and the `G i` add up to the
identity, and those of the `G i` and the `F j` are the identity or zero. -/
def IsSumOfShifts (W V : ℤ × ℤ → ℤ) {n : ℕ} (t : Fin n → ℤ) : Prop :=
  ∃ (N : ℕ) (F G : Fin n → FreeAlgebra (SymPoly 2 ℤ) Move), (∀ p ∉ box N, V p = W p) ∧
    ∀ (H H' : ℤ × ℤ →₀ ℤ) (c : ℤ), IsBounded 2 H → (∀ p ∈ box (N + 1), H p = c + W p) →
      (∀ p, H' p = H p + (V p - W p)) →
        (∀ i, (∃ f, (F i, f) ∈ compositeValues (box N) H H' (t i)) ∧
          ∃ g, (G i, g) ∈ compositeValues (box N) H' H (-t i)) ∧
        IsScalar (box N) H 0 (∑ i, F i * G i) 1 ∧
          ∀ i j, IsScalar (box N) H' (t j - t i) (G i * F j) (if i = j then 1 else 0)

end FoamCat.Sl2

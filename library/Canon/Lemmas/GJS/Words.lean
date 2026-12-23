/-
Words for the graded algebras of a planar algebra: degree, products and adjoints.
-/
import Canon.PlanarAlgebra.Star
import Mathlib.Analysis.Complex.Basic
import Canon.Lemmas.PlanarAlgebra.WordCalculus
import Canon.Lemmas.PlanarAlgebra.WordMoves

/-!
# Words of the graded algebra of a planar algebra

A list of slices that leads from `k` points to `d + k` points is read as a box with `k` points
on its left, `d` points on its top and `k` points on its right: the upper edge of the list is the
left side of the box, the first `d` points of the lower edge are its top and the last `k` points
its right side.  Such lists are multiplied by joining the right side of the first to the left
side of the second and then joining `i` neighbouring pairs of top points, for every possible `i`.

## Main definitions

* `PlanarAlgebraB.GJS.deg`: the number of top points of a list of slices.
* `PlanarAlgebraB.GJS.mulW`: the `i`-th term of the product of two lists.
* `PlanarAlgebraB.GJS.starW`: the adjoint of a list.
* `PlanarAlgebraB.GJS.Hom`: the formal combinations of lists between given numbers of points.
-/

open MonoidAlgebra

namespace PlanarAlgebraB.GJS

universe u

variable {L : ℕ → Type u}

/-- The number of points that a list of slices adds: points below minus points above. -/
def deg (w : List (Slice L)) : ℕ :=
  (w.map Slice.bot).sum - (w.map Slice.top).sum

/-- The list of slices `w` leads from `k` points to `deg w + k` points, the far left region
being unshaded: it is a box of level `k` with `deg w` points on its top. -/
def IsAt (k : ℕ) (w : List (Slice L)) : Prop :=
  Valid false k w (deg w + k)

/-- The list of slices is a box of some level. -/
def IsGJS (w : List (Slice L)) : Prop :=
  ∃ k, IsAt k w

/-- Nested caps: `m` caps with `p` strings on the left of the outermost one. -/
def capsN (p m : ℕ) : List (Slice L) :=
  (List.range m).map fun j => Slice.cap (p + j)

/-- Nested cups: `m` cups with `p` strings on the left of the outermost one, innermost first. -/
def cupsN (p m : ℕ) : List (Slice L) :=
  (List.range m).reverse.map fun j => Slice.cup (p + j)

/-- The cups that join the `i` points on the left of the place `s` to the `i` points on its
right, innermost first. -/
def cupsDown (s i : ℕ) : List (Slice L) :=
  (List.range i).map fun j => Slice.cup (s - 1 - j)

/-- The `i`-th term of the product of two boxes: the second box is put on the right of the top
points of the first, and the last `i` top points of the first are joined to the first `i` top
points of the second. -/
def mulW (i : ℕ) (x y : List (Slice L)) : List (Slice L) :=
  x ++ y.map (Slice.shift (deg x)) ++ cupsDown (deg x) i

/-- The adjoint of a box: the reflected list of slices, its top points led around the left. -/
def starW [∀ k, Star (L k)] (x : List (Slice L)) : List (Slice L) :=
  capsN 0 (deg x) ++ (starWord x).map (Slice.shift (deg x))

/-- The last string of a box of level `k + 1` closed around the right: a box of level `k`. -/
def closeW (k : ℕ) (x : List (Slice L)) : List (Slice L) :=
  Slice.cap k :: (x ++ [Slice.cup (deg x + k)])

/-- Formal combinations of lists of slices, the free module on all lists. -/
abbrev V (L : ℕ → Type u) : Type u :=
  WordCalc.W ℂ (Slice L)

/-- The formal combinations of the lists of slices that lead from `p` points to `q` points. -/
noncomputable def Hom (p q : ℕ) : Submodule ℂ (V L) :=
  Submodule.span ℂ {v | ∃ w : List (Slice L), Valid false p w q ∧ v = WordCalc.wd w}

/-- The linear map on formal combinations of lists of slices with given values on the lists. -/
noncomputable def ofWords {M : Type*} [AddCommMonoid M] [Module ℂ M] (f : List (Slice L) → M) :
    V L →ₗ[ℂ] M :=
  (MonoidAlgebra.basis (FreeMonoid (Slice L)) ℂ).constr ℂ fun w => f w.toList

/-- The linear map with given values on the lists of slices takes these values. -/
theorem ofWords_wd {M : Type*} [AddCommMonoid M] [Module ℂ M] (f : List (Slice L) → M)
    (w : List (Slice L)) : ofWords f (WordCalc.wd w) = f w := by
  have : (WordCalc.wd w : V L) =
      MonoidAlgebra.basis (FreeMonoid (Slice L)) ℂ (FreeMonoid.ofList w) := by
    simp [WordCalc.wd]
  rw [ofWords, this, Module.Basis.constr_basis]
  rfl

/-- The formal combination with every list of slices moved `d` strings to the right. -/
noncomputable def shiftL (d : ℕ) : V L →ₗ[ℂ] V L :=
  ofWords fun w => WordCalc.wd (w.map (Slice.shift d))

/-- The adjoint of a formal combination of lists of slices: the coefficients are conjugated
and the lists reflected. -/
noncomputable def starL [∀ k, Star (L k)] (x : V L) : V L :=
  ofWords (fun w => WordCalc.wd (starWord w)) (MonoidAlgebra.map (starRingEnd ℂ : ℂ →+ ℂ) x)

open Classical in
/-- The part of a formal combination on the boxes with at least `i` top points. -/
noncomputable def cut (i : ℕ) : V L →ₗ[ℂ] V L :=
  ofWords fun w => if IsGJS w ∧ i ≤ deg w then WordCalc.wd w else 0

/-- The `i`-th term of the left multiplication by the box `x`, on formal combinations: boxes
with fewer than `i` top points and lists that are not boxes are sent to zero. -/
noncomputable def lmulTerm (i : ℕ) (x : List (Slice L)) : V L →ₗ[ℂ] V L :=
  (LinearMap.mulLeft ℂ (WordCalc.wd x : V L)).comp
    ((LinearMap.mulRight ℂ (WordCalc.wd (cupsDown (deg x) i) : V L)).comp
      ((shiftL (deg x)).comp (cut i)))

/-- The left multiplication by the box `x` on formal combinations of boxes. -/
noncomputable def lmul (x : List (Slice L)) : V L →ₗ[ℂ] V L :=
  ∑ i ∈ Finset.range (deg x + 1), lmulTerm i x

end PlanarAlgebraB.GJS

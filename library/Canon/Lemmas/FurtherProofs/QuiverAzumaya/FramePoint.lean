/-
Points of the classical locus with arbitrary values at some arrows.
-/
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.Monomials
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Points with arbitrary values at some arrows

Let `f` be a family of arrows of a quiver.  We consider the points of the classical locus whose
matrices at the `f c` are arbitrary, while those of the reverses are zero and those of all other
arrows are fixed: they are one point over a ring of polynomials.

* `FurtherProofs.QuiverAzumaya.IsFramePoint`: this point.
* `FurtherProofs.QuiverAzumaya.letterDegree`: the degrees of the matrices of the arrows.
* `FurtherProofs.QuiverAzumaya.lowestMonomial`: the monomial of lowest degree.
-/

noncomputable section

open QuantumGroup SourceTargetQuiver FurtherTheory.QuiverAzumaya MvPolynomial

namespace FurtherProofs.QuiverAzumaya

variable {P : SourceTargetQuiver.{0, 0}} (d : P.I₀ → ℕ) {κ : Type} (f : κ → P.I₁)

/-- The places of the matrices of the arrows `f c`. -/
abbrev FramePlace : Type := Σ c, Fin (d (P.s (f c))) × Fin (d (P.t (f c)))

variable {d} in
/-- The point whose coordinates are the variables at the arrows `f c`, zero at their reverses, and
constants at the other arrows. -/
structure IsFramePoint [DecidableEq P.I₀] [Fintype P.I₁]
    (y : FramedCoordinateRing ℂ P d →ₐ[ℂ] MvPolynomial (FramePlace d f) ℂ) : Prop where
  up : ∀ c i k, y (FramedCoordinateRing.gen ℂ P d (.inl (f c)) i k) = X ⟨c, (i, k)⟩
  down : ∀ c i k, y (FramedCoordinateRing.gen ℂ P d (.inr (f c)) i k) = 0
  old : ∀ x, (∀ c, Sum.elim id id x ≠ f c) → ∀ i k, ∃ r,
    y (FramedCoordinateRing.gen ℂ P d x i k) = C r

open Classical in
/-- The degrees of the matrix of an arrow: one at `c` for `f c` and minus one for its reverse. -/
def letterDegree (x : P.I₁ ⊕ P.I₁) (c : κ) : ℤ :=
  (if x = .inl (f c) then 1 else 0) - (if x = .inr (f c) then 1 else 0)

open Classical in
/-- The product of the highest powers of the entries of the reverses of the arrows `f c`. -/
def lowestMonomial [DecidableEq P.I₀] [Fintype P.I₁] [LinearOrder P.I₁] (q : ℂˣ) (ℓ : ℕ) :
    DetLocalizedQuantumQuiverAlgebra q P d :=
  monomial (DetLocalizedQuantumQuiverAlgebra.gen q P d) fun e =>
    if ∃ c, e.1 = .inr (f c) then ℓ - 1 else 0

end FurtherProofs.QuiverAzumaya

end

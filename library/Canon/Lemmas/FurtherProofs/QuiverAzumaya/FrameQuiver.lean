/-
A quiver with new arrows at its vertices.
-/
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.Fibre
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.FramePoint
import Canon.QuantumGroup.QuantumQuiver.MomentMap
import Mathlib.Data.Sum.Order

/-!
# The framed quiver

We add to a quiver one arrow into a vertex `v₀` and, for every basis vector at a vertex, one arrow
out of this vertex; the other ends of the new arrows are new vertices of dimension one.  Over a
point `x` of the classical locus of the quiver there lie the points with arbitrary matrices of the
new arrows whose reverses are zero.  The base change of the quantised algebra to all of them is a
graded algebra.

* `FurtherProofs.QuiverAzumaya.frameQuiver`: the quiver.
* `FurtherProofs.QuiverAzumaya.IsFrameFibre`: the graded algebra.
* `FurtherProofs.QuiverAzumaya.frameInvariants`: the elements of a given degree of its left ideal
  of lowest degree on which the moment matrices at the old vertices are given scalars.
-/

noncomputable section

open QuantumGroup SourceTargetQuiver MvPolynomial

namespace FurtherProofs.QuiverAzumaya

variable {Q : SourceTargetQuiver.{0, 0}} (d : Q.I₀ → ℕ) (v₀ : Q.I₀)

/-- The new arrows: one into the vertex `v₀`, and one for every basis vector of a vertex, out of
this vertex. -/
abbrev Frame : Type := Option (Σ v, Fin (d v))

/-- The quiver `Q` with new arrows, greater than the old ones, each with a new vertex at its other
end. -/
abbrev frameQuiver : SourceTargetQuiver.{0, 0} where
  I₀ := Q.I₀ ⊕ Frame d
  I₁ := Q.I₁ ⊕ₗ Frame d
  s e := Sum.elim (fun e => .inl (Q.s e)) (fun o => o.elim (.inr none) fun i => .inl i.1) (ofLex e)
  t e := Sum.elim (fun e => .inl (Q.t e)) (fun o => o.elim (.inl v₀) fun i => .inr (some i))
    (ofLex e)

/-- The new vertices have dimension one. -/
abbrev frameDim : (frameQuiver d v₀).I₀ → ℕ := Sum.elim d fun _ => 1

/-- The new arrows as arrows of the new quiver. -/
abbrev frame (c : Frame d) : (frameQuiver d v₀).I₁ := toLex (.inr c)

/-- The number of entries of the matrix of a new arrow. -/
def frameSize (c : Frame d) : ℕ := c.elim (d v₀) fun i => d i.1

variable {d v₀}

/-- The matrices of the old arrows. -/
def oldFamily {B : Type} (G : (frameQuiver d v₀).MatrixFamily (frameDim d v₀) B) :
    Q.MatrixFamily d B
  | .inl e => G (.inl (toLex (.inl e)))
  | .inr e => G (.inr (toLex (.inl e)))

variable [DecidableEq Q.I₀]

variable (v₀) in
/-- The scalars at the old vertices that correspond to `ξ` for the new quiver. -/
def frameScalar (q : ℂˣ) (ξ : Q.I₀ → ℂˣ) (v : Q.I₀) : ℂˣ := if v = v₀ then q ^ 2 * ξ v else ξ v

variable [Fintype Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁] [LinearOrder (Frame d)] {q : ℂˣ} {ℓ : ℕ}
  {B : Type} [Ring B] [Algebra ℂ B]

/-- The graded base change along the points that extend `x` by arbitrary values at the new
arrows. -/
structure IsFrameFibre (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)
    [Algebra (MvPolynomial (FramePlace (frameDim d v₀) (frame d v₀)) ℂ) B]
    (x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ) (𝒜 : (Frame d → ℤ) → Submodule ℂ B)
    (y : FramedCoordinateRing ℂ (frameQuiver d v₀) (frameDim d v₀) →ₐ[ℂ]
      MvPolynomial (FramePlace (frameDim d v₀) (frame d v₀)) ℂ)
    (j : DetLocalizedQuantumQuiverAlgebra q (frameQuiver d v₀) (frameDim d v₀) →ₐ[ℂ] B) : Prop where
  isFibre : IsFibre hℓ hℓ1 hq y j
  isFramePoint : IsFramePoint (frame d v₀) y
  old : ∀ a i k, y (oldFamily (FramedCoordinateRing.gen ℂ (frameQuiver d v₀) _) a i k) =
    C (x (FramedCoordinateRing.gen ℂ Q d a i k))
  moment : ∀ v i k, y (FramedCoordinateRing.momentMap ℂ (frameQuiver d v₀) _ (Sum.inl v) i k) =
    C (x (FramedCoordinateRing.momentMap ℂ Q d v i k))
  moment_new : ∀ c i k,
    y (FramedCoordinateRing.momentMap ℂ (frameQuiver d v₀) _ (Sum.inr c) i k) = 1
  gen_mem : ∀ a i k, j (DetLocalizedQuantumQuiverAlgebra.gen q _ _ a i k) ∈
    𝒜 (letterDegree (frame d v₀) a)
  X_mem : ∀ u : FramePlace (frameDim d v₀) (frame d v₀),
    algebraMap (MvPolynomial (FramePlace (frameDim d v₀) (frame d v₀)) ℂ) B (X u) ∈
      𝒜 (Pi.single u.1 (ℓ : ℤ))

variable (ℓ) in
/-- The elements of degree `a` above the lowest one, in the left ideal of the monomial of lowest
degree, on which the moment matrices at the old vertices are the scalars that correspond to `ξ`. -/
def frameInvariants (𝒜 : (Frame d → ℤ) → Submodule ℂ B)
    (j : DetLocalizedQuantumQuiverAlgebra q (frameQuiver d v₀) (frameDim d v₀) →ₐ[ℂ] B)
    (ξ : Q.I₀ → ℂˣ) (a : Frame d → ℕ) : Submodule ℂ B :=
  killedPart 𝒜 (j (lowestMonomial _ (frame d v₀) q ℓ)) {σ | ∃ v i k, σ = j
      (DetLocalizedQuantumQuiverAlgebra.momentMap q (frameQuiver d v₀) (frameDim d v₀) (Sum.inl v)
        i k) - algebraMap ℂ B (if i = k then (frameScalar v₀ q ξ v : ℂ) else 0)}
    fun c => a c - (frameSize d v₀ c * (ℓ - 1 : ℕ) : ℤ)

end FurtherProofs.QuiverAzumaya

end

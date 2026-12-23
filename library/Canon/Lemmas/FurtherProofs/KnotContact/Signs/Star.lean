/-
Cauchy-Riemann problems with one end put into a problem with punctures.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Piece
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Gauged
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.SignRule
import Mathlib.Data.Sigma.Order
import Mathlib.Data.Sum.Order

/-!
# Stars of linear problems

A problem with one end is put into a problem with punctures at each of its punctures, at small scales.
So operators are glued in at the punctures of a disc, and the linear problem of a disc near a building
arises from those of its parts.  Such a star is framed when its parts are, with bounds that do not see
the scales, and its sign is the product of theirs.

## Main definitions

* `KnotContact.EndOperator.IsCap C r`: operators with one end that is slow and invariant under scaling.
* `KnotContact.DiscProblem.HasEnds P top C`: the ends of a problem tend to those of such operators.
* `KnotContact.EndProblem.IsPiece`: problems with one end that are invertible, with bounds.
* `KnotContact.DiscProblem.IsStar P X Q Z y lam ρ Λ η R eU eQ`: the problem `R` is a star with the
  centre `P` and the pieces `Z i`.
* `KnotContact.DiscProblem.filled P top Q Z ε`: the exact star at the scale `ε`.
-/

open Set
open scoped ContDiff

noncomputable section

namespace KnotContact

open ScaledHalfPlane (BorderedOperator scale)

/-- A problem with one end as a problem without punctures, for the radial vector `r`. -/
def EndProblem.problem (E : EndProblem) (r : Vec) : DiscProblem :=
  ⟨0, Fin.elim0, E.frame, E.potential, r, E.unknowns, E.image⟩

namespace EndOperator

variable (C : EndOperator)

/-- Outside the radius `R` the operator is invariant under scaling. -/
def IsStatic (R : ℝ) : Prop :=
  0 < R ∧ (∀ s ≥ R, C.frame s = C.frame R) ∧ (∀ s ≤ -R, C.frame s = C.frame (-R)) ∧
    ∀ z ∈ upperHalf, R ≤ ‖z‖ → ∀ t ≥ (1 : ℝ), t • C.potential (t * z) = C.potential z

/-- The operator is framed by its equations, and its end is slow and invariant under scaling. -/
structure IsCap (r : Vec) : Prop where
  isFramed : C.IsFramed r
  exists_isStatic : ∃ R, C.IsStatic R
  hasIndex : (C.toProblem.problem r).HasIndex C.index

end EndOperator

namespace DiscProblem

variable (P : DiscProblem) (top : EndOperator)

/-- At the end `σ` of the strip at the point `x` the problem tends to the end of the operator `C`. -/
def HasEnd (x σ : ℝ) (C : EndOperator) : Prop :=
  ∃ R, C.IsStatic R ∧ IsExpDecaying σ (fun w => P.frame (x + Real.exp w.re) - C.frame R) ∧
    IsExpDecaying σ (fun w => P.frame (x - Real.exp w.re) - C.frame (-R)) ∧
    IsExpDecaying σ fun w => (starRingEnd ℂ) (Complex.exp w) • P.potential (x + Complex.exp w) -
      (starRingEnd ℂ) (R * Complex.exp (w.im * Complex.I)) •
        C.potential (R * Complex.exp (w.im * Complex.I))

/-- The problem tends to `top` at infinity and to the operators `C i` at the punctures, and the images
of the added unknowns vanish there. -/
structure HasEnds (C : Fin P.arity → EndOperator) : Prop where
  contDiffOn_frame : ContDiffOn ℝ ∞ P.frame {s | ∀ i, s ≠ P.puncture i}
  totallyReal : ∀ s, (∀ i, s ≠ P.puncture i) →
    LinearIndependent ℂ fun i => P.frame s (Pi.single i 1)
  top : P.HasEnd 0 1 top
  hasEnd : ∀ i, P.HasEnd (P.puncture i) (-1) (C i)
  image_eq_zero : ∃ η > 0, ∀ j, ∀ z : ℂ, (1 ≤ η * ‖z‖ ∨ ∃ i, ‖z - P.puncture i‖ ≤ η) →
    P.image j z = 0

end DiscProblem

/-- A frame of a boundary condition and its derivative are bounded at the scale of the marked points `X`,
and it is uniformly totally real. -/
structure IsTameFrame (X : Finset ℂ) (C : ℝ) (F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ F {s | (s : ℂ) ∉ X}
  norm_le : ∀ s : ℝ, (s : ℂ) ∉ X → ‖F s‖ ≤ C
  norm_deriv_le : ∀ s : ℝ, (s : ℂ) ∉ X → scale X s * ‖deriv F s‖ ≤ C
  le_norm : ∀ s : ℝ, (s : ℂ) ∉ X → ∀ a b, ‖a‖ ≤ C * ‖F s a + Complex.I • F s b‖

/-- On the part `O` of the half plane two boundary conditions and terms of order zero agree up to `η` at
the scale of the marked points `X`. -/
structure IsClose (X : Finset ℂ) (O : Set ℂ) (η : ℝ) (F F' : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec)
    (B B' : ℂ → Vec →L[ℝ] Vec) : Prop where
  frame : ∀ s : ℝ, (s : ℂ) ∈ O \ X → ‖F' s - F s‖ ≤ η
  deriv : ∀ s : ℝ, (s : ℂ) ∈ O \ X → scale X s * ‖deriv F' s - deriv F s‖ ≤ η
  potential : ∀ z ∈ (O ∩ upperHalf) \ X, scale X z * ‖B' z - B z‖ ≤ η

/-- A problem with one end is invertible in the weighted spaces, with bounds for all its data, when its
added unknowns and equations are multiplied by positive numbers; there are at most `n` of each. -/
def EndProblem.IsPiece (Z : EndProblem) (n : ℕ) (C M δ : ℝ) : Prop :=
  Z.unknowns ≤ n ∧ Z.equations ≤ n ∧
    ∃ (X : Finset ℂ) (f : Fin Z.equations → ℂ →₀ (Vec →L[ℝ] ℝ)) (a : Fin Z.unknowns → ℝ)
      (b : Fin Z.equations → ℝ),
      (∀ x ∈ X, x.im < 0 ∧ ‖x‖ ≤ C) ∧ IsTameFrame X C Z.frame ∧ (∀ j, 0 < a j) ∧ (∀ i, 0 < b i) ∧
        (∀ j, ∀ z ∈ upperHalf, C ≤ ‖z‖ → Z.image j z = 0) ∧
        (∀ i, ∀ z ∈ (f i).support, z ∈ upperHalf ∧ ‖z‖ ≤ C) ∧
        (∀ i ξ, Z.form i ξ = (f i).sum fun z ℓ => ℓ (ξ z)) ∧
        let A : BorderedOperator 3 (Fin Z.unknowns) (Fin Z.equations) :=
          ⟨X, Gluing.endWeight X δ 0, fun s => (Z.frame s).range, Z.potential,
            fun j => a j • Z.image j, fun i => b i • f i⟩
        A.IsAdmissible n C ∧ A.IsInvertible M

namespace DiscProblem

variable (P : DiscProblem)

/-- The problem `R` is that of the pieces `Z i`, in the coordinate `(z - y i) / lam i`, about the
punctures of `P`, up to the factor `exp Λ` beyond the radius `ρ i`, and up to this factor before it, and
everywhere else, it is within `η` of `P`; `X` is a marking of `P`.  It has the added unknowns and the
equations `Q` of `P`, followed by those of the pieces. -/
structure IsStar (X : Finset ℂ) {n : ℕ} (Q : Fin n → (ℂ → Vec) → ℝ) (Z : Fin P.arity → EndProblem)
    (y lam ρ : Fin P.arity → ℝ) (Λ η : ℝ) (R : EndProblem)
    (eU : Fin P.unknowns ⊕ₗ (Σₗ i, Fin (Z i).unknowns) ≃o Fin R.unknowns)
    (eQ : Fin n ⊕ₗ (Σₗ i, Fin (Z i).equations) ≃o Fin R.equations) : Prop where
  lam_pos : ∀ i, 0 < lam i
  inner : ∀ i, Real.exp Λ * (lam i + |y i - P.puncture i|) ≤ ρ i
  outer : ∀ i, Real.exp Λ * ρ i ≤ 1
  isClose : IsClose X {z | ∀ i, Real.exp (-Λ) * ρ i < ‖z - P.puncture i‖} η P.frame R.frame
    P.potential R.potential
  frame_eq : ∀ i, ∀ s : ℝ, |s - P.puncture i| ≤ Real.exp Λ * ρ i →
    R.frame s = (Z i).frame ((s - y i) / lam i)
  potential_eq : ∀ i, ∀ z ∈ upperHalf, ‖z - P.puncture i‖ ≤ Real.exp Λ * ρ i →
    R.potential z = (lam i)⁻¹ • (Z i).potential ((z - y i) / lam i)
  norm_image_sub_le : ∀ j z, ‖R.image (eU (toLex (.inl j))) z - P.image j z‖ ≤ η
  image_eq_zero : ∀ j z, P.image j =ᶠ[nhds z] 0 → R.image (eU (toLex (.inl j))) z = 0
  image_eq : ∀ i k z, R.image (eU (toLex (.inr (toLex ⟨i, k⟩)))) z =
    (lam i)⁻¹ • (Z i).image k ((z - y i) / lam i)
  form_eq : ∀ i ξ, R.form (eQ (toLex (.inl i))) ξ = Q i ξ
  form_eq_piece : ∀ i k ξ, R.form (eQ (toLex (.inr (toLex ⟨i, k⟩)))) ξ =
    (Z i).form k fun ζ => ξ (y i + lam i * ζ)

/-- The problem with the problems `Z i` put in at its punctures at the scale `ε`, as operators are
inserted, and with the end of `top`. -/
def filled (top : EndOperator) {n : ℕ} (Q : Fin n → (ℂ → Vec) → ℝ) (Z : Fin P.arity → EndProblem)
    (ε : ℝ) : EndProblem where
  frame := P.cappedFrame top (fun i => ((Z i).frame, (Z i).potential, ⟨0, Fin.elim0⟩)) ε
  potential := P.cappedPotential top (fun i => ((Z i).frame, (Z i).potential, ⟨0, Fin.elim0⟩)) ε
  unknowns := P.unknowns + ∑ i, (Z i).unknowns
  image := Fin.append P.image fun j z => let x := finSigmaFinEquiv.symm j
    (ε ^ 2)⁻¹ • (Z x.1).image x.2 (insertedCoord (P.puncture x.1) ε z)
  equations := n + ∑ i, (Z i).equations
  form := Fin.append Q fun j ξ => let x := finSigmaFinEquiv.symm j
    (Z x.1).form x.2 fun ζ => ξ (insertedPoint (P.puncture x.1) ε ζ)

end DiscProblem

end KnotContact

end

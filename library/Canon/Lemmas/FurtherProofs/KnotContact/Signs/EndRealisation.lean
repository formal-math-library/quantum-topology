/-
Banach spaces for Cauchy-Riemann problems with one given end.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Realisation
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.EndProblem

/-!
# Realisation of problems with one end

The signs of problems with the end of a given operator are computed in Banach spaces.  Here is what
has to be known of these: every term of order zero that is the given one far out gives a Fredholm
operator, which depends continuously on it, and values at points are continuous forms.

## Main definitions

* `KnotContact.EndOperator.potentials`: the terms of order zero that are those of an operator far out.
* `KnotContact.EndRealisation`: Banach spaces for the problems with a given end.
* `KnotContact.IsContinuousForm`: sums of linear functions of values, depending on a parameter.
-/

open Set
open scoped ContDiff

noncomputable section

namespace KnotContact

open FloerAnalysis.Orientation (Realisation)

/-- The smooth terms of order zero that far out are that of the operator. -/
def EndOperator.potentials (top : EndOperator) : Set (ℂ → Vec →L[ℝ] Vec) :=
  {B | ContDiffOn ℝ ∞ B upperHalf ∧ ∃ R : ℝ, ∀ z ∈ upperHalf, R ≤ ‖z‖ → B z = top.potential z}

/-- Banach spaces `W` and `E` for the sections that satisfy the boundary condition of `top` and tend
to real multiples of `r` at infinity, and for their images.  Every term of order zero that far out is
that of `top` gives a Fredholm operator. -/
structure EndRealisation (top : EndOperator) (r : Vec) (W E : Type*) [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The sections. -/
  source : Submodule ℝ (ℂ → Vec)
  /-- The right-hand sides. -/
  target : Submodule ℝ (ℂ → Vec)
  coe_source : (source : Set (ℂ → Vec)) = discSections (Fin.elim0 : Fin 0 → ℝ) top.frame r
  coe_target : (target : Set (ℂ → Vec)) = discTargets (Fin.elim0 : Fin 0 → ℝ)
  /-- The inclusions. -/
  spaces : Realisation source target (discForms (Fin.elim0 : Fin 0 → ℝ)) W E
  /-- The operator with a given term of order zero. -/
  operator : (ℂ → Vec →L[ℝ] Vec) → W →L[ℝ] E
  /-- The value at a point. -/
  value : ℂ → W →L[ℝ] Vec
  realises : ∀ B ∈ top.potentials,
    spaces.Realises (dbarOperator (Fin.elim0 : Fin 0 → ℝ) B) (operator B)
  isFredholm : ∀ B ∈ top.potentials, (operator B).IsFredholm
  norm_operator_sub_le : ∀ R : ℝ, ∃ C : ℝ, ∀ B ∈ top.potentials, ∀ B' ∈ top.potentials,
    (∀ z ∈ upperHalf, R ≤ ‖z‖ → B z = B' z) → ∀ η : ℝ, (∀ z ∈ upperHalf, ‖B z - B' z‖ ≤ η) →
      ‖operator B - operator B'‖ ≤ C * η
  norm_tgt_le : ∀ R : ℝ, ∃ C : ℝ, ∀ f : target, (∀ z ∈ upperHalf, R ≤ ‖z‖ → f.1 z = 0) →
    ∀ η : ℝ, (∀ z ∈ upperHalf, ‖f.1 z‖ ≤ η) → ‖spaces.tgt f‖ ≤ C * η
  /-- The right-hand sides that vanish far out are dense. -/
  dense_tgt : ∀ (y : E) (η : ℝ), 0 < η → ∃ f : target,
    (∃ R : ℝ, ∀ z ∈ upperHalf, R ≤ ‖z‖ → f.1 z = 0) ∧ ‖spaces.tgt f - y‖ < η
  continuousOn_value : ContinuousOn value upperHalf
  value_emb : ∀ z ∈ upperHalf, ∀ u : source, value z (spaces.emb u) = u.1 z

/-- A form that depends continuously on a parameter: a sum of linear functions of values at moving
points. -/
def IsContinuousForm (q : ℝ → (ℂ → Vec) → ℝ) : Prop :=
  ∃ (N : ℕ) (z : Fin N → ℝ → ℂ) (l : Fin N → ℝ → Vec →L[ℝ] ℝ),
    (∀ k, Continuous (z k) ∧ Continuous (l k) ∧ ∀ t, z k t ∈ upperHalf) ∧
      ∀ t ξ, q t ξ = ∑ k, l k t (ξ (z k t))

end KnotContact

end

/-
The trace calculus of formal combinations of lists of slices in a spherical C*-planar algebra.
-/
import Canon.Lemmas.GJS.Words
import Canon.PlanarAlgebra.Trace
import Canon.Lemmas.PlanarAlgebra.Moves

/-!
# The trace calculus of a spherical C*-planar algebra

A presentation evaluates the lists of slices that are tangles on `k` strings in its `k`-th
level, and its normalised trace gives a number for each of them.  This file extends both to
formal combinations of lists and collects the rules of the resulting calculus: the trace is
cyclic for lists between different numbers of points, positive, invariant under isotopy, under
the removal of loops and under moving a list to the right.

## Main definitions

* `PlanarAlgebraB.GJS.ev`, `PlanarAlgebraB.GJS.evL`: the image of a list of slices, and of a
  formal combination of lists.
* `PlanarAlgebraB.GJS.tau`, `PlanarAlgebraB.GJS.tauL`: the trace of a list of slices, and of a
  formal combination of lists.
* `PlanarAlgebraB.GJS.Std`: the standing hypotheses, a spherical C*-planar algebra with loop
  parameter `δ > 0`.
* `PlanarAlgebraB.GJS.Null`: the negligible combinations between given numbers of points.
-/

open scoped ComplexConjugate ComplexOrder

namespace PlanarAlgebraB.GJS

universe u v

variable {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra ℂ (P k)]
  {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)}

/-- The image under a presentation of a list of slices read as a tangle on `k` strings; it is
zero if the list is not such a tangle. -/
noncomputable def ev (Φ : Presentation ℂ L P incl) (k : ℕ) (w : List (Slice L)) : P k :=
  if h : Valid false k w k then Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.ofWord w h)) else 0

/-- The image under a presentation of a formal combination of lists of slices read as tangles
on `k` strings. -/
noncomputable def evL (Φ : Presentation ℂ L P incl) (k : ℕ) : V L →ₗ[ℂ] P k :=
  ofWords (ev Φ k)

open Classical in
/-- The trace of a list of slices: the normalised trace of its image on the least number of
strings on which it is a tangle, and zero if there is none. -/
noncomputable def tau (Φ : Presentation ℂ L P incl) (w : List (Slice L)) : ℂ :=
  if h : ∃ p, Valid false p w p then Φ.trace (Nat.find h) (ev Φ (Nat.find h) w) else 0

/-- The trace of a formal combination of lists of slices. -/
noncomputable def tauL (Φ : Presentation ℂ L P incl) : V L →ₗ[ℂ] ℂ :=
  ofWords (tau Φ)

/-- The negligible combinations of lists of slices from `p` points to `q` points: those whose
product with every combination back from `q` points to `p` points has trace zero. -/
noncomputable def Null (Φ : Presentation ℂ L P incl) (p q : ℕ) : Submodule ℂ (V L) where
  carrier := {u | u ∈ Hom p q ∧ ∀ b ∈ Hom q p, tauL Φ (u * b) = 0}
  add_mem' := fun {u u'} hu hu' =>
    ⟨add_mem hu.1 hu'.1, fun b hb => by rw [add_mul, map_add, hu.2 b hb, hu'.2 b hb, add_zero]⟩
  zero_mem' := ⟨zero_mem _, fun b _ => by rw [zero_mul, map_zero]⟩
  smul_mem' := fun c u hu =>
    ⟨Submodule.smul_mem _ c hu.1, fun b hb => by
      rw [smul_mul_assoc, map_smul, hu.2 b hb, smul_zero]⟩

variable [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)]

/-- The standing hypotheses: the presentation is a spherical C*-planar algebra whose loop
parameter is the positive number `δ`. -/
structure Std (Φ : Presentation ℂ L P incl) (δ : ℝ) : Prop where
  spherical : Φ.IsSpherical
  cstar : Φ.IsCStar
  pos : 0 < δ
  loop : Φ.loopParameter false = (δ : ℂ)

end PlanarAlgebraB.GJS

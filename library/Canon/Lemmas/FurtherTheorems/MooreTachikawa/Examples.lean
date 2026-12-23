/-
The symplectic plane as a correspondence.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Holonomic.Nondegenerate
import Canon.Lemmas.Hamiltonian.Point
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.PlaneScaling
import Canon.FurtherTheorems.MooreTachikawa.Basic

/-!
# The symplectic plane as a correspondence

## Main definitions

* `FurtherTheorems.MooreTachikawa.Correspondence.ofSource`: one group acts, the other trivially.

## Main results

* `FurtherTheorems.MooreTachikawa.exists_planeScaling`: the scalings of the symplectic plane.
-/

noncomputable section

open TensorProduct HopfAlgebra MvPolynomial HamiltonianWitness GarsideBaxter.MooreTachikawa
open LaurentPolynomial (T)

namespace FurtherTheorems.MooreTachikawa

/-- A holonomic variety on which the source acts and the target does not. -/
abbrev Correspondence.ofSource {A : Type} [CommRing A] [Algebra ℂ A] {P : PoissonAlgebra ℂ A}
    {G : ComplexAlgebraicGroup} [Algebra.FiniteType ℂ A] [IsReduced A] (hP : IsHolonomic P)
    (a : HamiltonianAction P G) (H : ComplexAlgebraicGroup) (s : Scaling P)
    (hs : ∀ t g x, s.act t (a.act g x) = a.act g (s.act t x))
    (hm : ∀ t ξ, s.act t (a.comoment ξ) = t (T 2) • a.comoment ξ) : Correspondence G H where
  carrier := A
  poisson := P
  isSymplectic := hP.isHolomorphicSymplecticVariety
  isHolonomic := hP
  source := a
  target := .trivial P H
  act_comm g h x := by simp
  source_comoment g η := by simp
  target_comoment h ξ := by simp
  scaling := s
  scale_source := hs
  scale_target t h x := by simp
  scale_source_comoment := hm
  scale_target_comoment t η := by simp

/-- Weights of the coordinates of the plane that add up to two give a scaling, which commutes with
the torus. -/
theorem exists_planeScaling {a b : ℤ} (h : a + b = 2) :
    ∃ s : Scaling planePoisson, s.coaction = weightComodule (planeWeight a b) ∧
      (∀ t p, s.act t p = weightAct (planeWeight a b) t p) ∧
      (∀ t g x, s.act t (planeAction.act g x) = planeAction.act g (s.act t x)) ∧
      ∀ t ξ, s.act t (planeAction.comoment ξ) = t (T 2) • planeAction.comoment ξ :=
  ⟨planeScaling a b h, rfl, planeScaling_act h, planeScaling_act_act h, planeScaling_comoment h⟩

end FurtherTheorems.MooreTachikawa

import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.SignedFloer

/-!
# Shifts of the gradings of Floer data

An integer may be added to both gradings of data for Floer cohomology: the squared phases stay, so
do the degrees of the intersection points, which only see the difference, and so does the
cohomology, mod two and with signs.

## Main definitions

* `KhovanovStudies.SymplecticKhovanov.shiftFloer D m`.
-/

open Set EmbeddedKahler
open HeegaardFloer (CoherentOrientation)

noncomputable section

namespace KhovanovStudies.SymplecticKhovanov

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}

/-- An integer does not change the phase of a lift. -/
theorem exp_two_pi_add_intCast (a : ℝ) (m : ℤ) :
    Circle.exp (2 * Real.pi * (a + m)) = Circle.exp (2 * Real.pi * a) := by
  rw [mul_add, Circle.exp_add,
    Circle.exp_eq_one.2 (⟨m, by ring⟩ : ∃ n : ℤ, 2 * Real.pi * m = n * (2 * Real.pi)), mul_one]

/-- A grading plus an integer is a grading of the same submanifold. -/
theorem isGrading_add_intCast {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {L : Set E} {θ : E → ℝ}
    (h : IsGrading η L θ) (m : ℤ) : IsGrading η L fun y => θ y + m :=
  ⟨h.1.add continuousOn_const, fun y hy => by rw [exp_two_pi_add_intCast]; exact h.2 y hy⟩

variable {Y : Set E} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {L₀ L₁ : Set E} {θ₀ θ₁ : E → ℝ}

/-- The data with the integer `m` added to both gradings. -/
def shiftFloer (D : FloerData Y η L₀ θ₀ L₁ θ₁) (m : ℤ) :
    FloerData Y η L₀ (fun y => θ₀ y + m) L₁ (fun y => θ₁ y + m) where
  M := D.M
  finiteDimensional := D.finiteDimensional
  ι := D.ι
  isKahlerEmbedding := D.isKahlerEmbedding
  range_eq := D.range_eq
  isVolumeFormOn := D.isVolumeFormOn
  isGradedLagrangian_fst :=
    ⟨D.isGradedLagrangian_fst.1, D.isGradedLagrangian_fst.2.1, D.isGradedLagrangian_fst.2.2.1,
      D.isGradedLagrangian_fst.2.2.2.1, isGrading_add_intCast D.isGradedLagrangian_fst.2.2.2.2 m⟩
  isGradedLagrangian_snd :=
    ⟨D.isGradedLagrangian_snd.1, D.isGradedLagrangian_snd.2.1, D.isGradedLagrangian_snd.2.2.1,
      D.isGradedLagrangian_snd.2.2.2.1, isGrading_add_intCast D.isGradedLagrangian_snd.2.2.2.2 m⟩
  isCompact_fst := D.isCompact_fst
  isCompact_snd := D.isCompact_snd
  hamiltonian := D.hamiltonian
  flow := D.flow
  isHamiltonianFlow := D.isHamiltonianFlow
  grading := fun y s => D.grading y s + m
  continuousOn_grading := D.continuousOn_grading.add continuousOn_const
  grading_zero := fun y hy => by rw [D.grading_zero y hy]
  hasSquaredPhase := fun y hy s hs => by
    rw [exp_two_pi_add_intCast]; exact D.hasSquaredPhase y hy s hs
  J := D.J
  isRegularPath := D.isRegularPath

/-- The generators keep their degrees. -/
theorem hasDegree_shiftFloer (D : FloerData Y η L₀ θ₀ L₁ θ₁) (m : ℤ) (x : D.Generator) (k : ℤ) :
    (shiftFloer D m).HasDegree x k ↔ D.HasDegree x k := by
  simp only [FloerData.HasDegree, HasMaslovDegree, shiftFloer, add_sub_add_right_eq_sub]

/-- Cohomology depends only on the pieces of each degree. -/
theorem gradedCohomology_congr {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]
    (f : V →ₗ[R] V) {C C' : ℤ → Submodule R V} (h : ∀ i, C i = C' i) (k : ℤ) :
    Nonempty (gradedCohomology f C k ≃ₗ[R] gradedCohomology f C' k) := by
  obtain rfl : C = C' := funext h
  exact ⟨LinearEquiv.refl _ _⟩

/-- The cohomology modulo two does not see the shift. -/
theorem cohomology_shiftFloer (D : FloerData Y η L₀ θ₀ L₁ θ₁) (m k : ℤ) :
    Nonempty ((shiftFloer D m).cohomology k ≃ₗ[ZMod 2] D.cohomology k) :=
  gradedCohomology_congr D.differential
    (C := fun i => Finsupp.supported (ZMod 2) (ZMod 2) {x | (shiftFloer D m).HasDegree x i})
    (fun i => congrArg (Finsupp.supported (ZMod 2) (ZMod 2))
      (Set.ext fun x => hasDegree_shiftFloer D m x i)) k

/-- The strips and their orientations are the same. -/
def shiftOrientations (D : FloerData Y η L₀ θ₀ L₁ θ₁) (m : ℤ)
    (o : CoherentOrientation {D.J} D.firstSet D.secondSet) :
    CoherentOrientation {(shiftFloer D m).J} (shiftFloer D m).firstSet (shiftFloer D m).secondSet :=
  o

/-- With signs the cohomology does not see the shift either. -/
theorem cohomologyOver_shiftFloer (D : FloerData Y η L₀ θ₀ L₁ θ₁) (m k : ℤ) (R : Type)
    [CommRing R] (o : CoherentOrientation {D.J} D.firstSet D.secondSet) :
    Nonempty ((shiftFloer D m).cohomologyOver R (shiftOrientations D m o) k ≃ₗ[R]
      D.cohomologyOver R o k) :=
  gradedCohomology_congr (D.differentialOver R o)
    (C := fun i => Finsupp.supported R R {x | (shiftFloer D m).HasDegree x i})
    (fun i => congrArg (Finsupp.supported R R)
      (Set.ext fun x => hasDegree_shiftFloer D m x i)) k

end KhovanovStudies.SymplecticKhovanov

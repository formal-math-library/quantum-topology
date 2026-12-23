import Canon.Lemmas.FurtherProofs.PropertyP.Equation.Deformation

/-!
# The adjoint of the deformation operator of a connection

* `FurtherProofs.PropertyP.exists_deformationPotential_single`: the part of order zero preserves
  forms with real coefficients.
* `FurtherProofs.PropertyP.adjoint_deformationPotential_mem`: the adjoint of the part of order
  zero preserves forms with imaginary coefficients.
* `FurtherProofs.PropertyP.deformationAdjoint`: the formal adjoint of the deformation operator
  of a connection.
-/

open scoped Manifold ContDiff ENNReal Quaternion Topology RealInnerProductSpace
open Set Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ} {A : Fin 4 → M → ℍ[ℝ]}

/-- The part of order zero preserves forms with real coefficients. -/
theorem exists_deformationPotential_single (x : M) (i j : Fin 4) :
    ∃ c : ℝ, deformationPotential he A x (WithLp.toLp 2 (Pi.single i 1)) j = c • (1 : ℍ[ℝ]) := by
  have h1 (k l : Fin 4) : ⁅A k x, (Pi.single i 1 : Fin 4 → ℍ[ℝ]) l⁆ = 0 := by
    rcases eq_or_ne l i with rfl | h
    · simp [Ring.lie_def]
    · simp [Ring.lie_def, h]
  have h2 (c : Fin 4 → ℝ) : ∑ k, c k • (Pi.single i 1 : Fin 4 → ℍ[ℝ]) k = c i • (1 : ℍ[ℝ]) := by
    simp [Pi.single_apply]
  refine Fin.cases ⟨frameDivergence he i x, ?_⟩ (fun j => ⟨-(structureFunction he 0 j.succ i x +
    structureFunction he (j + 1).succ (j + 2).succ i x), ?_⟩) j
  · rw [deformationPotential_apply_zero]
    simp only [h1, add_zero, h2]
  · rw [deformationPotential_apply_succ]
    simp only [selfDual, h1, h2, sub_self, zero_sub, neg_smul, add_smul]
    abel

/-- The adjoint of the part of order zero preserves forms with imaginary coefficients. -/
theorem adjoint_deformationPotential_mem (x : M) (w : FormSpace) (hw : w ∈ imaginaryForms) :
    ContinuousLinearMap.adjoint (deformationPotential he A x) w ∈ imaginaryForms := fun i => by
  have h1 (p : ℍ[ℝ]) (c : ℝ) : ⟪p, c • (1 : ℍ[ℝ])⟫ = c * p.re := by
    rw [real_inner_smul_right, Quaternion.inner_def, star_one, mul_one]
  have h2 (v : FormSpace) : ⟪v, WithLp.toLp 2 (Pi.single i 1)⟫ = (v i).re := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i (fun j _ hj => by simp [hj])
      fun hi => absurd (Finset.mem_univ i) hi]
    simpa using h1 (v i) 1
  rw [← h2, ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  obtain ⟨c, hc⟩ := exists_deformationPotential_single (he := he) (A := A) x i j
  rw [hc, h1, hw j, mul_zero]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G] {N : ℝ}

/-- **The formal adjoint of the deformation operator** of a connection. -/
def deformationAdjoint (ht : IsTwist e q) (hA : IsConnection I q A)
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N)
    (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) :
    TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) :=
  twistedAdjoint ht ht.isTwistedSymbol_deformationSymbol hN
    (twistedField (frameVolume e) _ hm (ht.isTwistedField_deformationPotential hA))

end FurtherProofs.PropertyP

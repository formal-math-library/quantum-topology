/-
First consequences of the definition of the quantum representation by mapping cylinders.
-/
import Canon.Lemmas.Bordism.PushLagrangian
import Canon.Lemmas.FurtherNotions.MappingCylinder.CylinderGluing
import Canon.Lemmas.FurtherNotions.QuantumAction.HandlebodyBordism
import Canon.Lemmas.FurtherNotions.QuantumAction.SplittingSurface
import Canon.Lemmas.FieldTheoryResults.RTDefect.ClassSplit.PartCohomology
import Canon.Lemmas.WRT.EmptyVector
import Canon.Lemmas.WRT.PointStateSpace.Basic
import Canon.Lemmas.WRT.PointStateSpace.Empty
import Canon.Lemmas.WRT.PointStateSpaceEmpty
import Canon.WRT.QuantumRepresentation.MappingCylinder

/-!
# The closed first handlebody with boundary an extended surface

The quantum representation of the mapping class group is defined by the vectors of the closed first
handlebody of a Heegaard splitting and by the operators of mapping cylinders.

## Main results

* `FurtherNotions.MappingCylinder.exists_isFirstHandlebody`: the closed first handlebody of a splitting.
* `FurtherNotions.MappingCylinder.operator_unique`: a mapping cylinder has at most one operator.
* `FurtherNotions.MappingCylinder.three_le`: the index of a quantum representation is at least three.
-/

open scoped Manifold ContDiff
open BordismB Function Set Skein WRT FurtherNotions.QuantumAction

noncomputable section

namespace FurtherNotions.MappingCylinder

/-- A mapping cylinder has at most one operator. -/
theorem operator_unique {p : ℕ} {A : ℂˣ} {S : ExtendedSurface}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {hf : S.surface.orientation.Preserves S.surface.orientation f}
    {U U' : StateSpace p A S →ₗ[ℂ] StateSpace p A S}
    (hU : IsBordismOperator (StateSpace.mk p A) (ExtendedBordismB.mappingCylinder f hf) U)
    (hU' : IsBordismOperator (StateSpace.mk p A) (ExtendedBordismB.mappingCylinder f hf) U') :
    U = U' := by
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun ⟨⟨E, hE⟩, M, L⟩ => LinearMap.ext_ring ?_)
  obtain ⟨X, K, j₁, j₂, hg, hK⟩ := exists_isGluing_mappingCylinder M L f hf
  exact (hU M X L K j₁ j₂ hg hK).trans (hU' M X L K j₁ j₂ hg hK).symm

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} (s : HeegaardSplitting oF g)

/-- **A closed first handlebody** whose boundary is an extended surface with the Lagrangian subspace
of the classes that extend over the handlebody. -/
theorem exists_isFirstHandlebody :
    ∃ (S : ExtendedSurface) (e : F ≃ₘ^∞⟮J, 𝓡 2⟯ S.surface.carrier)
      (H : BordismB ExtendedSurface.empty.surface S.surface)
      (j : H.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsFirstHandlebody s e H j ∧
        H.pushLagrangian ExtendedSurface.empty.lagrangian = S.lagrangian ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, q.1.1 0 < ε →
          j (H.outCollar q) = s.bicollar (e.symm q.2, -q.1.1 0) := by
  obtain ⟨S, e, he⟩ := s.exists_closedOrientedManifold
  obtain ⟨H, j, hj, hji, hjo, hjr, hjb, hc⟩ := exists_handlebody s S he
  obtain ⟨β, hβ⟩ := FieldTheoryResults.RTDefect.exists_isCupPairing S
  obtain ⟨β₀, hβ₀, hL₀⟩ := ExtendedSurface.empty.isLagrangian
  exact ⟨⟨S, _, β, hβ, H.isLagrangianB_pushLagrangian hβ₀ hβ hL₀⟩, e, H, j,
    ⟨he, hj, hji, hjo, hjr, hjb⟩, rfl, hc⟩

variable {s} {p : ℕ} {A : ℂˣ}
  {ρ : Surface.Mod oF (∅ : Set F) →* (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) ⧸
    Subgroup.center (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A)}

/-- The constant `η` vanishes at the indices below those of the theory. -/
theorem eta_eq_zero (hA : IsPrimitiveRoot A (2 * p)) (hp : p < 3) : eta p A = 0 := by
  have h : ((A : ℂ) ^ 2) ^ 2 = 1 ∨ p = 0 := by
    rcases eq_or_ne p 0 with rfl | h0
    · exact Or.inr rfl
    · have h1 := congrArg (Units.val : ℂˣ → ℂ)
        ((hA.pow_eq_one_iff_dvd 4).2 (by interval_cases p <;> omega))
      rw [← pow_mul]
      exact Or.inl (by simpa using h1)
  rcases h with h | rfl
  · have hA0 : (A : ℂ) ≠ 0 := A.ne_zero
    have : (A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = 0 := by
      rw [Units.val_inv_eq_inv_val]
      field_simp
      linear_combination h
    rw [eta, this, zero_div]
  · simp [eta]

/-- **The index of the theory is at least three**: below it the spaces of the surfaces vanish. -/
theorem three_le (h : IsBHMVRepresentation s p A ρ) : 3 ≤ p := by
  by_contra hp
  obtain ⟨S, e, H, j, hj, -⟩ := exists_isFirstHandlebody s
  obtain ⟨Θ, -⟩ := h.2.2 S e ⟨H, 0⟩ j hj
  obtain ⟨ε, -⟩ := PointStateSpace.exists_linearEquiv_stateSpace (p := p) (A := A) S
  obtain ⟨x⟩ : Nonempty F := (compactSpace_of_bicollar s.isHeegaardSplitting s.isLocalDiffeomorph
    s.injective s.image_zero).2.1.toNonempty
  have hzero : (LinearMap.id : PointStateSpace p A (BandedPoints.empty S) →ₗ[ℂ] _) = 0 :=
    PointStateSpace.hom_ext fun M =>
      have : Nonempty M.2.1.toBordismB.carrier := ⟨M.2.1.toBordismB.outEnd (e x)⟩
      PointStateSpace.mk_eq_zero_of_nonempty M (eta_eq_zero h.2.1 (not_le.1 hp))
  exact s.mk_mk_empty_ne_zero ℂ A ((Θ.trans ε).map_eq_zero_iff.1 (LinearMap.congr_fun hzero _))

end FurtherNotions.MappingCylinder

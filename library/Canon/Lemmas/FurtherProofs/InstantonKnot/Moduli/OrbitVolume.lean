/-
Integrals over spaces of solutions which correspond.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.OrbitImage
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.Volume

/-!
# Integrals over spaces of solutions which correspond

If the solutions of two problems correspond, with their orbits and coordinates, then the volume of
the one space of orbits is carried to that of the other one, and so are the integrals of forms whose
values agree.  In particular the integral over a set depends only on the solutions in it.

## Main results

* `FurtherProofs.InstantonKnot.IsOrbitEquiv.volume_eq`: the volumes correspond.
* `FurtherProofs.InstantonKnot.IsOrbitEquiv.integral_eq`: **the integrals correspond**.
* `FurtherProofs.InstantonKnot.Problem.integral_eq_of_solutions_eq`: sets with the same solutions.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {P : Problem F.theory Λ Φ}
  {S : Set (Λ × (M → FormSpace))} [P.IsInvariant S] {k : ℕ}
  {sgn : Λ × (M → FormSpace) → (Λ × F.imaginaryForms.jets →L[ℝ]
    Lp (ImaginaryForm 4) 2 T.volume × (Φ × EuclideanSpace ℝ (Fin k))) → ℤ}
  {Ω : PairForm Λ M FormSpace k}

section Equiv

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I' N] [T2Space N]
  {T' : MetricFrame I' N 4} {F' : QuaternionBundle T'} {Λ' Φ' : Type*} [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ'] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ']
  {P' : Problem F'.theory Λ' Φ'} {S' : Set (Λ' × (N → FormSpace))} [P'.IsInvariant S']
  {e : P.SolutionSpace S ≃ P'.SolutionSpace S'} (h : IsOrbitEquiv F.boundedGaugeGroup
    F'.boundedGaugeGroup (Problem.coordinates k) (Problem.coordinates k) e)
  [LindelofSpace (OrbitSpace F.boundedGaugeGroup (P.SolutionSpace S))]
  (hγ : ∀ z : P.SolutionSpace S, ∃ (V : Set (EuclideanSpace ℝ (Fin k)))
    (γ : EuclideanSpace ℝ (Fin k) → P.SolutionSpace S),
      IsOrbitChart F.boundedGaugeGroup edist (Problem.coordinates k) V γ ∧ ∃ s ∈ V, γ s = z)
include h hγ

/-- **The volumes correspond**, if there are parametrisations near each solution. -/
theorem IsOrbitEquiv.volume_eq : P'.volume S' k = (P.volume S k).map h.orbits := by
  by_cases h1 : ∃ μ : Measure (OrbitSpace F.boundedGaugeGroup (P.SolutionSpace S)),
      SFinite μ ∧ Problem.IsVolume k μ
  · have h2 : SFinite (P.volume S k) ∧ Problem.IsVolume k (P.volume S k) := by
      rw [Problem.volume, dif_pos h1]
      exact h1.choose_spec
    obtain ⟨h3, h4⟩ := h2
    have h5 : Problem.IsVolume k ((P.volume S k).map h.orbits) :=
      fun V γ hγ => h.isDensityChart_map h4 hγ
    have h6 : ∃ μ : Measure (OrbitSpace F'.boundedGaugeGroup (P'.SolutionSpace S')),
        SFinite μ ∧ Problem.IsVolume k μ := ⟨_, inferInstance, h5⟩
    have h7 : Problem.IsVolume k (P'.volume S' k) := by
      rw [Problem.volume, dif_pos h6]
      exact h6.choose_spec.2
    have : LindelofSpace (OrbitSpace F'.boundedGaugeGroup (P'.SolutionSpace S')) := by
      refine ⟨?_⟩
      rw [← h.orbits.surjective.range_eq, ← image_univ]
      exact isLindelof_univ.image h.orbits.continuous
    refine eq_of_isOrbitChart (fun z => ?_) h7 h5
    obtain ⟨V, γ, hγ, s, hs, hz⟩ := hγ (e.symm z)
    exact ⟨V, _, h.isOrbitChart_comp hγ, s, hs, by
      rw [Function.comp_apply, hz, Equiv.apply_symm_apply]⟩
  · have h2 : ¬∃ μ : Measure (OrbitSpace F'.boundedGaugeGroup (P'.SolutionSpace S')),
        SFinite μ ∧ Problem.IsVolume k μ := fun ⟨μ, hμ, h3⟩ => h1 ⟨μ.map h.symm.orbits,
      inferInstance, fun V γ hγ => h.symm.isDensityChart_map h3 hγ⟩
    rw [Problem.volume, Problem.volume, dif_neg h1, dif_neg h2, Measure.map_zero]

section Value

variable {sgn' : Λ' × (N → FormSpace) → (Λ' × F'.imaginaryForms.jets →L[ℝ]
    Lp (ImaginaryForm 4) 2 T'.volume × (Φ' × EuclideanSpace ℝ (Fin k))) → ℤ}
  {Ω' : PairForm Λ' N FormSpace k} {c : ℝ}
  (hΩ : ∀ z w : P.SolutionSpace S,
    (OrbitSpace.mk z : OrbitSpace F.boundedGaugeGroup _) = OrbitSpace.mk w →
      P'.value sgn' Ω' ((e w).parameter, (e w).field) = c * P.value sgn Ω (z.parameter, z.field))
include hΩ

omit hγ [LindelofSpace (OrbitSpace F.boundedGaugeGroup (P.SolutionSpace S))] in
/-- The values at the representatives. -/
private theorem IsOrbitEquiv.value_orbits
    (q : OrbitSpace F.boundedGaugeGroup (P.SolutionSpace S)) :
    P'.value sgn' Ω' ((h.orbits q).exists_mk_eq.choose.parameter,
      (h.orbits q).exists_mk_eq.choose.field) =
        c * P.value sgn Ω (q.exists_mk_eq.choose.parameter, q.exists_mk_eq.choose.field) := by
  have h2 := (h.orbits q).exists_mk_eq.choose_spec
  obtain ⟨w, hw⟩ := e.surjective (h.orbits q).exists_mk_eq.choose
  rw [← hw, ← h.orbits_mk] at h2
  refine Eq.trans ?_ (hΩ _ w (q.exists_mk_eq.choose_spec.trans (h.orbits.injective h2).symm))
  exact congrArg (fun w => P'.value sgn' Ω' (Problem.SolutionSpace.parameter w,
    Problem.SolutionSpace.field w)) hw.symm

/-- **The integrals correspond**, if the values of the forms do. -/
theorem IsOrbitEquiv.integral_eq : P'.integral S' sgn' Ω' = c * P.integral S sgn Ω := by
  rw [Problem.integral, Problem.integral, h.volume_eq hγ,
    h.orbits.measurableEmbedding.integral_map, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ (h.value_orbits hΩ))

/-- Values are integrable if the corresponding ones are. -/
theorem IsOrbitEquiv.integrable_value
    (hi : Integrable (fun q : OrbitSpace F.boundedGaugeGroup (P.SolutionSpace S) =>
      P.value sgn Ω (q.exists_mk_eq.choose.parameter, q.exists_mk_eq.choose.field))
        (P.volume S k)) :
    Integrable (fun q : OrbitSpace F'.boundedGaugeGroup (P'.SolutionSpace S') =>
      P'.value sgn' Ω' (q.exists_mk_eq.choose.parameter, q.exists_mk_eq.choose.field))
        (P'.volume S' k) := by
  rw [h.volume_eq hγ, h.orbits.measurableEmbedding.integrable_map_iff]
  exact (hi.const_mul c).congr (ae_of_all _ fun q => (h.value_orbits hΩ q).symm)

end Value

end Equiv

section Solutions

variable {S' : Set (Λ × (M → FormSpace))} [P.IsInvariant S'] (h : P.solutions S = P.solutions S')
include h

/-- Sets with the same solutions. -/
private theorem Problem.isOrbitEquiv_of_solutions_eq :
    IsOrbitEquiv F.boundedGaugeGroup F.boundedGaugeGroup (coordinates k) (coordinates k)
      (Equiv.setCongr h : P.SolutionSpace S ≃ P.SolutionSpace S') where
  exists_smul_eq_iff x y := by
    rw [SolutionSpace.exists_smul_eq_iff, SolutionSpace.exists_smul_eq_iff]
    rfl
  exists_edist_le := ⟨1, fun x y => ⟨(one_mul _).ge, (one_mul _).ge⟩⟩
  exists_isometry x := ⟨.refl ℝ _, fun y _ => rfl⟩

variable [LindelofSpace (OrbitSpace F.boundedGaugeGroup (P.SolutionSpace S))]
  (hγ : ∀ z : P.SolutionSpace S, ∃ (V : Set (EuclideanSpace ℝ (Fin k)))
    (γ : EuclideanSpace ℝ (Fin k) → P.SolutionSpace S),
      IsOrbitChart F.boundedGaugeGroup edist (Problem.coordinates k) V γ ∧ ∃ s ∈ V, γ s = z)
  {sgn' : Λ × (M → FormSpace) → (Λ × F.imaginaryForms.jets →L[ℝ]
    Lp (ImaginaryForm 4) 2 T.volume × (Φ × EuclideanSpace ℝ (Fin k))) → ℤ}
  (hΩ : ∀ z w : P.SolutionSpace S,
    (OrbitSpace.mk z : OrbitSpace F.boundedGaugeGroup _) = OrbitSpace.mk w →
      P.value sgn' Ω (w.parameter, w.field) = P.value sgn Ω (z.parameter, z.field))
include hγ hΩ

/-- **Sets with the same solutions** have the same integrals. -/
theorem Problem.integral_eq_of_solutions_eq : P.integral S' sgn' Ω = P.integral S sgn Ω := by
  rw [← one_mul (P.integral S sgn Ω)]
  exact (isOrbitEquiv_of_solutions_eq h).integral_eq hγ fun z w hzw =>
    (hΩ z w hzw).trans (one_mul _).symm

/-- Sets with the same solutions have the same integrable values. -/
theorem Problem.integrable_value_of_solutions_eq
    (hi : Integrable (fun q : OrbitSpace F.boundedGaugeGroup (P.SolutionSpace S) =>
      P.value sgn Ω (q.exists_mk_eq.choose.parameter, q.exists_mk_eq.choose.field))
        (P.volume S k)) :
    Integrable (fun q : OrbitSpace F.boundedGaugeGroup (P.SolutionSpace S') =>
      P.value sgn' Ω (q.exists_mk_eq.choose.parameter, q.exists_mk_eq.choose.field))
        (P.volume S' k) :=
  (isOrbitEquiv_of_solutions_eq h).integrable_value hγ (fun z w hzw =>
    (hΩ z w hzw).trans (one_mul _).symm) hi

end Solutions

end FurtherProofs.InstantonKnot

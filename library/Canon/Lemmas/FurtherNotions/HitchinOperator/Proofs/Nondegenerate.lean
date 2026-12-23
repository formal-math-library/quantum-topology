/-
Hitchin's tensor is not degenerate at the class of the quaternion group.
-/
import Canon.Lemmas.FurtherNotions.HitchinOperator.Proofs.VelocityPairing
import Canon.Lemmas.FurtherNotions.HitchinOperator.QuaternionGroup

/-!
# Hitchin's tensor is not degenerate

On the moduli space of flat `SU(2)`-connections on a closed surface of genus two Hitchin's tensor of
some tangent vector of Teichmüller space is not degenerate at the class of the quaternion group.
There the twisted holomorphic forms are the combinations of three forms `φ_a`, and the tensor is
diagonal, with the pairings of the vector and the quadratic differentials `φ_a²` as entries.

## Main result

* `FurtherNotions.HitchinOperator.exists_variationPairing_nondegenerate`
-/

open Complex FurtherTheory.Faithful FlatConnection FurtherNotions.HitchinFormula QuantumRep.SUn Set
open UpperHalfPlane (upperHalfPlaneSet)
open scoped MatrixGroups

noncomputable section

namespace FurtherNotions.HitchinOperator

/-- The squares of the forms along one unit are the multiples of one quadratic differential. -/
theorem exists_finset_quadraticDifferentials {h : SurfaceGroupExtension 2 →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) {ρ : IrreducibleRep 2 2 0}
    (h0 : ∀ i : Fin 2, ρ.holonomy (FreeGroup.of (i, 0)) = quaternionUnit i.castSucc)
    (h1 : ∀ i : Fin 2, ρ.holonomy (FreeGroup.of (i, 1)) = 1) (a : Fin 3) :
    ∃ s : Finset (quadraticDifferentials (markingHom h)), (∀ q ∈ s, q ≠ 0) ∧
      ∀ φ : ℂ → ℂ, IsAdjointDifferential h ρ (fun z => φ z • quaternionUnit a) →
        ∀ z₀ ∈ upperHalfPlaneSet, φ z₀ ≠ 0 →
          ∃ q ∈ s, ∃ k : ℂ, k ≠ 0 ∧ ∀ z ∈ upperHalfPlaneSet, -2 * φ z ^ 2 = k * q.1 z := by
  by_cases H : ∃ φ : ℂ → ℂ, IsAdjointDifferential h ρ (fun z => φ z • quaternionUnit a) ∧
    ∃ z₀ ∈ upperHalfPlaneSet, φ z₀ ≠ 0
  · obtain ⟨φ, hφ, z₀, hz₀, hne⟩ := H
    have htr : ∀ z, (φ z • quaternionUnit a * φ z • quaternionUnit a).trace = -2 * φ z ^ 2 :=
      fun z => by
        rw [smul_mul_smul_comm, quaternionUnit_mul_self, Matrix.trace_smul]
        simp
        ring
    obtain ⟨q, hq⟩ : ∃ q : quadraticDifferentials (markingHom h), ∀ z ∈ upperHalfPlaneSet,
        q.1 z = -2 * φ z ^ 2 := ⟨⟨_, indicator_mem_quadraticDifferentials le_rfl hh hφ hφ⟩,
      fun z hz => (indicator_of_mem hz fun z => (φ z • quaternionUnit a *
        φ z • quaternionUnit a).trace).trans (htr z)⟩
    refine ⟨{q}, ?_, fun ψ hψ z₁ hz₁ h2 => ⟨q, Finset.mem_singleton_self q, ?_⟩⟩
    · simp only [Finset.mem_singleton, forall_eq]
      rintro rfl
      exact hne (by simpa using hq z₀ hz₀)
    · obtain ⟨k, hk⟩ := exists_eq_mul_of_component h0 h1 hh hφ hψ hz₀ hne
      refine ⟨k ^ 2, pow_ne_zero 2 fun hn => h2 (by rw [hk z₁ hz₁, hn, zero_mul]), fun z hz => ?_⟩
      rw [hq z hz, hk z hz]
      ring
  · push Not at H
    exact ⟨∅, by simp, fun φ hφ z hz hne => absurd (H φ hφ z hz) hne⟩

/-- **Hitchin's tensor is not degenerate** at the class of the quaternion group, for some tangent
vector of Teichmüller space. -/
theorem exists_variationPairing_nondegenerate {N : ℕ} (Q : QuantumModuli 2 2 0)
    (C : TeichmullerCoordinates 2 N) (y : EuclideanSpace ℝ (Fin N)) :
    ∃ (m : irreducibleModuli 2 2 0) (v : Fin N → ℝ),
      ∀ lam : EuclideanSpace ℝ (Fin (moduliDim 2 2)) →L[ℝ] ℂ,
        (∀ X, lam (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m X) = I * lam X) →
        lam ≠ 0 → ∃ mu : EuclideanSpace ℝ (Fin (moduliDim 2 2)) →L[ℝ] ℂ,
          (∀ X, mu (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m X) = I * mu X) ∧
            ∑ i, (v i : ℂ) * variationPairing Q C y i m lam mu ≠ 0 := by
  classical
  let := Q.charted
  have := Q.isManifold
  have hh := C.isTeichmullerPoint_lift y
  obtain ⟨ρ, h0, h1⟩ := exists_quaternionRep 0
  replace h1 := fun i : Fin 2 => h1 (i, 1) one_ne_zero
  have hp := isProperCocompact_markingHom le_rfl hh
  obtain ⟨χ, hχ⟩ := exists_isCutoff hp
  obtain ⟨L, hL⟩ := IsModuliAtlas.exists_isTangentMap Q.smooth_iff two_pos ρ
  have hJ := (Q.complexStructureData _ hh ρ.toModuli).2
  choose s hs hsφ using exists_finset_quadraticDifferentials hh h0 h1
  obtain ⟨v, hv⟩ := exists_sum_variationPairing_ne_zero Q C y hχ (Finset.univ.biUnion s)
    fun q hq => by
      obtain ⟨a, -, ha⟩ := Finset.mem_biUnion.1 hq
      exact hs a q ha
  refine ⟨ρ.toModuli, v, fun lam hlam hne => ?_⟩
  obtain ⟨f, hf, hfl⟩ := exists_formInner_eq_of_complex (markingHom_of le_rfl hh) hp hχ le_rfl hh hL
    hJ (ℓ := lam.toLinearMap) hlam
  obtain ⟨z₀, hz₀, hfz⟩ : ∃ z₀ ∈ upperHalfPlaneSet, f z₀ ≠ 0 := by
    by_contra! hn
    obtain ⟨F, -, hF, -⟩ := IsTangentForm.exists_holomorphic hL le_rfl hh hJ
    refine hne (ContinuousLinearMap.ext fun X => ?_)
    have h2 : lam X = formInner χ f (F X) := hfl X _ (hF X)
    rw [h2, ← conj_formInner, hχ.formInner_congr (b' := fun _ => 0) hn, formInner_eq_integral]
    simp
  obtain ⟨a, ha⟩ : ∃ a, component a (f z₀) ≠ 0 := by
    by_contra! hn
    refine hfz ?_
    rw [← sum_component (hf.2.1 ⟨z₀, hz₀⟩)]
    simp [hn]
  have hb := isAdjointDifferential_component h0 h1 hf a
  obtain ⟨mu, hmu, hmub⟩ := exists_higgsCovector le_rfl hh hL hJ hb
  obtain ⟨q, hq, k, hk, hφq⟩ := hsφ a _ hb z₀ hz₀ ha
  refine ⟨mu, hmu, hv ρ f _ hf hb lam mu hfl (hmub χ hχ)
    ⟨q, Finset.mem_biUnion.2 ⟨a, Finset.mem_univ a, hq⟩, k, hk, fun z hz => ?_⟩⟩
  rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_mul_comm, smul_eq_mul, ← hφq z hz,
    component_apply]
  ring

end FurtherNotions.HitchinOperator

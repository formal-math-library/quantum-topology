/-
Automorphisms of isomorphic bundles over orbifolds which are gauge transformations over a set.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Join.DualTurn
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.InnerOver
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.SliceAutomorphisms

/-!
# Inner automorphisms over a set and isomorphisms of bundles

An isomorphism of bundles carries automorphisms which are conjugation with a section of length one
over a set to such automorphisms.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.innerOver_anti`: smaller sets.
* `FurtherProofs.Orbifold.QuaternionBundle.conj_mem_innerOver`: isomorphic bundles.
-/

open scoped Manifold Quaternion
open Set

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}

theorem innerOver_anti {R R' : Set M} (h : R' ⊆ R) : F.innerOver R ≤ F.innerOver R' :=
  fun _ ⟨hU, v, hv⟩ => ⟨hU, v, fun x hx => hv x (h hx)⟩

/-- Automorphisms of the quaternions carry conjugations to conjugations. -/
theorem symm_conj {m : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hm : ∀ p q, m (p * q) = m p * m q) {v : ℍ[ℝ]}
    (hv : ‖v‖ = 1) (q : ℍ[ℝ]) : m.symm (v * m q * v⁻¹) = m.symm v * q * (m.symm v)⁻¹ := by
  have h0 : v ≠ 0 := norm_ne_zero_iff.1 (by simp [hv])
  rw [eq_mul_inv_iff_mul_eq₀ (by simpa using h0), ← m.injective.eq_iff, hm, hm]
  simp only [m.apply_symm_apply, inv_mul_cancel_right₀ h0]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {N : Type*}
  [TopologicalSpace N] [OrbifoldSpace J N] {T' : MetricFrame J N n} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph N M} {m : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {R : Set M}

/-- **Automorphisms are carried back** along isomorphisms of bundles. -/
theorem conj_mem_innerOver (hs : j.source = univ) (hj : T'.IsPositive T j)
    (hjm : F'.toMetricBundle.IsCovered F.toMetricBundle j m)
    (hm : ∀ x p q, m x (p * q) = m x p * m x q) (hU : U ∈ F.innerOver R) :
    (fun x => (m x).trans ((U (j x)).trans (m x).symm)) ∈ F'.innerOver (j ⁻¹' R) := by
  obtain ⟨hU, v, hv⟩ := hU
  refine ⟨conj_mem_automorphisms hjm hs hm hU, fun x => (m x).symm (v (j x)), fun x hx => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hv _ hx
  refine ⟨MetricBundle.IsCoveredAt.isSmoothAt ⟨j, hs.ge (mem_univ x), .rfl, hj, hjm⟩ h1,
    ((m x).symm.norm_map _).trans h2, fun q => ?_⟩
  rw [← symm_conj (hm x) h2, ← h3]
  rfl

end FurtherProofs.Orbifold.QuaternionBundle

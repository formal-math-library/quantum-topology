/-
Frames of a bundle along a map from a vector space, and connections in these frames.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineTurn
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.UnitPair

/-!
# Families of automorphisms of the quaternions

* `FurtherProofs.InstantonKnot.exists_conj_of_map_mul`: smooth families of automorphisms of the
  quaternions over a convex set are conjugations with smooth unit quaternions.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **Smooth families of automorphisms** of the quaternions over a convex set are conjugations with
smooth unit quaternions. -/
theorem exists_conj_of_map_mul {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {D : Set P} (hD : IsOpen D) (hc : Convex ℝ D)
    {τ : P → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hτ : ∀ y p q, τ y (p * q) = τ y p * τ y q)
    (hs : ∀ p, ContDiffOn ℝ ∞ (fun y => τ y p) D) : ∃ g : P → ℍ[ℝ], ContDiffOn ℝ ∞ g D ∧
      ∀ y ∈ D, ‖g y‖ = 1 ∧ ∀ p, τ y p = g y * p * (g y)⁻¹ := by
  let d : Fin 2 → ℍ[ℝ] := ![ofPair Complex.I 0, ofPair 0 1]
  have hd : PropertyP.IsUnitPair d :=
    ⟨fun i => by fin_cases i <;> ext <;> simp [d], by ext <;> simp [d]⟩
  have hp (p : ℍ[ℝ]) : p = p.re • 1 + p.imI • d 0 + p.imJ • d 1 + p.imK • (d 0 * d 1) := by
    ext <;> simp [d]
  have hτ1 (y : P) : τ y 1 = 1 :=
    (mul_eq_left₀ (show τ y 1 ≠ 0 by simp)).1 (by rw [← hτ, mul_one])
  obtain ⟨g, hg, hg1, hgd⟩ := PropertyP.exists_conj_eq_of_isUnitPair (e := fun i y => τ y (d i))
    hD hc (fun i => hs (d i)) (fun y _ => ⟨fun i => by rw [← hτ, hd.mul_self, map_neg, hτ1], by
      rw [← hτ, ← hτ, hd.anticommute, map_neg]⟩) hd
  refine ⟨g, hg, fun y hy => ⟨hg1 y hy, fun p => ?_⟩⟩
  have h0 : g y ≠ 0 := norm_ne_zero_iff.1 (by simp [hg1 y hy])
  have h1 := hgd y hy
  refine (eq_mul_inv_iff_mul_eq₀ h0).2 ?_
  rw [hp p]
  simp only [map_add, map_smul, hτ1, hτ, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul,
    mul_one, h1, mul_assoc]
  rw [← mul_assoc, h1, mul_assoc]

end FurtherProofs.InstantonKnot

import Canon.Geometry.Manifold.LoopGroup.Correspondence
import Canon.Lemmas.Geometry.Manifold.LoopGroup.PlaneRotation
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.Braiding
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.SpecialUnitaryClass

/-!
# Isomorphisms of quasi-Hamiltonian spaces

Isomorphism is symmetric, the twist `x ↦ Φ x • x` is one, and it tells apart two classes of
`SU(2)` and two spaces that differ only in the two-form.

## Main results

* `LieGroup.QuasiHamiltonianSpace.isIsomorphic_comm`: symmetry.
* `LieGroup.QuasiHamiltonianSpace.exists_twist`: the automorphism given by the moment map.
* `LieGroup.exists_not_isIsomorphic_unitQuaternions`: two classes.
* `LieGroup.exists_not_isIsomorphic_of_form`: two spaces that differ only in the form.
-/

open Metric Function
open scoped Quaternion Manifold ContDiff

noncomputable section

namespace LieGroup

namespace QuasiHamiltonianSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {m : OrthogonalStructure 𝓘(ℝ, E) G} {d d' : ℕ} {M : QuasiHamiltonianSpace.{0} m d}
  {M' : QuasiHamiltonianSpace.{0} m d'}

/-- Isomorphism is symmetric. -/
theorem IsIsomorphic.symm (h : M.IsIsomorphic M') : M'.IsIsomorphic M := by
  obtain ⟨f, hf, hform, hmom⟩ := h
  refine ⟨f.symm, fun g p => ?_, ?_, fun p => ?_⟩
  · refine f.injective ?_
    show f (f.symm (g • p)) = f (g • f.symm p)
    rw [hf, Diffeomorph.apply_symm_apply, Diffeomorph.apply_symm_apply]
  · rw [← hform, ← Manifold.pullback_comp_form (f.contMDiff.mdifferentiable (by simp))
      (f.symm.contMDiff.mdifferentiable (by simp)),
      show f ∘ f.symm = id from funext f.apply_symm_apply]
    funext p
    ext z
    rw [Manifold.pullback_apply, mfderiv_id]
    rfl
  · rw [← hmom, Diffeomorph.apply_symm_apply]

/-- Isomorphism does not depend on the order of the two spaces. -/
theorem isIsomorphic_comm : M.IsIsomorphic M' ↔ M'.IsIsomorphic M :=
  ⟨IsIsomorphic.symm, IsIsomorphic.symm⟩

/-- **The twist `x ↦ Φ x • x`** is an isomorphism of a space with itself. -/
theorem exists_twist (M : QuasiHamiltonianSpace.{0} m d) :
    ∃ T : M.carrier ≃ₘ⟮𝓡 d, 𝓡 d⟯ M.carrier, (∀ p, T p = M.momentMap p • p) ∧
      (∀ (g : G) (p : M.carrier), T (g • p) = g • T p) ∧
        Manifold.pullback (𝓡 d) (𝓡 d) T M.form = M.form ∧
          ∀ p, M.momentMap (T p) = M.momentMap p :=
  M.isQuasiHamiltonian.exists_twist

/-- A value of the moment map of one space outside the values of the other forbids isomorphism. -/
theorem not_isIsomorphic_of_forall_ne (p : M.carrier)
    (h : ∀ p', M'.momentMap p' ≠ M.momentMap p) : ¬ M.IsIsomorphic M' := by
  rintro ⟨f, -, -, hf⟩
  exact h (f p) (hf p)

end QuasiHamiltonianSpace

section UnitQuaternions

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.lieGroup_infty_unitSphere

set_option synthInstance.maxHeartbeats 100000 in
/-- **Two classes of `SU(2)`**, each with the inclusion as moment map, are not isomorphic. -/
theorem exists_not_isIsomorphic_unitQuaternions :
    ∃ (m : OrthogonalStructure (𝓡 3) (sphere (0 : ℍ[ℝ]) 1)) (d d' : ℕ)
      (M : QuasiHamiltonianSpace.{0} m d) (M' : QuasiHamiltonianSpace.{0} m d'),
      Nonempty M.carrier ∧ Nonempty M'.carrier ∧ 0 < d ∧ ¬ M.IsIsomorphic M' := by
  obtain ⟨m, d, M, hm, hd, -, g, p, -, hgp⟩ := exists_quasiHamiltonianSpace_unitQuaternions
  obtain ⟨d', M', -, ⟨p', -⟩, hrange⟩ := exists_quasiHamiltonianSpace_conjugacyClass m hm 1
  refine ⟨m, d, d', M, M', ⟨p⟩, ⟨p'⟩, hd,
    QuasiHamiltonianSpace.not_isIsomorphic_of_forall_ne p fun q hq => hgp ?_⟩
  rw [← hq, isConj_one_right.1 (hrange q), mul_one, one_mul]

end UnitQuaternions

section Plane

open PlaneRotation

attribute [local instance] rotCharts lieGroup_rot

/-- **The two-form matters**: two spaces with the same carrier, action and moment map whose forms
differ in sign are both quasi-Hamiltonian and are not isomorphic. -/
theorem exists_not_isIsomorphic_of_form :
    ∃ M M' : QuasiHamiltonianSpace.{0} rotForm 2, Nonempty M.carrier ∧
      (∃ f : M.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ M'.carrier, (∀ (g : Rot) p, f (g • p) = g • f p) ∧
        ∀ p, M'.momentMap (f p) = M.momentMap p) ∧
      ¬ M.IsIsomorphic M' := by
  let := rotAction
  have hact : ∀ g : Rot, ∃ L : Plane →L[ℝ] Plane, (∀ v, g • v = L v) ∧
      ∀ ε, Manifold.pullback (𝓡 2) (𝓡 2) L (area ε) = area ε :=
    fun g => ⟨turn g, fun _ => rfl, fun ε => pullback_turn ε g⟩
  refine ⟨⟨Plane, area 1, fun _ => 1, isQuasiHamiltonian hact one_ne_zero⟩,
    ⟨Plane, area (-1), fun _ => 1, isQuasiHamiltonian hact (neg_ne_zero.2 one_ne_zero)⟩,
    ⟨(0 : Plane)⟩, ⟨Diffeomorph.refl (𝓡 2) Plane ∞, fun _ _ => rfl, fun _ => rfl⟩, ?_⟩
  rintro ⟨f, hf, hp, -⟩
  refine false_of_commute_of_pullback
    ((f.contMDiff (0 : Plane)).mdifferentiableAt (by simp)).differentiableAt (fun p => ?_) hp
  rw [← turn_gen]
  exact hf _ p

end Plane

end LieGroup

end

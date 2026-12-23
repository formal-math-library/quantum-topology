/-
Bifolds carried along by homeomorphisms.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.LocalIso
import Canon.Lemmas.StatementNotions.ConicalBifold.Move

/-!
# Carried bifolds

A homeomorphism which keeps the singular set and is smooth off it carries a bifold to another one.
Where it is smooth it keeps normal coordinates.

## Main results

* `FoamBifolds.exists_move`: the carried bifold.
* `FoamBifolds.isIsoAt_id_of_move`: isomorphisms become the identity.
-/

open scoped ContDiff Topology Manifold
open Set Filter InstantonWeb

noncomputable section

namespace FoamBifolds

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M}

/-- **Bifolds are carried along** by homeomorphisms which are smooth off the singular set. -/
theorem exists_move (A : BifoldAtlas n I M S) (h : M ≃ₜ M) (hS : ∀ p, h p ∈ S ↔ p ∈ S)
    (hs : ∀ p ∉ S, IsLocalDiffeomorphAt I I ∞ h p) : ∃ B : BifoldAtlas n I M S, ∀ p,
      A.IsIsoAt B h p ∧
        (IsLocalDiffeomorphAt I I ∞ h p → A.IsConicalAt p → B.IsConicalAt (h p)) := by
  refine ⟨StatementNotions.ConicalBifold.move A h hS fun i x hx hf => ?_, fun p => ⟨?_, ?_⟩⟩
  · have h1 := hs (A.chart i x) fun h1 => (A.chart_mem_iff i x hx).1 h1 hf
    have h2 := A.contMDiffAt_chart i x hx hf
    refine ⟨h1.contMDiffAt.comp x h2, ?_⟩
    rw [mfderiv_comp x (h1.mdifferentiableAt (by simp)) (h2.mdifferentiableAt (by simp)),
      ← h1.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (h1.mfderivToContinuousLinearEquiv (by simp)).bijective.comp
      (A.bijective_mfderiv i x hx hf)
  · obtain ⟨i, x, hx, rfl⟩ := A.exists_chart p
    exact ⟨i, i, id, x, hx, rfl, hx, (Diffeomorph.refl _ _ _).isLocalDiffeomorph x,
      .of_forall fun _ => rfl⟩
  · rintro h1 ⟨i, φ, ψ, q, hφ0, rfl, hφ, hψ, hq, hc⟩
    have h0 : q 0 = 0 := by
      have h1 : stretch {k ∈ A.axes i | φ 0 k = 0} 0 (0 : Coord n) = 0 := by
        ext k
        simp [stretch]
      simpa [h1] using hq.2.2.1 0
    rw [hc.self_of_nhds, h0] at h1
    exact ⟨i, φ, h ∘ ψ, q, hφ0, rfl, hφ, hψ.comp (g := h) _ _ h1, hq,
      hc.mono fun v hv => congrArg h hv⟩

/-- After a bifold is moved along an isomorphism to another one the two agree. -/
theorem isIsoAt_id_of_move {A A' B : BifoldAtlas n I M S} {h : M ≃ₜ M} {p : M}
    (hB : A.IsIsoAt B h p) (hA' : A.IsIsoAt A' h p) : B.IsIsoAt A' id (h p) := by
  have h1 := hB.symm (g := h.symm) (.of_forall h.symm_apply_apply)
  refine (h1.trans (by rwa [h.symm_apply_apply])).congr (.of_forall fun q => ?_)
  exact (h.apply_symm_apply q).symm

end FoamBifolds

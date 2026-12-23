/-
Existence of the duals of tangent vectors of the Teichmüller space.
-/
import Canon.Lemmas.FurtherNotions.WeilPetersson.FormExists

/-!
# Duals of tangent vectors

On a surface with punctures every tangent vector of the Teichmüller space has exactly one dual
quadratic differential for the Weil–Petersson co-metric, whichever metric represents its point.

## Main result

* `FurtherNotions.WeilPetersson.existsUnique_isDual`
-/

open Topology UpperHalfPlane

namespace FurtherNotions.WeilPetersson

open Teichmuller

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {j : S → Sbar} {g n : ℕ}
  {F K : Type*} [Fintype F] [Fintype K] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Every tangent vector has exactly one dual** on a surface with punctures, for each covering of
a metric at its point, if the lengths of closed curves are differentiable there. -/
theorem existsUnique_isDual (hS : Surface.IsPuncturedSurface j g n)
    (T : Surface.IdealTriangulation S F K) {X : V → FiniteAreaSpace S} {y : V}
    (hX : ∀ c, DifferentiableAt ℝ (fun u => FiniteAreaSpace.lengthFunction c (X u)) y) {p : ℍ → S}
    (hp : IsFiniteAreaUniformization p) (hpX : FiniteAreaSpace.mk p hp = X y) (v : V) :
    ∃! ψ, IsDual X y v p ψ := by
  obtain ⟨q, hq, φ, hqX, -, hφ, -⟩ := exists_dual_sideForm hS T
    (differentiableAt_signedLength hS T hX).hasFDerivAt
    (.of_forall fun u => ⟨(⟨X u, fun _ => ⟨1, one_pos⟩⟩ : DecoratedSpace j), rfl, fun _ => rfl⟩)
  obtain ⟨ψ, hψ⟩ : ∃ ψ, IsDual X y v p ψ := by
    obtain ⟨k, f, hk, hf⟩ := FiniteAreaSpace.mk_eq_mk_iff.1 (hpX.trans hqX.symm)
    obtain ⟨m, hm | hm⟩ := exists_eq_smul_or_smul_mirror f.isometry
    · have h (z : ℍ) : k (p z) = q (m • z) := (congrFun hf z).trans (congrArg q (hm z))
      obtain ⟨ψ, hψ⟩ := exists_quadraticDifferential_slash h (φ v)
      exact ⟨ψ, (hφ v).slash h hk (hp := hp) (hq := hq) (hpX.trans hqX.symm) hψ⟩
    · have h (z : ℍ) : k (p z) = (q ∘ mirror) (mirrorConj m • z) := by
        rw [Function.comp_apply, mirror_smul, mirrorConj_mirrorConj]
        exact (congrFun hf z).trans (congrArg q (hm z))
      obtain ⟨φ', hφ'⟩ := exists_quadraticDifferential_mirror (p := q) rfl (φ v)
      obtain ⟨ψ, hψ⟩ := exists_quadraticDifferential_slash h (-φ')
      exact ⟨ψ, ((hφ v).reflect hq hφ').slash h hk (hp := hp) (hq := hq.comp_mirror)
        (hpX.trans (hqX.symm.trans (FiniteAreaSpace.mk_comp_mirror hq).symm)) hψ⟩
  exact ⟨ψ, hψ, fun _ h => h.unique hp hS hψ⟩

end FurtherNotions.WeilPetersson

/-
The skeleton and the symplectisation coordinates of the Liouville flow.
-/
import Canon.Geometry.Conifold.CotangentSphere
import Canon.Geometry.Conifold.ResolvedConifold
import Canon.Lemmas.Geometry.Conifold.Basic

/-!
# The Liouville flow of the cotangent bundle of the three-sphere

* `ConifoldTransition.pullback_canonicalForm_liouvilleFlow`: the flow pulls `ω₀` back to
  `e^s ω₀`.
* `ConifoldTransition.tendsto_liouvilleFlow_atBot`, `liouvilleFlow_eq_self_iff`: backwards the
  flow tends to the zero section, which is its fixed set.
* `ConifoldTransition.existsUnique_unit_liouvilleFlow`: off the zero section the flow identifies
  the cotangent bundle with the unit covectors times the line.
-/

noncomputable section

open Filter Topology
open scoped RealInnerProductSpace

namespace ConifoldTransition

/-- The flow scales the canonical form exponentially. -/
theorem pullback_canonicalForm_liouvilleFlow (s : ℝ)
    (x u v : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    pullbackTwoForm (liouvilleFlow s) canonicalForm x ![u, v] =
      Real.exp s * canonicalForm x ![u, v] := by
  have hL : HasFDerivAt (liouvilleFlow s)
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))).prod
        (Real.exp s • ContinuousLinearMap.snd ℝ _ _)) x :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_smul (Real.exp s))
  rw [pullbackTwoForm_apply, hL.fderiv, canonicalForm_apply, canonicalForm_apply]
  simp [inner_smul_left]
  ring

/-- Backwards the flow tends to the zero section. -/
theorem tendsto_liouvilleFlow_atBot (x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    Tendsto (fun s => liouvilleFlow s x) atBot (𝓝 (x.1, 0)) := by
  have h := (Real.tendsto_exp_atBot.smul_const x.2)
  rw [zero_smul] at h
  exact tendsto_const_nhds.prodMk_nhds h

/-- The zero section is the fixed set of the flow. -/
theorem liouvilleFlow_eq_self_iff {s : ℝ} (hs : s ≠ 0)
    (x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    liouvilleFlow s x = x ↔ x.2 = 0 := by
  refine ⟨fun h => ?_, fun h => Prod.ext rfl (by simp [liouvilleFlow, h])⟩
  have h' : (Real.exp s - 1) • x.2 = 0 := by
    rw [sub_smul, one_smul, sub_eq_zero]
    exact congrArg Prod.snd h
  exact (smul_eq_zero.1 h').resolve_left (sub_ne_zero.2 fun e => hs (Real.exp_eq_one_iff s |>.1 e))

/-- **Symplectisation coordinates**: a covector off the zero section is at exactly one time the
image of a unit covector. -/
theorem existsUnique_unit_liouvilleFlow {x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ cotangentSphere) (hp : x.2 ≠ 0) :
    ∃! s : ℝ, ∃ a ∈ cotangentSphere, ‖a.2‖ = 1 ∧ liouvilleFlow s a = x := by
  refine ⟨Real.log ‖x.2‖, ⟨(x.1, ‖x.2‖⁻¹ • x.2), ⟨hx.1, ?_⟩, ?_, Prod.ext rfl ?_⟩, ?_⟩
  · simp [inner_smul_right, hx.2]
  · simp [norm_smul, hp]
  · simp [liouvilleFlow, Real.exp_log (norm_pos_iff.2 hp), smul_smul, hp]
  · rintro s ⟨a, -, ha, rfl⟩
    simp [liouvilleFlow, norm_smul, ha]

end ConifoldTransition

end

/-
Links on the curves of a system of tubes at rest.
-/
import Canon.Lemmas.FurtherTheory.OrientedCurveDirection
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.TubeField
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.TubeOrbifold

/-!
# Links on curves at rest

The vector field of a system of tubes at rest is tangent to each link of the 3-sphere on its curves.

## Main results

* `TubeSystem.eq_smul_of_curve`: the velocity of a curve in the 3-sphere that runs on the curves of
  the system.
* `TubeSystem.exists_tangentField`: the vector field as a field tangent to a link.
-/

open Set Filter Topology SingularInstanton Matrix Metric
open scoped Quaternion ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace FurtherProofs.SingularCube.TubeSystem

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {T : TubeSystem ι κ} {τ : ι → ℝ}

omit [Fintype κ] in
/-- Curves at rest are a motion that does not move. -/
theorem isMotion_const (hr : ∀ j x, (T.curve j).rate τ x = 0) : T.IsMotion fun _ => τ :=
  ⟨contDiff_const, fun j t x => by simpa [hr] using hasDerivAt_const t ((T.curve j).equation τ x)⟩

/-- **The velocity of a curve on the 3-sphere** that runs on the curves of the system is a multiple
of the vector field. -/
theorem eq_smul_of_curve (hr : ∀ j x, (T.curve j).rate τ x = 0) {γ : ℝ → ℍ[ℝ]} {t : ℝ} {v : ℍ[ℝ]}
    (hγ : HasDerivAt γ v t) (h1 : ∀ s, ‖γ s‖ = 1) {j : κ}
    (h : ∀ᶠ s in 𝓝 t, (T.curve j).zeta τ (T.chart (γ s)) = 0) {c : Fin 3 → ℝ}
    (hc : v = ∑ k, c k • (γ t * imUnit k)) :
    c = (T.direction τ (γ t) ⬝ᵥ (T.frame τ (γ t)).mulVec c) • T.unitVector τ (γ t) := by
  have h0 : (T.curve j).zeta τ (T.chart (γ t)) = 0 := h.self_of_nhds
  have h2 : (γ t).imK < capHeight (T.radius + 1) :=
    imK_lt_of_zeta_lt (j := j) (σ := τ) (h1 t) (by simpa [h0] using T.size_pos)
  refine eq_smul_unitVector (hr j) (by simpa [h0] using T.size_pos.le) ?_
  have h3 : DifferentiableAt ℝ (fun x => (T.curve j).zeta τ (T.chart x)) (γ t) :=
    ((((T.contDiff_zeta j).comp (contDiff_const.prodMk contDiff_id)).contDiffAt).comp (γ t)
      (contDiffAt_sphereChart h2)).differentiableAt (by simp)
  have h4 := (h3.hasFDerivAt.comp_hasDerivAt t hγ).unique
    ((hasDerivAt_const t 0).congr_of_eventuallyEq h)
  rw [← surfaceDeriv_zeta (isMotion_const hr) j (t := 0) (h1 t) h2, ← h4, hc, map_sum, surfaceDeriv]
  simp only [cons_val_zero, zero_smul, zero_add, cons_val_succ, map_smul,
    frameDeriv_eq_of_hasFDerivAt _ h3.hasFDerivAt]

variable {m : ℕ} {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- The velocity of a link on the curves of the system. -/
theorem exists_deriv_link_eq (hr : ∀ j x, (T.curve j).rate τ x = 0)
    (hK : ∀ i t, ∃ j, (T.curve j).zeta τ (T.chart (toQuaternion (K i t))) = 0) (i : Fin m) (t : ℝ) :
    ∃ c : Fin 3 → ℝ, toQuaternion (deriv (fun s => (K i s : EuclideanSpace ℝ (Fin 4))) t) =
        ∑ k, c k • (toQuaternion (K i t) * imUnit k) ∧ c ≠ 0 ∧
      c = (T.direction τ (toQuaternion (K i t)) ⬝ᵥ (T.frame τ (toQuaternion (K i t))).mulVec c) •
        T.unitVector τ (toQuaternion (K i t)) := by
  let γ : ℝ → ℍ[ℝ] := fun s => toQuaternion (K i s)
  have h1 (s : ℝ) : ‖γ s‖ = 1 := (norm_toQuaternion _).trans (mem_sphere_zero_iff_norm.1 (K i s).2)
  have hγ : HasDerivAt γ (toQuaternion (deriv (fun s => (K i s : EuclideanSpace ℝ (Fin 4))) t)) t :=
    Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t
      (FurtherTheory.differentiable_coe_link K i t).hasDerivAt
  set v := toQuaternion (deriv (fun s => (K i s : EuclideanSpace ℝ (Fin 4))) t)
  have hv : ⟪γ t, v⟫ = 0 := by
    have h2 := hγ.norm_sq.unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
      (.of_forall fun s => by simp only [h1, one_pow]))
    simpa using h2
  have hv' := (sum_inner_smul_mul_imUnit (h1 t) hv).symm
  refine ⟨fun k => ⟪v, γ t * imUnit k⟫, hv', fun h0 => ?_, ?_⟩
  · refine FurtherTheory.deriv_coe_link_ne_zero K i t
      (Quaternion.linearIsometryEquivTuple.symm.injective ((hv'.trans ?_).trans (map_zero _).symm))
    exact Finset.sum_eq_zero fun k _ => by
      rw [show ⟪v, γ t * imUnit k⟫ = 0 from congrFun h0 k, zero_smul]
  · obtain ⟨j, hj⟩ := hK i t
    refine eq_smul_of_curve hr hγ h1 (j := j) ?_ hv'
    have h2 : (γ t).imK < capHeight (T.radius + 1) :=
      imK_lt_of_zeta_lt (j := j) (σ := τ) (h1 t) (by simpa [γ, hj] using T.size_pos)
    have h3 : ContinuousAt (fun s => ‖(T.curve j).zeta τ (T.chart (γ s))‖ ^ 2) t :=
      ((((T.contDiff_zeta j).continuous.comp
        (continuous_const.prodMk continuous_id)).continuousAt.comp
          ((contDiffAt_sphereChart h2).continuousAt.comp hγ.continuousAt)).norm).pow 2
    filter_upwards [h3.eventually_lt continuousAt_const (by simpa [γ, hj] using T.size_pos)]
      with s hs
    obtain ⟨k, hk⟩ := hK i s
    exact T.eq_of_lt τ _ k j (by simpa [γ, hk] using T.size_pos) hs ▸ hk

/-- **The vector field of curves at rest** is tangent to the links on these curves. -/
theorem exists_tangentField (hr : ∀ j x, (T.curve j).rate τ x = 0)
    (hK : ∀ i t, ∃ j, (T.curve j).zeta τ (T.chart (toQuaternion (K i t))) = 0) :
    ∃ J : TangentField K, ∀ x, ‖x‖ = 1 → (fun a => J.toFun a x) = T.unitVector τ x := by
  refine ⟨TangentField.ofComponents (fun a x => T.unitVector τ x a) smoothOn_unitVector
    (fun x _ => ?_) fun i t => ?_, fun x hx => funext fun a =>
      TangentField.toFun_ofComponents _ _ _ _ a hx⟩
  · exact Function.ne_iff.1 (unitVector_ne_zero x)
  · obtain ⟨c, h1, h2, h3⟩ := exists_deriv_link_eq hr hK i t
    set r := T.direction τ (toQuaternion (K i t)) ⬝ᵥ (T.frame τ (toQuaternion (K i t))).mulVec c
    have hr0 : r ≠ 0 := fun h => h2 (by rw [h3, h, zero_smul])
    refine ⟨r⁻¹, ?_⟩
    rw [h1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, congrFun h3 k, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hr0]

end FurtherProofs.SingularCube.TubeSystem

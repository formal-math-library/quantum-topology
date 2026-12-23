/-
The solid angle of a closed curve tends to zero at infinity.
-/
import Canon.Lemmas.Analysis.GaussLinking.KernelBound
import Canon.Lemmas.Knot.LinkingPotential

/-!
# Decay of the solid angle at infinity

Seen from far away, a closed curve lies off the half-line of the monopole potential of the
direction opposite to the point of view, and that potential is small along the curve
(`GaussLinking.abs_monopole_le`).  So the solid angle under which the curve is seen, which is the
class modulo `4π` of the integral of the potential along the curve, tends to `0` at infinity.

## Main results

* `GaussLinking.tendsto_solidAngle_cocompact`, `Knot.tendsto_solidAngleAt_cocompact`: the solid
  angle of a closed continuously differentiable curve tends to `0` at infinity.
* `Knot.exists_forall_solidAngleAt_eq_coe_of_le_norm`: outside a large ball the solid angle is
  the class of a real number smaller than a given `ε > 0`.
-/

open Set Filter Topology

namespace GaussLinking

/-- A bound for the monopole potential at the points `r` with `n · r ≥ δ > 0`, in the maximum
norm: `|monopole n r ξ| ≤ 6 ‖ξ‖ / δ`. -/
theorem abs_monopole_le {n r ξ : ℝ × ℝ × ℝ} (hn : dot3 n n = 1) {δ : ℝ} (hδ : 0 < δ)
    (h : δ ≤ dot3 n r) : |monopole n r ξ| ≤ 6 * ‖ξ‖ / δ := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp [dot3] at h
    linarith
  have hρ : 0 < Real.sqrt (dot3 r r) := Real.sqrt_pos.2 (dot3_self_pos hr0)
  have hden : 0 < Real.sqrt (dot3 r r) * (Real.sqrt (dot3 r r) + dot3 n r) :=
    mul_pos hρ (by linarith)
  have hn1 : ‖n‖ ≤ 1 := by
    have := norm_le_sqrt_dot3 n
    rwa [hn, Real.sqrt_one] at this
  have hdet : |det3 n r ξ| ≤ 6 * Real.sqrt (dot3 r r) * ‖ξ‖ := by
    refine (abs_det3_le n r ξ).trans ?_
    have h1 : ‖n‖ * ‖r‖ ≤ 1 * Real.sqrt (dot3 r r) :=
      mul_le_mul hn1 (norm_le_sqrt_dot3 r) (norm_nonneg r) zero_le_one
    nlinarith [norm_nonneg ξ]
  rw [monopole, abs_div, abs_of_pos hden, div_le_div_iff₀ hden hδ]
  have h2 : 0 ≤ 6 * Real.sqrt (dot3 r r) * ‖ξ‖ := by positivity
  calc |det3 n r ξ| * δ ≤ 6 * Real.sqrt (dot3 r r) * ‖ξ‖ * δ :=
        mul_le_mul_of_nonneg_right hdet hδ.le
    _ ≤ 6 * Real.sqrt (dot3 r r) * ‖ξ‖ * (Real.sqrt (dot3 r r) + dot3 n r) :=
        mul_le_mul_of_nonneg_left (by linarith) h2
    _ = 6 * ‖ξ‖ * (Real.sqrt (dot3 r r) * (Real.sqrt (dot3 r r) + dot3 n r)) := by ring

/-- **The solid angle vanishes at infinity.**  The solid angle under which a closed continuously
differentiable curve is seen from the point `x` tends to `0` modulo `4π` as `x` goes to
infinity. -/
theorem tendsto_solidAngle_cocompact {K : ℝ → ℝ × ℝ × ℝ} {T : ℝ} (hK : ContDiff ℝ 1 K)
    (hp : Function.Periodic K T) :
    Tendsto (solidAngle T K) (cocompact (ℝ × ℝ × ℝ)) (𝓝 0) := by
  rcases eq_or_ne T 0 with rfl | hT
  · have h0 : solidAngle 0 K = fun _ => 0 := funext fun x => solidAngle_zero K x
    rw [h0]
    exact tendsto_const_nhds
  have hT0 : K T = K 0 := by simpa using hp 0
  -- bounds for the curve and for its velocity over a period
  obtain ⟨M, hM⟩ := (hp.isBounded_of_continuous hT hK.continuous).exists_norm_le
  obtain ⟨M', hM'⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    (hK.continuous_deriv le_rfl).continuousOn (s := uIcc 0 T)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (K 0) (mem_range_self 0))
  -- the direction opposite to `x` is good when `x` is far away
  let ν : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => (-(Real.sqrt (dot3 x x))⁻¹) • x
  let J : ℝ × ℝ × ℝ → ℝ := fun x => ∫ u in (0 : ℝ)..T, monopole (ν x) (K u - x) (deriv K u)
  have hfar : ∀ x : ℝ × ℝ × ℝ, 3 * M + 1 ≤ ‖x‖ →
      solidAngle T K x = (J x : AddCircle (4 * Real.pi)) ∧
        ‖J x‖ ≤ 6 * M' / (‖x‖ - 3 * M) * |T - 0| := by
    intro x hx
    have hxρ : ‖x‖ ≤ Real.sqrt (dot3 x x) := norm_le_sqrt_dot3 x
    have hρ : 0 < Real.sqrt (dot3 x x) := by linarith
    have hρ2 : Real.sqrt (dot3 x x) * Real.sqrt (dot3 x x) = dot3 x x :=
      Real.mul_self_sqrt (Real.sqrt_pos.1 hρ).le
    have hν : dot3 (ν x) (ν x) = 1 := by
      have e : dot3 (ν x) (ν x) = (Real.sqrt (dot3 x x))⁻¹ * (Real.sqrt (dot3 x x))⁻¹ *
          dot3 x x := by
        simp only [ν, dot3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      have e' : (Real.sqrt (dot3 x x))⁻¹ * (Real.sqrt (dot3 x x))⁻¹ * dot3 x x =
          (Real.sqrt (dot3 x x))⁻¹ * (Real.sqrt (dot3 x x))⁻¹ *
            (Real.sqrt (dot3 x x) * Real.sqrt (dot3 x x)) := by rw [hρ2]
      rw [e, e']
      field_simp
    have hνx : dot3 (ν x) x = -Real.sqrt (dot3 x x) := by
      have e : dot3 (ν x) x = -((Real.sqrt (dot3 x x))⁻¹ * dot3 x x) := by
        simp only [ν, dot3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      have e' : (Real.sqrt (dot3 x x))⁻¹ * dot3 x x =
          (Real.sqrt (dot3 x x))⁻¹ * (Real.sqrt (dot3 x x) * Real.sqrt (dot3 x x)) := by
        rw [hρ2]
      rw [e, e']
      field_simp
    have hν1 : ‖ν x‖ ≤ 1 := by
      have := norm_le_sqrt_dot3 (ν x)
      rwa [hν, Real.sqrt_one] at this
    have hlow : ∀ u, ‖x‖ - 3 * M ≤ dot3 (ν x) (K u - x) := by
      intro u
      have e : dot3 (ν x) (K u - x) = dot3 (ν x) (K u) - dot3 (ν x) x := by
        simp only [dot3, Prod.fst_sub, Prod.snd_sub]
        ring
      have h1 : |dot3 (ν x) (K u)| ≤ 3 * M := by
        refine (abs_dot3_le _ _).trans ?_
        have h2 : ‖ν x‖ * ‖K u‖ ≤ 1 * M :=
          mul_le_mul hν1 (hM _ (mem_range_self u)) (norm_nonneg _) zero_le_one
        linarith
      rw [e, hνx]
      linarith [(abs_le.1 h1).1]
    have hδ : 0 < ‖x‖ - 3 * M := by linarith
    have hgood : ∀ u, 0 < Real.sqrt (dot3 (K u - x) (K u - x)) + dot3 (ν x) (K u - x) :=
      fun u => add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (hδ.trans_le (hlow u))
    refine ⟨solidAngle_eq_coe hK hT0 hν hgood, ?_⟩
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
    have hu' : u ∈ uIcc 0 T := uIoc_subset_uIcc hu
    rw [Real.norm_eq_abs]
    refine (abs_monopole_le hν hδ (hlow u)).trans ?_
    have := hM' u hu'
    gcongr
  -- the integral tends to `0`
  have hJ : Tendsto J (cocompact (ℝ × ℝ × ℝ)) (𝓝 0) := by
    have hnorm : Tendsto (fun x : ℝ × ℝ × ℝ => ‖x‖ - 3 * M) (cocompact (ℝ × ℝ × ℝ)) atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_norm_cocompact_atTop
    have hbound : Tendsto (fun x : ℝ × ℝ × ℝ => 6 * M' / (‖x‖ - 3 * M) * |T - 0|)
        (cocompact (ℝ × ℝ × ℝ)) (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop hnorm).mul_const |T - 0|
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (3 * M + 1)] with x hx
    exact (hfar x hx).2
  have hcoe : Tendsto (fun x => (J x : AddCircle (4 * Real.pi))) (cocompact (ℝ × ℝ × ℝ))
      (𝓝 0) :=
    ((AddCircle.continuous_mk' (4 * Real.pi)).tendsto 0).comp hJ
  refine hcoe.congr' ?_
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (3 * M + 1)] with x hx
  exact (hfar x hx).1.symm

end GaussLinking

namespace Knot

open GaussLinking

/-- **The solid angle of a closed curve vanishes at infinity.**  The solid angle under which a
closed continuously differentiable curve of period `2π` in Euclidean 3-space is seen from the
point `x` tends to `0` modulo `4π` as `x` goes to infinity. -/
theorem tendsto_solidAngleAt_cocompact {C : ℝ → EuclideanSpace ℝ (Fin 3)} (hC : ContDiff ℝ 1 C)
    (hp : Function.Periodic C (2 * Real.pi)) :
    Tendsto (solidAngleAt C) (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 0) := by
  have hemb : Topology.IsClosedEmbedding coords3 :=
    LinearMap.isClosedEmbedding_of_injective
      (f := (coords3 : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ × ℝ × ℝ))
      (LinearMap.ker_eq_bot.2 coords3_injective)
  exact (tendsto_solidAngle_cocompact (K := fun u => coords3 (C u)) (coords3.contDiff.comp hC)
    fun u => congrArg coords3 (hp u)).comp hemb.tendsto_cocompact

/-- **The solid angle of a closed curve is small far away.**  Far from a closed continuously
differentiable curve of period `2π` in Euclidean 3-space, the solid angle under which the curve
is seen is, modulo `4π`, the class of a small real number. -/
theorem exists_forall_solidAngleAt_eq_coe_of_le_norm {C : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hC : ContDiff ℝ 1 C) (hp : Function.Periodic C (2 * Real.pi)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ x : EuclideanSpace ℝ (Fin 3), R ≤ ‖x‖ →
      ∃ s : ℝ, |s| < ε ∧ (s : AddCircle (4 * Real.pi)) = solidAngleAt C x := by
  have hopen : IsOpen (((↑) : ℝ → AddCircle (4 * Real.pi)) '' Ioo (-ε) ε) :=
    QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have h0 : (0 : AddCircle (4 * Real.pi)) ∈ ((↑) : ℝ → AddCircle (4 * Real.pi)) '' Ioo (-ε) ε :=
    ⟨0, ⟨by linarith, hε⟩, rfl⟩
  have h := tendsto_solidAngleAt_cocompact hC hp (hopen.mem_nhds h0)
  rw [mem_map, ← Metric.cobounded_eq_cocompact] at h
  obtain ⟨R, -, hR⟩ := Filter.hasBasis_cobounded_norm.mem_iff.1 h
  refine ⟨R, fun x hx => ?_⟩
  obtain ⟨s, hs, hsx⟩ := hR hx
  exact ⟨s, abs_lt.2 hs, hsx⟩

end Knot


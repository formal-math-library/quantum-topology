import Canon.Diagram.Plane
import Canon.Knot.Basic
import Canon.Lemmas.Analysis.EuclideanDeriv
import Canon.Lemmas.Diagram.PlaneCrossings
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Order.Monotone.Union

/-!
# Desingularising a generic front

A Legendrian link `t ↦ (x, y, z)` of the standard contact space has `z' = y x'`, so its front
`t ↦ (x, z)` is singular where `x'` vanishes.  The curve `t ↦ (x, z + ε x' y')` is immersed for
`ε ≠ 0`.  For small `ε > 0` it has no double point near a cusp, every double point of it is
transversal and has `x' ≠ 0` on both branches, and it has no triple point.

## Main definitions and results

* `Knot.Link.frontHeight`: the function `z + ε x' y'`.
* `Knot.Link.frontHeightDeriv_ne_zero`: the pushed front is immersed.
* `Knot.Link.exists_nhds_frontHeight_injective`: it is locally injective, uniformly in `ε ≥ 0`.
* `Knot.Link.eventually_frontDet_pos`: for small `ε ≥ 0` its double points are transversal.
* `Knot.Link.eventually_sameParam_of_triple`: for small `ε ≥ 0` it has no triple point.
-/

open scoped Manifold ContDiff Topology
open Diagram (SameParam)
open Filter Set

noncomputable section

namespace Knot.Link

variable {n : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)

/-- The height `z + ε x' y'` of the pushed front. -/
def frontHeight (ε : ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  L i t 2 + ε * (deriv (L i) t 0 * deriv (L i) t 1)

/-- The derivative `y x' + ε (x'' y' + x' y'')` of the height of the pushed front of a Legendrian
link. -/
def frontHeightDeriv (ε : ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  L i t 1 * deriv (L i) t 0 + ε * (deriv (fun u => deriv (L i) u 0) t * deriv (L i) t 1 +
    deriv (L i) t 0 * deriv (fun u => deriv (L i) u 1) t)

/-- The determinant of the velocities of two branches of the pushed front. -/
def frontDet (ε : ℝ) (i j : Fin n) (s t : ℝ) : ℝ :=
  deriv (L i) s 0 * L.frontHeightDeriv ε j t - L.frontHeightDeriv ε i s * deriv (L j) t 0

/-- The height of the front is the height of the link. -/
@[simp] theorem frontHeight_zero (i : Fin n) (t : ℝ) : L.frontHeight 0 i t = L i t 2 := by
  simp [frontHeight]

/-- The coordinates of a link are smooth. -/
theorem contDiff_apply (i : Fin n) (c : Fin 3) : ContDiff ℝ ∞ fun t => L i t c :=
  (EuclideanSpace.proj c : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp (L.contDiff i)

/-- The velocity of a link is smooth. -/
theorem contDiff_deriv_apply (i : Fin n) (c : Fin 3) :
    ContDiff ℝ ∞ fun t => deriv (L i) t c :=
  (EuclideanSpace.proj c : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
    (contDiff_infty_iff_deriv.1 (L.contDiff i)).2

/-- The derivative of a coordinate is the coordinate of the velocity. -/
theorem hasDerivAt_apply (i : Fin n) (c : Fin 3) (t : ℝ) :
    HasDerivAt (fun u => L i u c) (deriv (L i) t c) t :=
  (EuclideanSpace.proj c : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
    ((L.contDiff i).differentiable (by simp) t).hasDerivAt

/-- The derivative of a coordinate of the velocity. -/
theorem hasDerivAt_deriv_apply (i : Fin n) (c : Fin 3) (t : ℝ) :
    HasDerivAt (fun u => deriv (L i) u c) (deriv (fun u => deriv (L i) u c) t) t :=
  ((L.contDiff_deriv_apply i c).differentiable (by simp) t).hasDerivAt

/-- The second derivatives of the coordinates are continuous. -/
theorem continuous_deriv_deriv_apply (i : Fin n) (c : Fin 3) :
    Continuous (deriv fun u => deriv (L i) u c) :=
  (L.contDiff_deriv_apply i c).continuous_deriv (by simp)

/-- The velocity of a link is periodic. -/
theorem periodic_deriv (i : Fin n) : Function.Periodic (deriv (L i)) (2 * Real.pi) := by
  intro t
  rw [← deriv_comp_add_const]
  exact congrArg (fun f => deriv f t) (funext (L.periodic i))

/-- The second derivative of a link is periodic. -/
theorem periodic_deriv_deriv_apply (i : Fin n) (c : Fin 3) :
    Function.Periodic (deriv fun u => deriv (L i) u c) (2 * Real.pi) := by
  intro t
  rw [← deriv_comp_add_const]
  exact congrArg (fun f => deriv f t) (funext fun u => by rw [L.periodic_deriv i u])

/-- The height of the pushed front is periodic. -/
theorem periodic_frontHeight (ε : ℝ) (i : Fin n) :
    Function.Periodic (L.frontHeight ε i) (2 * Real.pi) := fun t => by
  simp only [frontHeight, L.periodic i t, L.periodic_deriv i t]

/-- The derivative of the height of the pushed front is periodic. -/
theorem periodic_frontHeightDeriv (ε : ℝ) (i : Fin n) :
    Function.Periodic (L.frontHeightDeriv ε i) (2 * Real.pi) := fun t => by
  simp only [frontHeightDeriv, L.periodic i t, L.periodic_deriv i t,
    L.periodic_deriv_deriv_apply i _ t]

/-- The height of the pushed front depends continuously on `ε` and the parameter. -/
theorem continuous_frontHeight (i : Fin n) :
    Continuous fun q : ℝ × ℝ => L.frontHeight q.1 i q.2 := by
  exact ((L.contDiff_apply i 2).continuous.comp continuous_snd).add
    (continuous_fst.mul (((L.contDiff_deriv_apply i 0).continuous.comp continuous_snd).mul
      ((L.contDiff_deriv_apply i 1).continuous.comp continuous_snd)))

/-- The derivative of the height depends continuously on `ε` and the parameter. -/
theorem continuous_frontHeightDeriv (i : Fin n) :
    Continuous fun q : ℝ × ℝ => L.frontHeightDeriv q.1 i q.2 := by
  exact (((L.contDiff_apply i 1).continuous.comp continuous_snd).mul
    ((L.contDiff_deriv_apply i 0).continuous.comp continuous_snd)).add
    (continuous_fst.mul
      ((((L.continuous_deriv_deriv_apply i 0).comp continuous_snd).mul
        ((L.contDiff_deriv_apply i 1).continuous.comp continuous_snd)).add
      (((L.contDiff_deriv_apply i 0).continuous.comp continuous_snd).mul
        ((L.continuous_deriv_deriv_apply i 1).comp continuous_snd))))

/-- A pair of parameters reduces to the standard period. -/
theorem forall_of_forall_mem_Icc {P : ℝ → ℝ → Prop}
    (hs : ∀ s t, P (s + 2 * Real.pi) t ↔ P s t) (ht : ∀ s t, P s (t + 2 * Real.pi) ↔ P s t)
    (h : ∀ s ∈ Icc 0 (2 * Real.pi), ∀ t ∈ Icc 0 (2 * Real.pi), P s t) (s t : ℝ) : P s t := by
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  have hs' : ∀ t, Function.Periodic (fun s => P s t) (2 * Real.pi) := fun t s => propext (hs s t)
  have ht' : ∀ s, Function.Periodic (fun t => P s t) (2 * Real.pi) := fun s t => propext (ht s t)
  obtain ⟨s', hs1, hs2⟩ := (hs' t).exists_mem_Ico₀ hp s
  obtain ⟨t', ht1, ht2⟩ := (ht' s').exists_mem_Ico₀ hp t
  rw [hs2, ht2]
  exact h s' (Ico_subset_Icc_self hs1) t' (Ico_subset_Icc_self ht1)

variable {L}
variable (hleg : ∀ i t, deriv (L i) t 2 = L i t 1 * deriv (L i) t 0)
variable (hcusp : ∀ i t, deriv (L i) t 0 = 0 → deriv (fun u => deriv (L i) u 0) t ≠ 0)

include hleg

/-- At a cusp of the front the `y`-coordinate moves. -/
theorem deriv_apply_one_ne_zero {i : Fin n} {t : ℝ} (h : deriv (L i) t 0 = 0) :
    deriv (L i) t 1 ≠ 0 := by
  intro h1
  refine L.deriv_ne_zero i t (PiLp.ext fun c => ?_)
  fin_cases c
  · simpa using h
  · simpa using h1
  · simpa [h] using hleg i t

/-- The derivative of the height of the pushed front. -/
theorem hasDerivAt_frontHeight (ε : ℝ) (i : Fin n) (t : ℝ) :
    HasDerivAt (L.frontHeight ε i) (L.frontHeightDeriv ε i t) t := by
  have h := (L.hasDerivAt_apply i 2 t).add
    (((L.hasDerivAt_deriv_apply i 0 t).mul (L.hasDerivAt_deriv_apply i 1 t)).const_mul ε)
  rw [hleg] at h
  exact h

include hcusp

/-- The pushed front is immersed. -/
theorem frontHeightDeriv_ne_zero {ε : ℝ} (hε : ε ≠ 0) {i : Fin n} {t : ℝ}
    (h : deriv (L i) t 0 = 0) : L.frontHeightDeriv ε i t ≠ 0 := by
  simp [frontHeightDeriv, h, hε, hcusp i t h, deriv_apply_one_ne_zero hleg h]

/-- Near every parameter the pushed front is injective, uniformly in `ε ≥ 0`: also across a
cusp. -/
theorem exists_nhds_frontHeight_injective (i : Fin n) (τ : ℝ) :
    ∃ U ∈ 𝓝 τ, ∀ ε : ℝ, 0 ≤ ε → ∀ s ∈ U, ∀ t ∈ U, L i s 0 = L i t 0 →
      L.frontHeight ε i s = L.frontHeight ε i t → s = t := by
  rcases eq_or_ne (deriv (L i) τ 0) 0 with h0 | h0
  · have hb := deriv_apply_one_ne_zero hleg h0
    have ha := hcusp i τ h0
    obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = deriv (fun u => deriv (L i) u 0) τ * deriv (L i) τ 1 :=
      ⟨_, rfl⟩
    have hA : ∀ᶠ u in 𝓝 τ,
        0 < deriv (fun u => deriv (L i) u 0) τ * deriv (fun u => deriv (L i) u 0) u :=
      continuousAt_const.eventually_lt
        (continuousAt_const.mul (L.continuous_deriv_deriv_apply i 0).continuousAt)
        (mul_self_pos.2 ha)
    have hB : ∀ᶠ u in 𝓝 τ, 0 < deriv (L i) τ 1 * deriv (L i) u 1 :=
      continuousAt_const.eventually_lt
        (continuousAt_const.mul (L.contDiff_deriv_apply i 1).continuous.continuousAt)
        (mul_self_pos.2 hb)
    have hR : ∀ᶠ u in 𝓝 τ, 0 < κ * (deriv (fun u => deriv (L i) u 0) u * deriv (L i) u 1 +
        deriv (L i) u 0 * deriv (fun u => deriv (L i) u 1) u) :=
      continuousAt_const.eventually_lt
        (continuousAt_const.mul
          (((L.continuous_deriv_deriv_apply i 0).continuousAt.mul
            (L.contDiff_deriv_apply i 1).continuous.continuousAt).add
          ((L.contDiff_deriv_apply i 0).continuous.continuousAt.mul
            (L.continuous_deriv_deriv_apply i 1).continuousAt)))
        (by rw [h0, zero_mul, add_zero, hκ]; exact mul_self_pos.2 (mul_ne_zero ha hb))
    obtain ⟨δ, hδ, hgood⟩ := Metric.eventually_nhds_iff_ball.1 (hA.and (hB.and hR))
    refine ⟨Icc (τ - δ / 2) (τ + δ / 2), Icc_mem_nhds (sub_lt_self _ (div_pos hδ zero_lt_two))
        (lt_add_of_pos_right _ (div_pos hδ zero_lt_two)),
      fun ε hε => ?_⟩
    obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ,
        g = fun u => κ * (L.frontHeight ε i u - L i τ 1 * L i u 0) := ⟨_, rfl⟩
    have hgd : ∀ u, HasDerivAt g (κ * ((L i u 1 - L i τ 1) * deriv (L i) u 0) +
        ε * (κ * (deriv (fun u => deriv (L i) u 0) u * deriv (L i) u 1 +
          deriv (L i) u 0 * deriv (fun u => deriv (L i) u 1) u))) u := by
      intro u
      rw [hg]
      refine (((hasDerivAt_frontHeight hleg ε i u).sub
        ((L.hasDerivAt_apply i 0 u).const_mul (L i τ 1))).const_mul κ).congr_deriv ?_
      unfold frontHeightDeriv
      ring
    have hpos : ∀ u ∈ Icc (τ - δ / 2) (τ + δ / 2), u ≠ τ → 0 < deriv g u := by
      intro u hu hne
      have hmem : ∀ v ∈ uIcc τ u, v ∈ Metric.ball τ δ := by
        intro v hv
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        rcases mem_uIcc.1 hv with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
          exact ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩
      have hy : 0 < deriv (L i) τ 1 * (L i u 1 - L i τ 1) * (u - τ) := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun v => L i v 1)
            (fun v => deriv (L i) v 1) hlt (L.contDiff_apply i 1).continuous.continuousOn
            fun v _ => L.hasDerivAt_apply i 1 v
          have hb' := (hgood c (hmem c (Icc_subset_uIcc' (Ioo_subset_Icc_self hc)))).2.1
          rw [hceq] at hb'
          have h2 : 0 < (τ - u) ^ 2 := pow_pos (sub_pos.2 hlt) 2
          calc (0 : ℝ) < deriv (L i) τ 1 * ((L i τ 1 - L i u 1) / (τ - u)) * (τ - u) ^ 2 :=
                mul_pos hb' h2
            _ = _ := by field_simp [(sub_pos.2 hlt).ne']; ring
        · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun v => L i v 1)
            (fun v => deriv (L i) v 1) hgt (L.contDiff_apply i 1).continuous.continuousOn
            fun v _ => L.hasDerivAt_apply i 1 v
          have hb' := (hgood c (hmem c (Icc_subset_uIcc (Ioo_subset_Icc_self hc)))).2.1
          rw [hceq] at hb'
          have h2 : 0 < (u - τ) ^ 2 := pow_pos (sub_pos.2 hgt) 2
          calc (0 : ℝ) < deriv (L i) τ 1 * ((L i u 1 - L i τ 1) / (u - τ)) * (u - τ) ^ 2 :=
                mul_pos hb' h2
            _ = _ := by field_simp [(sub_pos.2 hgt).ne']
      have hx : 0 < deriv (fun u => deriv (L i) u 0) τ * deriv (L i) u 0 * (u - τ) := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun v => deriv (L i) v 0)
            (deriv fun v => deriv (L i) v 0) hlt
            (L.contDiff_deriv_apply i 0).continuous.continuousOn
            fun v _ => L.hasDerivAt_deriv_apply i 0 v
          have ha' := (hgood c (hmem c (Icc_subset_uIcc' (Ioo_subset_Icc_self hc)))).1
          rw [hceq, h0] at ha'
          have h2 : 0 < (τ - u) ^ 2 := pow_pos (sub_pos.2 hlt) 2
          calc (0 : ℝ) < deriv (fun u => deriv (L i) u 0) τ * ((0 - deriv (L i) u 0) / (τ - u)) *
                (τ - u) ^ 2 := mul_pos ha' h2
            _ = _ := by field_simp [(sub_pos.2 hlt).ne']; ring
        · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun v => deriv (L i) v 0)
            (deriv fun v => deriv (L i) v 0) hgt
            (L.contDiff_deriv_apply i 0).continuous.continuousOn
            fun v _ => L.hasDerivAt_deriv_apply i 0 v
          have ha' := (hgood c (hmem c (Icc_subset_uIcc (Ioo_subset_Icc_self hc)))).1
          rw [hceq, h0, sub_zero] at ha'
          have h2 : 0 < (u - τ) ^ 2 := pow_pos (sub_pos.2 hgt) 2
          calc (0 : ℝ) < deriv (fun u => deriv (L i) u 0) τ * (deriv (L i) u 0 / (u - τ)) *
                (u - τ) ^ 2 := mul_pos ha' h2
            _ = _ := by field_simp [(sub_pos.2 hgt).ne']
      rw [(hgd u).deriv]
      refine add_pos_of_pos_of_nonneg (pos_of_mul_pos_left (b := (u - τ) ^ 2) ?_ (sq_nonneg _))
        (mul_nonneg hε (hgood u (hmem u right_mem_uIcc)).2.2.le)
      calc (0 : ℝ) < (deriv (L i) τ 1 * (L i u 1 - L i τ 1) * (u - τ)) *
            (deriv (fun u => deriv (L i) u 0) τ * deriv (L i) u 0 * (u - τ)) := mul_pos hy hx
        _ = _ := by rw [hκ]; ring
    have hgc : Continuous g := continuous_iff_continuousAt.2 fun u => (hgd u).continuousAt
    have hm : StrictMonoOn g (Icc (τ - δ / 2) (τ + δ / 2)) := by
      rw [← Icc_union_Icc_eq_Icc (b := τ) (sub_le_self _ (div_nonneg hδ.le zero_le_two))
          (le_add_of_nonneg_right (div_nonneg hδ.le zero_le_two))]
      refine StrictMonoOn.union ?_ ?_ (isGreatest_Icc
          (sub_le_self _ (div_nonneg hδ.le zero_le_two))) (isLeast_Icc
          (le_add_of_nonneg_right (div_nonneg hδ.le zero_le_two)))
      · refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hgc.continuousOn fun u hu => ?_
        rw [interior_Icc] at hu
        exact hpos u ⟨hu.1.le, le_add_of_le_of_nonneg hu.2.le (div_nonneg hδ.le zero_le_two)⟩
            hu.2.ne
      · refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hgc.continuousOn fun u hu => ?_
        rw [interior_Icc] at hu
        exact hpos u ⟨by linarith [hu.1], hu.2.le⟩ hu.1.ne'
    intro s hs t ht hxst hwst
    exact hm.injOn hs ht (by simp [hg, hxst, hwst])
  · obtain ⟨δ, hδ, hgood⟩ := Metric.eventually_nhds_iff_ball.1
      ((L.contDiff_deriv_apply i 0).continuous.continuousAt.eventually_ne h0)
    refine ⟨Metric.ball τ δ, Metric.ball_mem_nhds _ hδ, fun ε _ s hs t ht hx _ => ?_⟩
    by_contra hst
    rw [Real.ball_eq_Ioo] at hs ht hgood
    rcases lt_or_gt_of_ne hst with hlt | hgt
    · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_zero hlt
        (L.contDiff_apply i 0).continuous.continuousOn hx fun v _ => L.hasDerivAt_apply i 0 v
      exact hgood c ⟨hs.1.trans hc.1, hc.2.trans ht.2⟩ hceq
    · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_zero hgt
        (L.contDiff_apply i 0).continuous.continuousOn hx.symm fun v _ => L.hasDerivAt_apply i 0 v
      exact hgood c ⟨ht.1.trans hc.1, hc.2.trans hs.2⟩ hceq

/-- Two branches of the pushed front that pass through nearby parameters of one point of the
circles do not meet. -/
theorem eventually_sameParam_of_meet {i j : Fin n} {s t : ℝ} (h : SameParam i j s t) :
    ∀ᶠ q in 𝓝 ((0 : ℝ), s, t), 0 ≤ q.1 → L i q.2.1 0 = L j q.2.2 0 →
      L.frontHeight q.1 i q.2.1 = L.frontHeight q.1 j q.2.2 → SameParam i j q.2.1 q.2.2 := by
  obtain ⟨rfl, k, hk⟩ := h
  obtain ⟨U, hU, hinj⟩ := exists_nhds_frontHeight_injective hleg hcusp i s
  have h1 : Tendsto (fun q : ℝ × ℝ × ℝ => q.2.1) (𝓝 (0, s, t)) (𝓝 s) :=
    (continuous_fst.comp continuous_snd).tendsto _
  have h2 : Tendsto (fun q : ℝ × ℝ × ℝ => q.2.2 + k * (2 * Real.pi)) (𝓝 (0, s, t)) (𝓝 s) := by
    have h : Continuous fun q : ℝ × ℝ × ℝ => q.2.2 + k * (2 * Real.pi) := by fun_prop
    have hs : t + k * (2 * Real.pi) = s := le_antisymm (le_sub_iff_add_le'.1 hk.ge)
        (sub_le_iff_le_add'.1 hk.le)
    simpa only [hs] using h.tendsto (0, s, t)
  filter_upwards [h1 hU, h2 hU] with q hq1 hq2 hε hx hw
  refine ⟨rfl, k, ?_⟩
  have hper : (L i (q.2.2 + k * (2 * Real.pi))) = L i q.2.2 := (L.periodic i).int_mul k _
  have hs : q.2.1 = q.2.2 + k * (2 * Real.pi) := by
    refine hinj q.1 hε _ hq1 _ hq2 (by rw [hper, hx]) ?_
    rw [hw]
    exact (((L.periodic_frontHeight q.1 i).int_mul k) _).symm
  exact sub_eq_iff_eq_add'.2 hs

variable (hdouble : ∀ i j s t, L i s 0 = L j t 0 → L i s 2 = L j t 2 → ¬ SameParam i j s t →
  deriv (L i) s 0 ≠ 0)

omit hleg hcusp in
/-- The two branches at a double point of the front have different `y`. -/
theorem apply_one_ne_of_frontDouble {i j : Fin n} {s t : ℝ} (hx : L i s 0 = L j t 0)
    (hz : L i s 2 = L j t 2) (hne : ¬ SameParam i j s t) : L i s 1 ≠ L j t 1 := by
  intro hy
  refine hne (L.injective (PiLp.ext fun c => ?_))
  fin_cases c
  · exact hx
  · exact hy
  · exact hz

include hdouble

/-- For small `ε ≥ 0` the double points of the pushed front are transversal, with `x' ≠ 0` on both
branches, and cross with the sign of the front. -/
theorem eventually_frontDet_pos :
    ∀ᶠ ε in 𝓝 (0 : ℝ), 0 ≤ ε → ∀ i j s t, ¬ SameParam i j s t → L i s 0 = L j t 0 →
      L.frontHeight ε i s = L.frontHeight ε j t →
      0 < L.frontDet ε i j s t *
        (deriv (L i) s 0 * deriv (L j) t 0 * (L j t 1 - L i s 1)) := by
  have hev : ∀ i j, ∀ᶠ ε in 𝓝 (0 : ℝ),
      ∀ p ∈ Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi),
      0 ≤ ε → ¬ SameParam i j p.1 p.2 → L i p.1 0 = L j p.2 0 →
      L.frontHeight ε i p.1 = L.frontHeight ε j p.2 →
      0 < L.frontDet ε i j p.1 p.2 *
        (deriv (L i) p.1 0 * deriv (L j) p.2 0 * (L j p.2 1 - L i p.1 1)) := by
    intro i j
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      fun p _ => ?_
    by_cases hsp : SameParam i j p.1 p.2
    · filter_upwards [eventually_sameParam_of_meet hleg hcusp hsp] with q hq hε hne hx hw
      exact absurd (hq hε hx hw) hne
    have hxi : Continuous fun q : ℝ × ℝ × ℝ => L i q.2.1 0 :=
      (L.contDiff_apply i 0).continuous.comp (by fun_prop)
    have hxj : Continuous fun q : ℝ × ℝ × ℝ => L j q.2.2 0 :=
      (L.contDiff_apply j 0).continuous.comp (by fun_prop)
    have hwi : Continuous fun q : ℝ × ℝ × ℝ => L.frontHeight q.1 i q.2.1 :=
      (L.continuous_frontHeight i).comp (f := fun q : ℝ × ℝ × ℝ => (q.1, q.2.1)) (by fun_prop)
    have hwj : Continuous fun q : ℝ × ℝ × ℝ => L.frontHeight q.1 j q.2.2 :=
      (L.continuous_frontHeight j).comp (f := fun q : ℝ × ℝ × ℝ => (q.1, q.2.2)) (by fun_prop)
    by_cases hx0 : L i p.1 0 = L j p.2 0
    swap
    · filter_upwards [(isOpen_ne_fun hxi hxj).mem_nhds (x := (0, p)) hx0] with q hq _ _ hx _
      exact absurd hx hq
    by_cases hz0 : L i p.1 2 = L j p.2 2
    swap
    · filter_upwards [(isOpen_ne_fun hwi hwj).mem_nhds (x := (0, p)) (by simpa using hz0)]
        with q hq _ _ _ hw
      exact absurd hw hq
    have ha := hdouble i j p.1 p.2 hx0 hz0 hsp
    have hb := hdouble j i p.2 p.1 hx0.symm hz0.symm fun h => hsp h.symm
    have hy := apply_one_ne_of_frontDouble hx0 hz0 hsp
    have hai : Continuous fun q : ℝ × ℝ × ℝ => deriv (L i) q.2.1 0 :=
      (L.contDiff_deriv_apply i 0).continuous.comp (by fun_prop)
    have haj : Continuous fun q : ℝ × ℝ × ℝ => deriv (L j) q.2.2 0 :=
      (L.contDiff_deriv_apply j 0).continuous.comp (by fun_prop)
    have hyi : Continuous fun q : ℝ × ℝ × ℝ => L i q.2.1 1 :=
      (L.contDiff_apply i 1).continuous.comp (by fun_prop)
    have hyj : Continuous fun q : ℝ × ℝ × ℝ => L j q.2.2 1 :=
      (L.contDiff_apply j 1).continuous.comp (by fun_prop)
    have hdi : Continuous fun q : ℝ × ℝ × ℝ => L.frontHeightDeriv q.1 i q.2.1 :=
      (L.continuous_frontHeightDeriv i).comp (f := fun q : ℝ × ℝ × ℝ => (q.1, q.2.1))
        (by fun_prop)
    have hdj : Continuous fun q : ℝ × ℝ × ℝ => L.frontHeightDeriv q.1 j q.2.2 :=
      (L.continuous_frontHeightDeriv j).comp (f := fun q : ℝ × ℝ × ℝ => (q.1, q.2.2))
        (by fun_prop)
    have hG : Continuous fun q : ℝ × ℝ × ℝ => L.frontDet q.1 i j q.2.1 q.2.2 *
        (deriv (L i) q.2.1 0 * deriv (L j) q.2.2 0 * (L j q.2.2 1 - L i q.2.1 1)) :=
      ((hai.mul hdj).sub (hdi.mul haj)).mul ((hai.mul haj).mul (hyj.sub hyi))
    filter_upwards [(isOpen_lt continuous_const hG).mem_nhds (x := (0, p)) (by
      show (0 : ℝ) < _
      simp only [frontDet, frontHeightDeriv, zero_mul, add_zero]
      calc (0 : ℝ) < (deriv (L i) p.1 0 * deriv (L j) p.2 0 * (L j p.2 1 - L i p.1 1)) ^ 2 :=
            pow_two_pos_of_ne_zero (mul_ne_zero (mul_ne_zero ha hb) (sub_ne_zero.2 hy.symm))
        _ = _ := by ring)] with q hq _ _ _ _
    exact hq
  filter_upwards [eventually_all.2 fun i => eventually_all.2 (hev i)] with ε hε hε0 i j
  refine forall_of_forall_mem_Icc (fun s t => ?_) (fun s t => ?_)
    fun s hs t ht => hε i j (s, t) ⟨hs, ht⟩ hε0
  · have h : SameParam i j (s + 2 * Real.pi) t ↔ SameParam i j s t :=
      ⟨fun ⟨e, k, hk⟩ => ⟨e, k - 1, by push_cast; linarith⟩,
        fun ⟨e, k, hk⟩ => ⟨e, k + 1, by push_cast; linarith⟩⟩
    simp only [h, frontDet, L.periodic i s, L.periodic_deriv i s, L.periodic_frontHeight ε i s,
      L.periodic_frontHeightDeriv ε i s]
  · have h : SameParam i j s (t + 2 * Real.pi) ↔ SameParam i j s t :=
      ⟨fun ⟨e, k, hk⟩ => ⟨e, k + 1, by push_cast; linarith⟩,
        fun ⟨e, k, hk⟩ => ⟨e, k - 1, by push_cast; linarith⟩⟩
    simp only [h, frontDet, L.periodic j t, L.periodic_deriv j t, L.periodic_frontHeight ε j t,
      L.periodic_frontHeightDeriv ε j t]

omit hdouble in
/-- For small `ε ≥ 0` the pushed front has no triple point, if the front has none. -/
theorem eventually_sameParam_of_triple
    (htriple : ∀ i j k s t u, L i s 0 = L j t 0 → L i s 2 = L j t 2 → L j t 0 = L k u 0 →
      L j t 2 = L k u 2 → SameParam i j s t ∨ SameParam j k t u ∨ SameParam i k s u) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), 0 ≤ ε → ∀ i j k s t u, L i s 0 = L j t 0 →
      L.frontHeight ε i s = L.frontHeight ε j t → L j t 0 = L k u 0 →
      L.frontHeight ε j t = L.frontHeight ε k u →
      SameParam i j s t ∨ SameParam j k t u ∨ SameParam i k s u := by
  have hev : ∀ i j k, ∀ᶠ ε in 𝓝 (0 : ℝ),
      ∀ p ∈ Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi),
      0 ≤ ε → L i p.1 0 = L j p.2.1 0 → L.frontHeight ε i p.1 = L.frontHeight ε j p.2.1 →
      L j p.2.1 0 = L k p.2.2 0 → L.frontHeight ε j p.2.1 = L.frontHeight ε k p.2.2 →
      SameParam i j p.1 p.2.1 ∨ SameParam j k p.2.1 p.2.2 ∨ SameParam i k p.1 p.2.2 := by
    intro i j k
    refine (isCompact_Icc.prod (isCompact_Icc.prod
      isCompact_Icc)).eventually_forall_of_forall_eventually fun p _ => ?_
    have hx : ∀ (l : Fin n) {f : ℝ × ℝ × ℝ × ℝ → ℝ}, Continuous f →
        Continuous fun q => L l (f q) 0 :=
      fun l f hf => (L.contDiff_apply l 0).continuous.comp hf
    have hw : ∀ (l : Fin n) {f : ℝ × ℝ × ℝ × ℝ → ℝ}, Continuous f →
        Continuous fun q => L.frontHeight q.1 l (f q) :=
      fun l f hf => (L.continuous_frontHeight l).comp
        (f := fun q : ℝ × ℝ × ℝ × ℝ => (q.1, f q)) (continuous_fst.prodMk hf)
    by_cases hall : L i p.1 0 = L j p.2.1 0 ∧ L i p.1 2 = L j p.2.1 2 ∧
        L j p.2.1 0 = L k p.2.2 0 ∧ L j p.2.1 2 = L k p.2.2 2
    · obtain ⟨h1, h2, h3, h4⟩ := hall
      rcases htriple i j k p.1 p.2.1 p.2.2 h1 h2 h3 h4 with h | h | h
      · have hm : Tendsto (fun q : ℝ × ℝ × ℝ × ℝ => (q.1, q.2.1, q.2.2.1)) (𝓝 (0, p))
            (𝓝 (0, p.1, p.2.1)) := Continuous.tendsto (by fun_prop) _
        filter_upwards [hm.eventually (eventually_sameParam_of_meet hleg hcusp h)]
          with q hq hε e1 e2 e3 e4
        exact Or.inl (hq hε e1 e2)
      · have hm : Tendsto (fun q : ℝ × ℝ × ℝ × ℝ => (q.1, q.2.2.1, q.2.2.2)) (𝓝 (0, p))
            (𝓝 (0, p.2.1, p.2.2)) := Continuous.tendsto (by fun_prop) _
        filter_upwards [hm.eventually (eventually_sameParam_of_meet hleg hcusp h)]
          with q hq hε e1 e2 e3 e4
        exact Or.inr (Or.inl (hq hε e3 e4))
      · have hm : Tendsto (fun q : ℝ × ℝ × ℝ × ℝ => (q.1, q.2.1, q.2.2.2)) (𝓝 (0, p))
            (𝓝 (0, p.1, p.2.2)) := Continuous.tendsto (by fun_prop) _
        filter_upwards [hm.eventually (eventually_sameParam_of_meet hleg hcusp h)]
          with q hq hε e1 e2 e3 e4
        exact Or.inr (Or.inr (hq hε (e1.trans e3) (e2.trans e4)))
    · rw [not_and_or, not_and_or, not_and_or] at hall
      rcases hall with h | h | h | h
      · filter_upwards [(isOpen_ne_fun (hx i (f := fun q => q.2.1) (by fun_prop))
          (hx j (f := fun q => q.2.2.1) (by fun_prop))).mem_nhds (x := (0, p)) h]
          with q hq _ e1 _ _ _
        exact absurd e1 hq
      · filter_upwards [(isOpen_ne_fun (hw i (f := fun q => q.2.1) (by fun_prop))
          (hw j (f := fun q => q.2.2.1) (by fun_prop))).mem_nhds (x := (0, p)) (by simpa using h)]
          with q hq _ _ e2 _ _
        exact absurd e2 hq
      · filter_upwards [(isOpen_ne_fun (hx j (f := fun q => q.2.2.1) (by fun_prop))
          (hx k (f := fun q => q.2.2.2) (by fun_prop))).mem_nhds (x := (0, p)) h]
          with q hq _ _ _ e3 _
        exact absurd e3 hq
      · filter_upwards [(isOpen_ne_fun (hw j (f := fun q => q.2.2.1) (by fun_prop))
          (hw k (f := fun q => q.2.2.2) (by fun_prop))).mem_nhds (x := (0, p)) (by simpa using h)]
          with q hq _ _ _ _ e4
        exact absurd e4 hq
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 (hev i j)]
    with ε hε hε0 i j k s t u hx hw hx' hw'
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  have hred : ∀ (l : Fin n) (v : ℝ), ∃ v' ∈ Icc 0 (2 * Real.pi), SameParam l l v v' ∧
      L l v' 0 = L l v 0 ∧ L.frontHeight ε l v' = L.frontHeight ε l v := by
    intro l v
    refine ⟨toIcoMod hp 0 v, Ico_subset_Icc_self (by simpa using toIcoMod_mem_Ico hp 0 v),
      ⟨rfl, toIcoDiv hp 0 v, ?_⟩, ?_, ?_⟩
    · rw [toIcoMod, zsmul_eq_mul]
      exact sub_sub_cancel _ _
    · rw [toIcoMod, (L.periodic l).sub_zsmul_eq]
    · rw [toIcoMod, (L.periodic_frontHeight ε l).sub_zsmul_eq]
  obtain ⟨s', hs, ss, xs, ws⟩ := hred i s
  obtain ⟨t', ht, tt, xt, wt⟩ := hred j t
  obtain ⟨u', hu, uu, xu, wu⟩ := hred k u
  rcases hε i j k (s', t', u') ⟨hs, ht, hu⟩ hε0 (by simp only; rw [xs, xt, hx])
    (by simp only; rw [ws, wt, hw]) (by simp only; rw [xt, xu, hx'])
    (by simp only; rw [wt, wu, hw']) with h | h | h
  · exact Or.inl ((ss.trans h).trans tt.symm)
  · exact Or.inr (Or.inl ((tt.trans h).trans uu.symm))
  · exact Or.inr (Or.inr ((ss.trans h).trans uu.symm))

end Knot.Link

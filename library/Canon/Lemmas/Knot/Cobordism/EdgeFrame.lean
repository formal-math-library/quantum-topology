/-
Frames of a parametrized surface along a piece of its boundary at the height `0` or `1`.
-/
import Canon.Knot.Cobordism
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Frames at the boundary of a parametrized surface

For a map `φ` of the plane into `ℝ³ × ℝ` that keeps an interval of the axis `q.2 = 0` in the two
levels `0` and `1`: the first partial derivative there is horizontal, the height part of the
second one has the sign of the height differences inside, and so the sign of a collar pair of
forms on the two of them decides the direction of the first.
-/

open scoped Topology

namespace Knot

namespace EdgeFrame

variable {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} {U : Set (ℝ × ℝ)} {q : ℝ × ℝ}

/-- If the edge stays at the heights `0` and `1`, its derivative is horizontal. -/
theorem horizontal (hU : IsOpen U) (hq : q ∈ U) (h0 : q.2 = 0) (hd : DifferentiableAt ℝ φ q)
    (he : ∀ r ∈ U, r.2 = 0 → (φ r).2 = 0 ∨ (φ r).2 = 1) : (fderiv ℝ φ q (1, 0)).2 = 0 := by
  have hl : HasDerivAt (fun u : ℝ => (u, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) q.1 :=
    (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 (0 : ℝ))
  have hqe : (q.1, (0 : ℝ)) = q := Prod.ext rfl h0.symm
  have hφ : HasFDerivAt φ (fderiv ℝ φ q) (q.1, (0 : ℝ)) := hqe.symm ▸ hd.hasFDerivAt
  have hd : HasDerivAt (fun u : ℝ => (φ (u, 0)).2) (fderiv ℝ φ q (1, 0)).2 q.1 :=
    (hasFDerivAt_snd.comp_hasDerivAt q.1 (hφ.comp_hasDerivAt q.1 hl)).congr_deriv rfl
  have hU' : ∀ᶠ u in 𝓝 q.1, (u, (0 : ℝ)) ∈ U :=
    hl.continuousAt.preimage_mem_nhds (hU.mem_nhds (hqe.symm ▸ hq))
  have hne : ∀ᶠ u in 𝓝 q.1, |(φ (u, 0)).2 - (φ q).2| < 1 := by
    have hc : ContinuousAt (fun u : ℝ => |(φ (u, 0)).2 - (φ q).2|) q.1 :=
      (hd.continuousAt.sub continuousAt_const).abs
    exact hc.eventually_lt continuousAt_const (by simp [hqe])
  have hev : (fun u : ℝ => (φ (u, 0)).2) =ᶠ[𝓝 q.1] fun _ => (φ q).2 := by
    filter_upwards [hU', hne] with u hu hu'
    rcases he (u, 0) hu rfl with a | a <;> rcases he q hq h0 with b | b <;> simp_all
  exact hd.unique ((hasDerivAt_const q.1 _).congr_of_eventuallyEq hev)

/-- The height part of the inward derivative has the sign of the height differences inside. -/
theorem inward_nonneg (hU : IsOpen U) (hq : q ∈ U) (h0 : q.2 = 0) (hd : DifferentiableAt ℝ φ q)
    (σ : ℝ) (hσ : ∀ r ∈ U, 0 < r.2 → 0 ≤ σ * ((φ r).2 - (φ q).2)) :
    0 ≤ σ * (fderiv ℝ φ q (0, 1)).2 := by
  have hl : HasDerivAt (fun v : ℝ => (q.1, v)) ((0 : ℝ), (1 : ℝ)) 0 :=
    (hasDerivAt_const (0 : ℝ) q.1).prodMk (hasDerivAt_id 0)
  have hqe : (q.1, (0 : ℝ)) = q := Prod.ext rfl h0.symm
  have hφ : HasFDerivAt φ (fderiv ℝ φ q) (q.1, (0 : ℝ)) := hqe.symm ▸ hd.hasFDerivAt
  have hd' : HasDerivAt (fun v : ℝ => (φ (q.1, v)).2) (fderiv ℝ φ q (0, 1)).2 0 :=
    (hasFDerivAt_snd.comp_hasDerivAt 0 (hφ.comp_hasDerivAt 0 hl)).congr_deriv rfl
  have hd : HasDerivAt (fun v : ℝ => σ * (φ (q.1, v)).2) (σ * (fderiv ℝ φ q (0, 1)).2) 0 :=
    hd'.const_mul σ
  have ht := hasDerivWithinAt_iff_tendsto_slope'
    (s := Set.Ioi (0 : ℝ)) (by simp) |>.1 (hd.hasDerivWithinAt (s := Set.Ioi 0))
  refine ge_of_tendsto ht ?_
  have hU₀ : ∀ᶠ v in 𝓝 (0 : ℝ), (q.1, v) ∈ U :=
    hl.continuousAt.preimage_mem_nhds (hU.mem_nhds (hqe.symm ▸ hq))
  have hU' : ∀ᶠ v in 𝓝[>] (0 : ℝ), (q.1, v) ∈ U := hU₀.filter_mono nhdsWithin_le_nhds
  filter_upwards [hU', self_mem_nhdsWithin] with v hv hv0
  have hv0' : (0 : ℝ) < v := hv0
  rw [slope_def_field, hqe, ← mul_sub, sub_zero]
  exact div_nonneg (hσ _ hv hv0') hv0'.le

/-- If `σ` is the sign of the height differences inside and the pair of forms is that of a collar
over `v`, then a positive wedge makes `σ` times the product of the edge with `v` positive. -/
theorem mul_inner_pos (hU : IsOpen U) (hq : q ∈ U) (h0 : q.2 = 0) (hd : DifferentiableAt ℝ φ q)
    (he : ∀ r ∈ U, r.2 = 0 → (φ r).2 = 0 ∨ (φ r).2 = 1) {σ : ℝ}
    (hσ : ∀ r ∈ U, 0 < r.2 → 0 ≤ σ * ((φ r).2 - (φ q).2)) (hσ0 : σ = 1 ∨ σ = -1)
    {ab : ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ)}
    (hw : 0 < wedge ab (fderiv ℝ φ q (1, 0)) (fderiv ℝ φ q (0, 1)))
    {v : EuclideanSpace ℝ (Fin 3)} (h2 : ∀ w, ab.2 w = w.2)
    (h1 : ∀ x, ab.1 (x, 0) = inner ℝ v x) :
    0 < σ * inner ℝ (fderiv ℝ φ q (1, 0)).1 v := by
  have ha := horizontal hU hq h0 hd he
  have hb := inward_nonneg hU hq h0 hd σ hσ
  have he' : fderiv ℝ φ q (1, 0) = ((fderiv ℝ φ q (1, 0)).1, 0) := Prod.ext rfl ha
  have hf : ab.1 (fderiv ℝ φ q (1, 0)) = inner ℝ (fderiv ℝ φ q (1, 0)).1 v := by
    rw [he', h1, real_inner_comm]
  simp only [wedge, h2, ha, mul_zero, sub_zero, hf] at hw
  have hσ2 : σ * σ = 1 := by rcases hσ0 with rfl | rfl <;> norm_num
  by_contra hcon
  rw [not_lt] at hcon
  have := mul_nonpos_of_nonpos_of_nonneg hcon hb
  nlinarith

end EdgeFrame

end Knot

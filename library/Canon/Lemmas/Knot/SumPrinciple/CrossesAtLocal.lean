/-
Transverse crossings of a surface by a curve: locality, framed charts, flat pieces.
-/
import Canon.Lemmas.Knot.SumPrinciple.CrossesAt
import Canon.Lemmas.Knot.SumPrinciple.Crossing
import Canon.Lemmas.Knot.SumPrinciple.PresentedSphere
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Where a curve crosses a surface

Three ways to see that a curve `j` of `ℝ³` crosses a set `S` at a parameter
(`Knot.CrossesAt S j t₀`), and two general facts about crossings.

## Main results

* `Knot.exists_ballChart`: the standard smooth chart of a ball, centred at a given point, whose
  differential at the origin is a homothety and which respects the coordinate planes through the
  centre.
* `Knot.CrossesAt.of_inter_eq`: crossing a surface is a local condition on the surface.
* `Knot.IsFramedChart.crossesAt`: the curve of a framed chart crosses the surface at the two
  parameters of the chart; `Knot.IsFramedChart.crossesAt_of_comp` is the same for a curve of which
  the chart frames a reparametrisation.
* `Knot.CrossesAt.of_comp`: a crossing of a reparametrised curve is a crossing of the curve.
* `Knot.crossesAt_of_flat`: a curve through a flat piece `x₀ = c` of a surface, with nonzero
  velocity in the first coordinate, crosses the surface.
-/

open scoped ContDiff Topology
open Set Metric

namespace Knot

/-- **The chart of a ball.**  For a point `p` and a radius `r > 0` there is a smooth injective map
`σ` of `ℝ³` into the ball of radius `r` about `p`, with positive Jacobian determinant, that sends
the origin to `p`, has differential `r • id` at the origin, and sends the plane `x₀ = 0`, and no
other point, into the plane through `p` parallel to it. -/
theorem exists_ballChart (p : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r) :
    ∃ σ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ σ ∧
      Function.Injective σ ∧ (∀ x, 0 < (fderiv ℝ σ x).det) ∧ (∀ x, σ x ∈ ball p r) ∧ σ 0 = p ∧
      (∀ v, fderiv ℝ σ 0 v = r • v) ∧ ∀ x, σ x 0 = p 0 ↔ x 0 = 0 := by
  set B : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
    OpenPartialHomeomorph.univUnitBall with hB
  set u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x => B x with hu
  have hus : ContDiff ℝ ∞ u := OpenPartialHomeomorph.contDiff_univUnitBall
  have hu1 : ∀ x, u x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun x =>
    B.map_source (mem_univ x)
  have hux : ∀ x, u x = (√(1 + ‖x‖ ^ 2))⁻¹ • x := fun x =>
    OpenPartialHomeomorph.univUnitBall_apply x
  set σ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x => p + r • u x with hσ
  have hσs : ContDiff ℝ ∞ σ :=
    (contDiff_const : ContDiff ℝ ∞ fun _ : EuclideanSpace ℝ (Fin 3) => p).add (hus.const_smul r)
  have hσball : ∀ x, σ x ∈ ball p r := by
    intro x
    rw [mem_ball, dist_eq_norm, hσ]
    simp only [add_sub_cancel_left]
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    have := mem_ball_zero_iff.mp (hu1 x)
    nlinarith
  have hσinj : Function.Injective σ := by
    intro x y hxy
    have h1 : r • u x = r • u y := add_left_cancel hxy
    have h2 : u x = u y := smul_right_injective _ hr.ne' h1
    exact B.injOn (mem_univ x) (mem_univ y) h2
  have hσ0 : σ 0 = p := by
    simp only [hσ, hux, smul_zero, add_zero]
  -- the differential at the origin
  have hc : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 3) => (√(1 + ‖x‖ ^ 2))⁻¹) 0 := by
    have h1 : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 3) => 1 + ‖x‖ ^ 2) 0 :=
      ((contDiff_norm_sq ℝ (n := 1)).differentiable one_ne_zero 0).const_add 1
    exact (h1.sqrt (by positivity)).inv (Real.sqrt_ne_zero'.mpr (by positivity))
  have hu0 : HasFDerivAt u
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) 0 := by
    have h1 := hc.hasFDerivAt.smul (hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin 3)))
    have h3 : (√(1 + ‖(0 : EuclideanSpace ℝ (Fin 3))‖ ^ 2))⁻¹ •
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) +
        (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 3) => (√(1 + ‖x‖ ^ 2))⁻¹) 0).smulRight
          (id (0 : EuclideanSpace ℝ (Fin 3))) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := by
      ext v
      simp
    rw [h3] at h1
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall hux)
  have hσd0 : HasFDerivAt σ (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) 0 :=
    (hu0.const_smul r).const_add p
  have hσd : ∀ v, fderiv ℝ σ 0 v = r • v := fun v => by
    rw [hσd0.fderiv]; rfl
  -- the differential is invertible everywhere: `σ` has a differentiable left inverse
  have hσdet : ∀ x, (fderiv ℝ σ x).det ≠ 0 := by
    intro x
    set g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y =>
      B.symm (r⁻¹ • (y - p)) with hg
    have h3 : ∀ x, r⁻¹ • (σ x - p) = u x := by
      intro x
      simp only [hσ, add_sub_cancel_left]
      rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    have hgl : ∀ x, g (σ x) = x := by
      intro x
      simp only [hg]
      rw [h3]
      exact B.left_inv (mem_univ x)
    refine det_fderiv_ne_zero_of_leftInverse (g := g) ?_
      ((hσs.differentiable (by simp)) x) hgl
    have h2 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) => r⁻¹ • (y - p)) (σ x) :=
      (differentiableAt_id.sub_const p).const_smul r⁻¹
    have h4 : DifferentiableAt ℝ B.symm (r⁻¹ • (σ x - p)) := by
      rw [h3]
      exact ((OpenPartialHomeomorph.contDiffOn_univUnitBall_symm (n := ⊤)).contDiffAt
        (isOpen_ball.mem_nhds (hu1 x))).differentiableAt (by simp)
    exact h4.comp (σ x) h2
  have hσpos : ∀ x, 0 < (fderiv ℝ σ x).det := by
    rcases forall_det_pos_or_forall_det_neg hσs hσdet with hpos | hneg
    · exact hpos
    · exfalso
      have h0 := hneg 0
      rw [hσd0.fderiv, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
        LinearMap.det_smul, ContinuousLinearMap.coe_id, LinearMap.det_id, mul_one] at h0
      exact absurd h0 (not_lt.mpr (pow_pos hr _).le)
  refine ⟨σ, hσs, hσinj, hσpos, hσball, hσ0, hσd, fun x => ?_⟩
  have h1 : σ x 0 = p 0 + r * ((√(1 + ‖x‖ ^ 2))⁻¹ * x 0) := by
    simp only [hσ, hux, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h2 : (√(1 + ‖x‖ ^ 2))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity))
  rw [h1]
  constructor
  · intro h
    have h' : r * ((√(1 + ‖x‖ ^ 2))⁻¹ * x 0) = 0 := by linarith
    rcases mul_eq_zero.mp h' with h | h
    · exact absurd h hr.ne'
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h h2
      · exact h
  · intro h
    rw [h, mul_zero, mul_zero, add_zero]

namespace CrossesAt

variable {S S' U : Set (EuclideanSpace ℝ (Fin 3))} {j : ℝ → EuclideanSpace ℝ (Fin 3)} {t₀ : ℝ}

/-- **Crossing is local.**  If the curve `j` crosses `S` at the parameter `t₀` and the set `S'`
agrees with `S` in an open set `U` around `j t₀`, then `j` crosses `S'` at `t₀`. -/
theorem of_inter_eq (h : CrossesAt S j t₀) (hU : IsOpen U) (hjU : j t₀ ∈ U)
    (hSU : S' ∩ U = S ∩ U) : CrossesAt S' j t₀ := by
  obtain ⟨κ, c, v, ⟨hκ, hinj, hdet, hmem, -⟩, hc0, hc, hv, hv0⟩ := h
  have hopen : IsOpen (κ ⁻¹' U) := hU.preimage hκ.continuous
  have hcU : c ∈ κ ⁻¹' U := by rw [mem_preimage, hc]; exact hjU
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen c hcU
  obtain ⟨σ, hσ, hσinj, hσdet, hσball, hσ0, hσd, hσplane⟩ := exists_ballChart c hr
  have hcomp : ∀ x, fderiv ℝ (κ ∘ σ) x = (fderiv ℝ κ (σ x)).comp (fderiv ℝ σ x) := fun x =>
    fderiv_comp x ((hκ.differentiable (by simp)) (σ x)) ((hσ.differentiable (by simp)) x)
  refine ⟨κ ∘ σ, 0, r⁻¹ • v, ⟨hκ.comp hσ, hinj.comp hσinj, fun x => ?_, fun x => ?_,
    subset_univ _⟩, rfl, ?_, ?_, ?_⟩
  · rw [hcomp, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    exact mul_pos (hdet _) (hσdet x)
  · have hxU : κ (σ x) ∈ U := hball (hσball x)
    have h1 : κ (σ x) ∈ S' ↔ κ (σ x) ∈ S :=
      ⟨fun hx => ((hSU ▸ (⟨hx, hxU⟩ : κ (σ x) ∈ S' ∩ U)) : κ (σ x) ∈ S ∩ U).1,
        fun hx => ((hSU.symm ▸ (⟨hx, hxU⟩ : κ (σ x) ∈ S ∩ U)) : κ (σ x) ∈ S' ∩ U).1⟩
    rw [Function.comp_apply, h1, hmem, ← hσplane x, hc0]
  · rw [Function.comp_apply, hσ0, hc]
  · rw [hcomp, ContinuousLinearMap.comp_apply, hσd, hσ0, smul_smul, mul_inv_cancel₀ hr.ne',
      one_smul, hv]
  · rw [PiLp.smul_apply, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero hr.ne') hv0

/-- **Crossing and reparametrisation.**  If the reparametrised curve `j ∘ φ` crosses `S` at `t`
and `φ` has a nonzero strict derivative at `t`, then `j` crosses `S` at `φ t`. -/
theorem of_comp {φ : ℝ → ℝ} {d t : ℝ} (h : CrossesAt S (fun s => j (φ s)) t)
    (hφ : HasStrictDerivAt φ d t) (hd : d ≠ 0) : CrossesAt S j (φ t) := by
  have hdiff : DifferentiableAt ℝ (fun s => j (φ s)) t := h.differentiableAt
  obtain ⟨κ, c, v, hκ, hc0, hc, hv, hv0⟩ := h
  have hφe := HasStrictDerivAt.hasStrictFDerivAt_equiv hφ hd
  set ψ : ℝ → ℝ := HasStrictDerivAt.localInverse φ d t hφ hd with hψ
  have hψd : HasStrictDerivAt ψ d⁻¹ (φ t) := HasStrictDerivAt.to_localInverse hφ hd
  have hψt : ψ (φ t) = t := hφe.localInverse_apply_image
  have hright : ∀ᶠ y in 𝓝 (φ t), φ (ψ y) = y := hφe.eventually_right_inverse
  have hj : HasDerivAt j (d⁻¹ • deriv (fun s => j (φ s)) t) (φ t) := by
    have h1 : HasDerivAt (fun s => j (φ s)) (deriv (fun s => j (φ s)) t) (ψ (φ t)) := by
      rw [hψt]
      exact hdiff.hasDerivAt
    have h2 : HasDerivAt ((fun s => j (φ s)) ∘ ψ) (d⁻¹ • deriv (fun s => j (φ s)) t) (φ t) :=
      h1.scomp (φ t) hψd.hasDerivAt
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [hright] with y hy
    rw [Function.comp_apply, hy]
  refine ⟨κ, c, d⁻¹ • v, hκ, hc0, hc, ?_, ?_⟩
  · rw [map_smul, hv, hj.deriv]
  · rw [PiLp.smul_apply, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero hd) hv0

end CrossesAt

/-- **A framed chart gives crossings.**  If `τ` is a framed chart of the curve `j` at `S`, then
`j` crosses `S` at every parameter `t` with `cos t = 0`. -/
theorem IsFramedChart.crossesAt_of_cos_eq_zero {S : Set (EuclideanSpace ℝ (Fin 3))}
    {j : ℝ → EuclideanSpace ℝ (Fin 3)}
    {τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (h : IsFramedChart S j τ) {t : ℝ}
    (ht : Real.cos t = 0) : CrossesAt S j t := by
  obtain ⟨hτ, hinj, hdet, hmem, ⟨η, hη, hj⟩, -⟩ := h
  refine ⟨τ, unknotCurve t, deriv unknotCurve t, ⟨hτ, hinj, hdet, hmem, subset_univ _⟩, ?_, ?_,
    ?_, ?_⟩
  · simpa [unknotCurve] using ht
  · exact (hj t (by rw [ht, abs_zero]; exact hη)).symm
  · have hopen : IsOpen {s : ℝ | |Real.cos s| < η} :=
      isOpen_lt (continuous_abs.comp Real.continuous_cos) continuous_const
    have hev : j =ᶠ[𝓝 t] τ ∘ unknotCurve := by
      filter_upwards [hopen.mem_nhds (show |Real.cos t| < η by rw [ht, abs_zero]; exact hη)]
        with s hs using hj s hs
    rw [hev.deriv_eq]
    exact (fderiv_comp_deriv t ((hτ.differentiable (by simp)) _)
      ((contDiff_unknotCurve.differentiable (by simp)) t)).symm
  · rw [(hasDerivAt_unknotCurve t).deriv]
    have hs : Real.sin t ≠ 0 := by
      intro hs
      have := Real.sin_sq_add_cos_sq t
      rw [hs, ht] at this
      norm_num at this
    simpa using hs

/-- The curve of a framed chart crosses the surface at the parameters `π / 2` and `3π / 2`. -/
theorem IsFramedChart.crossesAt {S : Set (EuclideanSpace ℝ (Fin 3))}
    {j : ℝ → EuclideanSpace ℝ (Fin 3)}
    {τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (h : IsFramedChart S j τ) :
    CrossesAt S j (Real.pi / 2) ∧ CrossesAt S j (3 * Real.pi / 2) := by
  refine ⟨h.crossesAt_of_cos_eq_zero Real.cos_pi_div_two, h.crossesAt_of_cos_eq_zero ?_⟩
  have h1 : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
  rw [h1, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]

/-- **A framed chart of a reparametrised curve gives crossings of the curve.**  If `τ` is a framed
chart at `S` of the curve `j'` with `j' t = j (φ t)`, where `φ` is smooth with positive
derivative, then `j` crosses `S` at the parameters `φ (π / 2)` and `φ (3π / 2)`. -/
theorem IsFramedChart.crossesAt_of_comp {S : Set (EuclideanSpace ℝ (Fin 3))}
    {j j' : ℝ → EuclideanSpace ℝ (Fin 3)}
    {τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {φ : ℝ → ℝ}
    (h : IsFramedChart S j' τ) (hj' : ∀ t, j' t = j (φ t)) (hφ : ContDiff ℝ ∞ φ)
    (hφ' : ∀ t, 0 < deriv φ t) :
    CrossesAt S j (φ (Real.pi / 2)) ∧ CrossesAt S j (φ (3 * Real.pi / 2)) := by
  have hj'' : j' = fun s => j (φ s) := funext hj'
  rw [hj''] at h
  have hs : ∀ t, HasStrictDerivAt φ (deriv φ t) t := fun t =>
    hφ.contDiffAt.hasStrictDerivAt (by simp)
  exact ⟨h.crossesAt.1.of_comp (hs _) (hφ' _).ne', h.crossesAt.2.of_comp (hs _) (hφ' _).ne'⟩

/-- **Crossing a flat piece.**  If inside an open set `W` the set `S` is the plane `x₀ = c`, and
the curve `j` passes through a point of `S` in `W` at the parameter `t₀` with nonzero velocity in
the first coordinate, then `j` crosses `S` at `t₀`. -/
theorem crossesAt_of_flat {S W : Set (EuclideanSpace ℝ (Fin 3))}
    {j : ℝ → EuclideanSpace ℝ (Fin 3)} {t₀ c : ℝ} (hW : IsOpen W) (hjW : j t₀ ∈ W)
    (hflat : S ∩ W = {x | x 0 = c} ∩ W) (hjS : j t₀ ∈ S) (hv : (deriv j t₀) 0 ≠ 0) :
    CrossesAt S j t₀ := by
  have hjc : j t₀ 0 = c := ((hflat ▸ (⟨hjS, hjW⟩ : j t₀ ∈ S ∩ W)) : j t₀ ∈ {x | x 0 = c} ∩ W).1
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW (j t₀) hjW
  obtain ⟨σ, hσ, hσinj, hσdet, hσball, hσ0, hσd, hσplane⟩ := exists_ballChart (j t₀) hr
  refine ⟨σ, 0, r⁻¹ • deriv j t₀, ⟨hσ, hσinj, hσdet, fun x => ?_, subset_univ _⟩, rfl, hσ0,
    ?_, ?_⟩
  · have hxW : σ x ∈ W := hball (hσball x)
    have h1 : σ x ∈ S ↔ σ x 0 = c :=
      ⟨fun hx => ((hflat ▸ (⟨hx, hxW⟩ : σ x ∈ S ∩ W)) : σ x ∈ {x | x 0 = c} ∩ W).1,
        fun hx => ((hflat.symm ▸ (⟨hx, hxW⟩ : σ x ∈ {x | x 0 = c} ∩ W)) : σ x ∈ S ∩ W).1⟩
    rw [h1, ← hjc, hσplane]
  · rw [hσd, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  · rw [PiLp.smul_apply, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero hr.ne') hv

end Knot

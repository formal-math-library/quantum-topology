/-
The second derivative of the time at a critical point of a surface in a hyperplane.
-/
import Canon.Lemmas.Knot.Cobordism.Cup
import Canon.Lemmas.Knot.Cobordism.SaddleCobordism
import Canon.Lemmas.Knot.Cobordism.Symm
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The second derivative of the time at a critical point

For a surface of the hyperplane `x₂ = 0` of `ℝ³ × ℝ` the time is, near a point at which it is
critical, a combination `c + u x₀² + w x₁²`.  Its second derivative there, in any parametrization,
is `2 u dx₀² + 2 w dx₁²`.  The cap, the cup and the saddle have one critical point each.

## Main results

* `Knot.fderiv_fderiv_of_eventuallyEq_squares`: the second derivative of `c + u a² + w b²` at a
  common zero of `a` and `b`.
* `Knot.cap_critical_hessian`, `Knot.cup_critical_hessian`, `Knot.saddle_critical_hessian`: the
  second derivative of the time at the critical points of the three surfaces.
-/

open scoped ContDiff Topology

open Set Filter

noncomputable section

namespace Knot

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b u w g : E → ℝ} {q : E}

/-- Near a point the derivative of `u a²` is `a² du + 2 u a da`, and at a zero of `a` the
derivative of this is `2 u (da v) da`. -/
theorem hasFDerivAt_fderiv_mul_sq (ha : ContDiffAt ℝ 2 a q) (hu : ContDiffAt ℝ 2 u q)
    (ha0 : a q = 0) :
    HasFDerivAt (fderiv ℝ fun r => u r * a r ^ 2)
      ((2 * u q) • (fderiv ℝ a q).smulRight (fderiv ℝ a q)) q := by
  have hev : fderiv ℝ (fun r => u r * a r ^ 2) =ᶠ[𝓝 q]
      fun r => (a r * a r) • fderiv ℝ u r + (2 * u r * a r) • fderiv ℝ a r := by
    filter_upwards [ha.eventually (by simp), hu.eventually (by simp)] with r hra hru
    have h1 := (hra.differentiableAt (by simp)).hasFDerivAt
    have h2 := (hru.differentiableAt (by simp)).hasFDerivAt
    have h3 : HasFDerivAt (fun s => u s * (a s * a s))
        (u r • (a r • fderiv ℝ a r + a r • fderiv ℝ a r) + (a r * a r) • fderiv ℝ u r) r :=
      h2.mul (h1.mul h1)
    have h4 : (fun s => u s * a s ^ 2) = fun s => u s * (a s * a s) :=
      funext fun s => by rw [sq]
    rw [h4, h3.fderiv]
    ext x
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  refine HasFDerivAt.congr_of_eventuallyEq ?_ hev
  have hda : DifferentiableAt ℝ (fderiv ℝ a) q :=
    (ha.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) q :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h1 := (ha.differentiableAt (by simp)).hasFDerivAt
  have h2 := (hu.differentiableAt (by simp)).hasFDerivAt
  refine (((h1.mul h1).smul hdu.hasFDerivAt).add
    (((h2.const_mul (2 : ℝ)).mul h1).smul hda.hasFDerivAt)).congr_fderiv ?_
  ext x y
  simp [ha0]
  ring

/-- The second derivative of `c + u a² + w b²` at a common zero of `a` and `b` is
`2 u da² + 2 w db²`. -/
theorem fderiv_fderiv_of_eventuallyEq_squares (ha : ContDiffAt ℝ 2 a q) (hb : ContDiffAt ℝ 2 b q)
    (hu : ContDiffAt ℝ 2 u q) (hw : ContDiffAt ℝ 2 w q) (ha0 : a q = 0) (hb0 : b q = 0) (c : ℝ)
    (hg : g =ᶠ[𝓝 q] fun r => c + u r * a r ^ 2 + w r * b r ^ 2) (v v' : E) :
    fderiv ℝ (fderiv ℝ g) q v v' =
      2 * u q * (fderiv ℝ a q v * fderiv ℝ a q v') +
        2 * w q * (fderiv ℝ b q v * fderiv ℝ b q v') := by
  have h1 : fderiv ℝ g =ᶠ[𝓝 q] fun r =>
      fderiv ℝ (fun s => u s * a s ^ 2) r + fderiv ℝ (fun s => w s * b s ^ 2) r := by
    filter_upwards [hg.eventuallyEq_nhds, ha.eventually (by simp), hb.eventually (by simp),
      hu.eventually (by simp), hw.eventually (by simp)] with r hr hra hrb hru hrw
    have d1 : DifferentiableAt ℝ (fun s => u s * a s ^ 2) r :=
      (hru.differentiableAt (by simp)).mul ((hra.differentiableAt (by simp)).pow 2)
    have d2 : DifferentiableAt ℝ (fun s => w s * b s ^ 2) r :=
      (hrw.differentiableAt (by simp)).mul ((hrb.differentiableAt (by simp)).pow 2)
    rw [hr.fderiv_eq]
    exact ((d1.hasFDerivAt.const_add c).add d2.hasFDerivAt).fderiv
  have h2 : HasFDerivAt
      (fun r => fderiv ℝ (fun s => u s * a s ^ 2) r + fderiv ℝ (fun s => w s * b s ^ 2) r) _ q :=
    (hasFDerivAt_fderiv_mul_sq ha hu ha0).add (hasFDerivAt_fderiv_mul_sq hb hw hb0)
  rw [h1.fderiv_eq, h2.fderiv]
  simp [mul_assoc]

end Calculus

section Surface

variable {S : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
  {co : EuclideanSpace ℝ (Fin 3) × ℝ →
    ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ)}
  {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} {q : ℝ × ℝ}

/-- The coordinates and the time along a parametrization are smooth. -/
theorem IsPositiveChart.contDiffAt_coords (h : IsPositiveChart S co V φ) (hq : q ∈ V) :
    (∀ i, ContDiffAt ℝ 2 (fun r => (φ r).1 i) q) ∧ ContDiffAt ℝ 2 (fun r => (φ r).2) q := by
  have hφ : ContDiffAt ℝ 2 φ q :=
    (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hq)).of_le (WithTop.coe_le_coe.2 le_top)
  exact ⟨fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp q hφ.fst, hφ.snd⟩

/-- At a critical point of the time on a surface of the hyperplane `x₂ = 0` the coordinates `x₀`
and `x₁` have independent differentials. -/
theorem IsPositiveChart.exists_apply_coords (h : IsPositiveChart S co V φ) (hq : q ∈ V)
    (hS : ∀ x ∈ S, x.1 2 = 0) (hcrit : fderiv ℝ (fun r => (φ r).2) q = 0) (y : ℝ × ℝ) :
    ∃ v, (fderiv ℝ (fun r => (φ r).1 0) q v, fderiv ℝ (fun r => (φ r).1 1) q v) = y := by
  set A := ((fderiv ℝ (fun r => (φ r).1 0) q).prod (fderiv ℝ (fun r => (φ r).1 1) q) :
    ℝ × ℝ →L[ℝ] ℝ × ℝ) with hA
  have hd := (h.differentiableAt hq).hasFDerivAt
  have hi : ∀ (i : Fin 3) v, fderiv ℝ (fun r => (φ r).1 i) q v = (fderiv ℝ φ q v).1 i := by
    intro i v
    have h1 : HasFDerivAt (fun r => (φ r).1 i) (((EuclideanSpace.proj i).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)).comp (fderiv ℝ φ q)) q :=
      ((EuclideanSpace.proj i).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)).hasFDerivAt.comp q hd
    rw [h1.fderiv]
    rfl
  have ht : ∀ v, (fderiv ℝ φ q v).2 = 0 := by
    intro v
    have h1 : HasFDerivAt (fun r => (φ r).2)
        ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).comp (fderiv ℝ φ q)) q :=
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).hasFDerivAt.comp q hd
    rw [h1.fderiv] at hcrit
    exact DFunLike.congr_fun hcrit v
  have h2 : fderiv ℝ (fun r => (φ r).1 2) q = 0 := by
    have hev : (fun r => (φ r).1 2) =ᶠ[𝓝 q] fun _ => 0 := by
      filter_upwards [h.isOpen.mem_nhds hq] with r hr
      exact hS _ (h.mapsTo hr)
    rw [hev.fderiv_eq]
    simp
  have hinj : Function.Injective (A : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    refine h.injective_fderiv hq ?_
    rw [map_zero]
    refine Prod.ext ?_ (ht v)
    ext i
    have h0 : fderiv ℝ (fun r => (φ r).1 0) q v = 0 := congrArg Prod.fst hv
    have h1 : fderiv ℝ (fun r => (φ r).1 1) q v = 0 := congrArg Prod.snd hv
    fin_cases i
    · rw [← hi]; exact h0
    · rw [← hi]; exact h1
    · rw [← hi]; exact DFunLike.congr_fun h2 v
  obtain ⟨v, hv⟩ := LinearMap.injective_iff_surjective.1 hinj y
  exact ⟨v, hv⟩

/-- If `x₀² + x₁² = f t` on a surface of the hyperplane `x₂ = 0`, then at a critical point of the
time `x₀` and `x₁` vanish. -/
theorem IsPositiveChart.coords_eq_zero_of_circles (h : IsPositiveChart S co V φ) (hq : q ∈ V)
    {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hS : ∀ x ∈ S, x.1 2 = 0 ∧ x.1 0 ^ 2 + x.1 1 ^ 2 = f x.2)
    (hcrit : fderiv ℝ (fun r => (φ r).2) q = 0) : (φ q).1 0 = 0 ∧ (φ q).1 1 = 0 := by
  obtain ⟨hc, ht⟩ := h.contDiffAt_coords hq
  have hev : (fun r => (φ r).1 0 ^ 2 + (φ r).1 1 ^ 2) =ᶠ[𝓝 q] fun r => f (φ r).2 := by
    filter_upwards [h.isOpen.mem_nhds hq] with r hr
    exact (hS _ (h.mapsTo hr)).2
  have h0 := ((hc 0).differentiableAt (by simp)).hasFDerivAt
  have h1 := ((hc 1).differentiableAt (by simp)).hasFDerivAt
  have hR : HasFDerivAt (fun r => f (φ r).2) (0 : ℝ × ℝ →L[ℝ] ℝ) q := by
    have := (hf _).hasFDerivAt.comp q (ht.differentiableAt (by simp)).hasFDerivAt
    rw [hcrit, ContinuousLinearMap.comp_zero] at this
    exact this
  have hD := ((h0.pow 2).add (h1.pow 2)).unique (hR.congr_of_eventuallyEq hev)
  have key : ∀ v, (φ q).1 0 * fderiv ℝ (fun r => (φ r).1 0) q v +
      (φ q).1 1 * fderiv ℝ (fun r => (φ r).1 1) q v = 0 := by
    intro v
    have := DFunLike.congr_fun hD v
    simp at this
    linarith
  constructor
  · obtain ⟨v, hv⟩ := h.exists_apply_coords hq (fun x hx => (hS x hx).1) hcrit (1, 0)
    simp only [Prod.mk.injEq] at hv
    simpa [hv.1, hv.2] using key v
  · obtain ⟨v, hv⟩ := h.exists_apply_coords hq (fun x hx => (hS x hx).1) hcrit (0, 1)
    simp only [Prod.mk.injEq] at hv
    simpa [hv.1, hv.2] using key v

/-- At a critical point of the time on the cap the second derivative of the time is
`(dx₀² + dx₁²) / 2`. -/
theorem cap_critical_hessian (h : IsPositiveChart capCarrier co V φ) (hq : q ∈ V)
    (hcrit : fderiv ℝ (fun r => (φ r).2) q = 0) (v v' : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ fun r => (φ r).2) q v v' =
      1 / 2 * (fderiv ℝ (fun r => (φ r).1 0) q v * fderiv ℝ (fun r => (φ r).1 0) q v') +
      1 / 2 * (fderiv ℝ (fun r => (φ r).1 1) q v * fderiv ℝ (fun r => (φ r).1 1) q v') := by
  obtain ⟨hc, ht⟩ := h.contDiffAt_coords hq
  obtain ⟨h0, h1⟩ := h.coords_eq_zero_of_circles hq
    (contDiff_capProfile.differentiable (by simp)) (fun x hx => hx) hcrit
  have hρ : capProfile (φ q).2 = 0 := by
    rw [← (h.mapsTo hq).2, h0, h1]
    norm_num
  have hlt : (φ q).2 < 11 / 20 := by
    rcases le_or_gt (φ q).2 (1 / 2) with h' | h'
    · linarith
    · exact absurd hρ (capProfile_pos h').ne'
  have hev : (fun r => (φ r).2) =ᶠ[𝓝 q]
      fun r => 1 / 2 + 1 / 4 * (φ r).1 0 ^ 2 + 1 / 4 * (φ r).1 1 ^ 2 := by
    filter_upwards [h.isOpen.mem_nhds hq,
      ht.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hlt)] with r hr hr'
    have := (h.mapsTo hr).2
    rw [capProfile_of_le (le_of_lt (show (φ r).2 < 11 / 20 from hr'))] at this
    linarith
  rw [fderiv_fderiv_of_eventuallyEq_squares (hc 0) (hc 1) contDiffAt_const contDiffAt_const
    h0 h1 _ hev]
  ring

/-- At a critical point of the time on the cup the second derivative of the time is
`-(dx₀² + dx₁²) / 2`. -/
theorem cup_critical_hessian (h : IsPositiveChart cupCobordism.carrier co V φ) (hq : q ∈ V)
    (hcrit : fderiv ℝ (fun r => (φ r).2) q = 0) (v v' : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ fun r => (φ r).2) q v v' =
      -(1 / 2) * (fderiv ℝ (fun r => (φ r).1 0) q v * fderiv ℝ (fun r => (φ r).1 0) q v') -
      1 / 2 * (fderiv ℝ (fun r => (φ r).1 1) q v * fderiv ℝ (fun r => (φ r).1 1) q v') := by
  obtain ⟨hc, ht⟩ := h.contDiffAt_coords hq
  have hS : ∀ x ∈ cupCobordism.carrier,
      x.1 2 = 0 ∧ x.1 0 ^ 2 + x.1 1 ^ 2 = capProfile (1 - x.2) :=
    fun x hx => (mem_image_capFlip_iff x.1 x.2).1 hx
  obtain ⟨h0, h1⟩ := h.coords_eq_zero_of_circles hq
    ((contDiff_capProfile.differentiable (by simp)).comp (differentiable_id.const_sub 1)) hS hcrit
  have hρ : capProfile (1 - (φ q).2) = 0 := by
    rw [← (hS _ (h.mapsTo hq)).2, h0, h1]
    norm_num
  have hlt : 9 / 20 < (φ q).2 := by
    rcases le_or_gt (1 / 2) (φ q).2 with h' | h'
    · linarith
    · exact absurd hρ (capProfile_pos (show 1 / 2 < 1 - (φ q).2 by linarith)).ne'
  have hev : (fun r => (φ r).2) =ᶠ[𝓝 q]
      fun r => 1 / 2 + -(1 / 4) * (φ r).1 0 ^ 2 + -(1 / 4) * (φ r).1 1 ^ 2 := by
    filter_upwards [h.isOpen.mem_nhds hq,
      ht.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hlt)] with r hr hr'
    have := (hS _ (h.mapsTo hr)).2
    have hr'' : 9 / 20 < (φ r).2 := hr'
    rw [capProfile_of_le (by linarith)] at this
    linarith
  rw [fderiv_fderiv_of_eventuallyEq_squares (hc 0) (hc 1) contDiffAt_const contDiffAt_const
    h0 h1 _ hev]
  ring

/-- At a critical point of the time on the saddle the second derivative of the time is
`-15 / 2 dx₀² + 15 / 4 dx₁²`. -/
theorem saddle_critical_hessian (h : IsPositiveChart saddleCarrier co V φ) (hq : q ∈ V)
    (hcrit : fderiv ℝ (fun r => (φ r).2) q = 0) (v v' : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ fun r => (φ r).2) q v v' =
      -(15 : ℝ) * (fderiv ℝ (fun r => (φ r).1 0) q v * fderiv ℝ (fun r => (φ r).1 0) q v') +
      15 / 4 * (fderiv ℝ (fun r => (φ r).1 1) q v * fderiv ℝ (fun r => (φ r).1 1) q v') := by
  obtain ⟨hc, ht⟩ := h.contDiffAt_coords hq
  have ha := ((hc 0).differentiableAt (by simp)).hasFDerivAt
  have hb := ((hc 1).differentiableAt (by simp)).hasFDerivAt
  have hev0 : (fun r => (φ r).1 0 ^ 2) =ᶠ[𝓝 q] fun r => saddleProfile ((φ r).1 1) (φ r).2 := by
    filter_upwards [h.isOpen.mem_nhds hq] with r hr
    exact (h.mapsTo hr).2
  have hR : HasFDerivAt (fun r => saddleProfile ((φ r).1 1) (φ r).2)
      ((fderiv ℝ (fun x : ℝ × ℝ => saddleProfile x.1 x.2) ((φ q).1 1, (φ q).2)).comp
        ((fderiv ℝ (fun r => (φ r).1 1) q).prod (fderiv ℝ (fun r => (φ r).2) q))) q :=
    (contDiff_saddleProfile.differentiable (by simp) _).hasFDerivAt.comp
      (f := fun r => ((φ r).1 1, (φ r).2)) q
      (hb.prodMk (ht.differentiableAt (by simp)).hasFDerivAt)
  have hD := (ha.pow 2).unique (hR.congr_of_eventuallyEq hev0)
  have key : ∀ y : ℝ × ℝ, 2 * (φ q).1 0 * y.1 = y.2 * saddleProfileQ ((φ q).1 1) (φ q).2 := by
    intro y
    obtain ⟨x, rfl⟩ := h.exists_apply_coords hq (fun x hx => hx.1) hcrit y
    have := DFunLike.congr_fun hD x
    rw [hcrit] at this
    have e : (fderiv ℝ (fun r => (φ r).1 1) q x, (0 : ℝ)) =
        fderiv ℝ (fun r => (φ r).1 1) q x • ((1 : ℝ), (0 : ℝ)) := by simp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      zero_apply, e, map_smul, ← saddleProfileQ_eq_fderiv] at this
    simpa [mul_assoc] using this
  have h0 : (φ q).1 0 = 0 := by simpa using key (1, 0)
  have hQ : saddleProfileQ ((φ q).1 1) (φ q).2 = 0 := by simpa using (key (0, 1)).symm
  have hγ : saddleProfile ((φ q).1 1) (φ q).2 = 0 := by
    rw [← (h.mapsTo hq).2, h0]
    norm_num
  have hbt : (φ q).1 1 = 0 ∧ (φ q).2 = 1 / 2 := by
    rcases saddleProfile_eq_zero_iff.1 hγ with h4 | ⟨h16, hσ⟩
    · rw [saddleProfileQ, (hasDerivAt_saddleProfile_fst_of_lt_sq (by linarith) _).deriv] at hQ
      nlinarith
    · rw [saddleProfileQ, (hasDerivAt_saddleProfile_fst (by linarith) _).deriv] at hQ
      have hσ0 : 0 < saddleTime (φ q).2 := by nlinarith [saddleTime_nonneg (φ q).2]
      have hb0 : (φ q).1 1 = 0 := by
        have h4 : 0 < (4 - (φ q).1 1 ^ 2) / 16 * (16 / 15 * saddleTime (φ q).2 * 2) := by
          have : 0 < 4 - (φ q).1 1 ^ 2 := by linarith
          positivity
        have h5 : (4 - (φ q).1 1 ^ 2) / 16 * (16 / 15 * saddleTime (φ q).2 * 2) * (φ q).1 1 = 0 := by
          rw [hσ, sub_self, mul_zero, zero_add] at hQ
          rw [← hQ]
          ring
        exact (mul_eq_zero.1 h5).resolve_left h4.ne'
      refine ⟨hb0, saddleTime_eq_iff.1 ?_⟩
      rw [hb0] at hσ
      linarith
  have hw : ∀ᶠ r in 𝓝 q, r ∈ V ∧ (φ r).1 1 ^ 2 < 1 / 4 ∧ 7 / 16 < (φ r).2 ∧ (φ r).2 < 9 / 16 := by
    filter_upwards [h.isOpen.mem_nhds hq,
      ((hc 1).continuousAt.pow 2).eventually_lt continuousAt_const (by show (φ q).1 1 ^ 2 < 1 / 4; rw [hbt.1]; norm_num),
      ht.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds
        (show (φ q).2 ∈ Ioo (7 / 16 : ℝ) (9 / 16) by rw [hbt.2]; constructor <;> norm_num))]
      with r hr hr1 hr2
    exact ⟨hr, hr1, hr2.1, hr2.2⟩
  have hev : (fun r => (φ r).2) =ᶠ[𝓝 q] fun r => 1 / 2 +
      (-30 / ((4 - (φ r).1 1 ^ 2) * (1 - (φ r).1 1 ^ 2))) * (φ r).1 0 ^ 2 +
      (15 / 8 / (1 - (φ r).1 1 ^ 2)) * (φ r).1 1 ^ 2 := by
    filter_upwards [hw] with r ⟨hr, hr1, hr2, hr3⟩
    have he := (h.mapsTo hr).2
    rw [saddleProfile_of_sq_le hr1.le, saddleTime_of_mem hr2.le hr3.le] at he
    have e1 : (4 : ℝ) - (φ r).1 1 ^ 2 ≠ 0 := by
      have : (0 : ℝ) < 4 - (φ r).1 1 ^ 2 := by linarith
      exact this.ne'
    have e2 : (1 : ℝ) - (φ r).1 1 ^ 2 ≠ 0 := by
      have : (0 : ℝ) < 1 - (φ r).1 1 ^ 2 := by linarith
      exact this.ne'
    rw [he]
    field_simp
    ring
  have hd : ContDiffAt ℝ 2 (fun r => 1 - (φ r).1 1 ^ 2) q := contDiffAt_const.sub ((hc 1).pow 2)
  rw [fderiv_fderiv_of_eventuallyEq_squares (hc 0) (hc 1)
    (contDiffAt_const.div ((contDiffAt_const.sub ((hc 1).pow 2)).mul hd)
      (by rw [hbt.1]; norm_num))
    (contDiffAt_const.div hd (by rw [hbt.1]; norm_num)) h0 hbt.1 _ hev]
  simp only [Pi.div_apply, hbt.1]
  ring

end Surface

end Knot

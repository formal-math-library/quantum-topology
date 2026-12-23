/-
The operators of Cauchy-Riemann type on a punctured surface in charts and in the coordinates of the
ends.
-/
import Canon.Lemmas.FloerApplications.Taubes.Surface.MassivePlane
import Canon.Lemmas.FloerApplications.Taubes.SurfaceOperator
import Canon.Lemmas.Manifold.ComplexModel
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.ChartDerivative
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Coordinates on a punctured surface

In a holomorphic coordinate `x + i y` in which the vector field `X` is the function `a`, the
operator `f ↦ df(X) + i df(iX) + T f` is the conjugate of `a` times `∂ₓ f + i ∂ᵧ f`, plus `T f`.
Such coordinates are the charts and, near a puncture, the coordinate `S + i t` of the end, which is
defined up to integral multiples of `i`.

## Main definitions

* `FarFloer.Taubes.IsCoordinate v X Ψ b Ω`: the map `Ψ` is a coordinate on `Ω`, and `b` is one over
  the conjugate of the vector field.
* `FarFloer.Taubes.endMap v p s`: the point of an end with a given coordinate.

## Main results

* `FarFloer.Taubes.IsCoordinate.operator_eq`: the operator in a coordinate.
* `FarFloer.Taubes.isCoordinate_chart`, `FarFloer.Taubes.exists_isCoordinate_end`: the coordinates.
* `FarFloer.Taubes.contMDiffOn_of_tendstoUniformlyOn`: uniform limits of solutions are solutions.
-/

universe u

open Complex EmbeddedContact Filter FurtherProofs.ContactClass.Stein Set
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ} {f : v.Domain → ℂ} {p z : v.Domain} {s : ℤˣ}
  {Ψ : ℂ → v.Domain} {b : ℂ → ℂ} {Ω : Set ℂ} {ζ : ℂ}

/-- The map `Ψ` from the open set `Ω` of the plane to the punctured surface is a holomorphic
coordinate without zeros, and `b` is one over the conjugate of the vector field `X` in it. -/
structure IsCoordinate (v : Parametrisation M) (X : v.Domain → ℂ) (Ψ : ℂ → v.Domain) (b : ℂ → ℂ)
    (Ω : Set ℂ) : Prop where
  isOpen : IsOpen Ω
  mem_interior {ζ : ℂ} : ζ ∈ Ω → Ψ ζ ∈ v.interior
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Ψ Ω
  contDiffOn : ContDiffOn ℝ ∞ b Ω
  ne_zero {ζ : ℂ} : ζ ∈ Ω → b ζ ≠ 0
  exists_inverse {ζ : ℂ} : ζ ∈ Ω → ∃ Φ : v.Domain → ℂ, Φ (Ψ ζ) = ζ ∧
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Φ (Ψ ζ) ∧ ∀ᶠ z in 𝓝 (Ψ ζ), Ψ (Φ z) = z
  apply_deriv {ζ : ℂ} : ζ ∈ Ω → ∀ L : ℂ →L[ℝ] ℂ,
    let dΨ : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ ζ
    L (dΨ 1) + I * L (dΨ I) = b ζ * (L (X (Ψ ζ)) + I * L (I * X (Ψ ζ)))

/-- A function is smooth when it is smooth in the coordinate. -/
theorem IsCoordinate.contMDiffAt (h : IsCoordinate v X Ψ b Ω) (hζ : ζ ∈ Ω)
    (hf : ContDiffAt ℝ ∞ (f ∘ Ψ) ζ) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f (Ψ ζ) := by
  obtain ⟨Φ, h0, h1, h2⟩ := h.exists_inverse hζ
  rw [← h0] at hf
  exact (hf.contMDiffAt.comp _ h1).congr_of_eventuallyEq (h2.mono fun z hz => by simp [hz])

/-- The operator off the punctures. -/
theorem surfaceOperator_of_mem {z : v.Domain} (hz : z ∈ v.interior) :
    ∃ L : ℂ →L[ℝ] ℂ, L = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z ∧
      surfaceOperator v X T f z = L (X z) + I * L (I * X z) + T z (f z) :=
  ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z, rfl, if_neg hz⟩

/-- The operator of a function that vanishes near a point. -/
theorem surfaceOperator_eq_zero (h : z ∈ v.interior → f =ᶠ[𝓝 z] 0) :
    surfaceOperator v X T f z = 0 := by
  by_cases hz : z ∈ v.interior
  · obtain ⟨L, hL, h1⟩ := surfaceOperator_of_mem (X := X) (T := T) (f := f) hz
    have h2 : L = 0 := by
      rw [hL, (h hz).mfderiv_eq]
      exact mfderiv_const
    rw [h1, h2, (h hz).self_of_nhds]
    simp
  · exact if_pos (not_not.1 hz)

/-- The operator in a coordinate. -/
theorem IsCoordinate.operator_eq (h : IsCoordinate v X Ψ b Ω) (hζ : ζ ∈ Ω)
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (Ψ ζ)) :
    fderiv ℝ (f ∘ Ψ) ζ 1 + I * fderiv ℝ (f ∘ Ψ) ζ I =
      b ζ * (surfaceOperator v X T f (Ψ ζ) - T (Ψ ζ) (f (Ψ ζ))) := by
  obtain ⟨L, hL, h2⟩ := surfaceOperator_of_mem (X := X) (T := T) (f := f) (h.mem_interior hζ)
  have h1 := (hf.hasMFDerivAt.comp ζ ((h.contMDiffOn.contMDiffAt
    (h.isOpen.mem_nhds hζ)).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  have h3 (w : ℂ) : fderiv ℝ (f ∘ Ψ) ζ w =
      L ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ ζ) w) := by
    rw [← mfderiv_eq_fderiv, hL]
    exact DFunLike.congr_fun h1 w
  rw [h2, add_sub_cancel_right, h3, h3]
  exact h.apply_deriv hζ L

/-- A smooth function in a coordinate. -/
theorem IsCoordinate.contDiffOn_comp (h : IsCoordinate v X Ψ b Ω) {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {f : v.Domain → W} (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, W) ∞ f v.interior) :
    ContDiffOn ℝ ∞ (f ∘ Ψ) Ω :=
  contMDiffOn_iff_contDiffOn.1 (hf.comp h.contMDiffOn fun _ hζ => h.mem_interior hζ)

/-- The punctured surface is open. -/
theorem isOpen_punctured [T1Space v.Domain] : IsOpen v.interior :=
  v.punctures.finite_toSet.isClosed.isOpen_compl

/-- The operator of a smooth function is smooth. -/
theorem contMDiffOn_surfaceOperator [T1Space v.Domain]
    (hc : ∀ z ∈ v.interior, ∃ Ψ b Ω, IsCoordinate v X Ψ b Ω ∧ z ∈ Ψ '' Ω)
    (hT : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞ T v.interior)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (surfaceOperator v X T f) v.interior := by
  intro z hz
  obtain ⟨Ψ, b, Ω, hΨ, ζ, hζ, rfl⟩ := hc z hz
  refine (hΨ.contMDiffAt hζ ?_).contMDiffWithinAt
  have h1 := hΨ.contDiffOn_comp hf
  have h2 := h1.fderiv_of_isOpen hΨ.isOpen (m := ∞) (by simp)
  have h3 : ContDiffOn ℝ ∞ (fun w => (b w)⁻¹ * (fderiv ℝ (f ∘ Ψ) w 1 + I * fderiv ℝ (f ∘ Ψ) w I) +
      T (Ψ w) (f (Ψ w))) Ω :=
    ((hΨ.contDiffOn.inv fun w hw => hΨ.ne_zero hw).mul ((h2.clm_apply contDiffOn_const).add
      (contDiffOn_const.mul (h2.clm_apply contDiffOn_const)))).add
      ((hΨ.contDiffOn_comp hT).clm_apply h1)
  refine (h3.contDiffAt (hΨ.isOpen.mem_nhds hζ)).congr_of_eventuallyEq ?_
  filter_upwards [hΨ.isOpen.mem_nhds hζ] with w hw
  rw [hΨ.operator_eq (T := T) hw ((hf.contMDiffAt (isOpen_punctured.mem_nhds
    (hΨ.mem_interior hw))).mdifferentiableAt (by simp)), inv_mul_cancel_left₀ (hΨ.ne_zero hw),
    sub_add_cancel]
  rfl

/-- **Uniform limits of solutions** on the punctured surface are solutions. -/
theorem contMDiffOn_of_tendstoUniformlyOn [T1Space v.Domain]
    (hc : ∀ z ∈ v.interior, ∃ Ψ b Ω, IsCoordinate v X Ψ b Ω ∧ z ∈ Ψ '' Ω)
    (hT : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞ T v.interior) {f : ℕ → v.Domain → ℂ}
    (hf : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (f n) v.interior) {g h : v.Domain → ℂ}
    (hg : TendstoUniformlyOn f g atTop v.interior)
    (hh : TendstoUniformlyOn (fun n => surfaceOperator v X T (f n)) h atTop v.interior)
    (hs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ h v.interior) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g v.interior ∧
      ∀ z ∈ v.interior, surfaceOperator v X T g z = h z := by
  have key (z : v.Domain) (hz : z ∈ v.interior) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g z ∧
      surfaceOperator v X T g z = h z := by
    obtain ⟨Ψ, b, Ω, hΨ, ζ, hζ, rfl⟩ := hc z hz
    have h1 : ∀ᶠ w in 𝓝 ζ, w ∈ Ω ∧ ‖b w‖ < ‖b ζ‖ + 1 :=
      (hΨ.isOpen.eventually_mem hζ).and ((hΨ.contDiffOn.contDiffAt
        (hΨ.isOpen.mem_nhds hζ)).continuousAt.norm.eventually_lt_const (lt_add_one _))
    obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
    have hfΨ := fun n => hΨ.contDiffOn_comp (hf n)
    have h3 := contDiffOn_of_tendstoUniformlyOn_plane (Metric.isOpen_ball (x := ζ) (ε := r))
      (S := fun w => b w • T (Ψ w))
      ((hΨ.contDiffOn.smul (hΨ.contDiffOn_comp hT)).mono fun w hw => (h2 w hw).1)
      (f := fun n => f n ∘ Ψ) (fun n => (hfΨ n).mono fun w hw => (h2 w hw).1)
      (g := g ∘ Ψ) (h := fun w => b w * h (Ψ w)) ?_ ?_
      ((hΨ.contDiffOn.mul (hΨ.contDiffOn_comp hs)).mono fun w hw => (h2 w hw).1)
    · have h4 := hΨ.contMDiffAt hζ ((h3.1.contDiffAt (Metric.ball_mem_nhds ζ hr)))
      refine ⟨h4, ?_⟩
      have h5 := h3.2 ζ (Metric.mem_ball_self hr)
      rw [hΨ.operator_eq (T := T) hζ (h4.mdifferentiableAt (by simp))] at h5
      have h6 : b ζ * surfaceOperator v X T g (Ψ ζ) = b ζ * h (Ψ ζ) := by
        rw [← h5]
        simp
        ring
      exact mul_left_cancel₀ (hΨ.ne_zero hζ) h6
    · exact (hg.comp Ψ).mono fun w hw => hΨ.mem_interior (h2 w hw).1
    · refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
      have h4 : 0 < ‖b ζ‖ + 1 := by positivity
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 hh (ε / (‖b ζ‖ + 1)) (by positivity)]
        with n hn w hw
      obtain ⟨hw1, hw2⟩ := h2 w hw
      have h5 := hn (Ψ w) (hΨ.mem_interior hw1)
      rw [hΨ.operator_eq (T := T) hw1 (((hf n).contMDiffAt (isOpen_punctured.mem_nhds
        (hΨ.mem_interior hw1))).mdifferentiableAt (by simp)), smul_apply, smul_eq_mul, ← mul_add,
        Function.comp_apply, sub_add_cancel, dist_eq_norm, ← mul_sub, norm_mul]
      rw [dist_eq_norm, lt_div_iff₀ h4, mul_comm] at h5
      exact (mul_le_mul_of_nonneg_right hw2.le (norm_nonneg _)).trans_lt h5
  exact ⟨fun z hz => (key z hz).1.contMDiffWithinAt, fun z hz => (key z hz).2⟩

/-- The antilinear part of a real linear map. -/
theorem apply_add_I_mul_apply (L : ℂ →L[ℝ] ℂ) (c : ℂ) :
    L c + I * L (I * c) = conj c * (L 1 + I * L I) := by
  have h (u : ℂ) : L u = u.re * L 1 + u.im * L I := by
    conv_lhs => rw [show u = u.re • (1 : ℂ) + u.im • I by simp]
    rw [map_add, map_smul, map_smul, real_smul, real_smul]
  rw [h c, h (I * c)]
  apply Complex.ext <;> simp <;> ring

/-- Charts are coordinates. -/
theorem isCoordinate_chart [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
    (hX : IsSurfaceField v σ l X) (z₀ : v.Domain) :
    IsCoordinate v X (chartAt ℂ z₀).symm (fun w => (conj (fieldInChart v X z₀ w))⁻¹)
      ((chartAt ℂ z₀).target ∩ (chartAt ℂ z₀).symm ⁻¹' v.interior) := by
  have hφ : (chartAt ℂ z₀).MDifferentiable 𝓘(ℂ) 𝓘(ℂ) := mdifferentiable_chart z₀
  have key {w : ℂ} (hw : w ∈ (chartAt ℂ z₀).target) : ∃ D : ℂ →L[ℂ] ℂ,
      HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ z₀).symm w (D.restrictScalars ℝ) ∧
        X ((chartAt ℂ z₀).symm w) = D (fieldInChart v X z₀ w) := by
    refine ⟨mfderiv 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ z₀).symm w,
      hasMFDerivAt_restrictScalars (hφ.mdifferentiableAt_symm hw).hasMFDerivAt, ?_⟩
    obtain ⟨x, hx, rfl⟩ : ∃ x ∈ (chartAt ℂ z₀).source, chartAt ℂ z₀ x = w :=
      ⟨_, (chartAt ℂ z₀).map_target hw, (chartAt ℂ z₀).right_inv hw⟩
    have h1 : fieldInChart v X z₀ (chartAt ℂ z₀ x) =
        (show ℂ →L[ℂ] ℂ from mfderiv 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ z₀) x) (X x) := by
      unfold fieldInChart
      rw [(chartAt ℂ z₀).left_inv hx,
        (hasMFDerivAt_restrictScalars (hφ.mdifferentiableAt hx).hasMFDerivAt).mfderiv]
      rfl
    rw [h1, (chartAt ℂ z₀).left_inv hx]
    exact (DFunLike.congr_fun (hφ.symm_comp_deriv hx) (X x)).symm
  have h0 {w : ℂ} (hw : w ∈ (chartAt ℂ z₀).target ∩ (chartAt ℂ z₀).symm ⁻¹' v.interior) :
      fieldInChart v X z₀ w ≠ 0 := fun h => by
    obtain ⟨D, -, h1⟩ := key hw.1
    exact hX.ne_zero _ hw.2 (by rw [h1, h, map_zero])
  exact
    { isOpen := (chartAt ℂ z₀).symm.isOpen_inter_preimage isOpen_punctured
      mem_interior := fun h => h.2
      contMDiffOn := (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ))).mono inter_subset_left
      contDiffOn := (conjCLE.contDiff.comp_contDiffOn (hX.contDiffOn z₀)).inv fun w hw =>
        (map_ne_zero conj).2 (h0 hw)
      ne_zero := fun h => inv_ne_zero ((map_ne_zero conj).2 (h0 h))
      exists_inverse := fun {w} hw => ⟨chartAt ℂ z₀, (chartAt ℂ z₀).right_inv hw.1,
        contMDiffOn_chart.contMDiffAt ((chartAt ℂ z₀).open_source.mem_nhds
          ((chartAt ℂ z₀).map_target hw.1)),
        (chartAt ℂ z₀).eventually_left_inverse ((chartAt ℂ z₀).map_target hw.1)⟩
      apply_deriv := fun {w} hw L => by
        obtain ⟨D, h1, h2⟩ := key hw.1
        have h3 (u : ℂ) : D u = D 1 * u := by
          rw [← mul_one u, ← smul_eq_mul, map_smul, smul_eq_mul, smul_eq_mul]
          ring
        have h4 : conj (fieldInChart v X z₀ w) ≠ 0 := (map_ne_zero conj).2 (h0 hw)
        rw [h1.mfderiv]
        change L (D 1) + I * L (D I) = _
        rw [h2, h3 I, h3 (fieldInChart v X z₀ w), mul_comm (D 1) I, apply_add_I_mul_apply,
          apply_add_I_mul_apply, map_mul]
        field_simp }

/-- Every point off the punctures lies in a coordinate. -/
theorem exists_isCoordinate [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
    (hX : IsSurfaceField v σ l X) (hz : z ∈ v.interior) :
    ∃ Ψ b Ω, IsCoordinate v X Ψ b Ω ∧ z ∈ Ψ '' Ω :=
  ⟨_, _, _, isCoordinate_chart hX z, chartAt ℂ z z, ⟨mem_chart_target ℂ z, by simpa using hz⟩,
    by simp⟩

/-- A holomorphic function with nonzero derivative has a smooth local inverse. -/
private theorem exists_local_inverse {E : ℂ → ℂ} (hE : AnalyticAt ℂ E ζ) (h0 : deriv E ζ ≠ 0) :
    ∃ g : ℂ → ℂ, g (E ζ) = ζ ∧ ContDiffAt ℝ ∞ g (E ζ) ∧ ∀ᶠ w in 𝓝 (E ζ), E (g w) = w := by
  have h1 := hE.hasStrictDerivAt.hasStrictFDerivAt_equiv h0
  have h2 : ContDiffAt ℂ ∞ E ζ := hE.contDiffAt
  have h3 := h2.to_localInverse h1.hasFDerivAt (by simp)
  refine ⟨h2.localInverse h1.hasFDerivAt (by simp), h2.localInverse_apply_image _ _,
    h3.restrict_scalars ℝ, ?_⟩
  exact (h2.hasStrictFDerivAt' h1.hasFDerivAt (by simp)).eventually_right_inverse

/-- Holomorphic changes of a coordinate. -/
theorem IsCoordinate.comp (h : IsCoordinate v X Ψ b Ω) {E : ℂ → ℂ} {Ω' : Set ℂ} (hΩ' : IsOpen Ω')
    (hE : DifferentiableOn ℂ E Ω') (hE0 : ∀ ζ ∈ Ω', deriv E ζ ≠ 0) (hm : MapsTo E Ω' Ω) :
    IsCoordinate v X (Ψ ∘ E) (fun ζ => conj (deriv E ζ) * b (E ζ)) Ω' := by
  have hEr : ContDiffOn ℝ ∞ E Ω' := (hE.contDiffOn hΩ').restrict_scalars ℝ
  exact
    { isOpen := hΩ'
      mem_interior := fun hζ => h.mem_interior (hm hζ)
      contMDiffOn := h.contMDiffOn.comp hEr.contMDiffOn hm
      contDiffOn := (conjCLE.contDiff.comp_contDiffOn
        (((hE.deriv hΩ').contDiffOn hΩ').restrict_scalars ℝ)).mul (h.contDiffOn.comp hEr hm)
      ne_zero := fun hζ => mul_ne_zero ((map_ne_zero conj).2 (hE0 _ hζ)) (h.ne_zero (hm hζ))
      exists_inverse := fun {ζ} hζ => by
        obtain ⟨Φ, h1, h2, h3⟩ := h.exists_inverse (hm hζ)
        obtain ⟨g, h4, h5, h6⟩ := exists_local_inverse (hE.analyticAt (hΩ'.mem_nhds hζ)) (hE0 _ hζ)
        refine ⟨g ∘ Φ, ?_, ?_, ?_⟩
        · simp only [Function.comp_apply, h1, h4]
        · exact ContMDiffAt.comp (Ψ (E ζ)) (by rw [h1]; exact h5.contMDiffAt) h2
        · have h7 := h2.continuousAt.tendsto
          rw [h1] at h7
          filter_upwards [h3, h7.eventually h6] with z hz hz'
          simp only [Function.comp_apply] at hz' ⊢
          rw [hz', hz]
      apply_deriv := fun {ζ} hζ L => by
        have h1 := (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds (hm hζ))).mdifferentiableAt
          (by simp)
        have h2 := (hE.differentiableAt (hΩ'.mem_nhds hζ)).hasDerivAt.hasFDerivAt.restrictScalars ℝ
        have h3 := (h1.hasMFDerivAt.comp ζ h2.hasMFDerivAt).mfderiv
        set D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ (E ζ) with hD
        have h4 (u : ℂ) : (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Ψ ∘ E) ζ) u =
            D (u * deriv E ζ) := DFunLike.congr_fun h3 u
        have h5 := h.apply_deriv (hm hζ) L
        have h6 := apply_add_I_mul_apply (L.comp D) (deriv E ζ)
        simp only [ContinuousLinearMap.comp_apply] at h6
        dsimp only at h5 ⊢
        rw [h4, h4, one_mul, h6, mul_assoc]
        exact congrArg (conj (deriv E ζ) * ·) h5 }

/-- The point of an end with the coordinate `ζ = S + i t`. -/
def endMap (v : Parametrisation M) (p : v.Domain) (s : ℤˣ) (ζ : ℂ) : v.Domain :=
  v.endPoint p s (Real.exp (-(2 * Real.pi * (s : ℤ) * ζ.re)), ζ.im)

/-- The point of an end in the chart at the puncture. -/
theorem endMap_eq (v : Parametrisation M) (p : v.Domain) (s : ℤˣ) (ζ : ℂ) : endMap v p s ζ =
    (chartAt ℂ p).symm (chartAt ℂ p p + exp (-(2 * Real.pi * (s : ℤ) * ζ))) := by
  rw [endMap, Parametrisation.endPoint, ofReal_exp, ← exp_add]
  congr 3
  apply Complex.ext <;> simp
  ring

/-- The coordinate of an end has the period `i`. -/
theorem endMap_add_I (v : Parametrisation M) (p : v.Domain) (s : ℤˣ) (ζ : ℂ) :
    endMap v p s (ζ + I) = endMap v p s ζ := by
  have h : exp (-(2 * Real.pi * (s : ℤ) * I)) = 1 := by
    rw [← exp_int_mul_two_pi_mul_I (-(s : ℤ))]
    congr 1
    push_cast
    ring
  rw [endMap_eq, endMap_eq, mul_add, neg_add, exp_add, h, mul_one]

/-- The coordinate of an end is a right inverse. -/
theorem endMap_endCoordinate (s : ℤˣ) (hz : z ∈ (chartAt ℂ p).source) (hzp : z ≠ p) :
    endMap v p s (endCoordinate v p s z) = z := by
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hs : ((s : ℤ) : ℂ) * (s : ℤ) = 1 := by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  have h1 : chartAt ℂ p z - chartAt ℂ p p ≠ 0 := sub_ne_zero.2 fun h =>
    hzp ((chartAt ℂ p).injOn hz (mem_chart_source ℂ p) h)
  have h2 : -(2 * Real.pi * (s : ℤ) * endCoordinate v p s z) =
      log (chartAt ℂ p z - chartAt ℂ p p) := by
    rw [endCoordinate]
    field_simp
    linear_combination log (chartAt ℂ p z - chartAt ℂ p p) * hs
  rw [endMap_eq, h2, exp_log h1, add_sub_cancel, (chartAt ℂ p).left_inv hz]

/-- The coordinate of a point of an end is determined up to integral multiples of `i`. -/
theorem exists_endCoordinate_endMap
    (h : chartAt ℂ p p + exp (-(2 * Real.pi * (s : ℤ) * ζ)) ∈ (chartAt ℂ p).target) :
    ∃ n : ℤ, endCoordinate v p s (endMap v p s ζ) = ζ - n * I := by
  obtain ⟨n, hn⟩ := log_exp_exists (-(2 * Real.pi * (s : ℤ) * ζ))
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hs : ((s : ℤ) : ℂ) * (s : ℤ) = 1 := by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  refine ⟨s * n, ?_⟩
  rw [endCoordinate, endMap_eq, (chartAt ℂ p).right_inv h, add_sub_cancel_left, hn]
  field_simp
  push_cast
  linear_combination ζ * hs

/-- The turn at a point of an end. -/
theorem endTurn_endMap (k : ℤ)
    (h : chartAt ℂ p p + exp (-(2 * Real.pi * (s : ℤ) * ζ)) ∈ (chartAt ℂ p).target) :
    endTurn v p s k (endMap v p s ζ) = exp (2 * Real.pi * k * ζ.im * I) := by
  obtain ⟨n, hn⟩ := exists_endCoordinate_endMap h
  have h1 : (ζ - n * I).im = ζ.im - n := by simp
  rw [endTurn, hn, h1, ← mul_one (exp _), ← exp_int_mul_two_pi_mul_I (k * n), ← exp_add]
  congr 1
  push_cast
  ring

/-- The points of an end are near the puncture. -/
theorem exists_endMap {P : v.Domain → Prop} (s : ℤˣ) (h : ∀ᶠ z in 𝓝[≠] p, P z) :
    ∃ R : ℝ, ∀ ζ : ℂ, R < s * ζ.re →
      chartAt ℂ p p + exp (-(2 * Real.pi * (s : ℤ) * ζ)) ∈ (chartAt ℂ p).target ∧
        endMap v p s ζ ≠ p ∧ P (endMap v p s ζ) := by
  have h1 : ∀ᶠ w in 𝓝 (chartAt ℂ p p), w ∈ (chartAt ℂ p).target ∧
      ((chartAt ℂ p).symm w ≠ p → P ((chartAt ℂ p).symm w)) :=
    ((chartAt ℂ p).open_target.eventually_mem (mem_chart_target ℂ p)).and
      (((chartAt ℂ p).tendsto_symm (mem_chart_source ℂ p)).eventually
        (eventually_nhdsWithin_iff.1 h))
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  refine ⟨-(Real.log δ / (2 * Real.pi)), fun ζ hζ => ?_⟩
  have h3 : chartAt ℂ p p + exp (-(2 * Real.pi * (s : ℤ) * ζ)) ∈ Metric.ball (chartAt ℂ p p) δ := by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_exp, ← Real.lt_log_iff_exp_lt hδ]
    have h4 : (-(2 * Real.pi * (s : ℤ) * ζ)).re = -(2 * Real.pi * (s * ζ.re)) := by
      rw [show (2 * Real.pi * (s : ℤ) * ζ : ℂ) = ((2 * Real.pi * s : ℝ) : ℂ) * ζ by push_cast; ring,
        neg_re, re_ofReal_mul, mul_assoc]
    rw [h4, neg_lt, mul_comm, ← div_lt_iff₀ (by positivity), neg_div]
    exact hζ
  obtain ⟨h4, h5⟩ := h2 _ h3
  have h6 : endMap v p s ζ ≠ p := fun h => by
    rw [endMap_eq] at h
    have h7 := congrArg (chartAt ℂ p) h
    rw [(chartAt ℂ p).right_inv h4, add_eq_left] at h7
    exact exp_ne_zero _ h7
  exact ⟨h4, h6, endMap_eq v p s ζ ▸ h5 (endMap_eq v p s ζ ▸ h6)⟩

/-- The coefficient of a coordinate only matters on the open set. -/
theorem IsCoordinate.congr (h : IsCoordinate v X Ψ b Ω) {b' : ℂ → ℂ} (hb : EqOn b' b Ω) :
    IsCoordinate v X Ψ b' Ω :=
  { h with
    contDiffOn := h.contDiffOn.congr hb
    ne_zero := fun hζ => (hb hζ).trans_ne (h.ne_zero hζ)
    apply_deriv := fun hζ L => (h.apply_deriv hζ L).trans (by rw [hb hζ]) }

/-- A vector field in the coordinate of an end and in the chart. -/
private theorem endCoordinateDeriv_symm (X : v.Domain → ℂ) {w : ℂ} (hw : w ∈ (chartAt ℂ p).target) :
    endCoordinateDeriv v p s ((chartAt ℂ p).symm w) (X ((chartAt ℂ p).symm w)) =
      -((s : ℤ) / (2 * Real.pi)) * (w - chartAt ℂ p p)⁻¹ * fieldInChart v X p w := by
  unfold endCoordinateDeriv fieldInChart
  rw [smul_apply, (chartAt ℂ p).right_inv hw, smul_eq_mul]

/-- **The coordinate of an end.** -/
theorem exists_isCoordinate_end [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
    (hX : IsSurfaceField v σ l X) (hp : p ∈ v.punctures) {P : v.Domain → Prop}
    (hP : ∀ᶠ z in 𝓝[≠] p, P z) :
    ∃ R : ℝ, IsCoordinate v X (endMap v p (σ p)) (fun ζ => exp (2 * Real.pi * l p * ζ.im * I))
      {ζ | R < σ p * ζ.re} ∧ ∀ ζ : ℂ, R < σ p * ζ.re → P (endMap v p (σ p) ζ) := by
  have h0 : ∀ᶠ z in 𝓝[≠] p, z ∈ v.interior := by
    have h1 : ((v.punctures : Set v.Domain) \ {p})ᶜ ∈ 𝓝 p :=
      (v.punctures.finite_toSet.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with z hz hzp
    exact fun h => hz ⟨h, hzp⟩
  obtain ⟨R, hR⟩ := exists_endMap (σ p) ((h0.and (hX.eventually_eq p hp)).and hP)
  refine ⟨R, ?_, fun ζ hζ => (hR ζ hζ).2.2.2⟩
  have hΩ : IsOpen {ζ : ℂ | R < σ p * ζ.re} :=
    isOpen_lt continuous_const (continuous_const.mul continuous_re)
  have hs : ((σ p : ℤ) : ℂ) * (σ p : ℤ) = 1 := by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  have hc : -(2 * Real.pi * (σ p : ℤ) : ℂ) ≠ 0 := neg_ne_zero.2 (mul_ne_zero (by simp) fun h => by
    simp [h] at hs)
  have hE (ζ : ℂ) : HasDerivAt (fun ζ => chartAt ℂ p p + exp (-(2 * Real.pi * (σ p : ℤ) * ζ)))
      (-(2 * Real.pi * (σ p : ℤ)) * exp (-(2 * Real.pi * (σ p : ℤ) * ζ))) ζ :=
    ((((hasDerivAt_id ζ).const_mul (2 * Real.pi * (σ p : ℤ) : ℂ)).fun_neg.cexp).const_add
      _).congr_deriv (by simp; ring)
  have h1 := (isCoordinate_chart hX p).comp hΩ
    (E := fun ζ => chartAt ℂ p p + exp (-(2 * Real.pi * (σ p : ℤ) * ζ)))
    (fun ζ _ => (hE ζ).differentiableAt.differentiableWithinAt)
    (fun ζ _ => by rw [(hE ζ).deriv]; exact mul_ne_zero hc (exp_ne_zero _))
    (fun ζ hζ => ⟨(hR ζ hζ).1, by rw [mem_preimage, ← endMap_eq]; exact (hR ζ hζ).2.2.1.1⟩)
  rw [show endMap v p (σ p) = (chartAt ℂ p).symm ∘ fun ζ => chartAt ℂ p p +
    exp (-(2 * Real.pi * (σ p : ℤ) * ζ)) from funext (endMap_eq v p (σ p))]
  refine h1.congr fun ζ hζ => ?_
  obtain ⟨h2, -, ⟨-, h3⟩, -⟩ := hR ζ hζ
  rw [endTurn_endMap (l p) h2] at h3
  rw [endMap_eq, endCoordinateDeriv_symm X h2, add_sub_cancel_left] at h3
  dsimp only
  rw [(hE ζ).deriv]
  set e := exp (-(2 * Real.pi * (σ p : ℤ) * ζ)) with he
  set t := exp (2 * Real.pi * l p * ζ.im * I) with ht
  set A := fieldInChart v X p (chartAt ℂ p p + e) with hA
  have he0 : e ≠ 0 := exp_ne_zero _
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have ht1 : t * conj t = 1 := by
    rw [mul_conj', ht, show (2 * Real.pi * l p * ζ.im * I : ℂ) =
      ((2 * Real.pi * l p * ζ.im : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
    simp
  have h4 : A = -(2 * Real.pi * (σ p : ℤ)) * e * t := by
    rw [← h3]
    field_simp
    linear_combination -A * hs
  have h5 : conj (-(2 * Real.pi * (σ p : ℤ)) * e) ≠ 0 :=
    (map_ne_zero conj).2 (mul_ne_zero hc he0)
  rw [h4, map_mul conj _ t, mul_inv, mul_inv_cancel_left₀ h5]
  exact eq_inv_of_mul_eq_one_left ht1

end FarFloer.Taubes

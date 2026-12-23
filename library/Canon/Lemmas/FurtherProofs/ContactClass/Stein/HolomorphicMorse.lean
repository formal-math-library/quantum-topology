/-
The Morse lemma for holomorphic functions of two variables.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# The Morse lemma for holomorphic functions of two variables

Hadamard's lemma, applied twice, writes a holomorphic function that vanishes to first order at a
point as a quadratic form in the coordinates with holomorphic coefficients.  If the second
derivative is nondegenerate, the discriminant of the form is not zero near the point, so the form
is a product of two linear forms with holomorphic coefficients, and these are coordinates.  A
function with another value at the point is treated through its logarithm.

## Main results

* `FurtherProofs.ContactClass.exists_eq_add_apply_sub`: Hadamard's lemma for analytic maps.
* `FurtherProofs.ContactClass.exists_eq_fst_mul_snd`: the Morse lemma on `ℂ²`.
* `FurtherProofs.ContactClass.exists_chart_eq_mul_exp`: a chart of a complex surface in which a
  function is the exponential of the product of the coordinates.
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace FurtherProofs.ContactClass

section Hadamard

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Hadamard's lemma** for analytic maps: the increment of the map is a linear map, depending
analytically on the point, applied to the increment of the point. -/
theorem exists_eq_add_apply_sub [CompleteSpace F] {f : E → F} {x : E} (hf : AnalyticAt 𝕜 f x) :
    ∃ φ : E → E →L[𝕜] F, AnalyticAt 𝕜 φ x ∧ ∀ᶠ y in 𝓝 x, f y = f x + φ y (y - x) := by
  obtain ⟨p, r, hp⟩ := hf
  have hφ := (p.shift.hasFPowerSeriesOnBall
    (by simpa using hp.r_pos.trans_le hp.r_le)).comp_sub x
  rw [zero_add] at hφ
  have h := hφ.unshift (z := f x)
  have hu : p.shift.unshift (f x) = p := by
    ext1 n
    cases n with
    | zero =>
      ext v
      simp [FormalMultilinearSeries.unshift, hp.coeff_zero]
    | succ n => exact (continuousMultilinearCurryRightEquiv' 𝕜 n E F).symm_apply_apply (p (n + 1))
  rw [hu, p.radius_shift] at h
  exact ⟨_, hφ.analyticAt, mem_of_superset (Metric.eball_mem_nhds x hp.r_pos)
    (hp.unique (h.mono hp.r_pos hp.r_le))⟩

variable {f : E → F} {φ : E → E →L[𝕜] F} {x : E} {c : F}

/-- The derivative at `x` of `y ↦ c + φ y (y - x)`. -/
theorem hasFDerivAt_of_eq_add_apply_sub (hφ : DifferentiableAt 𝕜 φ x)
    (h : ∀ᶠ y in 𝓝 x, f y = c + φ y (y - x)) : HasFDerivAt f (φ x) x := by
  simpa using ((hφ.hasFDerivAt.clm_apply ((hasFDerivAt_id x).sub_const x)).const_add
    c).congr_of_eventuallyEq h

/-- The second derivative at `x` of `y ↦ c + φ y (y - x)`. -/
theorem fderiv_fderiv_apply_of_eq_add_apply_sub [CompleteSpace F] (hφ : AnalyticAt 𝕜 φ x)
    (h : ∀ᶠ y in 𝓝 x, f y = c + φ y (y - x)) (v w : E) :
    fderiv 𝕜 (fderiv 𝕜 f) x v w = fderiv 𝕜 φ x v w + fderiv 𝕜 φ x w v := by
  have h1 : fderiv 𝕜 f =ᶠ[𝓝 x] fun y => φ y + (fderiv 𝕜 φ y).flip (y - x) := by
    filter_upwards [h.eventually_nhds, hφ.eventually_analyticAt] with y hy hφy
    exact (((hφy.differentiableAt.hasFDerivAt.clm_apply
      ((hasFDerivAt_id y).sub_const x)).const_add c).congr_of_eventuallyEq hy).fderiv
  have h2 := ((ContinuousLinearMap.flipₗᵢ 𝕜 E E F).differentiableAt
    (F := E →L[𝕜] E →L[𝕜] F)).comp x hφ.fderiv.differentiableAt
  rw [h1.fderiv_eq, (hφ.differentiableAt.hasFDerivAt.fun_add
    (hasFDerivAt_of_eq_add_apply_sub (c := 0) h2 (by simp))).fderiv]
  simp

end Hadamard

/-- Near a point where its discriminant is not zero, a quadratic equation with holomorphic
coefficients has a holomorphic solution without zeros. -/
theorem exists_sq_add_eq_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {b c : E → ℂ}
    {a : E} (hb : ContDiffAt ℂ ω b a) (hc : ContDiffAt ℂ ω c a) (h : b a ^ 2 - 4 * c a ≠ 0) :
    ∃ u : E → ℂ, ContDiffAt ℂ ω u a ∧ u a ≠ 0 ∧ ∀ᶠ z in 𝓝 a, u z ^ 2 + c z = b z * u z := by
  have hroot : ∀ w : ℂ, w ≠ 0 → Complex.exp (Complex.log w / 2) ^ 2 = w := fun w hw => by
    rw [← Complex.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, Complex.exp_log hw]
  obtain ⟨s, hs⟩ : ∃ s, s ^ 2 = b a ^ 2 - 4 * c a := ⟨_, hroot _ h⟩
  wlog hsb : b a + s ≠ 0 generalizing s
  · refine this (-s) (by rw [neg_sq, hs]) fun hn => h ?_
    rw [← hs, show s = 0 by linear_combination (not_not.1 hsb - hn) / 2, zero_pow two_ne_zero]
  set δ := fun z => (b z ^ 2 - 4 * c z) / (b a ^ 2 - 4 * c a)
  have hδ : ContDiffAt ℂ ω δ a := by fun_prop
  have hδa : δ a = 1 := div_self h
  have hlog : ContDiffAt ℂ ω (fun z => Complex.log (δ z)) a :=
    (AnalyticAt.clog hδ.analyticAt (by simp [hδa])).contDiffAt
  refine ⟨fun z => (b z + s * Complex.exp (Complex.log (δ z) / 2)) / 2, by fun_prop,
    by simpa [hδa] using hsb, ?_⟩
  filter_upwards [hδ.continuousAt.eventually_ne (hδa.trans_ne one_ne_zero)] with z hz
  have hz' : (b a ^ 2 - 4 * c a) * δ z = b z ^ 2 - 4 * c z := mul_div_cancel₀ _ h
  linear_combination (s ^ 2 * hroot _ hz + δ z * hs + hz') / 4

/-- A linear map on `ℂ²` by its values on the standard basis. -/
theorem apply_eq_fst_smul_add_snd_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (l : ℂ × ℂ →L[ℂ] F) (v : ℂ × ℂ) : l v = v.1 • l (1, 0) + v.2 • l (0, 1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  simp

/-- A holomorphic family of quadratic forms in two variables is near a nondegenerate member the
product of two holomorphic families of linear forms. -/
theorem exists_apply_apply_eq_mul {ψ : ℂ × ℂ → ℂ × ℂ →L[ℂ] ℂ × ℂ →L[ℂ] ℂ} {a : ℂ × ℂ}
    (hψ : ContDiffAt ℂ ω ψ a) (h : ∀ v ≠ 0, ∃ w, ψ a v w + ψ a w v ≠ 0) :
    ∃ l m : ℂ × ℂ → ℂ × ℂ →L[ℂ] ℂ, ContDiffAt ℂ ω l a ∧ ContDiffAt ℂ ω m a ∧
      ∀ᶠ z in 𝓝 a, ∀ v, ψ z v v = l z v * m z v := by
  set A := fun z => ψ z (1, 0) (1, 0)
  set B := fun z => ψ z (1, 0) (0, 1) + ψ z (0, 1) (1, 0)
  set D := fun z => ψ z (0, 1) (0, 1)
  have hA : ContDiffAt ℂ ω A a := by fun_prop
  have hB : ContDiffAt ℂ ω B a := by fun_prop
  have hD : ContDiffAt ℂ ω D a := by fun_prop
  have hψ' : ∀ z (v w : ℂ × ℂ), ψ z v w + ψ z w v =
      2 * A z * v.1 * w.1 + B z * (v.1 * w.2 + v.2 * w.1) + 2 * D z * v.2 * w.2 := by
    intro z v w
    rw [apply_eq_fst_smul_add_snd_smul (ψ z) v, apply_eq_fst_smul_add_snd_smul (ψ z) w,
      apply_eq_fst_smul_add_snd_smul _ v, apply_eq_fst_smul_add_snd_smul _ w]
    simp only [A, B, D, add_apply, smul_apply, smul_eq_mul]
    ring
  have hdisc : B a ^ 2 - 4 * (A a * D a) ≠ 0 := by
    intro h0
    have h1 : ∀ v : ℂ × ℂ, 2 * A a * v.1 + B a * v.2 = 0 → B a * v.1 + 2 * D a * v.2 = 0 →
        v = 0 := fun v hv hv' => by
      by_contra hn
      obtain ⟨w, hw⟩ := h v hn
      exact hw ((hψ' a v w).trans (by linear_combination w.1 * hv + w.2 * hv'))
    obtain ⟨hBa, hAa⟩ : B a = 0 ∧ A a = 0 := by
      simpa using h1 (B a, -2 * A a) (by ring) (by linear_combination h0)
    exact one_ne_zero (congrArg Prod.fst (h1 (1, 0) (by simp [hAa]) (by simp [hBa])))
  obtain ⟨u, hu, hua, huB⟩ := exists_sq_add_eq_mul hB (hA.mul hD) hdisc
  refine ⟨fun z => ContinuousLinearMap.fst ℂ ℂ ℂ + (D z / u z) • ContinuousLinearMap.snd ℂ ℂ ℂ,
    fun z => A z • ContinuousLinearMap.fst ℂ ℂ ℂ + u z • ContinuousLinearMap.snd ℂ ℂ ℂ,
    by fun_prop (disch := assumption), by fun_prop, ?_⟩
  filter_upwards [huB, hu.continuousAt.eventually_ne hua] with z hz hz' v
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  field_simp
  linear_combination u z * hψ' z v v / 2 - v.1 * v.2 * hz

/-- **The Morse lemma on `ℂ²`.**  Near a nondegenerate critical point with value zero a holomorphic
function is the product of two holomorphic functions with independent differentials. -/
theorem exists_eq_fst_mul_snd {g : ℂ × ℂ → ℂ} {a : ℂ × ℂ} (hg : AnalyticAt ℂ g a) (h0 : g a = 0)
    (h1 : fderiv ℂ g a = 0) (h2 : ∀ v ≠ 0, ∃ w, fderiv ℂ (fderiv ℂ g) a v w ≠ 0) :
    ∃ Φ : ℂ × ℂ → ℂ × ℂ, ContDiffAt ℂ ω Φ a ∧ Φ a = 0 ∧ (∀ v, fderiv ℂ Φ a v = 0 → v = 0) ∧
      ∀ᶠ z in 𝓝 a, g z = (Φ z).1 * (Φ z).2 := by
  obtain ⟨φ, hφ, hgφ⟩ := exists_eq_add_apply_sub hg
  obtain ⟨ψ, hψ, hφψ⟩ := exists_eq_add_apply_sub hφ
  have hφa : φ a = 0 := by
    rw [← h1, (hasFDerivAt_of_eq_add_apply_sub hφ.differentiableAt hgφ).fderiv]
  simp only [fderiv_fderiv_apply_of_eq_add_apply_sub hφ hgφ,
    (hasFDerivAt_of_eq_add_apply_sub hψ.differentiableAt hφψ).fderiv] at h2
  obtain ⟨l, m, hl, hm, hlm⟩ := exists_apply_apply_eq_mul hψ.contDiffAt h2
  refine ⟨fun z => (l z (z - a), m z (z - a)), by fun_prop, by simp, fun v hv => ?_, ?_⟩
  · have hd : ∀ {k : ℂ × ℂ → ℂ × ℂ →L[ℂ] ℂ}, ContDiffAt ℂ ω k a →
        HasFDerivAt (fun z => k z (z - a)) (k a) a := fun hk =>
      hasFDerivAt_of_eq_add_apply_sub (c := 0) (hk.differentiableAt (by simp)) (by simp)
    rw [((hd hl).prodMk (hd hm)).fderiv] at hv
    obtain ⟨hlv : l a v = 0, hmv : m a v = 0⟩ := Prod.ext_iff.1 hv
    by_contra hn
    obtain ⟨w, hw⟩ := h2 v hn
    have h := hlm.self_of_nhds (v + w)
    simp only [map_add, add_apply, hlm.self_of_nhds v, hlm.self_of_nhds w, hlv, hmv] at h
    exact hw (by linear_combination h)
  · filter_upwards [hgφ, hφψ, hlm] with z hz hz' hz''
    rw [hz, hz', h0, hφa, zero_add, zero_add, hz'']

/-- The Morse lemma on `ℂ²` for a function with value other than zero at the critical point: the
function is its value there times the exponential of a product of coordinates. -/
theorem exists_eq_mul_exp {f : ℂ × ℂ → ℂ} {a : ℂ × ℂ} (hf : AnalyticAt ℂ f a) (h0 : f a ≠ 0)
    (h1 : fderiv ℂ f a = 0) (h2 : ∀ v ≠ 0, ∃ w, fderiv ℂ (fderiv ℂ f) a v w ≠ 0) :
    ∃ Φ : ℂ × ℂ → ℂ × ℂ, ContDiffAt ℂ ω Φ a ∧ Φ a = 0 ∧ (∀ v, fderiv ℂ Φ a v = 0 → v = 0) ∧
      ∀ᶠ z in 𝓝 a, f z = f a * Complex.exp ((Φ z).1 * (Φ z).2) := by
  set g := fun z => Complex.log ((f a)⁻¹ * f z)
  have hq : AnalyticAt ℂ (fun z => (f a)⁻¹ * f z) a := analyticAt_const.mul hf
  have hs : (f a)⁻¹ * f a ∈ Complex.slitPlane := by simp [h0]
  have hd : fderiv ℂ g =ᶠ[𝓝 a] fun z => (f z)⁻¹ • fderiv ℂ f z := by
    filter_upwards [hf.eventually_analyticAt,
      hq.continuousAt.eventually_mem (Complex.isOpen_slitPlane.mem_nhds hs)] with z hz hz'
    rw [((hz.differentiableAt.hasFDerivAt.const_mul (f a)⁻¹).clog hz').fderiv, smul_smul, mul_inv,
      inv_inv, mul_right_comm, mul_inv_cancel₀ h0, one_mul]
  have hd' : fderiv ℂ (fderiv ℂ g) a = (f a)⁻¹ • fderiv ℂ (fderiv ℂ f) a := by
    rw [hd.fderiv_eq, fderiv_fun_smul (hf.differentiableAt.fun_inv h0) hf.fderiv.differentiableAt,
      h1]
    simp
  obtain ⟨Φ, hΦ, hΦa, hΦi, hΦg⟩ := exists_eq_fst_mul_snd (g := g) (hq.clog hs) (by simp [g, h0])
    (ContinuousLinearMap.ext fun v => by simp [hd.self_of_nhds, h1])
    fun v hv => (h2 v hv).imp fun w hw => by simp [hd', h0, hw]
  refine ⟨Φ, hΦ, hΦa, hΦi, ?_⟩
  filter_upwards [hΦg, hf.continuousAt.eventually_ne h0] with z hz hz'
  rw [← hz, Complex.exp_log (mul_ne_zero (inv_ne_zero h0) hz'), mul_inv_cancel_left₀ h0]

/-- **The Morse lemma for holomorphic functions of two variables.**  Near a nondegenerate critical
point with value other than zero a holomorphic function on a complex surface is its value there
times the exponential of the product of two complex coordinates. -/
theorem exists_chart_eq_mul_exp {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V]
    [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V] {F : V → ℂ} {p : V}
    (hF : ∀ᶠ y in 𝓝 p, MDifferentiableAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) F y) (h0 : F p ≠ 0)
    (hcrit : mfderiv 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) F p = 0)
    (hnd : ∀ v : ℂ × ℂ, v ≠ 0 → ∃ w : ℂ × ℂ,
      fderiv ℂ (fderiv ℂ (F ∘ (chartAt (ℂ × ℂ) p).symm)) (chartAt (ℂ × ℂ) p p) v w ≠ 0) :
    ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ × ℂ) ω V, p ∈ φ.source ∧ φ p = 0 ∧
      ∀ x ∈ φ.source, F x = F p * Complex.exp ((φ x).1 * (φ x).2) := by
  set e := chartAt (ℂ × ℂ) p
  have hp : p ∈ e.source := mem_chart_source _ p
  have hep : e.symm (e p) = p := e.left_inv hp
  have hf : AnalyticAt ℂ (F ∘ e.symm) (e p) := by
    obtain ⟨U, hU, hUo, hpU⟩ := _root_.eventually_nhds_iff.1 hF
    have h := (StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn hUo
      fun y hy => (hU y hy).mdifferentiableWithinAt).contMDiffAt (hUo.mem_nhds hpU)
    exact (contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := F) (e p) (hep.symm ▸ h)
      (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p)
        (mem_chart_target _ p)))).analyticAt
  have hf' : fderiv ℂ (F ∘ e.symm) (e p) = 0 := by
    simp only [mfderiv, hF.self_of_nhds, writtenInExtChartAt, chartAt_self_eq, fderivWithin_univ,
      mfld_simps] at hcrit
    exact hcrit
  obtain ⟨Φ, hΦ, hΦp, hΦi, hΦf⟩ := exists_eq_mul_exp hf (by simpa [hep] using h0) hf' hnd
  set L := (LinearEquiv.ofInjectiveEndo (fderiv ℂ Φ (e p) : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ)
    ((injective_iff_map_eq_zero _).2 hΦi)).toContinuousLinearEquiv
  have hL : HasFDerivAt Φ (L : ℂ × ℂ →L[ℂ] ℂ × ℂ) (e p) :=
    (hΦ.differentiableAt (by simp)).hasFDerivAt
  set Γ := hΦ.toOpenPartialHomeomorph Φ hL (by simp)
  have hΓp : e p ∈ Γ.source := hΦ.mem_toOpenPartialHomeomorph_source hL (by simp)
  have hΓ : ContDiffAt ℂ ω Γ.symm (Φ (e p)) := hΦ.to_localInverse hL (by simp)
  obtain ⟨S, hS, hSo, hpS⟩ := _root_.eventually_nhds_iff.1 (hΦf.and ((hΦ.eventually
    (by simp)).and (hΦ.continuousAt.eventually (hΓ.eventually (by simp)))))
  set Δ := Γ.restrOpen S hSo
  refine ⟨e ≫ₕ Δ, OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_,
    by simp [Δ, hp, hΓp, hpS], hΦp, fun x hx => ?_⟩
  · have h : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ω Φ S := contMDiffOn_iff_contDiffOn.2
      fun z hz => (hS z hz).2.1.contDiffWithinAt
    exact h.comp (contMDiffOn_chart.mono fun x hx => hx.1) fun x hx => hx.2.2
  · have h : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ω Δ.symm Δ.target := contMDiffOn_iff_contDiffOn.2
      fun z hz => by
        have h := (hS _ (Δ.map_target hz).2).2.2
        rw [show Φ (Δ.symm z) = z from Δ.right_inv hz] at h
        exact h.contDiffWithinAt
    exact contMDiffOn_chart_symm.comp (h.mono fun x hx => hx.1) fun x hx => hx.2
  · have h : F (e.symm (e x)) = F (e.symm (e p)) * Complex.exp ((Φ (e x)).1 * (Φ (e x)).2) :=
      (hS _ hx.2.2).1
    rwa [hep, e.left_inv hx.1] at h

end FurtherProofs.ContactClass

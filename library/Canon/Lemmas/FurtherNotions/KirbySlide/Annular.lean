/-
Bands in annular coordinates of the plane.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Skein.ComponentCount

/-!
# Bands in annular coordinates

A band of a framed link, read in polar coordinates of the plane: the angle runs along the band and
the height in the band is a function of the radius.

## Main definitions

* `FurtherNotions.RelativeHandlebody.annular`: the band in annular coordinates.

## Main results

* `FurtherNotions.RelativeHandlebody.contMDiffOn_annular`,
  `FurtherNotions.RelativeHandlebody.injective_mfderiv_annular`,
  `FurtherNotions.RelativeHandlebody.injOn_annular`: it is an embedding.
* `FurtherNotions.RelativeHandlebody.image_annular`: the image of a ring.
-/

open Set Function Filter Metric Topology Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {g : ℝ × ℝ → M} {τ : ℝ → ℝ}

/-- The band `g` in annular coordinates, with the height `τ r` at the radius `r`. -/
def annular (g : ℝ × ℝ → M) (τ : ℝ → ℝ) (w : ℂ) : M :=
  g (w.arg / (2 * Real.pi), τ ‖w‖)

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- A map of period `1` depends only on the angle. -/
theorem apply_eq_of_circleExp_eq (hper : ∀ s t, g (s + 1, t) = g (s, t)) {x y : ℝ}
    (h : Circle.exp x = Circle.exp y) (t : ℝ) :
    g (x / (2 * Real.pi), t) = g (y / (2 * Real.pi), t) :=
  Manifold.eq_of_circleExp_eq (γ := fun u => g (u / (2 * Real.pi), t)) (fun u => by
    show g ((u + 2 * Real.pi) / (2 * Real.pi), t) = _
    rw [add_div, div_self (by positivity), hper]) h

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- Near a point other than the centre the annular map is the band after a local
diffeomorphism. -/
theorem exists_annular_eq (hper : ∀ s t, g (s + 1, t) = g (s, t)) (hτ : ContDiff ℝ ∞ τ) {w : ℂ}
    (hw : w ≠ 0) : ∃ (A : ℂ → ℝ × ℝ) (W : Set ℂ), IsOpen W ∧ w ∈ W ∧ ContDiffOn ℝ ∞ A W ∧
      EqOn (annular g τ) (g ∘ A) W ∧ A w = (w.arg / (2 * Real.pi), τ ‖w‖) ∧
      (deriv τ ‖w‖ ≠ 0 → Injective (fderiv ℝ A w)) := by
  set α : ℂ → ℝ := fun z => Complex.arg (z * w⁻¹) + Complex.arg w with hα
  set W : Set ℂ := {z | z * w⁻¹ ∈ Complex.slitPlane} with hW
  have hWo : IsOpen W := Complex.isOpen_slitPlane.preimage (continuous_mul_const _)
  have hwW : w ∈ W := by
    show w * w⁻¹ ∈ Complex.slitPlane
    rw [mul_inv_cancel₀ hw]
    exact Complex.one_mem_slitPlane
  have hne : ∀ z ∈ W, z ≠ 0 := by
    rintro _ hz rfl
    have : (0 : ℂ) * w⁻¹ ∈ Complex.slitPlane := hz
    simp at this
  have hαs : ContDiffOn ℝ ∞ α W := fun z hz =>
    (((Manifold.contDiffAt_arg hz).comp (g := Complex.arg) (f := fun z : ℂ => z * w⁻¹) z
      (contDiff_id.mul contDiff_const).contDiffAt).add contDiffAt_const).contDiffWithinAt
  have hexp : ∀ z : ℂ, z ≠ 0 → Circle.exp (α z) = Circle.exp z.arg := fun z hz => by
    apply Circle.ext
    have h1 : ∀ w : ℂ, w ≠ 0 → Complex.exp (Complex.arg w * Complex.I) = w / (‖w‖ : ℂ) :=
      fun w hw => (eq_div_iff (by simpa using hw)).2
        ((mul_comm _ _).trans (Complex.norm_mul_exp_arg_mul_I w))
    simp only [Circle.coe_exp, α]
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, h1 z hz, h1 w hw,
      h1 _ (mul_ne_zero hz (inv_ne_zero hw)), norm_mul, norm_inv]
    push_cast
    have : (‖w‖ : ℂ) ≠ 0 := by simpa using hw
    field_simp
  set P : ℂ → ℝ × ℝ := fun z => (α z, ‖z‖) with hP
  have hPs : ContDiffOn ℝ ∞ P W := hαs.prodMk fun z hz =>
    (contDiffAt_norm ℝ (hne z hz)).contDiffWithinAt
  set B : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 / (2 * Real.pi), τ p.2) with hB
  have hBs : ContDiff ℝ ∞ B := (contDiff_fst.div_const _).prodMk (hτ.comp contDiff_snd)
  have hαw : α w = w.arg := by simp [hα, hw]
  refine ⟨B ∘ P, W, hWo, hwW, hBs.comp_contDiffOn hPs, fun z hz => ?_, ?_, fun hd => ?_⟩
  · exact apply_eq_of_circleExp_eq hper (hexp z (hne z hz)).symm _
  · simp [hB, hP, hαw]
  · have hPd : DifferentiableAt ℝ P w :=
      (hPs.contDiffAt (hWo.mem_nhds hwW)).differentiableAt (by simp)
    rw [fderiv_comp w (hBs.differentiable (by simp) _) hPd, ContinuousLinearMap.coe_comp]
    refine Injective.comp ?_ ?_
    · have h1 : HasFDerivAt B (((2 * Real.pi)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (deriv τ ‖w‖ • ContinuousLinearMap.snd ℝ ℝ ℝ)) (P w) := by
        refine HasFDerivAt.prodMk ?_ ?_
        · have h2 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := P w)).const_smul
            (2 * Real.pi)⁻¹
          refine h2.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
          simp [div_eq_inv_mul]
        · exact (hτ.differentiable (by simp) ‖w‖).hasDerivAt.comp_hasFDerivAt (P w) hasFDerivAt_snd
      rw [h1.fderiv]
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      obtain ⟨hv1, hv2⟩ := Prod.mk.inj hv
      exact Prod.ext ((mul_eq_zero.1 (show (2 * Real.pi)⁻¹ * v.1 = 0 from hv1)).resolve_left
        (by positivity)) ((mul_eq_zero.1 (show deriv τ ‖w‖ * v.2 = 0 from hv2)).resolve_left hd)
    · -- a smooth left inverse
      set q : ℝ × ℝ → ℂ := fun p => (p.2 : ℂ) * Complex.exp (p.1 * Complex.I)
      have hq : ContDiff ℝ ∞ q := (Complex.ofRealCLM.contDiff.comp contDiff_snd).mul
        ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).cexp
      have hinv : q ∘ P =ᶠ[𝓝 w] id := by
        filter_upwards [hWo.mem_nhds hwW] with z hz
        have h1 := congrArg (fun u : Circle => (u : ℂ)) (hexp z (hne z hz))
        simp only [Circle.coe_exp] at h1
        show (‖z‖ : ℂ) * Complex.exp (α z * Complex.I) = z
        rw [h1]
        exact Complex.norm_mul_exp_arg_mul_I z
      have hd' : (fderiv ℝ q (P w)).comp (fderiv ℝ P w) = ContinuousLinearMap.id ℝ ℂ := by
        rw [← fderiv_comp w (hq.differentiable (by simp) _) hPd, hinv.fderiv_eq, fderiv_id]
      intro u v huv
      have h2 := fun x => DFunLike.congr_fun hd' x
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h2
      rw [← h2 u, ← h2 v, huv]

/-- The annular map is smooth off the centre. -/
theorem contMDiffOn_annular (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g)
    (hper : ∀ s t, g (s + 1, t) = g (s, t)) (hτ : ContDiff ℝ ∞ τ) :
    ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (annular g τ) {0}ᶜ := fun w hw => by
  obtain ⟨A, W, hW, hwW, hA, hAW, -, -⟩ := exists_annular_eq hper hτ hw
  exact ((hg.comp_contMDiffOn hA.contMDiffOn).contMDiffAt (hW.mem_nhds hwW)
    |>.congr_of_eventuallyEq (hAW.eventuallyEq_of_mem (hW.mem_nhds hwW))).contMDiffWithinAt

/-- The differential of the annular map is injective where the band is an immersion and the height
is not stationary. -/
theorem injective_mfderiv_annular (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g)
    (hper : ∀ s t, g (s + 1, t) = g (s, t)) (hτ : ContDiff ℝ ∞ τ) {w : ℂ} (hw : w ≠ 0)
    (hd : deriv τ ‖w‖ ≠ 0)
    (hgd : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I g (w.arg / (2 * Real.pi), τ ‖w‖))) :
    Injective (mfderiv 𝓘(ℝ, ℂ) I (annular g τ) w) := by
  obtain ⟨A, W, hW, hwW, hA, hAW, hAw, hAd⟩ := exists_annular_eq hper hτ hw
  rw [(hAW.eventuallyEq_of_mem (hW.mem_nhds hwW)).mfderiv_eq, mfderiv_comp w
    (hg.mdifferentiableAt (by simp)) ((hA.contDiffAt (hW.mem_nhds hwW)).differentiableAt
      (by simp)).mdifferentiableAt, mfderiv_eq_fderiv]
  rw [← hAw] at hgd
  exact hgd.comp (hAd hd)

/-- The annular map is injective on a set of radii on which the height is injective. -/
theorem injOn_annular {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (i : Fin n)
    {S : Set ℝ} (hS : ∀ r ∈ S, |τ r| ≤ 1) (hτ : InjOn τ S) :
    InjOn (annular (b i) τ) {w | ‖w‖ ∈ S} := by
  intro w hw z hz h
  obtain ⟨-, h1, k, hk⟩ := hb.2.2.2.1 i i _ _ _ _ (hS _ hw) (hS _ hz) h
  have hn : ‖w‖ = ‖z‖ := hτ hw hz h1
  have harg : Circle.exp z.arg = Circle.exp w.arg :=
    Circle.exp_eq_exp.2 ⟨k, by field_simp at hk; linarith⟩
  have h2 := congrArg (fun u : Circle => (u : ℂ)) harg
  simp only [Circle.coe_exp] at h2
  rw [← Complex.norm_mul_exp_arg_mul_I w, ← Complex.norm_mul_exp_arg_mul_I z, hn, h2]

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- The image of a set of radii is a lengthwise part of the band. -/
theorem image_annular (hper : ∀ s t, g (s + 1, t) = g (s, t)) {S : Set ℝ} (hS : ∀ r ∈ S, 0 < r) :
    annular g τ '' {w | ‖w‖ ∈ S} = g '' (univ ×ˢ (τ '' S)) := by
  apply Subset.antisymm
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨_, ⟨mem_univ _, ‖w‖, hw, rfl⟩, rfl⟩
  · rintro _ ⟨⟨s, t⟩, ⟨-, r, hr, rfl⟩, rfl⟩
    have h1 := hS r hr
    have hn : ‖(r : ℂ) * Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I)‖ = r := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg h1.le]
    refine ⟨(r : ℂ) * Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I), ?_, ?_⟩
    · show ‖_‖ ∈ S
      rwa [hn]
    · show g (_, τ ‖_‖) = g (s, τ r)
      rw [hn, apply_eq_of_circleExp_eq hper (x := Complex.arg _) (y := 2 * Real.pi * s)
        (by rw [Complex.arg_real_mul _ h1, ← Circle.coe_exp, Circle.exp_arg]),
        mul_div_cancel_left₀ _ (by positivity)]

end FurtherNotions.RelativeHandlebody

end

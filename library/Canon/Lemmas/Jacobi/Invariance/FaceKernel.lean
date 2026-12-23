/-
The kernel of the differential along a face.
-/
import Canon.Lemmas.Jacobi.Invariance.FaceSmooth

/-!
# The differential along a face

The points of a face depend on the screen only up to scale, and on nothing less.

## Main results

* `Jacobi.Invariance.Face.exists_eq_smul_euler`: the kernel of the differential of the blow-up
  coordinates along a face is the line of the Euler vector of the screen.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped ContDiff Topology Classical

noncomputable section

namespace Jacobi.Invariance

open Convergence (Space Config velocity)
open Compactification (Ambient BlowupSpace direction spread direction_sub spread_pos)

variable {t s : ℕ} {Γ : CurveFamily} {u₀ : ℝ}

theorem fderiv_param (l : Fin s) (c a : Config t s) :
    fderiv ℝ (fun c : Config t s => c.1 l) c a = a.1 l :=
  DFunLike.congr_fun (HasFDerivAt.fderiv (((ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin s => ℝ) l).comp (ContinuousLinearMap.fst ℝ (Fin s → ℝ) (Fin t → Space))
      ).hasFDerivAt (x := c))) a

theorem fderiv_vertex (i : Fin t) (c a : Config t s) :
    fderiv ℝ (fun c : Config t s => c.2 i) c a = a.2 i :=
  DFunLike.congr_fun (HasFDerivAt.fderiv (((ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin t => Space) i).comp (ContinuousLinearMap.snd ℝ (Fin s → ℝ) (Fin t → Space))
      ).hasFDerivAt (x := c))) a

namespace Face

variable (F : Face t s)

/-- The motion of a configuration in which the screen grows. -/
def euler (c : Config t s) : Config t s := c - F.scale 0 c

theorem scale_eq_add (μ : ℝ) (c : Config t s) : F.scale μ c = F.scale 0 c + μ • F.euler c := by
  refine Prod.ext (funext fun l => ?_) (funext fun i => ?_)
  · by_cases h : Sum.inr l ∈ F.moving <;> simp [euler, scale, h]
  · by_cases h : Sum.inl i ∈ F.moving <;> simp [euler, scale, h]

/-- A screen with distinct points is not fixed by scalings. -/
theorem euler_ne_zero {γ : ℝ → Space} {c : Config t s} (hc : c ∈ F.domain γ) : F.euler c ≠ 0 := by
  intro h
  have h0 : ∀ v ∈ F.A, F.screen γ c v = 0 := fun v _ => by
    have hs := F.screen_scale γ 0 c v
    rw [zero_smul, ← sub_eq_zero.1 h] at hs
    exact hs
  obtain ⟨v, hv, w, hw, hne⟩ := Finset.one_lt_card.1 F.two_le
  exact hne (hc.1 hv hw ((h0 v hv).trans (h0 w hw).symm))

/-- A gauge grows at unit rate along the Euler vector. -/
theorem IsGauge.fderiv_euler {γ : ℝ → Space} {ρ : Config t s → ℝ} (hρ : F.IsGauge γ ρ)
    {c : Config t s} (hc : c ∈ F.domain γ) : fderiv ℝ ρ c (F.euler c) = 1 := by
  have hμ : HasDerivAt (fun μ : ℝ => F.scale μ c) (F.euler c) 1 := by
    rw [funext fun μ => F.scale_eq_add μ c]
    simpa using ((hasDerivAt_id (1 : ℝ)).smul_const (F.euler c)).const_add (F.scale 0 c)
  have hlog : HasDerivAt (fun μ : ℝ => ρ c + Real.log μ) 1 1 := by
    simpa using (Real.hasDerivAt_log one_ne_zero).const_add (ρ c)
  exact ((((hρ.smooth c hc).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    (f := fun μ : ℝ => F.scale μ c) (1 : ℝ) hμ (F.scale_one c).symm).unique
      (hlog.congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds one_pos)
        fun μ hμ => hρ.scale c hc μ hμ)))

/-- **The kernel of the differential along a face.** -/
theorem exists_eq_smul_euler {c : Config t s} (hc : c ∈ F.domain (Γ.curve u₀)) {a : Config t s}
    (ha : fderiv ℝ (fun c => F.point Γ u₀ (0, c)) c a = 0) : ∃ μ : ℝ, a = μ • F.euler c := by
  set γ := Γ.curve u₀
  have hmem := F.mem_regular Γ u₀ hc
  have hP : DifferentiableAt ℝ (fun c => F.point Γ u₀ (0, c)) c :=
    (((F.contDiffOn_point Γ u₀).contDiffAt ((F.isOpen_regular Γ u₀).mem_nhds hmem)).comp c
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  -- the places stay
  have hplace : ∀ v, fderiv ℝ (fun c => F.collapsed γ c v) c a = 0 := by
    intro v
    have h3 : (F.point Γ u₀ (0, c)).1 (some v) 3 ≠ 1 := Knot.stereoInv_apply_three_ne_one _
    have hg : DifferentiableAt ℝ (fun z : BlowupSpace t s => Knot.stereoProj (z.1 (some v)))
        (F.point Γ u₀ (0, c)) :=
      (((Compactification.contDiffOn_stereoProj.contDiffAt
        ((isOpen_ne_fun (EuclideanSpace.proj (3 : Fin 4)).continuous
          continuous_const).mem_nhds h3)).comp (F.point Γ u₀ (0, c))
        (((contDiff_apply ℝ Ambient (some v)).comp contDiff_fst).contDiffAt))).differentiableAt
          (by simp)
    have h := hg.hasFDerivAt.comp c hP.hasFDerivAt
    have he : (fun z : BlowupSpace t s => Knot.stereoProj (z.1 (some v))) ∘
        (fun c => F.point Γ u₀ (0, c)) = fun c => F.collapsed γ c v :=
      funext fun x => (Knot.stereoProj_stereoInv _).trans (F.position_config_zero Γ u₀ x v)
    rw [he] at h
    rw [h.fderiv, ContinuousLinearMap.comp_apply, ha, map_zero]
  -- the coordinates outside the screen stay
  have hbase : ∀ v, v ∉ F.moving → velocity γ c v a = 0 := by
    intro v hv
    rw [← (Convergence.hasFDerivAt_knotPosition (Γ.contDiff_curve u₀) c v).fderiv]
    refine Eq.trans ?_ (hplace v)
    by_cases hA : v ∈ F.A
    · obtain rfl : v = F.a := by_contra fun hne => hv ((F.mem_moving).2 ⟨hA, hne⟩)
      simp only [collapsed, if_pos F.a_mem]
      rfl
    · simp only [collapsed, if_neg hA]
      rfl
  have hleg : ∀ l, Sum.inr l ∉ F.moving → a.1 l = 0 := fun l hl => by
    simpa [velocity, Γ.immersion u₀ (c.1 l), γ] using hbase _ hl
  have hvert : ∀ i, Sum.inl i ∉ F.moving → a.2 i = 0 := fun i hi => by
    simpa [velocity] using hbase _ hi
  have hparam : fderiv ℝ F.baseParam c a = 0 := by
    rcases hF : F.a with i | l
    · rw [show F.baseParam = fun _ => 0 from funext fun c => by simp [baseParam, hF]]
      simp
    · have hl := F.anchor_not_moving
      rw [hF] at hl
      rw [show F.baseParam = fun c : Config t s => c.1 l from
        funext fun c => by simp [baseParam, hF]]
      rw [fderiv_param]
      exact hleg l hl
  -- the screen only grows
  set P := F.basePoint γ c
  set C := F.A.image some with hC
  have hne : ∃ i ∈ C, ∃ j ∈ C, F.sphereQuotient Γ u₀ (0, c) i ≠ F.sphereQuotient Γ u₀ (0, c) j := by
    obtain ⟨v, hv, w, hw, hvw⟩ := Finset.one_lt_card.1 F.two_le
    exact ⟨some v, Finset.mem_image_of_mem _ hv, some w, Finset.mem_image_of_mem _ hw,
      hmem.2 v hv w (Finset.mem_erase.2 ⟨Ne.symm hvw, hw⟩)⟩
  have hS : ∀ o, ContDiff ℝ ∞ fun c => F.sphereQuotient Γ u₀ (0, c) o := fun o =>
    (F.contDiff_sphereQuotient Γ u₀ o).comp (contDiff_const.prodMk contDiff_id)
  set σ : Config t s → ℝ := fun c => spread C fun o => F.sphereQuotient Γ u₀ (0, c) o
  set d : Fin t ⊕ Fin s → Config t s → Ambient := fun v c =>
    (F.point Γ u₀ (0, c)).2 C (some v) - (F.point Γ u₀ (0, c)).2 C (some F.a)
  have hd : ∀ c, ∀ v ∈ F.A, d v c = (σ c)⁻¹ • (F.sphereQuotient Γ u₀ (0, c) (some v) -
      F.sphereQuotient Γ u₀ (0, c) (some F.a)) := fun c v hv => by
    simp only [d, σ, point, C, subset_refl, if_true]
    exact direction_sub (Finset.mem_image_of_mem _ hv) (Finset.mem_image_of_mem _ F.a_mem)
  have hσ : 0 < σ c := spread_pos hne
  have hanchor : ∀ c, F.sphereQuotient Γ u₀ (0, c) (some F.a) = 0 := fun c => by
    rw [F.sphereQuotient_zero Γ u₀ c F.a_mem]
    simp [screen, F.anchor_not_moving]
  have hσd : DifferentiableAt ℝ σ c := by
    have h1 : DifferentiableAt ℝ
        (fun c => ∑ o ∈ C, ‖Compactification.centred C (fun o => F.sphereQuotient Γ u₀ (0, c) o) o‖ ^ 2)
        c := by
      refine DifferentiableAt.fun_sum fun o _ => DifferentiableAt.norm_sq ℝ ?_
      refine ((hS o).sub (ContDiff.const_smul _ (ContDiff.sum fun l _ => hS l))).differentiable
        (by simp) c
    exact h1.sqrt (by
      have := hσ
      simp only [σ, spread] at this
      exact (Real.sqrt_pos.1 this).ne')
  set κ := fderiv ℝ σ c a / σ c
  have hscreen : ∀ v ∈ F.A, fderiv ℝ (fun c => F.screen γ c v) c a = κ • F.screen γ c v := by
    intro v hv
    have hdv : DifferentiableAt ℝ (d v) c := by
      have hp : ∀ o, DifferentiableAt ℝ (fun c => (F.point Γ u₀ (0, c)).2 C o) c := fun o =>
        DifferentiableAt.comp (g := fun z : BlowupSpace t s => z.2 C o)
          (f := fun c => F.point Γ u₀ (0, c)) c (((((contDiff_apply ℝ Ambient o).comp
          (contDiff_apply ℝ (Option (Fin t ⊕ Fin s) → Ambient) C)).comp
            contDiff_snd).differentiable (n := ∞) (by simp)) (F.point Γ u₀ (0, c))) hP
      exact (hp _).sub (hp _)
    have hd0 : fderiv ℝ (d v) c a = 0 := by
      have hL : DifferentiableAt ℝ (fun z : BlowupSpace t s =>
          z.2 C (some v) - z.2 C (some F.a)) (F.point Γ u₀ (0, c)) :=
        ((((contDiff_apply ℝ Ambient (some v)).comp
          (contDiff_apply ℝ (Option (Fin t ⊕ Fin s) → Ambient) C)).comp contDiff_snd).sub
        (((contDiff_apply ℝ Ambient (some F.a)).comp
          (contDiff_apply ℝ (Option (Fin t ⊕ Fin s) → Ambient) C)).comp
            contDiff_snd)).differentiable (n := ∞) (by simp) _
      have hcomp : HasFDerivAt (d v) _ c := HasFDerivAt.comp (g := fun z : BlowupSpace t s =>
        z.2 C (some v) - z.2 C (some F.a)) (f := fun c => F.point Γ u₀ (0, c)) c hL.hasFDerivAt
          hP.hasFDerivAt
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ha, map_zero]
    have hev : (fun c => F.sphereQuotient Γ u₀ (0, c) (some v)) =ᶠ[𝓝 c] fun c => σ c • d v c := by
      filter_upwards [hσd.continuousAt.eventually_ne hσ.ne'] with c' hc'
      rw [hd c' v hv, smul_inv_smul₀ hc', hanchor, sub_zero]
    have hM : DifferentiableAt ℝ (fun c => sphereIncr (F.basePoint γ c, F.basePoint γ c)) c :=
      ((contDiff_sphereIncr.comp ((F.contDiff_basePoint Γ u₀).prodMk
        (F.contDiff_basePoint Γ u₀))).differentiable (n := ∞) (by simp)) c
    have hscr : DifferentiableAt ℝ (fun c => F.screen γ c v) c :=
      ((F.contDiff_screen Γ u₀ v).differentiable (n := ∞) (by simp)) c
    have h1 : fderiv ℝ (fun c => F.sphereQuotient Γ u₀ (0, c) (some v)) c a =
        sphereIncr (P, P) (fderiv ℝ (fun c => F.screen γ c v) c a) := by
      rw [funext fun c => F.sphereQuotient_zero Γ u₀ c hv, fderiv_clm_apply hM hscr]
      have hb : fderiv ℝ (fun c => sphereIncr (F.basePoint γ c, F.basePoint γ c)) c a = 0 := by
        have hbp : fderiv ℝ (F.basePoint γ) c a = 0 := by
          have := hplace F.a
          simpa [collapsed, F.a_mem] using this
        have hout : DifferentiableAt ℝ (fun x : Space => sphereIncr (x, x)) P :=
          (contDiff_sphereIncr.comp (contDiff_id.prodMk contDiff_id)).differentiable (n := ∞) (by simp) _
        have h := hout.hasFDerivAt.comp c
          (((F.contDiff_basePoint Γ u₀).differentiable (n := ∞) (by simp)) c).hasFDerivAt
        rw [show fderiv ℝ (fun c => sphereIncr (F.basePoint γ c, F.basePoint γ c)) c = _ from
          h.fderiv]
        rw [ContinuousLinearMap.comp_apply, hbp, map_zero]
      simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply, hb, _root_.zero_apply, add_zero]
      rfl
    have h2 : fderiv ℝ (fun c => σ c • d v c) c a =
        fderiv ℝ σ c a • d v c := by
      rw [fderiv_fun_smul hσd hdv]
      simp [hd0]
    have h3 : sphereIncr (P, P) (fderiv ℝ (fun c => F.screen γ c v) c a) =
        sphereIncr (P, P) (κ • F.screen γ c v) := by
      rw [← h1, hev.fderiv_eq, h2, hd c v hv, hanchor, sub_zero, map_smul, smul_smul,
        F.sphereQuotient_zero Γ u₀ c hv]
      rfl
    exact injective_sphereIncr_self P h3
  refine ⟨κ, Prod.ext (funext fun l => ?_) (funext fun i => ?_)⟩
  · by_cases h : Sum.inr l ∈ F.moving
    · have hv := hscreen _ ((F.mem_moving).1 h).1
      simp only [screen, if_pos h, Sum.elim_inr] at hv
      have hder : DifferentiableAt ℝ (fun c => deriv γ (F.baseParam c)) c :=
        (((contDiff_infty_iff_deriv.1 (Γ.contDiff_curve u₀)).2.comp
          F.contDiff_baseParam).differentiable (n := ∞) (by simp)) c
      have hder0 : fderiv ℝ (fun c => deriv γ (F.baseParam c)) c a = 0 := by
        have hout : DifferentiableAt ℝ (deriv γ) (F.baseParam c) :=
          ((contDiff_infty_iff_deriv.1 (Γ.contDiff_curve u₀)).2.differentiable (n := ∞) (by simp)) _
        rw [show fderiv ℝ (fun c => deriv γ (F.baseParam c)) c = _ from
          (hout.hasFDerivAt.comp c
            ((F.contDiff_baseParam.differentiable (n := ∞) (by simp)) c).hasFDerivAt).fderiv]
        simp [hparam]
      have hl : DifferentiableAt ℝ (fun c : Config t s => c.1 l) c :=
        (((contDiff_apply ℝ ℝ l).comp contDiff_fst).differentiable (n := ∞) (by simp)) c
      have hlin : fderiv ℝ (fun c : Config t s => c.1 l) c a = a.1 l := fderiv_param l c a
      rw [fderiv_fun_smul hl hder] at hv
      simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply, hder0,
        smul_zero, zero_add, hlin, smul_smul] at hv
      simpa [euler, scale, h] using smul_left_injective ℝ (Γ.immersion u₀ _) hv
    · simp [euler, scale, h, hleg l h]
  · by_cases h : Sum.inl i ∈ F.moving
    · have hv := hscreen _ ((F.mem_moving).1 h).1
      simp only [screen, if_pos h, Sum.elim_inl] at hv
      rw [fderiv_vertex] at hv
      simpa [euler, scale, h] using hv
    · simp [euler, scale, h, hvert i h]

end Face

end Jacobi.Invariance

import Canon.Lemmas.Links2.Proofs.SurfaceKnot.Member
import Canon.Lemmas.SurfaceKnot.Isolated
import Canon.SurfaceKnot.RosemanMove

/-!
# The sheets of a Roseman move to second order

At a Roseman move the moving projection of each sheet is a local model after changes of coordinates.
This file compares the first and second derivatives of a sheet and its velocity with those of its
model.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Published2.Links.SurfaceKnot

open _root_.SurfaceKnot (Atlas Family E2 E3 E4)

section Curves

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The first two derivatives of a map along a curve. -/
theorem hasDerivAt_comp_curve {f : E → F} {c c' : ℝ → E} {u : E} {s₀ : ℝ}
    (hf : ContDiffAt ℝ 2 f (c s₀)) (hc : ∀ᶠ s in 𝓝 s₀, HasDerivAt c (c' s) s)
    (hc' : HasDerivAt c' u s₀) :
    (∀ᶠ s in 𝓝 s₀, HasDerivAt (f ∘ c) (fderiv ℝ f (c s) (c' s)) s) ∧
      HasDerivAt (fun s => fderiv ℝ f (c s) (c' s))
        (fderiv ℝ (fderiv ℝ f) (c s₀) (c' s₀) (c' s₀) + fderiv ℝ f (c s₀) u) s₀ := by
  have hc0 := hc.self_of_nhds
  have h1 : ∀ᶠ x in 𝓝 (c s₀), DifferentiableAt ℝ f x :=
    (hf.eventually (by simp)).mono fun x hx => hx.differentiableAt (by norm_num)
  have h2 : DifferentiableAt ℝ (fderiv ℝ f) (c s₀) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  refine ⟨?_, (h2.hasFDerivAt.comp_hasDerivAt s₀ hc0).clm_apply hc'⟩
  filter_upwards [hc, hc0.continuousAt.eventually h1] with s hs hs'
  exact hs'.hasFDerivAt.comp_hasDerivAt s hs

/-- A curve has only one first and one second derivative. -/
theorem eq_of_hasDerivAt_curve {h k h' k' : ℝ → F} {a b : F} {s₀ : ℝ} (heq : h =ᶠ[𝓝 s₀] k)
    (hh : ∀ᶠ s in 𝓝 s₀, HasDerivAt h (h' s) s) (hh' : HasDerivAt h' a s₀)
    (hk : ∀ᶠ s in 𝓝 s₀, HasDerivAt k (k' s) s) (hk' : HasDerivAt k' b s₀) :
    h' s₀ = k' s₀ ∧ a = b := by
  have h1 : h' =ᶠ[𝓝 s₀] k' := by
    filter_upwards [hh, hk, heq.eventuallyEq_nhds] with s hs hs' hs''
    exact hs.unique (hs'.congr_of_eventuallyEq hs'')
  exact ⟨h1.eq_of_nhds, hh'.unique (hk'.congr_of_eventuallyEq h1)⟩

end Curves

variable {M : Type*} [TopologicalSpace M] {A : Atlas M} {e : Family A} {t : ℝ} {a : M}
  {φ : ℝ × E2 → M} {Φ : ℝ × E3 → E3} {m : ℝ → E2 → E3} {τ : ℝ → ℝ} {l q : E2 → E3} {v : E3}

/-- The coordinates of the points of a sheet. -/
theorem contDiffAt_chart_comp (hφa : φ (1 / 2, 0) = a)
    (hφ : ContMDiffAt (M' := Surface A) 𝓘(ℝ, ℝ × E2) (𝓡 2) ∞ φ (1 / 2, 0)) :
    ContDiffAt ℝ ∞ (fun sp => A.chart a (φ sp)) (1 / 2, 0) := by
  have h : ContMDiffAt (𝓡 2) 𝓘(ℝ, E2) ∞ (extChartAt (M := Surface A) (𝓡 2) a)
      (φ (1 / 2, 0) : Surface A) := by
    rw [hφa]
    exact contMDiffAt_extChartAt
  exact (ContMDiffAt.comp (1 / 2, 0) h hφ).contDiffAt

/-- The coordinates of the points of a sheet at the time of the event are a change of coordinates.
-/
theorem bijective_fderiv_chart_comp (hφa : φ (1 / 2, 0) = a)
    (hφ : ContMDiffAt (M' := Surface A) 𝓘(ℝ, ℝ × E2) (𝓡 2) ∞ φ (1 / 2, 0))
    (hb : Function.Bijective
      (mfderiv (M' := Surface A) (𝓡 2) (𝓡 2) (fun p => φ (1 / 2, p)) 0)) :
    Function.Bijective (fderiv ℝ (fun p : E2 => A.chart a (φ (1 / 2, p))) 0) := by
  subst hφa
  have hin : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ × E2) ∞ (fun p : E2 => ((1 / 2 : ℝ), p)) 0 :=
    (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt
  have h : MDifferentiableAt (M' := Surface A) (𝓡 2) (𝓡 2) (fun p : E2 => φ (1 / 2, p)) 0 :=
    (ContMDiffAt.comp (0 : E2) hφ hin).mdifferentiableAt (by simp)
  have h1 : mfderiv (M' := Surface A) (𝓡 2) (𝓡 2) (fun p : E2 => φ (1 / 2, p)) 0 =
      fderiv ℝ (fun p : E2 => A.chart (φ (1 / 2, 0)) (φ (1 / 2, p))) 0 := by
    refine h.mfderiv.trans ?_
    rw [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    rfl
  exact (congrArg (fun L : E2 →L[ℝ] E2 => Function.Bijective L) h1).mp hb

/-- The velocity of a sheet. -/
theorem exists_velocity_eq (hφa : φ (1 / 2, 0) = a)
    (hφ : ContMDiffAt (M' := Surface A) 𝓘(ℝ, ℝ × E2) (𝓡 2) ∞ φ (1 / 2, 0))
    (hΦ : ContDiffAt ℝ ∞ Φ (1 / 2, 0)) (hτ0 : τ (1 / 2) = 0) (hτ : ContDiffAt ℝ ∞ τ (1 / 2))
    (heq : ∀ᶠ sp in 𝓝 ((1 / 2 : ℝ), (0 : E2)),
      e.shadow (sp.1 + (t - 1 / 2)) (φ sp) = Φ (sp.1, m (τ sp.1) sp.2))
    (hv : ∀ r, m r 0 = r • v) :
    ∃ y, e.shadowVelocity t a + e.shadowDeriv t a y = fderiv ℝ Φ (1 / 2, 0) (1, 0) +
      deriv τ (1 / 2) • fderiv ℝ (fun z => Φ (1 / 2, z)) 0 v := by
  have hα : ContDiffAt ℝ ∞ (fun s : ℝ => A.chart a (φ (s, 0))) (1 / 2) :=
    (contDiffAt_chart_comp hφa hφ).comp (1 / 2 : ℝ) (f := fun s : ℝ => (s, (0 : E2)))
      (contDiffAt_id.prodMk contDiffAt_const)
  have hα' := (hα.differentiableAt (by simp)).hasDerivAt
  set y := deriv (fun s : ℝ => A.chart a (φ (s, 0))) (1 / 2) with hy
  refine ⟨y, ?_⟩
  have hx₀ : A.chart a a ∈ (A.chart a).target := (A.chart a).map_source (A.mem_source a)
  have hin : ContinuousAt (fun s : ℝ => (s, (0 : E2))) (1 / 2) := by fun_prop
  -- the projection of the moving point
  have h1 : HasDerivAt (fun s => e.shadow (s + (t - 1 / 2)) (φ (s, 0)))
      (fderiv ℝ (e.chartShadow a) (t, A.chart a a) (1, y)) (1 / 2) := by
    have hF : HasFDerivAt (e.chartShadow a) (fderiv ℝ (e.chartShadow a) (t, A.chart a a))
        ((1 / 2 : ℝ) + (t - 1 / 2), A.chart a (φ (1 / 2, 0))) := by
      rw [add_sub_cancel, hφa]
      exact (e.hasStrictFDerivAt_chartShadow (p := (t, A.chart a a)) hx₀).hasFDerivAt
    have h := hF.comp_hasDerivAt (1 / 2 : ℝ)
      (((hasDerivAt_id (1 / 2 : ℝ)).add_const (t - 1 / 2)).prodMk hα')
    refine h.congr_of_eventuallyEq ?_
    have hsrc : ∀ᶠ s : ℝ in 𝓝 (1 / 2), φ (s, 0) ∈ (A.chart a).source := by
      have hc : ContinuousAt (fun s : ℝ => φ (s, 0)) (1 / 2) :=
        ContinuousAt.comp (f := fun s : ℝ => (s, (0 : E2))) (x := 1 / 2) hφ.continuousAt hin
      exact hc.eventually ((A.chart a).open_source.mem_nhds (by
        simpa only [hφa] using A.mem_source a))
    refine hsrc.mono fun s hs => ?_
    simp [Family.chartShadow, Family.chartMap, Family.shadow, (A.chart a).left_inv hs]
  -- the model of the moving point
  have hΦ' : HasFDerivAt Φ (fderiv ℝ Φ (1 / 2, 0)) (1 / 2, 0) :=
    (hΦ.differentiableAt (by simp)).hasFDerivAt
  have h2 : HasDerivAt (fun s => Φ (s, m (τ s) 0))
      (fderiv ℝ Φ (1 / 2, 0) (1, deriv τ (1 / 2) • v)) (1 / 2) := by
    simp only [hv]
    have hΦ0 : HasFDerivAt Φ (fderiv ℝ Φ (1 / 2, 0)) (1 / 2, τ (1 / 2) • v) := by
      rwa [hτ0, zero_smul]
    exact hΦ0.comp_hasDerivAt (1 / 2 : ℝ) ((hasDerivAt_id (1 / 2 : ℝ)).prodMk
      ((hτ.differentiableAt (by simp)).hasDerivAt.smul_const v))
  have h3 := h1.unique (h2.congr_of_eventuallyEq (hin.eventually heq))
  have h4 : HasFDerivAt (fun z => Φ (1 / 2, z)) ((fderiv ℝ Φ (1 / 2, 0)).comp
      (ContinuousLinearMap.inr ℝ ℝ E3)) 0 :=
    HasFDerivAt.comp (0 : E3) hΦ'
      ((hasFDerivAt_const (1 / 2 : ℝ) (0 : E3)).prodMk (hasFDerivAt_id 0))
  rw [e.shadowVelocity_eq t (A.mem_source a), e.shadowDeriv_eq, h4.fderiv, ← map_smul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    ContinuousLinearMap.inr_apply, ← map_add, ← map_add]
  simpa using h3

/-- The first two derivatives of a sheet. -/
theorem exists_jet_eq (hφa : φ (1 / 2, 0) = a)
    (hφ : ContMDiffAt (M' := Surface A) 𝓘(ℝ, ℝ × E2) (𝓡 2) ∞ φ (1 / 2, 0))
    (hb : Function.Bijective (mfderiv (M' := Surface A) (𝓡 2) (𝓡 2) (fun p => φ (1 / 2, p)) 0))
    (hΦ : ContDiffAt ℝ ∞ Φ (1 / 2, 0)) (hτ0 : τ (1 / 2) = 0)
    (heq : ∀ᶠ sp in 𝓝 ((1 / 2 : ℝ), (0 : E2)),
      e.shadow (sp.1 + (t - 1 / 2)) (φ sp) = Φ (sp.1, m (τ sp.1) sp.2))
    (hm : ∀ w, ∃ k, ∀ r : ℝ, m 0 (r • w) = r • l w + r ^ 2 • q w + r ^ 3 • k) :
    ∃ T : E2 →L[ℝ] E2, Function.Bijective T ∧ ∀ w,
      e.shadowDeriv t a (T w) = fderiv ℝ (fun z => Φ (1 / 2, z)) 0 (l w) ∧
      ∃ u, e.shadowSecond t a (T w) + e.shadowDeriv t a u =
        fderiv ℝ (fderiv ℝ fun z => Φ (1 / 2, z)) 0 (l w) (l w) +
          fderiv ℝ (fun z => Φ (1 / 2, z)) 0 ((2 : ℝ) • q w) := by
  set β : E2 → E2 := fun p => A.chart a (φ (1 / 2, p)) with hβdef
  have hx₀ : A.chart a a ∈ (A.chart a).target := (A.chart a).map_source (A.mem_source a)
  have hin : ContinuousAt (fun p : E2 => ((1 / 2 : ℝ), p)) 0 := by fun_prop
  have hβ : ContDiffAt ℝ 2 β 0 :=
    ((contDiffAt_chart_comp hφa hφ).comp (0 : E2) (f := fun p : E2 => ((1 / 2 : ℝ), p))
      (contDiffAt_const.prodMk contDiffAt_id)).of_le (WithTop.coe_le_coe.2 le_top)
  have hβ0 : β 0 = A.chart a a := by simp only [hβdef, hφa]
  have hT : Function.Bijective (fderiv ℝ β 0) := bijective_fderiv_chart_comp hφa hφ hb
  set f := e.shadow t ∘ (A.chart a).symm with hf
  have hf2 : ContDiffAt ℝ 2 f (β 0) := by
    rw [hβ0]
    exact (e.contDiffAt_shadow_chart t a hx₀).of_le (WithTop.coe_le_coe.2 le_top)
  set Ψ := fun z : E3 => Φ (1 / 2, z) with hΨdef
  have hΨ : ContDiffAt ℝ 2 Ψ 0 :=
    (hΦ.comp (0 : E3) (f := fun z : E3 => ((1 / 2 : ℝ), z))
      (contDiffAt_const.prodMk contDiffAt_id)).of_le (WithTop.coe_le_coe.2 le_top)
  have heq' : ∀ᶠ p : E2 in 𝓝 0, f (β p) = Ψ (m 0 p) := by
    have hsrc : ∀ᶠ p : E2 in 𝓝 0, φ (1 / 2, p) ∈ (A.chart a).source := by
      have hc : ContinuousAt (fun p : E2 => φ (1 / 2, p)) 0 :=
        ContinuousAt.comp (f := fun p : E2 => ((1 / 2 : ℝ), p)) (x := 0) hφ.continuousAt hin
      exact hc.eventually ((A.chart a).open_source.mem_nhds (by
        simpa only [hφa] using A.mem_source a))
    filter_upwards [hsrc, hin.eventually heq] with p hp hp'
    simp only [hτ0, add_sub_cancel] at hp'
    rw [hf, Function.comp_apply, hβdef, (A.chart a).left_inv hp, hp']
  refine ⟨fderiv ℝ β 0, hT, fun w => ?_⟩
  obtain ⟨k, hk⟩ := hm w
  -- the curve in the coordinates of the sheet
  have hline : ContinuousAt (fun r : ℝ => r • w) 0 := by fun_prop
  have hd0 : ∀ᶠ r : ℝ in 𝓝 0, HasDerivAt (fun r : ℝ => r • w) w r :=
    Eventually.of_forall fun r => by simpa using (hasDerivAt_id r).smul_const w
  obtain ⟨c1, c2⟩ := hasDerivAt_comp_curve (f := β) (c := fun r : ℝ => r • w) (c' := fun _ => w)
    (u := 0) (s₀ := 0) (by simpa using hβ) hd0 (hasDerivAt_const 0 w)
  obtain ⟨d1, d2⟩ := hasDerivAt_comp_curve (f := f) (s₀ := 0) (by simpa using hf2) c1 c2
  -- the curve in the model
  have hm0 : m 0 0 = 0 := by simpa using hk 0
  have hd1 : ∀ᶠ r : ℝ in 𝓝 0, HasDerivAt (fun r : ℝ => m 0 (r • w))
      (l w + (2 * r) • q w + (3 * r ^ 2) • k) r := by
    refine Eventually.of_forall fun r => ?_
    simp only [hk]
    have h := (((hasDerivAt_id r).smul_const (l w)).add
      ((hasDerivAt_pow 2 r).smul_const (q w))).add ((hasDerivAt_pow 3 r).smul_const k)
    exact h.congr_deriv (by simp)
  have hd2 : HasDerivAt (fun r : ℝ => l w + (2 * r) • q w + (3 * r ^ 2) • k) ((2 : ℝ) • q w) 0 := by
    have h := ((((hasDerivAt_id (0 : ℝ)).const_mul 2).smul_const (q w)).const_add (l w)).add
      (((hasDerivAt_pow 2 (0 : ℝ)).const_mul 3).smul_const k)
    exact h.congr_deriv (by simp)
  obtain ⟨g1, g2⟩ := hasDerivAt_comp_curve (f := Ψ) (c := fun r : ℝ => m 0 (r • w)) (s₀ := 0)
    (by simpa [hm0] using hΨ) hd1 hd2
  have hev : f ∘ β ∘ (fun r : ℝ => r • w) =ᶠ[𝓝 0] Ψ ∘ fun r : ℝ => m 0 (r • w) :=
    (show Tendsto (fun r : ℝ => r • w) (𝓝 0) (𝓝 0) by simpa using hline.tendsto).eventually heq'
  obtain ⟨h1, h2⟩ := eq_of_hasDerivAt_curve hev d1 d2 g1 g2
  simp only [Function.comp_apply, zero_smul, hβ0, hm0, mul_zero, add_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, map_zero] at h1 h2
  refine ⟨h1, fderiv ℝ (fderiv ℝ β) 0 w w, ?_⟩
  rw [e.shadowSecond_eq]
  exact h2

end Published2.Links.SurfaceKnot

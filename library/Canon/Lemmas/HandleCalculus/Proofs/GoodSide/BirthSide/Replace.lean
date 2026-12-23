/-
Putting the model function on a tube.
-/
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.TubeDomain

/-!
# Putting the model function on a tube

A function which grows along the rays of a tube for `1 ≤ ‖w‖ ≤ 2` and is there at least
`‖w‖² - ρ²` is changed inside the tube of radius `2` into one which is the model on the unit tube
and whose only critical points in the tube are the two low ones on the core.

## Main results

* `HandleCalculus.exists_replaceTube`: the new function.
-/

noncomputable section

open Set Filter Function Metric Real
open scoped Manifold ContDiff Topology

namespace HandleCalculus

open Canon Cerf Bridge

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {m : ℕ} {T : Fin m → ℝ × ℂ → M} {f : M → ℝ}

/-- A function growing along the rays of a tube between the radii one and two is changed inside
the tube into one with the model on the unit tube and no new critical points but the low ones on
the core. -/
theorem exists_replaceTube (hT : IsTubes T) (l : Fin m) (ρ : ℝ)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hray : ∀ s w, 1 ≤ ‖w‖ → ‖w‖ ≤ 2 → 0 < fderiv ℝ (fun v => f (T l (s, v))) w w)
    (hle : ∀ s w, 1 ≤ ‖w‖ → ‖w‖ ≤ 2 → ‖w‖ ^ 2 - ρ ^ 2 ≤ f (T l (s, w))) :
    ∃ f' : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f' ∧
      (∀ s w, ‖w‖ ≤ 1 → f' (T l (s, w)) = tubeGerm ρ (s, w)) ∧
      (∀ x ∉ T l '' (univ ×ˢ closedBall (0 : ℂ) 2), f' =ᶠ[𝓝 x] f) ∧
      ∀ s w, ‖w‖ ≤ 2 → IsCriticalPoint (𝓡 3) f' (T l (s, w)) →
        w = 0 ∧ IsNondegenerateCriticalPoint (𝓡 3) f' (T l (s, w)) ∧
          IsLowCritical f' (T l (s, w)) := by
  classical
  set b : ℂ → ℝ := fun w => smoothTransition (2 - ‖w‖ ^ 2)
  set F : ℝ × ℂ → ℝ := fun p => (1 - b p.2) * f (T l p) + b p.2 * tubeGerm ρ p with hFdef
  have hwin := fun a : ℝ => injOn_windowMap (T := T) (l := l)
    (fun _ _ _ _ e => (hT.injective _ _ _ _ _ _ e).2) a
  have hper : ∀ (n : ℤ) (s : ℝ) (w : ℂ), F (s + n * (2 * π), w) = F (s, w) := fun n s w => by
    simp only [F, tubeGerm_add_int, apply_add_int (hT.periodic l)]
  have hFc : ContDiff ℝ ∞ (F ∘ tubeCoords) := by
    have h1 : ContDiff ℝ ∞ (f ∘ windowMap T l) :=
      contMDiff_iff_contDiff.1 (hf.comp (contMDiff_windowMap hT l))
    have h2 : ContDiff ℝ ∞ fun y : E3 => b (tubeCoords y).2 :=
      smoothTransition.contDiff.comp
        (contDiff_const.sub ((contDiff_norm_sq ℝ).comp tubeCoords.contDiff.snd))
    exact ((contDiff_const.sub h2).mul h1).add
      (h2.mul ((contDiff_tubeGerm ρ).comp tubeCoords.contDiff))
  set f' : M → ℝ := fun x => if h : ∃ p, T l p = x then F h.choose else f x
  have hval : ∀ p, f' (T l p) = F p := fun p => by
    have hex : ∃ q, T l q = T l p := ⟨p, rfl⟩
    simp only [f', dif_pos hex]
    obtain ⟨-, h2, n, hn⟩ := hT.injective l l hex.choose.1 p.1 hex.choose.2 p.2 hex.choose_spec
    rw [show hex.choose = (p.1 + n * (2 * π), p.2) from Prod.ext (by linarith) h2, hper]
  set K := T l '' (univ ×ˢ closedBall (0 : ℂ) 2)
  have hK : IsClosed K :=
    (isCompact_tube_image (hT.contMDiff l).continuous (hT.periodic l) 2).isClosed
  have hoff : ∀ x ∉ K, f' x = f x := fun x hx => by
    by_cases h : ∃ p, T l p = x
    · obtain ⟨p, rfl⟩ := h
      have hp : 2 < ‖p.2‖ := not_le.1 fun h =>
        hx ⟨p, ⟨trivial, mem_closedBall_zero_iff.2 h⟩, rfl⟩
      rw [hval]
      simp [F, b, smoothTransition.zero_of_nonpos (x := 2 - ‖p.2‖ ^ 2) (by nlinarith)]
    · simp only [f', dif_neg h]
  have hev : ∀ x ∉ K, f' =ᶠ[𝓝 x] f := fun x hx =>
    eventually_of_mem (hK.isOpen_compl.mem_nhds hx) hoff
  have hf' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f' := fun x => by
    by_cases hx : x ∈ K
    swap
    · exact hf.contMDiffAt.congr_of_eventuallyEq (hev x hx)
    obtain ⟨⟨s, w⟩, -, rfl⟩ := hx
    obtain ⟨ψ, hψ, hsrc, -, hψv, -⟩ := exists_chart_of_injOn (isOpen_periodWindow s)
      (contMDiff_windowMap hT l).contMDiffOn (hwin s)
      fun y _ => bijective_mfderiv_windowMap hT l y
    have hmem : T l (s, w) ∈ ψ.source := hsrc ▸ ⟨tubeCoords.symm (s, w),
      by simp [periodWindow, ← tubeCoords_fst, pi_pos], windowMap_symm_apply l s w⟩
    refine (hFc.contMDiff.contMDiffAt.comp (T l (s, w))
      (contMDiffAt_of_mem_maximalAtlas hψ hmem)).congr_of_eventuallyEq
      (eventually_of_mem (ψ.open_source.mem_nhds hmem) fun z hz => ?_)
    rw [hsrc] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    rw [Function.comp_apply, hψv y hy, Function.comp_apply]
    exact hval _
  have hgerm : ∀ s w, ‖w‖ ≤ 1 → f' (T l (s, w)) = tubeGerm ρ (s, w) := fun s w hw => by
    rw [hval]
    simp [F, b, smoothTransition.one_of_one_le (x := 2 - ‖w‖ ^ 2) (by nlinarith [norm_nonneg w])]
  refine ⟨f', hf', hgerm, hev, fun s w hw hc => ?_⟩
  rcases lt_or_ge ‖w‖ 1 with h1 | h1
  · refine isNondegenerate_isLow_of_tubeGerm hT hf' (ρ := ρ) (c := 0)
      (eventually_of_mem ((isOpen_lt continuous_snd.norm continuous_const).mem_nhds h1)
        fun p hp => ?_) hc
    rw [add_zero]
    exact hgerm p.1 p.2 hp.le
  -- between the radii one and two the new function grows along the rays
  exfalso
  set y : E3 := tubeCoords.symm (s, w)
  have h0 : fderiv ℝ (F ∘ tubeCoords) y = 0 := by
    have h := (isCriticalPoint_iff_of_param (isOpen_periodWindow s)
      (contMDiff_windowMap hT l).contMDiffOn (hwin s)
      (fun z _ => bijective_mfderiv_windowMap hT l z) hf'
      (show y ∈ periodWindow s by simp [periodWindow, y, ← tubeCoords_fst, pi_pos])).1
      (windowMap_symm_apply l s w ▸ hc)
    rwa [show f' ∘ windowMap T l = F ∘ tubeCoords from funext fun z => hval _] at h
  have hline : HasDerivAt (fun t : ℝ => F (s, w + t • w)) 0 0 := by
    have hl : HasDerivAt (fun t : ℝ => tubeCoords.symm (s, w + t • w))
        (tubeCoords.symm ((0 : ℝ), w)) 0 :=
      (tubeCoords.symm : ℝ × ℂ →L[ℝ] E3).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_const (0 : ℝ) s).prodMk
          (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add w))
    have h := (hFc.differentiable (by simp) y).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl
      (by simp [y])
    rw [h0] at h
    simpa using h.congr_of_eventuallyEq
      (Eventually.of_forall fun t => by simp [Function.comp_apply])
  set n := ‖w‖ ^ 2
  have hn : 1 ≤ n := one_le_pow₀ h1
  have hsq : ∀ t : ℝ, ‖w + t • w‖ ^ 2 = (1 + t) ^ 2 * n := fun t => by
    rw [show w + t • w = (1 + t) • w by module, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hq : HasDerivAt (fun t : ℝ => (1 + t) ^ 2 * n) (2 * n) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).mul_const n
  have hσ := ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    (2 - n)).hasDerivAt.comp_of_eq (0 : ℝ) (hq.const_sub 2) (by simp)
  have hfl : HasDerivAt (fun t : ℝ => f (T l (s, w + t • w)))
      (fderiv ℝ (fun v => f (T l (s, v))) w w) 0 := by
    have hd : DifferentiableAt ℝ (fun v => f (T l (s, v))) w :=
      (contMDiff_iff_contDiff.1 ((hf.comp (hT.contMDiff l)).comp
        ((contMDiff_const (c := s)).prodMk contMDiff_id))).differentiable (by simp) w
    exact hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add w) (by simp)
  have hd := ((hσ.const_sub 1).mul hfl).add (hσ.mul (hq.sub_const (ρ ^ 2)))
  have hev' : (fun t : ℝ => F (s, w + t • w)) =ᶠ[𝓝 0] fun t =>
      (1 - smoothTransition (2 - (1 + t) ^ 2 * n)) * f (T l (s, w + t • w)) +
        smoothTransition (2 - (1 + t) ^ 2 * n) * ((1 + t) ^ 2 * n - ρ ^ 2) := by
    filter_upwards [hq.continuousAt.eventually
      (eventually_gt_nhds (show 1 / 4 < (1 + (0 : ℝ)) ^ 2 * n by linarith))] with t ht
    simp only [F, b, tubeGerm_eq (p := (s, w + t • w)) (by rw [hsq]; exact ht.le), hsq]
  have h := (hd.congr_of_eventuallyEq hev').unique hline
  simp only [Function.comp_apply, add_zero, one_pow, one_mul, zero_smul] at h
  set σ := smoothTransition (2 - n)
  set D := deriv smoothTransition (2 - n)
  set P := fderiv ℝ (fun v => f (T l (s, v))) w w
  have hP : 0 < P := hray s w h1 hw
  have hD : 0 ≤ D := smoothTransition.monotone.deriv_nonneg
  have hfw : n - ρ ^ 2 ≤ f (T l (s, w)) := hle s w h1 hw
  have hpos : 0 < (1 - σ) * P + σ * (2 * n) :=
    convex_Ioi (0 : ℝ) (mem_Ioi.2 hP) (mem_Ioi.2 (by linarith : 0 < 2 * n))
      (sub_nonneg.2 (smoothTransition.le_one _)) (smoothTransition.nonneg _) (sub_add_cancel 1 σ)
  nlinarith [mul_nonneg (mul_nonneg hD (show 0 ≤ 2 * n by linarith)) (sub_nonneg.2 hfw)]

end HandleCalculus

end

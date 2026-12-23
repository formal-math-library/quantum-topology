/-
Maps of the product of a surface and a circle whose phase is moved.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CircleProduct
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.HoleLists
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.QuickPhase

/-!
# Moving the phase of a hole

On the product of a surface and a circle let a map to the circle be the product of one of the
surface and one of the circle.  When the phase of the second is moved, the hole along the fibre can
be replaced by that of the new map.

## Main results

* `FurtherProofs.PropertyP.IsCircleProduct.exists_map`: maps with a given phase.
* `FurtherProofs.PropertyP.IsCircleProduct.replacesHoles_of_isPhaseMove`: the phase is moved.
-/

open scoped Manifold ContDiff
open Set Manifold Real

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {S : Type}
  [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {J : S × ℝ → N} {g : S → ℂ}
  {θ θ' : ℝ → ℝ} {d : ℤ}

/-- A map has no critical point where its phase or the map of the surface has none. -/
private theorem mfderiv_ne_zero_of_phase {s : S} {t : ℝ}
    (hJ : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) J (s, t)) {E : N → ℂ} (hE : IsCircleMap E)
    (hθ : DifferentiableAt ℝ θ t)
    (h : ∀ s t, E (J (s, t)) = g s * Complex.exp (θ t * Complex.I))
    (h0 : deriv θ t ≠ 0 ∨ mfderiv (𝓡 2) 𝓘(ℝ, ℂ) g s ≠ 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E (J (s, t)) ≠ 0 := by
  intro h'
  have h1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℂ) E (J (s, t)) 0 :=
    h' ▸ (hE.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
  rcases h0 with h0 | h0
  · have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t : ℝ => J (s, t)) t :=
      MDifferentiableAt.comp t hJ (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    have h3 : HasFDerivAt (fun t : ℝ => g s * Complex.exp (θ t * Complex.I)) (0 : ℝ →L[ℝ] ℂ) t := by
      have := HasMFDerivAt.comp (f := fun t : ℝ => J (s, t)) t h1 h2.hasMFDerivAt
      rw [show E ∘ (fun t : ℝ => J (s, t)) = _ from funext (h s)] at this
      exact this.hasFDerivAt.congr_fderiv (ContinuousLinearMap.zero_comp _)
    have h4 := (hθ.hasDerivAt.ofReal_comp.mul_const Complex.I).cexp.const_mul (g s)
    have h5 := h4.unique (h3.hasDerivAt.congr_deriv (zero_apply _))
    have h6 : g s ≠ 0 := fun h6 => by simpa [h, h6] using hE.norm_eq_one (J (s, t))
    simp only [mul_eq_zero, h6, Complex.exp_ne_zero, Complex.I_ne_zero, Complex.ofReal_eq_zero, h0,
      or_self] at h5
  · have h2 : MDifferentiableAt (𝓡 2) (𝓡 3) (fun s => J (s, t)) s :=
      MDifferentiableAt.comp s hJ (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
    let L := ContinuousLinearMap.mul ℝ ℂ (Complex.exp (-(θ t * Complex.I)))
    have h3 := HasMFDerivAt.comp s L.hasFDerivAt.hasMFDerivAt
      (HasMFDerivAt.comp (f := fun s => J (s, t)) s h1 h2.hasMFDerivAt)
    have h4 : L ∘ E ∘ (fun s => J (s, t)) = g := funext fun s => by
      simp only [L, Function.comp_apply, ContinuousLinearMap.mul_apply', h]
      rw [mul_left_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    rw [h4] at h3
    exact h0 (h3.mfderiv.trans (ContinuousLinearMap.ext fun v => map_zero L))

namespace IsCircleProduct

/-- **There is a map to the circle with a given phase.** -/
theorem exists_map (hJ : IsCircleProduct J) (hgs : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ g)
    (hg1 : ∀ s, ‖g s‖ = 1) (hθ : ContDiff ℝ ∞ θ) (hd : ∀ t, θ (t + 2 * π) = θ t + d * (2 * π)) :
    ∃ E : N → ℂ, IsCircleMap E ∧ ∀ s t, E (J (s, t)) = g s * Complex.exp (θ t * Complex.I) := by
  obtain ⟨E, hE, h⟩ := hJ.exists_comp_eq (I := 𝓘(ℝ, ℂ))
    (F := fun p => g p.1 * Complex.exp (θ p.2 * Complex.I))
    (contMDiffOn_univ.1 (contMDiffOn_complex_mul (hgs.comp contMDiff_fst).contMDiffOn
      (((Complex.ofRealCLM.contDiff.comp hθ).mul contDiff_const).cexp.contMDiff.comp
        contMDiff_snd).contMDiffOn)) fun s t => by
    rw [hd]
    push_cast
    rw [add_mul, Complex.exp_add, mul_assoc (d : ℂ), Complex.exp_int_mul_two_pi_mul_I, mul_one]
  refine ⟨E, ⟨hE, fun y => ?_⟩, fun s t => h (s, t)⟩
  obtain ⟨p, rfl⟩ := hJ.surjective y
  rw [h, norm_mul, hg1, Complex.norm_exp_ofReal_mul_I, one_mul]

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {n : Counting} {a b : N → ℂ}
  {l l' : List (N → ℂ)}

/-- **The phase of one of the maps is moved.** -/
theorem replacesHoles_of_isPhaseMove (hn : IsInvariant n) (hJ : IsCircleProduct J)
    (hgs : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ g) (hg1 : ∀ s, ‖g s‖ = 1)
    (hg : ∀ s, g s ≠ 1 → mfderiv (𝓡 2) 𝓘(ℝ, ℂ) g s ≠ 0) (hθ : ContDiff ℝ ∞ θ)
    (hθ' : ContDiff ℝ ∞ θ') (hd : ∀ t, θ (t + 2 * π) = θ t + d * (2 * π))
    (hd' : ∀ t, θ' (t + 2 * π) = θ' t + d * (2 * π)) (h : IsPhaseMove θ θ') {E E' : N → ℂ}
    (hE : ∀ s t, E (J (s, t)) = g s * Complex.exp (θ t * Complex.I))
    (hE' : ∀ s t, E' (J (s, t)) = g s * Complex.exp (θ' t * Complex.I)) :
    ReplacesHoles n a b (l ++ E :: l') (l ++ E' :: l') ∧
      ReplacesHoles n a b (l ++ E' :: l') (l ++ E :: l') := by
  obtain ⟨φ, hφ, hφJ⟩ := hJ.exists_comp_eq (I := 𝓘(ℝ, ℝ)) (F := fun p => θ' p.2 - θ p.2)
    ((hθ'.sub hθ).contMDiff.comp contMDiff_snd) fun s t => by rw [hd, hd', add_sub_add_right_eq_sub]
  have h1 (u : ℝ) (s : S) (t : ℝ) :
      E (J (s, t)) * Complex.exp ((u * φ (J (s, t)) : ℝ) * Complex.I) =
        g s * Complex.exp ((θ t + u * (θ' t - θ t) : ℝ) * Complex.I) := by
    rw [hφJ, hE, mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
  refine replacesHoles_of_path hn hφ (fun y => ?_) fun u hu y hy => ?_
  · obtain ⟨⟨s, t⟩, rfl⟩ := hJ.surjective y
    have h2 := h1 1 s t
    rw [one_mul, one_mul, add_sub_cancel] at h2
    rw [h2, hE']
  set ψ : ℝ → ℝ := fun t => θ t + u * (θ' t - θ t)
  obtain ⟨F, hF, hFJ⟩ := hJ.exists_map hgs hg1 (θ := ψ) (d := d)
    (hθ.add (contDiff_const.mul (hθ'.sub hθ))) fun t => by simp only [ψ, hd, hd']; ring
  have h2 : F = fun y => E y * Complex.exp ((u * φ y : ℝ) * Complex.I) := funext fun y => by
    obtain ⟨⟨s, t⟩, rfl⟩ := hJ.surjective y
    rw [hFJ, h1]
  obtain ⟨⟨s, t⟩, rfl⟩ := hJ.surjective y
  rw [h1] at hy
  have k1 := (hθ.differentiable (by simp) t).hasDerivAt
  have k2 : HasDerivAt ψ (deriv θ t + u * (deriv θ' t - deriv θ t)) t :=
    k1.fun_add (((hθ'.differentiable (by simp) t).hasDerivAt.fun_sub k1).const_mul u)
  rw [← h2]
  refine mfderiv_ne_zero_of_phase ((hJ.isLocalDiffeomorph (s, t)).mdifferentiableAt (by simp)) hF
    k2.differentiableAt hFJ ?_
  rw [k2.deriv]
  rcases h t with h3 | ⟨m, h3, h4⟩
  · refine .inl fun h5 => ?_
    have h6 := (convex_Ioi (0 : ℝ)) (mul_self_pos.2 (left_ne_zero_of_mul h3.ne')) h3
      (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel 1 u)
    refine h6.out.ne' ?_
    simp only [smul_eq_mul]
    linear_combination deriv θ t * h5
  · refine .inr (hg s fun h5 => ?_)
    rw [h5, one_mul] at hy
    obtain ⟨l, hl⟩ := Complex.exp_eq_one_iff.1 hy
    have h6 : ψ t = l * (2 * π) := by simpa using congrArg Complex.im hl
    have h7 : ψ t ∈ Ioo (m * (2 * π)) ((m + 1) * (2 * π)) := by
      have := (convex_Ioo _ _) h3 h4 (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel 1 u)
      convert this using 1
      simp only [ψ, smul_eq_mul]
      ring
    rw [h6, mem_Ioo, mul_lt_mul_iff_left₀ two_pi_pos, mul_lt_mul_iff_left₀ two_pi_pos] at h7
    norm_cast at h7
    omega

end IsCircleProduct

end FurtherProofs.PropertyP

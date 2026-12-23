import Canon.Lemmas.Links2.Analysis.CriticalCurve
import Canon.Lemmas.Links2.Analysis.CubeCoordinate
import Canon.Lemmas.Links2.Analysis.MorseFamily
import Canon.Lemmas.Links2.Morse.ThirdDerivative

/-!
# Critical points with a Hessian of corank one

Where the Hessian of a function has a kernel of dimension one, along which the third derivative does
not vanish, the function is in smooth coordinates a constant plus a cube and a quadratic form.
-/

open Filter Set Topology
open scoped ContDiff

namespace Published2.Morse

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The second derivative along a curve through a critical point. -/
theorem iteratedDeriv_two_comp {g : W → ℝ} {c : ℝ → W} (hg : ContDiff ℝ ∞ g) (hc : ContDiff ℝ ∞ c)
    (h : fderiv ℝ g (c 0) = 0) :
    iteratedDeriv 2 (g ∘ c) 0 = fderiv ℝ (fderiv ℝ g) (c 0) (deriv c 0) (deriv c 0) := by
  have h1 (r : ℝ) : HasDerivAt (g ∘ c) (fderiv ℝ g (c r) (deriv c r)) r :=
    (hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r
      (hc.differentiable (by simp) r).hasDerivAt
  have h2 : HasDerivAt (fun r => fderiv ℝ g (c r)) (fderiv ℝ (fderiv ℝ g) (c 0) (deriv c 0)) 0 :=
    ((hg.fderiv_right (m := ∞) (by simp)).differentiable
      (by simp) _).hasFDerivAt.comp_hasDerivAt 0 (hc.differentiable (by simp) 0).hasDerivAt
  have h3 : HasDerivAt (deriv c) (deriv (deriv c) 0) 0 :=
    ((contDiffAt_deriv (m := ∞) hc.contDiffAt (by simp)).differentiableAt
      (by simp)).hasDerivAt
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun r => (h1 r).deriv]
  refine (h2.clm_apply h3).deriv.trans ?_
  simp [h]

variable [FiniteDimensional ℝ W]

/-- A non-degenerate bilinear form as an isomorphism with the dual space. -/
theorem exists_equiv_of_injective {B : W →L[ℝ] W →L[ℝ] ℝ} (h : ∀ u, B u = 0 → u = 0) :
    ∃ Q : W ≃L[ℝ] (W →L[ℝ] ℝ), (Q : W →L[ℝ] W →L[ℝ] ℝ) = B := by
  have h1 : Module.finrank ℝ W = Module.finrank ℝ (W →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap : (W →ₗ[ℝ] ℝ) ≃ₗ[ℝ] W →L[ℝ] ℝ).finrank_eq]
    exact Subspace.dual_finrank_eq.symm
  exact ⟨(LinearMap.linearEquivOfInjective B.toLinearMap
    ((injective_iff_map_eq_zero _).2 h) h1).toContinuousLinearEquiv, rfl⟩

/-- **The normal form at a critical point with a Hessian of corank one.**  The direction of the line
lies in the kernel of the Hessian of `F`, which is non-degenerate on `W`, and the third derivative
along the line is not zero.  Then `F` is, in smooth coordinates centred at the origin, a constant
plus the cube of the first coordinate and the quadratic form of half the Hessian on `W` in the
others. -/
theorem exists_cubic_chart {F : ℝ × W → ℝ} (hF : ContDiff ℝ ∞ F) (h0 : fderiv ℝ F 0 = 0)
    (h1 : fderiv ℝ (fderiv ℝ F) 0 (1, 0) = 0)
    (h2 : ∀ u : W, (∀ w : W, fderiv ℝ (fderiv ℝ F) 0 (0, u) (0, w) = 0) → u = 0)
    (h3 : iteratedDeriv 3 (fun t => F (t, 0)) 0 ≠ 0) :
    ∃ φ : OpenPartialHomeomorph (ℝ × W) (ℝ × W), 0 ∈ φ.source ∧ φ 0 = 0 ∧
      ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧ ∀ x ∈ φ.source,
        F x = F 0 + (φ x).1 ^ 3 +
          1 / 2 * fderiv ℝ (fderiv ℝ F) 0 (0, (φ x).2) (0, (φ x).2) := by
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  -- the Hessian on `W`
  set B : W →L[ℝ] W →L[ℝ] ℝ := ((ContinuousLinearMap.compL ℝ W (ℝ × W) ℝ).flip
    (ContinuousLinearMap.inr ℝ ℝ W)).comp
      ((fderiv ℝ (fderiv ℝ F) 0).comp (ContinuousLinearMap.inr ℝ ℝ W)) with hB
  have hBa (u w : W) : B u w = fderiv ℝ (fderiv ℝ F) 0 (0, u) (0, w) := rfl
  obtain ⟨Q, hQ⟩ := exists_equiv_of_injective (B := B) fun u hu =>
    h2 u fun w => DFunLike.congr_fun hu w
  obtain ⟨P, hP⟩ := exists_equiv_of_injective (B := (1 / 2 : ℝ) • B) fun u hu =>
    h2 u fun w => by simpa [hBa] using DFunLike.congr_fun hu w
  obtain ⟨c, hc, hc0, hc1, hcrit⟩ := exists_critical_curve hF h0 (fun w => by rw [h1]; rfl)
    (Q := Q) fun u w => DFunLike.congr_fun (DFunLike.congr_fun hQ u) w
  -- the family centred at its critical points
  set G : ℝ → W → ℝ := fun t w => F (t, c t + w) with hG
  have hGs : ContDiff ℝ ∞ fun p : ℝ × W => G p.1 p.2 :=
    hF.comp (contDiff_fst.prodMk ((hc.comp contDiff_fst).add contDiff_snd))
  have hGc : ∀ᶠ t in 𝓝 (0 : ℝ), fderiv ℝ (G t) 0 = 0 := hcrit.mono fun t ht => by
    rw [hG, fderiv_comp_add_left (f := fun w => F (t, w)), add_zero, ht]
  have hGP : (P : W →L[ℝ] W →L[ℝ] ℝ) = (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (G 0)) 0 := by
    have h4 : fderiv ℝ (G 0) = fun w =>
        (fderiv ℝ F (0, w)).comp (ContinuousLinearMap.inr ℝ ℝ W) := by
      simp only [hG, hc0, zero_add]
      exact funext fun w => fderiv_member hF (0, w)
    have h5 : HasFDerivAt (fun w => fderiv ℝ F (0, w))
        ((fderiv ℝ (fderiv ℝ F) 0).comp (ContinuousLinearMap.inr ℝ ℝ W)) (0 : W) :=
      ((hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp) _).hasFDerivAt.comp (0 : W)
        (hasFDerivAt_prodMk_right 0 0)
    rw [hP, h4, (h5.clm_comp (hasFDerivAt_const _ _)).fderiv]
    congr 1
    ext u w
    simp [hBa]
  obtain ⟨U, Y, hU, h0U, hY, hY0, hY1, hYG⟩ := exists_family_coordinates hGs hGc hGP
  -- the function on the curve of critical points
  have hγ : ContDiff ℝ ∞ fun t : ℝ => (t, c t) := contDiff_id.prodMk hc
  have hγ' : HasDerivAt (fun t : ℝ => (t, c t)) (1, 0) 0 := by
    have h4 := (hc.differentiable (by simp) 0).hasDerivAt
    rw [hc1] at h4
    exact (hasDerivAt_id 0).prodMk h4
  have h0' : ((0, c 0) : ℝ × W) = 0 := by rw [hc0]; rfl
  have h4 : fderiv ℝ F (0, c 0) = 0 := by rw [h0', h0]
  have h5 : fderiv ℝ (fderiv ℝ F) (0, c 0) (1, 0) = 0 := by rw [h0', h1]
  obtain ⟨V, τ, a, hV, h0V, hτ, hτ0, ha, hτ', hτg⟩ := exists_cube_coordinate (hF.comp hγ)
    (((hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hγ').deriv.trans (by simp [h4]))
    (by rw [iteratedDeriv_two_comp hF hγ h4, hγ'.deriv, h5]; rfl)
    (by
      have h6 : HasDerivAt (fun t : ℝ => ((t, 0) : ℝ × W)) (1, 0) 0 :=
        (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 0)
      rw [iteratedDeriv_three_comp_congr (g := F) (d := fun t : ℝ => ((t, 0) : ℝ × W))
        (hF.contDiffAt.of_le (by norm_cast)) (hγ.contDiffAt.of_le (by norm_cast))
        (contDiff_id.prodMk contDiff_const).contDiffAt h0' (hγ'.deriv.trans h6.deriv.symm) h4
        (by rw [hγ'.deriv, h5])]
      exact h3)
  -- the coordinates
  set O : Set (ℝ × W) := Prod.fst ⁻¹' V ∩ (fun p => (p.1, p.2 - c p.1)) ⁻¹' U with hO
  have hs : ContDiff ℝ ∞ fun p : ℝ × W => (p.1, p.2 - c p.1) :=
    contDiff_fst.prodMk (contDiff_snd.sub (hc.comp contDiff_fst))
  have hOo : IsOpen O := (hV.preimage continuous_fst).inter (hU.preimage hs.continuous)
  have h0O : (0 : ℝ × W) ∈ O := ⟨h0V, by simpa [hc0] using h0U⟩
  have hd : HasFDerivAt (fun p : ℝ × W => (τ p.1, Y (p.1, p.2 - c p.1)))
      ((ContinuousLinearEquiv.smulLeft (M₁ := ℝ) (Units.mk0 a ha)).prodCongr
        (ContinuousLinearEquiv.refl ℝ W) : ℝ × W →L[ℝ] ℝ × W) 0 := by
    have h6 : HasFDerivAt (fun p : ℝ × W => (p.1, p.2 - c p.1))
        (ContinuousLinearMap.id ℝ (ℝ × W)) 0 := by
      have h7 := (hc.differentiable (by simp) 0).hasDerivAt.hasFDerivAt.comp (0 : ℝ × W)
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := W))
      rw [hc1] at h7
      refine (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.sub h7)).congr_fderiv ?_
      ext <;> simp
    have h7 : HasFDerivAt Y (ContinuousLinearMap.snd ℝ ℝ W)
        ((0 : ℝ × W).1, (0 : ℝ × W).2 - c 0) := by
      simpa [hc0] using hY1
    have h8 := hτ'.hasFDerivAt.comp (0 : ℝ × W) (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := W))
    refine (h8.prodMk (h7.comp (0 : ℝ × W) h6)).congr_fderiv ?_
    ext <;> simp
  obtain ⟨φ, h0φ, hφO, hφ, hφs, hφt⟩ := MorseLemma.exists_openPartialHomeomorph hOo h0O
    (Φ := fun p : ℝ × W => (τ p.1, Y (p.1, p.2 - c p.1)))
    ((hτ.comp contDiffOn_fst fun p hp => hp.1).prodMk (hY.comp hs.contDiffOn fun p hp => hp.2)) hd
  refine ⟨φ, h0φ, ?_, hφs, hφt, fun p hp => ?_⟩
  · rw [hφ]
    simp [hτ0, hc0, hY0]
  · obtain ⟨h6, h7⟩ := hφO hp
    have h8 := hYG _ h7
    have h9 := hτg _ h6
    have h10 (y : W) : P y y = 1 / 2 * fderiv ℝ (fderiv ℝ F) 0 (0, y) (0, y) :=
      DFunLike.congr_fun (DFunLike.congr_fun hP y) y
    simp only [hG, add_sub_cancel, add_zero, Function.comp_apply, h10, h0'] at h8 h9
    rw [hφ, h8, h9]

end Published2.Morse

/-
The sign of the Jacobian of polar points in positive charts of the sphere.
-/
import Canon.Lemmas.FloerLinks.Ball.CoordChange.PolarChart
import Canon.Lemmas.Lasagna.GlTwo.Reading.Transfer

/-!
# Jacobians through polar points

Space before height, the polar point of a positive chart of the sphere reverses the orientation of
four-space, whatever the chart.  So a map of space-time that is, through two such charts, a map of
four-space of positive Jacobian multiplies determinants of frames by a positive number.

## Main results

* `FloerLinks.Ball.det_fderiv_polarPoint_neg`: the sign.
* `FloerLinks.Ball.exists_pos_frameDet_eq`: frames under a map read through polar points.
-/

open FoamCat Set Function Metric Filter Module Lasagna.GlTwo
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerLinks.Ball

/-- Euclidean four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of four-space. -/
private abbrev S₃ : Type := sphere (0 : E₄) 1

attribute [local instance] fact_finrank_four

variable {q q₀ : S₃} {τ τ₀ : R3 → S₃}

/-- The polar point of a positive chart, space before height, reverses orientation. -/
theorem det_fderiv_polarPoint_neg (hτ : IsSphereChart q τ) {w : R3 × ℝ} (ht : -1 < w.2) :
    LinearMap.det ((fderiv ℝ (fun z : R3 × ℝ => polarPoint τ (z.2, z.1)) w).comp
      (spaceTime : E₄ →L[ℝ] R3 × ℝ) : E₄ →ₗ[ℝ] E₄) < 0 := by
  set T : R3 → E₄ := fun x => (τ x : E₄)
  set r : ℝ := 1 / 2 + 1 / 2 * w.2
  have hr : 0 < r := by simp only [r]; linarith
  have hTd : DifferentiableAt ℝ T w.1 :=
    ((contMDiff_coe_sphere.comp hτ.1).contDiff.differentiable (by simp)) w.1
  set e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  -- the positive frame of the sphere
  have hpos : 0 < e.det (Fin.cons (τ w.1 : E₄) fun j =>
      fderiv ℝ T w.1 (EuclideanSpace.single j 1)) := by
    have happ : ∀ (n : ℕ) [Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1)]
        (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
        (v : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))) → TangentSpace (𝓡 n) x),
        Manifold.sphereForm n x v = (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det
          (Fin.cons (x : EuclideanSpace ℝ (Fin (n + 1))) fun j : Fin n =>
            (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
              (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
                EuclideanSpace ℝ (Fin (n + 1))) x
              (v (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm j)) :
              EuclideanSpace ℝ (Fin (n + 1)))) := fun _ _ _ _ => rfl
    obtain ⟨A, hA, hAo⟩ := hτ.2.2.2 w.1
    let b₀ : Basis (Fin (finrank ℝ R3)) ℝ R3 :=
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
    let A₀ : R3 ≃ₗ[ℝ] R3 := A
    let c : Basis (Fin (finrank ℝ R3)) ℝ R3 := (b₀.map A₀).reindex (finCongr A₀.finrank_eq)
    let F : R3 [⋀^Fin (finrank ℝ R3)]→ₗ[ℝ] ℝ := Manifold.sphereForm 3 (τ w.1)
    have hF : F ≠ 0 := Manifold.sphereForm_ne_zero 3 (τ w.1)
    have hb : b₀.orientation = (Manifold.Orientation.euclidean 3).toFun w.1 := by
      show (Basis.reindex (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis _).orientation = _
      rw [Basis.orientation_reindex]
      rfl
    have hco : ((b₀.map A₀).reindex (finCongr A₀.finrank_eq)).orientation =
        _root_.Orientation.reindex ℝ R3 (finCongr A₀.finrank_eq)
          (_root_.Orientation.map (Fin (finrank ℝ R3)) A₀ b₀.orientation) := by
      rw [Basis.orientation_reindex, Basis.orientation_map]
    have ho : c.orientation = rayOfNeZero ℝ F hF :=
      hco.trans ((congrArg (fun o : _root_.Orientation ℝ R3 (Fin (finrank ℝ R3)) =>
        _root_.Orientation.reindex ℝ R3 (finCongr A₀.finrank_eq)
          (_root_.Orientation.map (Fin (finrank ℝ R3)) A₀ o)) hb).trans hAo)
    obtain ⟨r₁, r₂, h₁, h₂, h⟩ :=
      ((ray_eq_iff c.det_ne_zero hF).1 ho).exists_pos c.det_ne_zero hF
    have hc : r₁ * c.det ⇑c = r₂ * F ⇑c := DFunLike.congr_fun h ⇑c
    rw [Basis.det_self, mul_one] at hc
    have hFc : 0 < F ⇑c := (mul_pos_iff_of_pos_left h₂).1 (by rw [← hc]; exact h₁)
    -- the chain rule, read in four-space
    let D : R3 →L[ℝ] E₄ := mfderiv (𝓡 3) 𝓘(ℝ, E₄) (Subtype.val : S₃ → E₄) (τ w.1)
    let B : R3 →L[ℝ] R3 := mfderiv (𝓡 3) (𝓡 3) τ w.1
    have hv : ContMDiff (𝓡 3) 𝓘(ℝ, E₄) ∞ (Subtype.val : S₃ → E₄) := contMDiff_coe_sphere
    have hvd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E₄) (Subtype.val : S₃ → E₄) (τ w.1) :=
      (hv (τ w.1)).mdifferentiableAt (by simp)
    have hτd : MDifferentiableAt (𝓡 3) (𝓡 3) τ w.1 := (hτ.1 w.1).mdifferentiableAt (by simp)
    have hch := mfderiv_comp w.1 hvd hτd
    have hT : mfderiv (𝓡 3) 𝓘(ℝ, E₄) T w.1 = fderiv ℝ T w.1 := mfderiv_eq_fderiv
    have hDB : fderiv ℝ T w.1 = D.comp B := hT.symm.trans hch
    have hcol : ∀ j : Fin 3, fderiv ℝ T w.1 (EuclideanSpace.single j 1) =
        D (c (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm j)) := by
      intro j
      have hcj : c (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm j) =
          A₀ (EuclideanSpace.single j 1) := by
        show (b₀.map A₀).reindex (finCongr A₀.finrank_eq) _ = _
        rw [Basis.reindex_apply, Basis.map_apply]
        refine congrArg A₀ ?_
        show (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm) _ = _
        rw [Basis.reindex_apply]
        simp
      have hBA : B (EuclideanSpace.single j 1) = A₀ (EuclideanSpace.single j 1) :=
        (hA (EuclideanSpace.single j 1)).symm
      rw [hcj, ← hBA, hDB]
      rfl
    rw [funext hcol]
    exact lt_of_lt_of_eq hFc (@happ 3 ⟨finrank_euclideanSpace_fin⟩ (τ w.1) ⇑c)
  -- the four columns
  have hd : ∀ v : R3 × ℝ, fderiv ℝ (fun z : R3 × ℝ => polarPoint τ (z.2, z.1)) w v =
      (1 / 2 * v.2) • T w.1 + r • fderiv ℝ T w.1 v.1 := by
    intro v
    have h1 : HasFDerivAt (fun z : R3 × ℝ => 1 / 2 + 1 / 2 * z.2)
        ((1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ R3 ℝ) w :=
      ((hasFDerivAt_snd (p := w)).const_mul (1 / 2 : ℝ)).const_add _
    have h2 : HasFDerivAt (fun z : R3 × ℝ => polarPoint τ (z.2, z.1)) _ w :=
      h1.smul (hTd.hasFDerivAt.comp w (hasFDerivAt_fst (p := w)))
    rw [h2.fderiv]
    simp [r, T, add_comm]
  set L : E₄ →ₗ[ℝ] E₄ := ((fderiv ℝ (fun z : R3 × ℝ => polarPoint τ (z.2, z.1)) w).comp
      (spaceTime : E₄ →L[ℝ] R3 × ℝ) : E₄ →ₗ[ℝ] E₄)
  set a : Fin 3 → E₄ := fun j => fderiv ℝ T w.1 (EuclideanSpace.single j 1)
  have hcol : (L ∘ e) = ![r • a 0, r • a 1, r • a 2, (1 / 2 : ℝ) • (τ w.1 : E₄)] := by
    funext i
    have hst : spaceTime (e i) = (![((EuclideanSpace.single 0 1 : R3), (0 : ℝ)),
        (EuclideanSpace.single 1 1, 0), (EuclideanSpace.single 2 1, 0), (0, 1)] : Fin 4 → R3 × ℝ)
        i := by
      apply stCoord_injective
      funext j
      rw [stCoord_spaceTime]
      fin_cases i <;> fin_cases j <;> simp [e, stCoord]
    show fderiv ℝ (fun z : R3 × ℝ => polarPoint τ (z.2, z.1)) w (spaceTime (e i)) = _
    rw [hd, hst]
    fin_cases i <;> simp [a, T]
  have hdet : LinearMap.det L = -(r ^ 3 * (1 / 2)) * e.det (Fin.cons (τ w.1 : E₄) a) := by
    have h := Basis.det_comp e L e
    rw [Basis.det_self, mul_one, hcol] at h
    have ec : (Fin.cons (τ w.1 : E₄) a : Fin 4 → E₄) = ![(τ w.1 : E₄), a 0, a 1, a 2] := by
      funext i
      fin_cases i <;> rfl
    rw [ec, ← h, Basis.det_apply, Basis.det_apply, Matrix.det_succ_row_zero,
      Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_four]
    simp [Matrix.det_fin_three, Fin.succAbove, Basis.toMatrix_apply, e]
    ring
  rw [hdet]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hpos

/-- **Frames under a map read through polar points.** -/
theorem exists_pos_frameDet_eq (hτ : IsSphereChart q τ) (hτ₀ : IsSphereChart q₀ τ₀)
    {Φ : R3 × ℝ → R3 × ℝ} {w : R3 × ℝ} (ht : -1 < w.2) (ht₀ : -1 < (Φ w).2)
    (hΦ : DifferentiableAt ℝ Φ w) {D : E₄ → E₄}
    (hD : DifferentiableAt ℝ D (polarPoint τ (w.2, w.1)))
    (hdet : 0 < LinearMap.det (fderiv ℝ D (polarPoint τ (w.2, w.1)) : E₄ →ₗ[ℝ] E₄))
    (he : (fun z => polarPoint τ₀ ((Φ z).2, (Φ z).1)) =ᶠ[𝓝 w]
      fun z => D (polarPoint τ (z.2, z.1))) :
    ∃ c > 0, ∀ u v a b, frameDet (fderiv ℝ Φ w u) (fderiv ℝ Φ w v) (fderiv ℝ Φ w a)
      (fderiv ℝ Φ w b) = c * frameDet u v a b := by
  have hsw : ∀ (σ : R3 → S₃) (hσ : ContMDiff (𝓡 3) (𝓡 3) ∞ σ) (z : R3 × ℝ),
      DifferentiableAt ℝ (fun z : R3 × ℝ => polarPoint σ (z.2, z.1)) z := fun σ hσ z =>
    ((contDiff_polarPoint hσ).comp (contDiff_snd.prodMk contDiff_fst)).differentiable (by simp) z
  set A : E₄ →L[ℝ] E₄ := (spaceTime.symm : R3 × ℝ →L[ℝ] E₄).comp
    ((fderiv ℝ Φ w).comp (spaceTime : E₄ →L[ℝ] R3 × ℝ))
  refine ⟨LinearMap.det (A : E₄ →ₗ[ℝ] E₄), ?_, fun u v a b => ?_⟩
  · have hchain : ((fderiv ℝ (fun z : R3 × ℝ => polarPoint τ₀ (z.2, z.1)) (Φ w)).comp
        (spaceTime : E₄ →L[ℝ] R3 × ℝ) : E₄ →ₗ[ℝ] E₄) ∘ₗ (A : E₄ →ₗ[ℝ] E₄) =
        (fderiv ℝ D (polarPoint τ (w.2, w.1)) : E₄ →ₗ[ℝ] E₄) ∘ₗ
        ((fderiv ℝ (fun z : R3 × ℝ => polarPoint τ (z.2, z.1)) w).comp
          (spaceTime : E₄ →L[ℝ] R3 × ℝ) : E₄ →ₗ[ℝ] E₄) := by
      refine LinearMap.ext fun x => ?_
      have h := he.fderiv_eq (𝕜 := ℝ)
      rw [show (fun z => polarPoint τ₀ ((Φ z).2, (Φ z).1)) =
          (fun z : R3 × ℝ => polarPoint τ₀ (z.2, z.1)) ∘ Φ from rfl,
        show (fun z : R3 × ℝ => D (polarPoint τ (z.2, z.1))) =
          D ∘ fun z : R3 × ℝ => polarPoint τ (z.2, z.1) from rfl,
        fderiv_comp w (hsw τ₀ hτ₀.1 _) hΦ, fderiv_comp w hD (hsw τ hτ.1 _)] at h
      have hx := DFunLike.congr_fun h (spaceTime x)
      simpa [A] using hx
    have h := congrArg LinearMap.det hchain
    rw [LinearMap.det_comp, LinearMap.det_comp] at h
    nlinarith [det_fderiv_polarPoint_neg hτ₀ ht₀,
      mul_neg_of_pos_of_neg hdet (det_fderiv_polarPoint_neg hτ ht)]
  · have h := frameDet_spaceTime_map A (spaceTime.symm u) (spaceTime.symm v) (spaceTime.symm a)
      (spaceTime.symm b)
    simpa [A] using h

end FloerLinks.Ball

end

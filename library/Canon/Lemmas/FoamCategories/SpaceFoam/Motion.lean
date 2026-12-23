/-
Foams seen through motions of the plane.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.GeneralPosition

/-!
# Foams seen through motions of the plane

A left-directed foam seen through a motion of the plane is a left-directed foam. It is in general
position if the given foam is.

## Main results

* `FoamCat.SpaceFoam.IsLeftDirected.comp`, `FoamCat.SpaceFoam.IsGeneric.comp`: these two facts.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace FoamCat.SpaceFoam

variable {ι : Type} {κ : ι → ℕ × ℕ × ℕ} {N : ℕ} {F : SpaceFoam ι} {φ ψ : ℂ ≃ₜ ℂ}

/-! ### Motions -/

theorem comp_refl : F.comp (Homeomorph.refl ℂ) = F := rfl

theorem comp_comp : (F.comp φ).comp ψ = F.comp (ψ.trans φ) := rfl

namespace IsPlaneMotion

theorem refl : IsPlaneMotion (Homeomorph.refl ℂ) :=
  ⟨.refl, 0, one_pos, fun _ _ => rfl⟩

theorem symm (h : IsPlaneMotion φ) : IsPlaneMotion φ.symm := by
  obtain ⟨r, hr, hfix⟩ := h.exists_fixed
  exact ⟨h.isOrientedDiffeo.symm, r, hr, fun z hz => by rw [φ.symm_apply_eq, hfix z hz]⟩

theorem trans (h : IsPlaneMotion φ) (h' : IsPlaneMotion ψ) : IsPlaneMotion (φ.trans ψ) := by
  obtain ⟨r, hr, hfix⟩ := h.exists_fixed
  obtain ⟨r', hr', hfix'⟩ := h'.exists_fixed
  refine ⟨h.isOrientedDiffeo.trans h'.isOrientedDiffeo, max r r', max_lt hr hr', fun z hz => ?_⟩
  rw [Homeomorph.trans_apply, hfix z (hz.imp (le_max_left _ _).trans (le_max_left _ _).trans),
    hfix' z (hz.imp (le_max_right _ _).trans (le_max_right _ _).trans)]

/-- A motion keeps the square. -/
theorem abs_lt (h : IsPlaneMotion φ) {z : ℂ} (hz : |z.re| < 1 ∧ |z.im| < 1) :
    |(φ z).re| < 1 ∧ |(φ z).im| < 1 := by
  obtain ⟨r, hr, hfix⟩ := h.exists_fixed
  by_contra hn
  rw [not_and_or, not_lt, not_lt] at hn
  have h1 := hfix (φ z) (hn.imp hr.le.trans hr.le.trans)
  rw [φ.injective h1] at hn
  exact hn.elim hz.1.not_ge hz.2.not_ge

/-- The derivative of a motion is onto. -/
theorem surjective_fderiv (h : IsPlaneMotion φ) (z : ℂ) : Function.Surjective (fderiv ℝ φ z) :=
  fun v => ⟨fderiv ℝ φ.symm (φ z) v, by
    have h1 : HasFDerivAt φ.symm (fderiv ℝ φ.symm (φ z)) (φ z) :=
      (h.isOrientedDiffeo.contDiff_symm.differentiable (by simp) _).hasFDerivAt
    have h2 : HasFDerivAt φ (fderiv ℝ φ z) (φ.symm (φ z)) := by
      rw [φ.symm_apply_apply]
      exact (h.isOrientedDiffeo.contDiff.differentiable (by simp) _).hasFDerivAt
    have h3 := h2.comp (φ z) h1
    rw [φ.self_comp_symm] at h3
    exact DFunLike.congr_fun (h3.unique (hasFDerivAt_id _)) v⟩

end IsPlaneMotion

/-- The derivative of a gap seen through a motion. -/
theorem fderiv_comp_motion (h : IsPlaneMotion φ) {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (z : ℂ) :
    fderiv ℝ (fun z => f (φ z)) z = (fderiv ℝ f (φ z)).comp (fderiv ℝ φ z) :=
  fderiv_comp z (hf.differentiable (by simp) _)
    (h.isOrientedDiffeo.contDiff.differentiable (by simp) _)

/-- Two functionals stay independent when they are seen through a surjective map. -/
theorem mul_ne_mul_comp {f g : ℂ →L[ℝ] ℝ} {L : ℂ →L[ℝ] ℂ} (hL : Function.Surjective L)
    (h : f 1 * g Complex.I ≠ f Complex.I * g 1) :
    f.comp L 1 * g.comp L Complex.I ≠ f.comp L Complex.I * g.comp L 1 := by
  have hd : f 1 * g Complex.I - f Complex.I * g 1 ≠ 0 := sub_ne_zero.2 h
  obtain ⟨v, hv⟩ := hL (⟨g Complex.I / (f 1 * g Complex.I - f Complex.I * g 1),
    -g 1 / (f 1 * g Complex.I - f Complex.I * g 1)⟩ : ℂ)
  obtain ⟨w, hw⟩ := hL (⟨-f Complex.I / (f 1 * g Complex.I - f Complex.I * g 1),
    f 1 / (f 1 * g Complex.I - f Complex.I * g 1)⟩ : ℂ)
  refine mul_ne_mul_of_apply (v := v) (w := w) ?_ ?_ ?_
  · rw [ContinuousLinearMap.comp_apply, hv, apply_eq_re_im, div_mul_eq_mul_div, div_mul_eq_mul_div,
      ← add_div, div_eq_one_iff_eq hd]
    ring
  · rw [ContinuousLinearMap.comp_apply, hw, apply_eq_re_im]
    ring
  · rw [ContinuousLinearMap.comp_apply, hw, apply_eq_re_im, div_mul_eq_mul_div, div_mul_eq_mul_div,
      ← add_div, div_eq_one_iff_eq hd]
    ring

/-! ### Foams seen through motions -/

theorem IsSlice.comp {I : Set ℝ} {t : ℝ} {w : List ℕ} (h : F.IsSlice I t w) (hφ : IsPlaneMotion φ)
    (ht : 1 ≤ |t|) : (F.comp φ).IsSlice I t w := by
  obtain ⟨r, hr, hfix⟩ := hφ.exists_fixed
  have h0 : ∀ k x, (F.comp φ).gap k ⟨x, t⟩ = F.gap k ⟨x, t⟩ := fun k x =>
    congrArg (F.gap k) (hfix _ (.inr (hr.le.trans ht)))
  have h1 : ∀ k x, dx ((F.comp φ).gap k) ⟨x, t⟩ = dx (F.gap k) ⟨x, t⟩ := fun k x => by
    have h2 : (F.comp φ).gap k =ᶠ[𝓝 ⟨x, t⟩] F.gap k := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im.abs).mem_nhds
        (hr.trans_le ht : r < |(⟨x, t⟩ : ℂ).im|)] with z hz
      exact congrArg (F.gap k) (hfix z (.inr hz.le))
    rw [dx, dx, h2.fderiv_eq]
  have h2 : ∀ i, ((F.comp φ).dot i).im = t → (F.comp φ).dot i = F.dot i := fun i hi => by
    have h3 := hfix ((F.comp φ).dot i) (.inr (by rw [hi]; exact hr.le.trans ht))
    rw [← h3]
    exact φ.apply_symm_apply _
  obtain ⟨⟨xs, h₀, h₁, h₂⟩, h₃, h₄⟩ := h
  exact ⟨⟨xs, h₀, h₁, fun x k => by rw [h0, h₂]⟩, fun x hx k hk => by
    rw [h1]
    exact h₃ x hx k (by rwa [← h0]), fun i hi => by
    rw [h2 i hi]
    exact h₄ i (by rwa [← h2 i hi])⟩

/-- A left-directed foam seen through a motion is a left-directed foam. -/
theorem IsLeftDirected.comp (hF : F.IsLeftDirected κ N) (h : IsPlaneMotion φ) :
    (F.comp φ).IsLeftDirected κ N where
  smooth k := (hF.smooth k).comp h.isOrientedDiffeo.contDiff
  outer k hk z := hF.outer k hk (φ z)
  side k z hz := by
    obtain ⟨r, hr, hfix⟩ := h.exists_fixed
    change F.gap k (φ z) ≠ 0
    rw [hfix z (.inl (hr.le.trans hz))]
    exact hF.side k z hz
  ends t ht := (hF.ends t ht).imp fun w hw => hw.comp h ht
  seam k z hz := by
    change fderiv ℝ (fun z => F.gap k (φ z)) z ≠ 0
    rw [fderiv_comp_motion h (hF.smooth k)]
    refine fun h0 => hF.seam k (φ z) hz (ContinuousLinearMap.ext fun v => ?_)
    obtain ⟨w, rfl⟩ := h.surjective_fderiv z v
    exact DFunLike.congr_fun h0 w
  vertex k l z hkl hk hl := (hF.vertex k l (φ z) hkl hk hl).imp id fun h0 => by
    change fderiv ℝ (fun z => F.gap k (φ z)) z 1 * fderiv ℝ (fun z => F.gap l (φ z)) z Complex.I ≠
      fderiv ℝ (fun z => F.gap k (φ z)) z Complex.I * fderiv ℝ (fun z => F.gap l (φ z)) z 1
    rw [fderiv_comp_motion h (hF.smooth k), fderiv_comp_motion h (hF.smooth l)]
    exact mul_ne_mul_comp (h.surjective_fderiv z) h0
  corner k l m z := hF.corner k l m (φ z)
  dot i b a j hi := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hF.dot i b a j hi
    have h6 := h.symm.abs_lt ⟨h3, h4⟩
    refine ⟨h1, h2, h6.1, h6.2, ?_⟩
    simpa [SpaceFoam.comp] using h5

/-- A foam in general position stays so when it is seen through a motion. -/
theorem IsGeneric.comp (hF : F.IsLeftDirected κ N) (hG : F.IsGeneric) (h : IsPlaneMotion φ) :
    (F.comp φ).IsGeneric where
  vertex k l z hkl hk hl := by
    change fderiv ℝ (fun z => F.gap k (φ z)) z 1 * fderiv ℝ (fun z => F.gap l (φ z)) z Complex.I ≠
      fderiv ℝ (fun z => F.gap k (φ z)) z Complex.I * fderiv ℝ (fun z => F.gap l (φ z)) z 1
    rw [fderiv_comp_motion h (hF.smooth k), fderiv_comp_motion h (hF.smooth l)]
    exact mul_ne_mul_comp (h.surjective_fderiv z) (hG.vertex k l (φ z) hkl hk hl)
  corner k l m z := hG.corner k l m (φ z)
  gap_dot i k := by simpa [SpaceFoam.comp] using hG.gap_dot i k
  dot_injective := φ.symm.injective.comp hG.dot_injective

theorem openRight_comp (h : IsPlaneMotion φ) : (F.comp φ).openRight N = F.openRight N := by
  obtain ⟨r, hr, hfix⟩ := h.exists_fixed
  have h1 : φ 1 = 1 := hfix 1 (.inl (by simpa using hr.le))
  simp [openRight, SpaceFoam.comp, h1]

end FoamCat.SpaceFoam

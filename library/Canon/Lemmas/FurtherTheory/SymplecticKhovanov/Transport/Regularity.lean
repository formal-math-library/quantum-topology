/-
Rescaled transport of compact sets with its regularity.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Primitive
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Rescaled

/-!
# Transport of compact sets

In a tame family every compact subset of the first member has a rescaled transport along a smooth
path, by maps that are smooth with smooth inverses, depend continuously on the time with their
derivatives, and pull the Liouville form back to a multiple of itself plus a differential.

## Main result

* `SeidelSmith.Transport.IsTameFamily.exists_transport`
-/

open EmbeddedKahler Function Set Filter Topology
open scoped ContDiff InnerProductSpace

noncomputable section

namespace SeidelSmith.Transport

variable {B E W : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {G : B × E → W} {O : Set B}

/-- **Compact sets have rescaled transports**, with good maps at all times. -/
theorem IsTameFamily.exists_transport (h : IsTameFamily G O) {β : ℝ → B} (hβ : ContDiff ℝ ∞ β)
    (hβO : ∀ s ∈ Icc (0 : ℝ) 1, β s ∈ O) {L : Set E} (hc : IsCompact L) (hL : L ⊆ level G (β 0)) :
    ∃ (c σ : ℝ) (U : E → ℝ → E) (g : ℝ → E → E),
      IsRescaledTransport (fun s => level G (β s)) c σ U ∧ (∀ y ∈ L, ‖y‖ ^ 2 / 4 ≤ c) ∧
      (∀ s ∈ Icc 0 (1 + σ), ContDiff ℝ ∞ (fun y => U y s) ∧ ContDiff ℝ ∞ (g s) ∧
        (∀ y, g s (U y s) = y) ∧ ∃ (r : ℝ) (k : E → ℝ), ContDiff ℝ ∞ k ∧
          ∀ y ∈ L, ∀ v ∈ tangent (level G (β 0)) y,
            liouvilleForm (U y s) (fderiv ℝ (fun y => U y s) y v) =
              r * liouvilleForm y v + fderiv ℝ k y v) ∧
      Continuous (fun p : ℝ × E => U p.2 p.1) ∧
      Continuous fun p : ℝ × E => fderiv ℝ (fun y => U y p.1) p.2 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨R, hR⟩ := hc.isBounded.exists_norm_le
  obtain ⟨c, σ, hc0, hcR, hσ, hcr, hin⟩ := h.exists_isInwardAtLevel hβ hβO R
  obtain ⟨φ, hφ⟩ := h.exists_isEvolution (isCompact_Icc.image hβ.continuous)
    (image_subset_iff.2 hβO) (b := fun p : ℝ × ℝ => β p.2) (hβ.comp contDiff_snd) (σ := fun _ => σ)
    contDiff_const (ordConnected_Icc (a := (0 : ℝ)) (b := 1)) (S := univ)
    fun _ _ s hs => mem_image_of_mem β hs
  obtain ⟨l, hl⟩ := h.exists_isEvolution (isCompact_singleton (x := β 1))
    (singleton_subset_iff.2 (hβO 1 h1)) (b := fun _ : ℝ × ℝ => β 1) contDiff_const
    (σ := fun _ => -1) contDiff_const (ordConnected_univ (α := ℝ)) (S := univ) fun _ _ _ _ => rfl
  have hU := h.isRescaledTransport hφ hl (q := 0) (mem_univ _) hβ hβO rfl hc0 hcr hσ (hin σ le_rfl)
  -- the maps of the transport are smooth in two times
  let F : (ℝ × ℝ) × E → E := fun p => l 0 1 p.1.2 (φ 0 0 p.1.1 p.2)
  have hF : ContDiff ℝ ∞ F :=
    hl.contDiff.comp (f := fun p : (ℝ × ℝ) × E => (0, 1, p.1.2, φ 0 0 p.1.1 p.2))
      (contDiff_const.prodMk (contDiff_const.prodMk ((contDiff_snd.comp contDiff_fst).prodMk
        (hφ.contDiff.comp (f := fun p : (ℝ × ℝ) × E => (0, 0, p.1.1, p.2)) (by fun_prop)))))
  let τ : ℝ → ℝ × ℝ := fun s => (min s 1, max s 1)
  have hτ : Continuous τ := by fun_prop
  refine ⟨c, σ, fun y s => F (τ s, y), fun s y => φ 0 (min s 1) 0 (l 0 (max s 1) 1 y), hU,
    fun y hy => ?_, fun s hs => ⟨hF.comp (contDiff_prodMk_right _), ?_, fun y => ?_, ?_⟩, ?_, ?_⟩
  · have h2 := pow_le_pow_left₀ (norm_nonneg y) (hR y hy) 2
    linarith
  · exact hφ.contDiff.comp (f := fun y => (0, min s 1, 0, l 0 (max s 1) 1 y))
      (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk
        (hl.contDiff.comp (f := fun y : E => (0, max s 1, 1, y)) (by fun_prop)))))
  · simp only [F, τ, hl.comp, hl.self, hφ.comp, hφ.self]
  · obtain ⟨κ, hκ, hκφ⟩ := hφ.exists_primitive contDiff_const ordConnected_Icc
    obtain ⟨k, hk, hkl⟩ := hl.exists_primitive contDiff_const ordConnected_univ
    have hφd : ∀ t y, HasFDerivAt (φ 0 0 t) (fderiv ℝ (φ 0 0 t) y) y := fun t y =>
      ((hφ.contDiff.comp (f := fun y : E => (0, 0, t, y)) (by fun_prop)).differentiable (by simp)
        y).hasFDerivAt
    have hκs : ∀ t, ContDiff ℝ ∞ (κ 0 0 t) := fun t =>
      hκ.comp (f := fun y : E => (0, 0, t, y)) (by fun_prop)
    have hks : ContDiff ℝ ∞ (k 0 1 s) := hk.comp (f := fun y : E => (0, 1, s, y)) (by fun_prop)
    have hls : ContDiff ℝ ∞ (l 0 1 s) :=
      hl.contDiff.comp (f := fun y : E => (0, 1, s, y)) (by fun_prop)
    have hκd : ∀ t y, HasFDerivAt (κ 0 0 t) (fderiv ℝ (κ 0 0 t) y) y := fun t y =>
      ((hκs t).differentiable (by simp) y).hasFDerivAt
    have key : ∀ a X Y D : ℝ, Real.exp a * X - Y = D → X = Real.exp (-a) * (Y + D) :=
      fun a X Y D hD => by
        rw [← hD, add_sub_cancel, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
          one_mul]
    have hφθ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ L, ∀ v ∈ tangent (level G (β 0)) y,
        liouvilleForm (φ 0 0 t y) (fderiv ℝ (φ 0 0 t) y v) =
          Real.exp (-(σ * (t - 0))) * (liouvilleForm y v + fderiv ℝ (κ 0 0 t) y v) :=
      fun t ht y hy v hv => key _ _ _ _ (hκφ 0 (mem_univ _) 0 h0 t ht y (hL hy) v
        ((h.mem_tangent_iff (hβO 0 h0) (hL hy) v).1 hv))
    rcases le_total s 1 with hs1 | hs1
    · have h2 : (fun y => F (τ s, y)) = φ 0 0 s := funext fun y => by
        simp only [F, τ, min_eq_left hs1, max_eq_right hs1, hl.self]
      refine ⟨Real.exp (-(σ * (s - 0))), fun y => Real.exp (-(σ * (s - 0))) * κ 0 0 s y,
        contDiff_const.mul (hκs s), fun y hy v hv => ?_⟩
      change liouvilleForm ((fun y => F (τ s, y)) y) (fderiv ℝ (fun y => F (τ s, y)) y v) = _
      rw [h2, hφθ s ⟨hs.1, hs1⟩ y hy v hv, ((hκd s y).const_mul _).fderiv, mul_add]
      rfl
    · have h2 : (fun y => F (τ s, y)) = fun y => l 0 1 s (φ 0 0 1 y) := funext fun y => by
        simp only [F, τ, min_eq_right hs1, max_eq_left hs1]
      refine ⟨Real.exp (-(-1 * (s - 1))) * Real.exp (-(σ * (1 - 0))), fun y =>
        Real.exp (-(-1 * (s - 1))) * (Real.exp (-(σ * (1 - 0))) * κ 0 0 1 y + k 0 1 s (φ 0 0 1 y)),
        contDiff_const.mul ((contDiff_const.mul (hκs 1)).add (hks.comp
          (hφ.contDiff.comp (f := fun y : E => (0, 0, 1, y)) (by fun_prop)))), fun y hy v hv => ?_⟩
      have hm := hφ.mem 0 (mem_univ _) 0 h0 1 h1 y (hL hy)
      have h3 : HasFDerivAt (fun y => l 0 1 s (φ 0 0 1 y)) _ y :=
        (hls.differentiable (by simp) (φ 0 0 1 y)).hasFDerivAt.comp y (hφd 1 y)
      have h4 := key _ _ _ _ (hkl 0 (mem_univ _) 1 (mem_univ _) s (mem_univ _) _ hm
        (fderiv ℝ (φ 0 0 1) y v) ((hφ.slope_fderiv 0 (mem_univ _) 0 h0 1 h1 y (hL hy) v).trans
          ((h.mem_tangent_iff (hβO 0 h0) (hL hy) v).1 hv)))
      have h5 : HasFDerivAt (fun y => Real.exp (-(-1 * (s - 1))) * (Real.exp (-(σ * (1 - 0))) *
          κ 0 0 1 y + k 0 1 s (φ 0 0 1 y))) _ y :=
        (((hκd 1 y).const_mul (Real.exp (-(σ * (1 - 0))))).add ((hks.differentiable (by simp)
          (φ 0 0 1 y)).hasFDerivAt.comp y (hφd 1 y))).const_mul (Real.exp (-(-1 * (s - 1))))
      have h6 := hφθ 1 h1 y hy v hv
      change liouvilleForm ((fun y => F (τ s, y)) y) (fderiv ℝ (fun y => F (τ s, y)) y v) = _
      rw [h2, h3.fderiv, h5.fderiv]
      simp only [liouvilleForm, symplecticForm, smul_apply, add_apply,
        ContinuousLinearMap.comp_apply, smul_eq_mul] at h6 ⊢
      rw [h4, h6]
      ring
  · exact hF.continuous.comp ((hτ.comp continuous_fst).prodMk continuous_snd)
  · have h2 : (fun p : ℝ × E => fderiv ℝ (fun y => F (τ p.1, y)) p.2) =
        fun p => (fderiv ℝ F (τ p.1, p.2)).comp (.inr ℝ (ℝ × ℝ) E) := funext fun p =>
      ((hF.differentiable (by simp) (τ p.1, p.2)).hasFDerivAt.comp p.2
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) (τ p.1) p.2)).fderiv
    rw [h2]
    exact ((hF.fderiv_right (m := ∞) (by simp)).continuous.comp
      ((hτ.comp continuous_fst).prodMk continuous_snd)).clm_comp continuous_const

end SeidelSmith.Transport

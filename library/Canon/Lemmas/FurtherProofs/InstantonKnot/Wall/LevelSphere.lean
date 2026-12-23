/-
The level sets of a form on the graph of a small map over a subspace are spheres.
-/
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Level spheres

A smooth function that increases along the rays from zero has spheres as level sets.  This is
applied to a quadratic form that is positive on a subspace `W`, on the vectors `φ` with `φ - N φ` in
`W`, where `N` is a small smooth map.

## Main results

* `FurtherProofs.InstantonKnot.exists_contDiffOn_smul`: the level set of a function.
* `FurtherProofs.InstantonKnot.exists_contDiffOn_sphere`: the level set of a form.
-/

open scoped ContDiff Topology NNReal
open Set Metric Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Let `h` be a smooth function on a ball, increasing along the rays.  The level set of a small
positive value is a sphere: each ray meets it in one point, which depends smoothly on the ray. -/
theorem exists_contDiffOn_smul [CompleteSpace F] {h : F → ℝ} {ρ R t : ℝ}
    (hs : ContDiffOn ℝ ∞ h (ball 0 ρ)) (h0 : h 0 = 0)
    (hd : ∀ x ∈ ball 0 ρ, x ≠ 0 → 0 < fderiv ℝ h x x) (ht : 0 < t) (hR : 0 < R) (hRρ : R < ρ)
    (hlarge : ∀ x, ‖x‖ = R → t < h x) :
    ∃ σ : F → ℝ, ContDiffOn ℝ ∞ σ {0}ᶜ ∧ ∀ x ≠ 0, 0 < σ x ∧ ‖σ x • x‖ < R ∧ h (σ x • x) = t ∧
      ∀ s > 0, ‖s • x‖ < ρ → h (s • x) = t → s = σ x := by
  have hdiff {x : F} (hx : x ∈ ball 0 ρ) : ContDiffAt ℝ ∞ h x :=
    hs.contDiffAt (isOpen_ball.mem_nhds hx)
  have hder {x : F} {s : ℝ} (hx : s • x ∈ ball 0 ρ) :
      HasDerivAt (fun s : ℝ => h (s • x)) (fderiv ℝ h (s • x) x) s := by
    have := (hasDerivAt_id s).smul_const x
    rw [one_smul] at this
    exact ((hdiff hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s this
  have hpos {x : F} (hx0 : x ≠ 0) {s : ℝ} (hs0 : 0 < s) (hx : s • x ∈ ball 0 ρ) :
      0 < fderiv ℝ h (s • x) x := by
    have := hd _ hx (smul_ne_zero hs0.ne' hx0)
    rw [map_smul, smul_eq_mul] at this
    exact pos_of_mul_pos_right this hs0.le
  have hmem {x : F} (hx0 : x ≠ 0) {s : ℝ} (hs0 : 0 ≤ s) {R : ℝ} :
      s • x ∈ ball 0 R ↔ s < R / ‖x‖ := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs0, lt_div_iff₀ (norm_pos_iff.2 hx0)]
  have hmono {x : F} (hx0 : x ≠ 0) :
      StrictMonoOn (fun s : ℝ => h (s • x)) (Ico 0 (ρ / ‖x‖)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico _ _)
      (fun s hs => (hder ((hmem hx0 hs.1).2 hs.2)).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [interior_Ico] at hs
    rw [(hder ((hmem hx0 hs.1.le).2 hs.2)).deriv]
    exact hpos hx0 hs.1 ((hmem hx0 hs.1.le).2 hs.2)
  have hex {x : F} (hx0 : x ≠ 0) : ∃ s : ℝ, 0 < s ∧ ‖s • x‖ < R ∧ h (s • x) = t := by
    have hx := norm_pos_iff.2 hx0
    have hR' : R / ‖x‖ < ρ / ‖x‖ := by gcongr
    obtain ⟨s, hs, hst⟩ := intermediate_value_Ioo (f := fun s : ℝ => h (s • x)) (by positivity)
      (fun s (hs : s ∈ Icc 0 (R / ‖x‖)) => (hder ((hmem hx0 hs.1).2
        (hs.2.trans_lt hR'))).continuousAt.continuousWithinAt)
      (show t ∈ Ioo _ _ from ⟨by simpa [h0] using ht, hlarge _ (by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hx.ne'])⟩)
    exact ⟨s, hs.1, mem_ball_zero_iff.1 ((hmem hx0 hs.1.le).2 hs.2), hst⟩
  choose! σ hσ0 hσR hσt using fun (x : F) (hx0 : x ≠ 0) => hex hx0
  have huniq {x : F} (hx0 : x ≠ 0) {s : ℝ} (hs0 : 0 < s) (hsρ : ‖s • x‖ < ρ)
      (hst : h (s • x) = t) : s = σ x :=
    (hmono hx0).injOn ⟨hs0.le, (hmem hx0 hs0.le).1 (mem_ball_zero_iff.2 hsρ)⟩
      ⟨(hσ0 x hx0).le, (hmem hx0 (hσ0 x hx0).le).1
        (mem_ball_zero_iff.2 ((hσR x hx0).trans hRρ))⟩ (hst.trans (hσt x hx0).symm)
  refine ⟨σ, fun x hx0 => ContDiffAt.contDiffWithinAt ?_,
    fun x hx0 => ⟨hσ0 x hx0, hσR x hx0, hσt x hx0, fun s => huniq hx0⟩⟩
  have hxρ : σ x • x ∈ ball 0 ρ := mem_ball_zero_iff.2 ((hσR x hx0).trans hRρ)
  have hf : ContDiffAt ℝ ∞ (fun p : F × ℝ => h (p.2 • p.1)) (x, σ x) :=
    ContDiffAt.comp (x, σ x) (hdiff hxρ) (by fun_prop)
  have hinv : (fderiv ℝ (fun p : F × ℝ => h (p.2 • p.1)) (x, σ x) ∘L
      .inr ℝ F ℝ).IsInvertible := by
    have h1 : HasDerivAt (fun s : ℝ => (x, s)) (0, 1) (σ x) :=
      (hasDerivAt_const (σ x) x).prodMk (hasDerivAt_id (σ x))
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ (hpos hx0 (hσ0 x hx0) hxρ).ne'),
      ContinuousLinearMap.ext_ring ?_⟩
    simpa using (hder hxρ).unique
      ((hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (σ x) h1)
  refine (hf.contDiffAt_implicitFunction (by simp) hinv).congr_of_eventuallyEq ?_
  have hself : hf.implicitFunction (by simp) hinv x = σ x := hf.implicitFunction_apply_self _ hinv
  have hcont : ContinuousAt (hf.implicitFunction (by simp) hinv) x :=
    (hf.contDiffAt_implicitFunction (by simp) hinv).continuousAt
  have h3 : ∀ᶠ y in 𝓝 x, 0 < hf.implicitFunction (by simp) hinv y :=
    hcont.eventually_const_lt (by rw [hself]; exact hσ0 x hx0)
  have h4 : ∀ᶠ y in 𝓝 x, ‖hf.implicitFunction (by simp) hinv y • y‖ < ρ :=
    (hcont.smul continuousAt_id).norm.eventually_lt_const (by
      simpa [hself] using mem_ball_zero_iff.1 hxρ)
  filter_upwards [hf.eventually_apply_implicitFunction (by simp) hinv, h3, h4,
    isOpen_ne.mem_nhds hx0] with y hy hy3 hy4 hy0
  exact (huniq hy0 hy3 hy4 (hy.trans (hσt x hx0))).symm

/-- The inverse of a small perturbation of the identity. -/
theorem exists_contDiffOn_inverse [CompleteSpace F] {N : F → F} {R : ℝ} (hN : ContDiff ℝ ∞ N)
    (h0 : N 0 = 0) (hR : 0 < R) (hle : ∀ x ∈ ball 0 R, ‖fderiv ℝ N x‖ ≤ 1 / 2) :
    ∃ g : F → F, ContDiffOn ℝ ∞ g (ball 0 (R / 4)) ∧
      (∀ y ∈ ball 0 (R / 4), g y ∈ ball 0 R ∧ g y - N (g y) = y) ∧
      ∀ x ∈ ball 0 R, g (x - N x) = x := by
  obtain _ | _ := subsingleton_or_nontrivial F
  · exact ⟨id, contDiffOn_id, fun y _ => ⟨by simpa [Subsingleton.elim y 0], Subsingleton.elim _ _⟩,
      fun _ _ => Subsingleton.elim _ _⟩
  have hlip : ApproximatesLinearOn (fun x => x - N x)
      (ContinuousLinearEquiv.refl ℝ F : F →L[ℝ] F) (ball 0 R) (1 / 2) := fun x hx y hy => by
    have h := (convex_ball 0 R).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hN.differentiable (by simp) x) hle hy hx
    rw [← norm_neg]
    refine le_of_eq_of_le (congrArg norm ?_) (h.trans_eq (by simp))
    change -(x - N x - (y - N y) - (x - y)) = N x - N y
    abel
  have h1 : ‖((ContinuousLinearEquiv.refl ℝ F).symm : F →L[ℝ] F)‖₊⁻¹ = 1 := by
    rw [inv_eq_one]
    exact NNReal.eq ContinuousLinearMap.norm_id
  have hc : Subsingleton F ∨ (1 / 2 : ℝ≥0) <
      ‖((ContinuousLinearEquiv.refl ℝ F).symm : F →L[ℝ] F)‖₊⁻¹ :=
    .inr (by rw [h1]; exact NNReal.half_lt_self one_ne_zero)
  let e := hlip.toOpenPartialHomeomorph _ _ hc isOpen_ball
  have htarget : ball 0 (R / 4) ⊆ e.target := by
    refine Subset.trans ?_ (hlip.closedBall_subset_target hc isOpen_ball (half_pos hR).le
      (closedBall_subset_ball (half_lt_self hR)))
    rw [h0, sub_zero]
    refine ball_subset_closedBall.trans (closedBall_subset_closedBall ?_)
    rw [h1]
    push_cast
    linarith
  refine ⟨e.symm, fun y hy => ContDiffAt.contDiffWithinAt ?_,
    fun y hy => ⟨e.map_target (htarget hy), e.right_inv (htarget hy)⟩, fun x hx => e.left_inv hx⟩
  have hy' : ‖fderiv ℝ N (e.symm y)‖ < 1 :=
    (hle _ (e.map_target (htarget hy))).trans_lt one_half_lt_one
  exact e.contDiffAt_symm (f₀' := ContinuousLinearEquiv.ofUnit (Units.oneSub _ hy')) (htarget hy)
    ((hasFDerivAt_id _).sub (hN.differentiable (by simp) _).hasFDerivAt)
    (contDiff_id.sub hN).contDiffAt

variable {b : F →L[ℝ] F →L[ℝ] ℝ} {K : ℝ}

/-- A form that is positive at a vector is positive at close vectors. -/
theorem sq_norm_le_of_norm_sub_le {w φ η : F} (hK : 1 ≤ K) (hb : ‖b‖ ≤ K)
    (hw : ‖w‖ ^ 2 ≤ K * b w w) (hφ : 12 * K ^ 2 * ‖φ - w‖ ≤ ‖φ‖)
    (hη : 12 * K ^ 2 * ‖η - w‖ ≤ ‖η‖) : ‖w‖ ^ 2 ≤ 2 * (K * b φ η) := by
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have key {x : F} (hx : 12 * K ^ 2 * ‖x - w‖ ≤ ‖x‖) : 11 * (K ^ 2 * ‖x - w‖) ≤ ‖w‖ := by
    have h1 := norm_le_norm_add_norm_sub' x w
    have h2 := mul_le_mul_of_nonneg_right hK2 (norm_nonneg (x - w))
    linarith
  have h1 : b φ η = b w w + (b (φ - w) η + b w (η - w)) := by
    simp only [map_sub, sub_apply]
    ring
  have h2 : ‖b (φ - w) η + b w (η - w)‖ ≤ K * ‖φ - w‖ * ‖η‖ + K * ‖w‖ * ‖η - w‖ :=
    norm_add_le_of_le (b.le_of_opNorm₂_le_of_le hb le_rfl le_rfl)
      (b.le_of_opNorm₂_le_of_le hb le_rfl le_rfl)
  have h3 := (abs_le.1 h2).1
  have h4 := key hφ
  have h5 := key hη
  have h6 : ‖η‖ ≤ 2 * ‖w‖ := by
    have h1 := norm_le_norm_add_norm_sub' η w
    have h2 := mul_le_mul_of_nonneg_right hK2 (norm_nonneg (η - w))
    have := norm_nonneg w
    linarith
  have h7 : K ^ 2 * ‖φ - w‖ * ‖η‖ ≤ ‖w‖ / 11 * (2 * ‖w‖) := by
    gcongr
    linarith
  have h8 : K ^ 2 * ‖η - w‖ * ‖w‖ ≤ ‖w‖ / 11 * ‖w‖ := by
    gcongr
    linarith
  have h9 := mul_le_mul_of_nonneg_left h3 (zero_le_one.trans hK)
  rw [h1]
  nlinarith [sq_nonneg ‖w‖]

variable {W : Submodule ℝ F} {N : F → F} {R : ℝ}

/-- A map that vanishes at zero and has a small derivative is small. -/
theorem norm_le_of_fderiv (hK : 1 ≤ K) (hN : ContDiff ℝ ∞ N) (h0 : N 0 = 0)
    (hle : ∀ x ∈ ball 0 R, 12 * K ^ 2 * ‖fderiv ℝ N x‖ ≤ 1) {x : F} (hx : x ∈ ball 0 R) :
    12 * K ^ 2 * ‖N x‖ ≤ ‖x‖ := by
  have hK2 : 0 < 12 * K ^ 2 := by positivity
  have h := (convex_ball 0 R).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (C := 1 / (12 * K ^ 2))
    (fun x _ => hN.differentiable (by simp) x)
    (fun x hx => (le_div_iff₀ hK2).2 (by rw [mul_comm]; exact hle x hx))
    (mem_ball_self (pos_of_mem_ball hx)) hx
  rw [h0, sub_zero, sub_zero, div_mul_eq_mul_div, one_mul, le_div_iff₀ hK2] at h
  linarith

/-- Let `N` be a small map and `b` a form that is positive on `W`.  The small solutions of
`b φ φ = t` with `φ - N φ` in `W` are a sphere: there is one over each ray of `W`, and it depends
smoothly on the ray.  The linearised equations can be solved. -/
theorem exists_contDiffOn_sphere [CompleteSpace F] (hW : IsClosed (W : Set F)) (hK : 1 ≤ K)
    (hb : ‖b‖ ≤ K) (hpos : ∀ w ∈ W, ‖w‖ ^ 2 ≤ K * b w w) (hN : ContDiff ℝ ∞ N) (h0 : N 0 = 0)
    (hle : ∀ x ∈ ball 0 R, 12 * K ^ 2 * ‖fderiv ℝ N x‖ ≤ 1) {t : ℝ} (ht : 0 < t)
    (htR : 2 * (K * t) < (R / 16) ^ 2) (hR : 0 < R) :
    ∃ v : W → F, ContDiffOn ℝ ∞ v {0}ᶜ ∧ (∀ ψ (s : ℝ), 0 < s → v (s • ψ) = v ψ) ∧
      (∀ ψ ≠ 0, ‖v ψ‖ < R / 8 ∧ b (v ψ) (v ψ) = t ∧
        (∃ s : ℝ, 0 < s ∧ v ψ - N (v ψ) = s • (ψ : F)) ∧
        ∀ (z : F) (y : ℝ), ∃ η, η - fderiv ℝ N (v ψ) η - z ∈ W ∧ b (v ψ) η + b η (v ψ) = y) ∧
      ∀ φ, ‖φ‖ < R / 8 → φ - N φ ∈ W → b φ φ = t → ∃ ψ ≠ 0, v ψ = φ := by
  have := hW.completeSpace_coe
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  obtain ⟨g, hg, hgN, hNg⟩ := exists_contDiffOn_inverse hN h0 hR fun x hx => by
    have h1 := hle x hx
    have h2 := mul_le_mul_of_nonneg_right hK2 (norm_nonneg (fderiv ℝ N x))
    linarith
  have hgd {x : F} (hx : x ∈ ball 0 (R / 4)) : ContDiffAt ℝ ∞ g x :=
    hg.contDiffAt (isOpen_ball.mem_nhds hx)
  have hnear {x : F} (hx : x ∈ ball 0 (R / 4)) : 12 * K ^ 2 * ‖g x - x‖ ≤ ‖g x‖ := by
    rw [sub_eq_of_eq_add (eq_add_of_sub_eq' (hgN x hx).2)]
    exact norm_le_of_fderiv hK hN h0 hle (hgN x hx).1
  have hder {x : F} (hx : x ∈ ball 0 (R / 4)) (y : F) :
      fderiv ℝ g x y - fderiv ℝ N (g x) (fderiv ℝ g x y) = y := by
    have h1 := ((hgd hx).differentiableAt (by simp)).hasFDerivAt
    have h2 := h1.sub ((hN.differentiable (by simp) (g x)).hasFDerivAt.comp x h1)
    have h3 : (fun x => g x - N (g x)) =ᶠ[𝓝 x] id := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy using (hgN y hy).2
    exact DFunLike.congr_fun ((h2.congr_of_eventuallyEq h3.symm).unique (hasFDerivAt_id x)) y
  have hnear' {x : F} (hx : x ∈ ball 0 (R / 4)) (y : F) :
      12 * K ^ 2 * ‖fderiv ℝ g x y - y‖ ≤ ‖fderiv ℝ g x y‖ := by
    rw [sub_eq_of_eq_add (eq_add_of_sub_eq' (hder hx y))]
    calc
      _ ≤ 12 * K ^ 2 * (‖fderiv ℝ N (g x)‖ * ‖fderiv ℝ g x y‖) := by
        gcongr
        exact ContinuousLinearMap.le_opNorm _ _
      _ = 12 * K ^ 2 * ‖fderiv ℝ N (g x)‖ * ‖fderiv ℝ g x y‖ := by ring
      _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) (hle _ (hgN x hx).1)
  let h (x : W) : ℝ := b (g x) (g x)
  have hsq {x : W} (hx : x ∈ ball 0 (R / 4)) : ‖x‖ ^ 2 ≤ 2 * (K * h x) :=
    sq_norm_le_of_norm_sub_le hK hb (hpos x x.2) (hnear hx) (hnear hx)
  have hslope {x : W} (hx : x ∈ ball 0 (R / 4)) (hx0 : x ≠ 0) :
      0 < b (g x) (fderiv ℝ g x x) + b (fderiv ℝ g x x) (g x) := by
    have h1 := sq_norm_le_of_norm_sub_le hK hb (hpos x x.2) (hnear hx) (hnear' hx x)
    have h2 := sq_norm_le_of_norm_sub_le hK hb (hpos x x.2) (hnear' hx x) (hnear hx)
    have h3 : 0 < ‖(x : F)‖ := norm_pos_iff.2 (by simpa using hx0)
    have h4 : 0 < K * (b (g x) (fderiv ℝ g x x) + b (fderiv ℝ g x x) (g x)) := by nlinarith
    exact pos_of_mul_pos_right h4 (zero_le_one.trans hK)
  have hhd {x : W} (hx : x ∈ ball 0 (R / 4)) : HasFDerivAt h
      ((b (g x) + b.flip (g x)) ∘L fderiv ℝ g x ∘L W.subtypeL) x := by
    have h1 := ((hgd (x := x) hx).differentiableAt (by simp)).hasFDerivAt.comp x
      W.subtypeL.hasFDerivAt
    have h2 := b.hasFDerivAt_of_bilinear h1 h1
    refine h2.congr_fderiv ?_
    ext y
    simp
  have hhs {x : W} (hx : x ∈ ball 0 (R / 4)) : ContDiffAt ℝ ∞ h x := by
    have h1 : ContDiffAt ℝ ∞ (fun x : W => g x) x :=
      ContDiffAt.comp x (hgd (x := x) hx) W.subtypeL.contDiff.contDiffAt
    exact (b.contDiff.contDiffAt.comp x h1).clm_apply h1
  have hg0 : g 0 = 0 := by simpa [h0] using hNg 0 (mem_ball_self hR)
  obtain ⟨σ, hσ, hσt⟩ := exists_contDiffOn_smul (h := h) (ρ := R / 4) (R := R / 16) (t := t)
    (fun x hx => (hhs hx).contDiffWithinAt) (by simp [h, hg0]) (fun x hx hx0 => by
      rw [(hhd hx).fderiv]
      exact hslope hx hx0) ht (by positivity) (by linarith) fun x hx => by
      have h1 := hsq (x := x) (by rw [mem_ball_zero_iff, hx]; linarith)
      rw [hx] at h1
      nlinarith
  have hmem {ψ : W} (hψ : ψ ≠ 0) : ((σ ψ • ψ : W) : F) ∈ ball 0 (R / 4) :=
    mem_ball_zero_iff.2 ((hσt ψ hψ).2.1.trans (by linarith))
  refine ⟨fun ψ => g ((σ ψ • ψ : W) : F), fun ψ hψ => ?_, fun ψ s hs => ?_,
    fun ψ hψ => ⟨?_, (hσt ψ hψ).2.2.1, ⟨σ ψ, (hσt ψ hψ).1, (hgN _ (hmem hψ)).2⟩, fun z y => ?_⟩,
    fun φ hφ hφW hφt => ?_⟩
  · exact (hgd (hmem hψ)).comp_contDiffWithinAt ψ
      (W.subtypeL.contDiff.comp_contDiffWithinAt ((hσ ψ hψ).smul contDiffWithinAt_id))
  · obtain rfl | hψ := eq_or_ne ψ 0
    · simp
    have hsψ : s • ψ ≠ 0 := smul_ne_zero hs.ne' hψ
    have h1 := hσt _ hsψ
    rw [smul_smul] at h1
    change g ((σ (s • ψ) • s • ψ : W) : F) = _
    rw [smul_smul, (hσt ψ hψ).2.2.2 _ (mul_pos h1.1 hs) (h1.2.1.trans (by linarith)) h1.2.2.1]
  · have h1 := hnear (hmem hψ)
    have h2 := norm_le_norm_add_norm_sub' (g ((σ ψ • ψ : W) : F)) ((σ ψ • ψ : W) : F)
    have h3 := mul_le_mul_of_nonneg_right hK2
      (norm_nonneg (g ((σ ψ • ψ : W) : F) - ((σ ψ • ψ : W) : F)))
    have h4 : ‖((σ ψ • ψ : W) : F)‖ < R / 16 := (hσt ψ hψ).2.1
    linarith
  · set x : W := σ ψ • ψ
    have hx : x ∈ ball 0 (R / 4) := hmem hψ
    have hs := hslope hx (smul_ne_zero (hσt ψ hψ).1.ne' hψ)
    set d := b (g x) (fderiv ℝ g x x) + b (fderiv ℝ g x x) (g x)
    set τ := (y - (b (g x) (fderiv ℝ g x z) + b (fderiv ℝ g x z) (g x))) / d with hτ
    refine ⟨fderiv ℝ g x (τ • x + z), ?_, ?_⟩
    · rw [hder hx, add_sub_cancel_right]
      exact W.smul_mem _ x.2
    · rw [eq_div_iff hs.ne'] at hτ
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      linarith
  · have hφR : φ ∈ ball 0 R := mem_ball_zero_iff.2 (hφ.trans (by linarith))
    have h1 := hNg φ hφR
    have hψ : (⟨φ - N φ, hφW⟩ : W) ≠ 0 := fun h0 => ht.ne' (by
      rw [← hφt, ← h1, show φ - N φ = 0 from congrArg Subtype.val h0]
      simp [hg0])
    refine ⟨⟨φ - N φ, hφW⟩, hψ, ?_⟩
    have h2 := norm_le_of_fderiv hK hN h0 hle hφR
    have h3 := mul_le_mul_of_nonneg_right hK2 (norm_nonneg (N φ))
    have h4 : ‖(⟨φ - N φ, hφW⟩ : W)‖ < R / 4 := (norm_sub_le _ _).trans_lt (by linarith)
    have h5 := (hσt _ hψ).2.2.2 1 one_pos (by rwa [one_smul]) (by
      rw [one_smul]
      simpa only [h, h1])
    change g ((σ ⟨φ - N φ, hφW⟩ • ⟨φ - N φ, hφW⟩ : W) : F) = φ
    rw [← h5, one_smul, h1]

end FurtherProofs.InstantonKnot

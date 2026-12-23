/-
Germs of a product with the line that keep the two half-spaces, extended by families keeping them.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.RealFrames
import Canon.Lemmas.Manifold.GermExtension
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Extending a germ that keeps two half-spaces

A germ at `0` of a map of `V × ℝ` which fixes `0`, keeps the sign of the last coordinate and has
positive determinant is the end of a compactly supported family of diffeomorphisms which all keep
this sign.  The path is linear in the part of
second order and runs through block triangular maps.

## Main results

* `FurtherTheory.FloerNaturality.exists_path_of_det_pos`: a smooth path to a positive map;
* `FurtherTheory.FloerNaturality.exists_supportedFamily_sideGerm`: the family.
-/

open Set Function Filter Metric Manifold
open scoped ContDiff Topology

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A linear map with positive determinant is joined to the identity by a smooth path of
injective maps. -/
theorem exists_path_of_det_pos {A : V →L[ℝ] V} (hA : 0 < A.det) :
    ∃ γ : ℝ → V →L[ℝ] V, ContDiff ℝ ∞ γ ∧ γ 0 = ContinuousLinearMap.id ℝ V ∧ γ 1 = A ∧
      ∀ t, Injective (γ t) := by
  set b := Module.finBasis ℝ V
  have hM : 0 < (LinearMap.toMatrix b b (A : V →ₗ[ℝ] V)).det := by
    rw [LinearMap.det_toMatrix]; exact hA
  obtain ⟨μ, hμ, h0, h1, hne⟩ := FloerAnalysis.Orientation.exists_smoothPath_of_det_pos hM
  refine ⟨fun t => LinearMap.toContinuousLinearMap (Matrix.toLin b b (μ t)),
    contDiff_clm_apply_iff.2 fun v => ?_, ?_, ?_, fun t => ?_⟩
  · simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLin_apply, Matrix.mulVec,
      dotProduct]
    exact ContDiff.sum fun i _ => (ContDiff.sum fun j _ => (hμ i j).mul contDiff_const).smul
      contDiff_const
  · simp only [h0, Matrix.toLin_one]; rfl
  · simp only [h1, Matrix.toLin_toMatrix]; rfl
  · have hdet : LinearMap.det (Matrix.toLin b b (μ t)) ≠ 0 := by
      rw [LinearMap.det_toLin]; exact hne t
    exact (LinearMap.equivOfDetNeZero _ hdet).injective

/-- The determinant of a block triangular map of `V × ℝ`. -/
theorem det_eq_mul_of_forall {D : V × ℝ →L[ℝ] V × ℝ} {c : V →L[ℝ] V} {b : V} {a : ℝ} (ha : a ≠ 0)
    (hD : ∀ y, D y = (c y.1 + y.2 • b, a * y.2)) : D.det = a * c.det := by
  have e : (D : V × ℝ →ₗ[ℝ] V × ℝ) =
      LinearMap.transvection (a⁻¹ • LinearMap.snd ℝ V ℝ) (b, 0) ∘ₗ
        (c : V →ₗ[ℝ] V).prodMap (a • LinearMap.id) := by
    refine LinearMap.ext fun y => ?_
    have : (D : V × ℝ →ₗ[ℝ] V × ℝ) y = _ := hD y
    rw [this]
    simp [LinearMap.transvection.apply, ha]
  rw [ContinuousLinearMap.det, e, LinearMap.det_comp, LinearMap.transvection.det,
    LinearMap.det_prodMap, LinearMap.det_smul]
  simp [ContinuousLinearMap.det, mul_comm]

omit [FiniteDimensional ℝ V] in
/-- The last coordinate and the last basis vector have norm at most one. -/
theorem norm_snd_mul_norm_le :
    ‖ContinuousLinearMap.snd ℝ V ℝ‖ * ‖((0 : V), (1 : ℝ))‖ ≤ 1 := by
  have h1 : ‖ContinuousLinearMap.snd ℝ V ℝ‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ..
  have h2 : ‖((0 : V), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  rwa [h2, mul_one]

/-- **Extension of a germ keeping the sides of the hyperplane `h = 0`.** -/
theorem exists_supportedFamily_sideGerm {O U : Set (V × ℝ)} (hO : IsOpen O) (h0O : 0 ∈ O)
    (hU : IsOpen U) (h0U : 0 ∈ U) {G : V × ℝ → V × ℝ} (hG : ContDiffOn ℝ ∞ G U) (hG0 : G 0 = 0)
    (hsign : ∀ y ∈ U, SignType.sign (G y).2 = SignType.sign y.2) (hdet : 0 < (fderiv ℝ G 0).det) :
    ∃ Θ : ℝ → V × ℝ → V × ℝ, IsSupportedFamily O Θ ∧
      (∀ t y, SignType.sign (Θ t y).2 = SignType.sign y.2) ∧ ∀ᶠ y in 𝓝 0, Θ 1 y = G y := by
  have hplane : ∀ y ∈ U, y.2 = 0 → (G y).2 = 0 := fun y hy h => by
    have := hsign y hy
    rwa [h, sign_zero, sign_eq_zero_iff] at this
  set D := fderiv ℝ G 0
  set c := (ContinuousLinearMap.fst ℝ V ℝ).comp (D.comp (ContinuousLinearMap.inl ℝ V ℝ))
  set b := (D (0, 1)).1
  set a := (D (0, 1)).2
  have hGd : HasFDerivAt G D 0 :=
    ((hG.contDiffAt (hU.mem_nhds h0U)).differentiableAt (by simp)).hasFDerivAt
  -- the differential keeps the hyperplane
  have hDv : ∀ v : V, (D (v, 0)).2 = 0 := fun v => by
    have hl : HasDerivAt (fun s : ℝ => (s • v, (0 : ℝ))) (v, (0 : ℝ)) 0 := by
      exact (((hasDerivAt_id (0 : ℝ)).smul_const v).congr_deriv (one_smul ℝ v)).prodMk
        (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    have h1 := hasFDerivAt_snd.comp_hasDerivAt (𝕜 := ℝ) (0 : ℝ)
      (hGd.comp_hasDerivAt_of_eq (0 : ℝ) hl (Prod.ext (by simp) (by simp)))
    refine h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [hl.continuousAt.preimage_mem_nhds
      (show U ∈ 𝓝 ((0 : ℝ) • v, (0 : ℝ)) by rw [zero_smul]; exact hU.mem_nhds h0U)] with s hs
      using hplane _ hs rfl
  have hD : ∀ y : V × ℝ, D y = (c y.1 + y.2 • b, a * y.2) := fun y => by
    have e : y = (y.1, 0) + y.2 • (0, 1) := by simp
    conv_lhs => rw [e, map_add, map_smul]
    refine Prod.ext ?_ ?_
    · simp [c, b]
    · simp [hDv, a, mul_comm]
  have hacross : 0 < a := by
    have hl : HasDerivAt (fun s : ℝ => ((0 : V), s)) ((0 : V), (1 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : V)).prodMk (hasDerivAt_id (0 : ℝ))
    have h1 : HasDerivAt (fun s : ℝ => (G ((0 : V), s)).2) a 0 :=
      (ContinuousLinearMap.snd ℝ V ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (hGd.comp_hasDerivAt_of_eq (0 : ℝ) hl rfl)
    have h2 : 0 ≤ a := by
      refine ge_of_tendsto h1.tendsto_slope_zero_right ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (hl.continuousAt.preimage_mem_nhds (hU.mem_nhds h0U))] with s (hs : 0 < s) hsU
      have h3 : 0 < (G ((0 : V), s)).2 := by
        rw [← sign_eq_one_iff, hsign _ hsU, sign_eq_one_iff]
        exact hs
      have h4 : (G ((0 : V), (0 : ℝ))).2 = 0 := congrArg Prod.snd hG0
      rw [zero_add, h4, sub_zero]
      exact smul_nonneg (inv_nonneg.2 hs.le) h3.le
    refine h2.lt_of_ne fun h0 => ?_
    obtain ⟨y, hy⟩ := (LinearMap.equivOfDetNeZero (D : V × ℝ →ₗ[ℝ] V × ℝ) hdet.ne').surjective
      (0, 1)
    have h3 : D y = (0, 1) := hy
    rw [hD, ← h0, zero_mul] at h3
    exact zero_ne_one (congrArg Prod.snd h3)
  have hc : 0 < c.det := by
    rw [det_eq_mul_of_forall hacross.ne' hD] at hdet
    exact pos_of_mul_pos_right hdet hacross.le
  obtain ⟨γ, hγ, hγ0, hγ1, hγi⟩ := exists_path_of_det_pos hc
  -- the linear path
  let α : ℝ → ℝ := fun s => 1 - s + s * a
  have hα : ∀ s ∈ Icc (0 : ℝ) 1, min 1 a ≤ α s := fun s hs => by
    have h1 := min_le_left (1 : ℝ) a
    have h2 := min_le_right (1 : ℝ) a
    simp only [α]
    nlinarith [hs.1, hs.2]
  set κ := min 1 a
  have hκ : 0 < κ := lt_min zero_lt_one hacross
  let Γ : ℝ → V × ℝ → V × ℝ := fun s y => (γ s y.1 + s • y.2 • b, α s * y.2)
  have hΓ : ContDiff ℝ ∞ (uncurry Γ) :=
    ((hγ.comp contDiff_fst).clm_apply (contDiff_fst.comp contDiff_snd) |>.add
      (contDiff_fst.smul ((contDiff_snd.comp contDiff_snd).smul contDiff_const))).prodMk
      (((contDiff_const.sub contDiff_fst).add (contDiff_fst.mul contDiff_const)).mul
        (contDiff_snd.comp contDiff_snd))
  -- the part of second order is small near `0`
  let e : V × ℝ → V × ℝ := fun y => G y - D y
  have hec : ContinuousAt (fun y => fderiv ℝ e y) 0 := by
    have : ContDiffAt ℝ ∞ e 0 :=
      (hG.contDiffAt (hU.mem_nhds h0U)).sub D.contDiff.contDiffAt
    exact this.continuousAt_fderiv (by simp)
  have he0 : fderiv ℝ e 0 = 0 := (hGd.sub D.hasFDerivAt).fderiv.trans (sub_self D)
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (hU.mem_nhds h0U)
    (hec.preimage_mem_nhds (ball_mem_nhds (fderiv ℝ e 0) (half_pos hκ))))
  set W := ball (0 : V × ℝ) ε
  have hlip : ∀ y ∈ W, |(e y).2| ≤ κ / 2 * |y.2| := fun y hy => by
    have hy' : (y.1, (0 : ℝ)) ∈ W := by
      rw [mem_ball_zero_iff] at hy ⊢
      simpa using lt_of_le_of_lt (le_max_left ‖y.1‖ ‖y.2‖) hy
    have h1 : ‖e y - e (y.1, (0 : ℝ))‖ ≤ κ / 2 * ‖y - (y.1, (0 : ℝ))‖ := by
      refine (convex_ball (0 : V × ℝ) ε).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun x hx => ?_) (fun x hx => ?_) hy' hy
      · exact ((hG.contDiffAt (hU.mem_nhds (hεU hx).1)).differentiableAt (by simp)).sub
          D.differentiableAt
      · have := (hεU hx).2
        rw [mem_preimage, he0, mem_ball_zero_iff] at this
        exact this.le
    have h0 : (e (y.1, (0 : ℝ))).2 = 0 := by
      simp [e, hplane _ (hεU hy').1 rfl, hDv]
    calc |(e y).2| = ‖(e y - e (y.1, (0 : ℝ))).2‖ := by simp [h0]
      _ ≤ κ / 2 * ‖y - (y.1, (0 : ℝ))‖ := (norm_snd_le _).trans h1
      _ = κ / 2 * |y.2| := by
        rw [show y - (y.1, (0 : ℝ)) = (0, y.2) from Prod.ext (sub_self _) (sub_zero _)]
        simp
  -- the path of germs
  let f : ℝ → V × ℝ → V × ℝ := fun s y => Γ s y + s • e y
  have hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ W) :=
    hΓ.contDiffOn.add (contDiff_fst.contDiffOn.smul ((hG.sub D.contDiff.contDiffOn).comp
      contDiff_snd.contDiffOn fun p hp => (hεU hp.2).1))
  have hf0 : ∀ s, f s 0 = 0 := fun s => by simp [f, Γ, e, hG0]
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, Bijective (fderiv ℝ (f s) 0) := fun s hs => by
    let L : V × ℝ →L[ℝ] V × ℝ :=
      ((γ s).comp (ContinuousLinearMap.fst ℝ V ℝ) +
        s • (ContinuousLinearMap.snd ℝ V ℝ).smulRight b).prod (α s • ContinuousLinearMap.snd ℝ V ℝ)
    have hL : HasFDerivAt (Γ s) L 0 := L.hasFDerivAt
    have := hL.add ((hGd.sub D.hasFDerivAt).const_smul s)
    rw [sub_self, smul_zero, add_zero] at this
    rw [show fderiv ℝ (f s) 0 = L from HasFDerivAt.fderiv this]
    have hinj : Injective L := (injective_iff_map_eq_zero _).2 fun y hy => by
      have h1 : α s * y.2 = 0 := congrArg Prod.snd hy
      have hy2 : y.2 = 0 := (mul_eq_zero.1 h1).resolve_left (hκ.trans_le (hα s hs)).ne'
      have h2 : γ s y.1 + s • y.2 • b = 0 := congrArg Prod.fst hy
      rw [hy2, zero_smul, smul_zero, add_zero] at h2
      exact Prod.ext (hγi s (by simp [h2])) hy2
    exact ⟨hinj, (LinearMap.injective_iff_surjective (f := (L : V × ℝ →ₗ[ℝ] V × ℝ))).1 hinj⟩
  obtain ⟨Θ, τ, hΘ, hkeep, -, hτ1, hev⟩ : ∃ (Θ : ℝ → V × ℝ → V × ℝ) (τ : ℝ → ℝ),
      IsSupportedFamily O Θ ∧ KeepsSides (ContinuousLinearMap.snd ℝ V ℝ) 0 Θ ∧ τ 0 = 0 ∧
        τ 1 = 1 ∧ ∀ᶠ y in 𝓝ˢ {(0 : V × ℝ)}, ∀ t, Θ t y = f (τ t) y := by
    obtain ⟨Θ, τ, hΘ, hkeep, -, h0, h1, -, hev⟩ :=
      exists_supportedFamily_extending (K := {0}) (V := ∅) isCompact_singleton isOpen_ball
        (singleton_subset_iff.2 (mem_ball_self hε)) hf
        (fun y _ => by simp [f, Γ, α, hγ0]) hO isOpen_empty (fun s y hy => hy.1.elim)
        (fun s _ => injOn_singleton _ _)
        (fun s hs y hy => by rw [mem_singleton_iff.1 hy]; exact hder s hs)
        fun s _ y hy => Or.inl (by rw [mem_singleton_iff.1 hy, hf0]; exact h0O)
    refine ⟨Θ, τ, hΘ, hkeep _ 0 (0, 1) rfl norm_snd_mul_norm_le fun r hr y hy => ?_, h0, h1, hev⟩
    show α r * y.2 + r • (e y).2 = 0 ↔ y.2 = 0
    have h1 := hα r hr
    have h2 : |r • (e y).2| ≤ κ / 2 * |y.2| := by
      rw [smul_eq_mul, abs_mul, abs_of_nonneg hr.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hr.2).trans (hlip y hy)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h3 : α r * |y.2| = |r • (e y).2| := by
        rw [← abs_of_nonneg (hκ.le.trans h1), ← abs_mul, eq_neg_of_add_eq_zero_left h, abs_neg]
      exact abs_nonpos_iff.1 (by nlinarith [abs_nonneg y.2])
    · rw [h, abs_zero, mul_zero] at h2
      rw [h, mul_zero, zero_add]
      exact abs_nonpos_iff.1 h2
  refine ⟨Θ, hΘ, fun t y => by simpa using hkeep t y, ?_⟩
  rw [nhdsSet_singleton] at hev
  filter_upwards [hev] with y hy
  rw [hy 1, hτ1]
  show Γ 1 y + (1 : ℝ) • (G y - D y) = G y
  simp [Γ, α, hγ1, hD y]

end FurtherTheory.FloerNaturality

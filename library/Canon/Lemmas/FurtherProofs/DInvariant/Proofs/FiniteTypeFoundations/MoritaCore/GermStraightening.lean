import Canon.Lemmas.Manifold.GermExtension

/-!
# Straight isotopies of germs

A map which fixes a compact set pointwise and whose differentials there are joined to the identity
through invertible ones by segments is, near the set, the end of a compactly supported family of
diffeomorphisms which fix the set; in the plane this straightens a map at a fixed point, a loop of
such maps, and a map fixing the unit circle.

## Main results

* `FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore.exists_supportedFamily_segment`: the
  general statement.
* `FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore.exists_supportedFamily_scale`: a
  compactly supported scaling. -/

open Set Function Filter Metric Manifold

open scoped ContDiff Topology

noncomputable section

namespace FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore

/-- **Straight isotopy of a germ along a compact set.**  The family fixes the set and keeps every
linear coordinate that the germ keeps. -/
theorem exists_supportedFamily_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K W O V : Set E} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W)
    {ψ : E → E} (hψ : ContDiffOn ℝ ∞ ψ W) (hψK : ∀ y ∈ K, ψ y = y)
    (hder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ K,
      Injective fun v => (1 - s) • v + s • fderiv ℝ ψ y v)
    (hO : IsOpen O) (hV : IsOpen V) (hfix : ∀ y ∈ V ∩ W, ψ y = y) (hKO : K ⊆ O ∪ V) :
    ∃ Θ : ℝ → E → E, IsSupportedFamily O Θ ∧ (∀ t, ∀ y ∈ K, Θ t y = y) ∧
      (∀ (ℓ : E →L[ℝ] ℝ) (e : E), ℓ e = 1 → ‖ℓ‖ * ‖e‖ ≤ 1 → (∀ y ∈ W, ℓ (ψ y) = ℓ y) →
        ∀ t x, ℓ (Θ t x) = ℓ x) ∧
      ∀ᶠ y in 𝓝ˢ K, Θ 1 y = ψ y := by
  set f : ℝ → E → E := fun s y => (1 - s) • y + s • ψ y with hf
  have hfK : ∀ s, ∀ y ∈ K, f s y = y := fun s y hy => by
    rw [hf]
    simp only [hψK y hy, ← add_smul, sub_add_cancel, one_smul]
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, Bijective (fderiv ℝ (f s) y) := fun s hs y hy => by
    have h := ((hψ.differentiableOn (by simp)).differentiableAt
      (hW.mem_nhds (hKW hy))).hasFDerivAt
    have hs' : HasFDerivAt (f s)
        ((1 - s) • ContinuousLinearMap.id ℝ E + s • fderiv ℝ ψ y) y :=
      ((hasFDerivAt_id y).const_smul (1 - s)).add (h.const_smul s)
    rw [hs'.fderiv]
    exact ⟨hder s hs y hy, LinearMap.injective_iff_surjective
      (f := (((1 - s) • ContinuousLinearMap.id ℝ E + s • fderiv ℝ ψ y : E →L[ℝ] E) :
        E →ₗ[ℝ] E)).1 (hder s hs y hy)⟩
  obtain ⟨Θ, τ, hΘ, hside, -, hτ, hτ0, hτ1, hτI, hnear⟩ :=
    exists_supportedFamily_extending_keeping hK hW hKW (f := f)
      (((contDiff_const.sub contDiff_fst).smul contDiff_snd).contDiffOn.add
        (contDiff_fst.contDiffOn.smul (hψ.comp contDiff_snd.contDiffOn fun p hp => hp.2)))
      (fun y _ => by simp [hf]) hO hV
      (fun s y hy => by simp only [hf, hfix y hy, ← add_smul, sub_add_cancel, one_smul])
      (fun s _ a ha b hb h => by rwa [hfK s a ha, hfK s b hb] at h) hd
      (fun s _ y hy => by rw [hfK s y hy]; exact hKO hy)
  refine ⟨Θ, hΘ, fun t y hy => (hnear.self_of_nhdsSet y hy t).trans (hfK _ y hy),
    fun ℓ e he hle hℓ t x => ?_, ?_⟩
  · have h := hside ℓ (ℓ x) e he hle (fun r _ y hy => by
      simp only [hf, map_add, map_smul, hℓ y hy, ← add_smul, sub_add_cancel, one_smul]) t x
    rw [sub_self, sign_zero, sign_eq_zero_iff] at h
    exact sub_eq_zero.1 h
  · filter_upwards [hnear] with y hy
    simp [hy 1, hτ1, hf]

/-- A linear map of the plane that keeps the positive real axis and the upper half plane is joined
to the identity by a segment of injective maps. -/
theorem injective_segment_of_upperTriangular (L : ℂ →L[ℝ] ℂ) {a : ℝ} (ha : 0 < a)
    (hone : L 1 = a) (hI : 0 < (L Complex.I).im) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Injective fun v => (1 - s) • v + s • L v := by
  intro v w h
  set u := v - w
  have hu : (1 - s) • u + s • L u = 0 := by
    have h' := sub_eq_zero.2 (show (1 - s) • v + s • L v = (1 - s) • w + s • L w from h)
    simp only [u, map_sub, smul_sub]
    linear_combination (norm := module) h'
  have hLu : L u = u.re • (a : ℂ) + u.im • L Complex.I := by
    conv_lhs => rw [← Complex.re_add_im u]
    rw [show (u.re : ℂ) = u.re • (1 : ℂ) by simp, show ((u.im : ℂ) * Complex.I) =
      u.im • Complex.I by simp, map_add, map_smul, map_smul, hone]
  rw [hLu] at hu
  have hp : ∀ c : ℝ, 0 < c → 0 < (1 - s) + s * c := fun c hc => by
    rcases hs.1.eq_or_lt with rfl | h0
    · norm_num
    · nlinarith [hs.2, mul_pos h0 hc]
  have him : u.im = 0 := by
    have e := congrArg Complex.im hu
    simp at e
    have : u.im * ((1 - s) + s * (L Complex.I).im) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right (hp _ hI).ne'
  have hre : u.re = 0 := by
    have e := congrArg Complex.re hu
    simp [him] at e
    have : u.re * ((1 - s) + s * a) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right (hp _ ha).ne'
  exact sub_eq_zero.1 (Complex.ext hre him)

/-- **A germ at a point.**  A map that fixes the origin with a differential keeping the positive
real axis and the upper half plane is, near the origin, the end of a supported family fixing it. -/
theorem exists_supportedFamily_point {ψ : ℂ → ℂ} {W O : Set ℂ} (hW : IsOpen W) (h0W : 0 ∈ W)
    (hψ : ContDiffOn ℝ ∞ ψ W) (h0 : ψ 0 = 0) {a : ℝ} (ha : 0 < a)
    (hone : fderiv ℝ ψ 0 1 = a) (hI : 0 < (fderiv ℝ ψ 0 Complex.I).im) (hO : IsOpen O)
    (h0O : 0 ∈ O) :
    ∃ Θ : ℝ → ℂ → ℂ, IsSupportedFamily O Θ ∧ (∀ t, Θ t 0 = 0) ∧
      ∀ᶠ v in 𝓝 0, Θ 1 v = ψ v := by
  obtain ⟨Θ, hΘ, hK, -, hnear⟩ := exists_supportedFamily_segment isCompact_singleton hW
    (singleton_subset_iff.2 h0W) hψ (by simpa using h0)
    (fun s hs y hy => by
      rw [mem_singleton_iff.1 hy]
      exact injective_segment_of_upperTriangular _ ha hone hI hs)
    hO isOpen_empty (by simp) (by simpa using h0O)
  exact ⟨Θ, hΘ, fun t => hK t 0 rfl, by simpa using hnear⟩

/-- **Scaling.**  A supported family fixing the origin ends in a scaling of a closed ball. -/
theorem exists_supportedFamily_scale {r c : ℝ} (hc : 0 < c) {O : Set ℂ} (hO : IsOpen O)
    (hball : closedBall (0 : ℂ) r ⊆ O) (hball' : closedBall (0 : ℂ) (c * r) ⊆ O) :
    ∃ Θ : ℝ → ℂ → ℂ, IsSupportedFamily O Θ ∧ (∀ t, Θ t 0 = 0) ∧
      ∀ᶠ v in 𝓝ˢ (closedBall (0 : ℂ) r), Θ 1 v = c • v := by
  rcases lt_or_ge r 0 with hr | hr
  · exact ⟨fun _ x => x, IsSupportedFamily.refl O, fun _ => rfl, by
      simp [closedBall_eq_empty.2 hr]⟩
  set f : ℝ → ℂ → ℂ := fun s v => (1 + s * (c - 1)) • v with hf
  have hpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < 1 + s * (c - 1) := fun s hs => by
    rcases hs.1.eq_or_lt with rfl | h
    · norm_num
    · nlinarith [hs.2, mul_pos h hc]
  obtain ⟨Θ, τ, hΘ, -, -, -, -, hτ1, -, hnear⟩ :=
    (exists_supportedFamily_extending_keeping (isCompact_closedBall (0 : ℂ) r) isOpen_univ
      (subset_univ _) (f := f) (((contDiff_const.add (contDiff_fst.mul contDiff_const)).smul
        contDiff_snd).contDiffOn) (fun y _ => by simp [hf]) hO isOpen_empty (by simp)
      (fun s hs => fun a _ b _ h => smul_right_injective ℂ (hpos s hs).ne' h)
      (fun s hs y _ => by
        have hs' : HasFDerivAt (f s) ((1 + s * (c - 1)) • ContinuousLinearMap.id ℝ ℂ) y :=
          (hasFDerivAt_id y).const_smul (1 + s * (c - 1))
        rw [hs'.fderiv]
        exact ⟨fun a b h => smul_right_injective ℂ (hpos s hs).ne' (by simpa using h),
          fun b => ⟨(1 + s * (c - 1))⁻¹ • b,
            (smul_inv_smul₀ (hpos s hs).ne' b : (1 + s * (c - 1)) • _ = b)⟩⟩)
      fun s hs y hy => Or.inl <| by
        rw [mem_closedBall_zero_iff] at hy
        rcases le_total c 1 with h | h
        · refine hball (mem_closedBall_zero_iff.2 ?_)
          rw [norm_smul, Real.norm_of_nonneg (hpos s hs).le]
          nlinarith [norm_nonneg y, hpos s hs, mul_nonneg hs.1 (sub_nonneg.2 h)]
        · refine hball' (mem_closedBall_zero_iff.2 ?_)
          rw [norm_smul, Real.norm_of_nonneg (hpos s hs).le]
          nlinarith [norm_nonneg y, hpos s hs,
            mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 h)])
  refine ⟨Θ, hΘ, fun t => (hnear.self_of_nhdsSet 0 (mem_closedBall_self hr) t).trans
    (smul_zero _), ?_⟩
  filter_upwards [hnear] with v hv
  simp [hv 1, hτ1, hf]

end FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore

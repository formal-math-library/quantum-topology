/-
Stretching a box of the plane times the line: a thin layer becomes thick, short segments long.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.SupportedFamilyFibre

/-!
# Stretching strips

Let `D` be an open subset of the plane which contains pairwise disjoint segments of the real line,
all of the same length `2 h`.  A family of diffeomorphisms supported in the box `D × (-B, B)` takes
the layer of heights `[c - δ, c + δ]` to the layer `[-a, a]`, and in it a shorter segment with the
same midpoint to each of the given segments.  Over a given compact subset of `D` nothing else comes
to the heights `[-a, a]`.

## Main results

* `FurtherNotions.FlatCrossing.exists_stretch`.
-/

open Set Function Filter Metric
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.FlatCrossing

/-- A family of diffeomorphisms of an interval stretches a smaller interval by a given factor. -/
theorem exists_stretch_line {B a c δ : ℝ} (ha : 0 < a) (haB : a < B) (hδ : 0 < δ)
    (hδB : Icc (c - δ) (c + δ) ⊆ Ioo (-B) B) :
    ∃ Φ : ℝ → ℝ → ℝ, Manifold.IsSupportedFamily (Ioo (-B) B) Φ ∧
      ∀ z ∈ Icc (c - δ) (c + δ), Φ 1 z = a / δ * (z - c) := by
  let f : ℝ → ℝ → ℝ := fun s z => (1 - s) * z + s * (a / δ * (z - c))
  have hf : ContDiff ℝ ∞ (uncurry f) := by
    simp only [f]
    fun_prop
  have hslope : ∀ s ∈ Icc (0 : ℝ) 1, 0 < 1 - s + s * (a / δ) := fun s hs => by
    have h1 : 0 < a / δ := div_pos ha hδ
    rcases eq_or_lt_of_le hs.1 with h | h
    · simp [← h]
    · nlinarith [mul_pos h h1, hs.2]
  have hder : ∀ s z, HasDerivAt (f s) (1 - s + s * (a / δ)) z := fun s z =>
    (((hasDerivAt_id z).const_mul (1 - s)).add
      ((((hasDerivAt_id z).sub_const c).const_mul (a / δ)).const_mul s)).congr_deriv (by simp)
  obtain ⟨Φ, τ, hΦ, -, -, -, hτ1, -, h⟩ := Manifold.exists_supportedFamily_extending
    (K := Icc (c - δ) (c + δ)) (W := univ) (V := ∅) (O := Ioo (-B) B) isCompact_Icc isOpen_univ
    (subset_univ _) (f := f) hf.contDiffOn (fun y _ => by simp [f]) isOpen_Ioo isOpen_empty
    (fun _ _ hy => hy.1.elim) (fun s hs y _ z _ hyz => by
      have h2 : (1 - s + s * (a / δ)) * (y - z) = 0 := by
        simp only [f] at hyz
        linear_combination hyz
      exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (hslope s hs).ne'))
    (fun s hs y _ => by
      have h1 := (hslope s hs).ne'
      rw [(hder s y).hasFDerivAt.fderiv]
      exact ⟨fun p q hpq => by simpa [h1] using hpq, fun p => ⟨p / (1 - s + s * (a / δ)), by
        simp [h1]⟩⟩)
    fun s hs y hy => Or.inl <| by
      have h2 : |a / δ * (y - c)| ≤ a := by
        rw [abs_mul, abs_of_pos (div_pos ha hδ), div_mul_eq_mul_div, div_le_iff₀ hδ]
        exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩) ha.le
      simpa [f] using (convex_Ioo (-B) B) (hδB hy) (abs_lt.1 (h2.trans_lt haB))
        (sub_nonneg.2 hs.2) hs.1 (by ring)
  exact ⟨Φ, hΦ, fun z hz => by
    rw [h.self_of_nhdsSet z hz 1, hτ1]
    simp [f]⟩

/-- A family of diffeomorphisms of an open subset of the plane stretches disjoint segments of the
real line to segments with the same midpoints. -/
theorem exists_stretch_segments {D : Set ℂ} (hD : IsOpen D) {N : ℕ} {x w : Fin N → ℝ} {h : ℝ}
    (hw : ∀ k, 0 < w k ∧ w k ≤ h) (hhD : ∀ k, ∀ u ∈ Icc (-h) h, ((x k + u : ℝ) : ℂ) ∈ D)
    (hx : ∀ k l, k ≠ l → 2 * h < |x k - x l|) :
    ∃ Φ : ℝ → ℂ → ℂ, Manifold.IsSupportedFamily D Φ ∧
      ∀ k, ∀ u ∈ Icc (-w k) (w k), Φ 1 ((x k + u : ℝ) : ℂ) = ((x k + h / w k * u : ℝ) : ℂ) := by
  -- the segments lie in disjoint open cells
  let U : Fin N → Set ℂ := fun k => {v | ∀ l, l ≠ k → |v.re - x k| < |v.re - x l|}
  have hU : ∀ k, IsOpen (U k) := fun k => by
    simp only [U, ofPred_forall]
    exact isOpen_iInter_of_finite fun l => isOpen_iInter_of_finite fun _ =>
      isOpen_lt (by fun_prop) (by fun_prop)
  let T : ℝ → Fin N → Set ℂ := fun r k => (fun u : ℝ => ((x k + u : ℝ) : ℂ)) '' Icc (-r) r
  have hTc : ∀ r k, IsCompact (T r k) := fun r k => isCompact_Icc.image (by fun_prop)
  have hTU : ∀ k, T h k ⊆ U k := by
    rintro k _ ⟨u, hu, rfl⟩ l hl
    have h1 := hx k l (Ne.symm hl)
    have h2 : |u| ≤ h := abs_le.2 hu
    have h3 : |x k - x l| ≤ |x k + u - x l| + |u| := by
      have := abs_sub (x k + u - x l) u
      rwa [show x k + u - x l - u = x k - x l by ring] at this
    simp only [Complex.ofReal_re, add_sub_cancel_left]
    linarith
  choose χ hχ hχI hχ1 C hC hCU hχ0 using fun k =>
    Manifold.exists_contDiff_eq_one_near (hTc h k) (hU k) (hTU k)
  let f : ℝ → ℂ → ℂ := fun s v => v + ∑ k, (s * (h / w k - 1) * χ k v) • (v - (x k : ℂ))
  have hf : ContDiff ℝ ∞ (uncurry f) := contDiff_snd.add <| ContDiff.sum fun k _ =>
    ((contDiff_fst.mul contDiff_const).mul ((hχ k).comp contDiff_snd)).smul
      (contDiff_snd.sub contDiff_const)
  have hnear : ∀ s k, ∀ y ∈ T h k,
      f s =ᶠ[𝓝 y] fun v => v + (s * (h / w k - 1)) • (v - (x k : ℂ)) := fun s k y hy => by
    filter_upwards [(hχ1 k).filter_mono (nhds_le_nhdsSet hy), (hU k).mem_nhds (hTU k hy)]
      with v hv hvU
    simp only [f]
    rw [Finset.sum_eq_single k (fun l _ hl => ?_) (by simp), hv, mul_one]
    rw [hχ0 l v fun hvC => lt_asymm (hvU l hl) (hCU l hvC k (Ne.symm hl)), mul_zero, zero_smul]
  have hwT : ∀ k, T (w k) k ⊆ T h k := fun k => image_mono (Icc_subset_Icc
    (neg_le_neg (hw k).2) (hw k).2)
  have hval : ∀ s k u, u ∈ Icc (-w k) (w k) →
      f s ((x k + u : ℝ) : ℂ) = ((x k + (1 + s * (h / w k - 1)) * u : ℝ) : ℂ) := fun s k u hu => by
    rw [(hnear s k _ (hwT k ⟨u, hu, rfl⟩)).self_of_nhds]
    push_cast [Complex.real_smul]
    ring
  have hslope : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, 0 < 1 + s * (h / w k - 1) ∧
      (1 + s * (h / w k - 1)) * w k ≤ h := fun s hs k => by
    have h1 : 1 ≤ h / w k := (one_le_div (hw k).1).2 (hw k).2
    have h2 : (1 + s * (h / w k - 1)) * w k = w k + s * (h - w k) := by
      rw [add_mul, one_mul, mul_assoc, sub_mul, div_mul_cancel₀ h (hw k).1.ne', one_mul]
    refine ⟨by nlinarith [mul_nonneg hs.1 (sub_nonneg.2 h1)], ?_⟩
    rw [h2]
    nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 (hw k).2)]
  have hmaps : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, ∀ y ∈ T (w k) k, f s y ∈ T h k := by
    rintro s hs k _ ⟨u, hu, rfl⟩
    refine ⟨(1 + s * (h / w k - 1)) * u, abs_le.1 ?_, (hval s k u hu).symm⟩
    rw [abs_mul, abs_of_pos (hslope s hs k).1]
    exact (mul_le_mul_of_nonneg_left (abs_le.2 hu) (hslope s hs k).1.le).trans (hslope s hs k).2
  obtain ⟨Φ, τ, hΦ, -, -, -, hτ1, -, hΦf⟩ := Manifold.exists_supportedFamily_extending
    (K := ⋃ k, T (w k) k) (W := univ) (V := ∅) (O := D) (isCompact_iUnion fun k => hTc _ k)
    isOpen_univ (subset_univ _) (f := f) hf.contDiffOn (fun y _ => by simp [f]) hD isOpen_empty
    (fun _ _ hy => hy.1.elim) (fun s hs y hy z hz hyz => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 hy
      obtain ⟨l, hl⟩ := mem_iUnion.1 hz
      have hkl : k = l := by
        by_contra hne
        have h1 := hTU k (hmaps s hs k y hk) l (Ne.symm hne)
        rw [hyz] at h1
        exact lt_asymm h1 (hTU l (hmaps s hs l z hl) k hne)
      subst hkl
      obtain ⟨u, hu, rfl⟩ := hk
      obtain ⟨u', hu', rfl⟩ := hl
      have h1 := hyz
      simp only [hval s k _ hu, hval s k _ hu', Complex.ofReal_inj, add_right_inj] at h1
      simp only [mul_left_cancel₀ (hslope s hs k).1.ne' h1])
    (fun s hs y hy => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 hy
      have h1 := (hslope s hs k).1.ne'
      have h2 : HasFDerivAt (f s) ((1 + s * (h / w k - 1)) • ContinuousLinearMap.id ℝ ℂ) y := by
        refine HasFDerivAt.congr_of_eventuallyEq ?_ (hnear s k y (hwT k hk))
        refine ((hasFDerivAt_id y).add
          (((hasFDerivAt_id y).sub_const (x k : ℂ)).const_smul (s * (h / w k - 1)))).congr_fderiv ?_
        refine ContinuousLinearMap.ext fun p => ?_
        simp
        ring
      rw [h2.fderiv]
      exact ⟨fun p q hpq => smul_right_injective ℂ h1 hpq, fun p => ⟨_, smul_inv_smul₀ h1 p⟩⟩)
    fun s hs y hy => Or.inl <| by
      obtain ⟨k, hk⟩ := mem_iUnion.1 hy
      obtain ⟨u, hu, e⟩ := hmaps s hs k y hk
      rw [← e]
      exact hhD k u hu
  refine ⟨Φ, hΦ, fun k u hu => ?_⟩
  rw [hΦf.self_of_nhdsSet _ (mem_iUnion.2 ⟨k, u, hu, rfl⟩) 1, hτ1, hval 1 k u hu]
  congr 2
  ring

/-- **Stretching strips**: short segments of the real line over the heights `[c - δ, c + δ]` become
segments of half length `h` over the heights `[-a, a]`. -/
theorem exists_stretch {D : Set ℂ} (hD : IsOpen D) {B a c δ : ℝ} (ha : 0 < a) (haB : a < B)
    (hδ : 0 < δ) (hδB : Icc (c - δ) (c + δ) ⊆ Ioo (-B) B) {Q : Set ℂ} (hQ : IsCompact Q)
    (hQD : Q ⊆ D) {N : ℕ} {x w : Fin N → ℝ} {h : ℝ} (hw : ∀ k, 0 < w k ∧ w k ≤ h)
    (hhD : ∀ k, ∀ u ∈ Icc (-h) h, ((x k + u : ℝ) : ℂ) ∈ D)
    (hx : ∀ k l, k ≠ l → 2 * h < |x k - x l|) :
    ∃ Θ : ℝ → ℂ × ℝ → ℂ × ℝ, Manifold.IsSupportedFamily (D ×ˢ Ioo (-B) B) Θ ∧
      (∀ k, ∀ z ∈ Icc (-a) a, ∀ u ∈ Icc (-w k) (w k),
        Θ 1 ((x k + u : ℝ), c + δ / a * z) = (((x k + h / w k * u : ℝ) : ℂ), z)) ∧
      ∀ v ∈ Q, ∀ z ∈ Ioo (-B) B, (Θ 1 (v, z)).2 ∈ Icc (-a) a → z ∈ Icc (c - δ) (c + δ) := by
  obtain ⟨Φ, hΦ, hΦ1⟩ := exists_stretch_line ha haB hδ hδB
  obtain ⟨Ψ, hΨ, hΨ1⟩ := exists_stretch_segments hD hw hhD hx
  let T : Set ℂ := ⋃ k, (fun u : ℝ => ((x k + u : ℝ) : ℂ)) '' Icc (-h) h
  have hT : IsCompact T := isCompact_iUnion fun k => isCompact_Icc.image (by fun_prop)
  obtain ⟨β, hβ, -, hβ1, C, hC, hCD, hβ0⟩ := Manifold.exists_contDiff_eq_one_near (hQ.union hT) hD
    (union_subset hQD (iUnion_subset fun k => by
      rintro _ ⟨u, hu, rfl⟩
      exact hhD k u hu))
  obtain ⟨γ, hγ, -, hγ1, C', hC', hCB, hγ0⟩ := Manifold.exists_contDiff_eq_one_near
    (isCompact_Icc (a := -a) (b := a)) isOpen_Ioo
    (Icc_subset_Ioo (neg_lt_neg haB) haB : Icc (-a) a ⊆ Ioo (-B) B)
  have hback : ∀ z ∈ Icc (-a) a, c + δ / a * z ∈ Icc (c - δ) (c + δ) ∧
      Φ 1 (c + δ / a * z) = z := fun z hz => by
    have h1 : |δ / a * z| ≤ δ := by
      rw [abs_mul, abs_of_pos (div_pos hδ ha), div_mul_eq_mul_div, div_le_iff₀ ha]
      exact mul_le_mul_of_nonneg_left (abs_le.2 hz) hδ.le
    have h2 : c + δ / a * z ∈ Icc (c - δ) (c + δ) :=
      ⟨by linarith [(abs_le.1 h1).1], by linarith [(abs_le.1 h1).2]⟩
    refine ⟨h2, ?_⟩
    rw [hΦ1 _ h2]
    field_simp
    ring
  refine ⟨_, (hΨ.fibre_fst hγ hC' hCB hγ0).comp (hΦ.fibre_snd hβ hC hCD hβ0),
    fun k z hz u hu => ?_, fun v hv z _ hz => ?_⟩
  · have h1 : β ((x k + u : ℝ) : ℂ) = 1 := hβ1.self_of_nhdsSet _ (Or.inr (mem_iUnion.2 ⟨k, u,
      Icc_subset_Icc (neg_le_neg (hw k).2) (hw k).2 hu, rfl⟩))
    simp only [h1, mul_one, (hback z hz).2, hγ1.self_of_nhdsSet z hz, hΨ1 k u hu]
  · simp only [hβ1.self_of_nhdsSet v (Or.inl hv), mul_one] at hz
    have h1 := hback _ hz
    rw [← (hΦ.bijective 1).1 h1.2]
    exact h1.1

end FurtherNotions.FlatCrossing

/-
Families of bands of the plane near a point which their cores pass, or where they end.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.Heights
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.Middle

/-!
# Zones

Two bands of the plane whose cores pass the origin at the time `c` from the left half plane into the
right one, with their cross fields on the same side, are joined near `c` by a family of immersed
bands whose cores pass in the same way: the cores are interpolated linearly and pushed to the right,
and the cross field is the velocity times the interpolated ratio of cross field and velocity.
Two bands which begin in the same segment of the imaginary axis and run into the right half plane
are joined near their common end by linear interpolation.

## Main results

* `FurtherTheory.ColouredRelUnique.exists_gateZone`, `FurtherTheory.ColouredRelUnique.exists_endZone`.
-/

open Set Filter
open scoped Topology ContDiff

noncomputable section

namespace FurtherTheory.ColouredRelUnique

/-- A linear map of the plane into `ℂ` is injective when the ratio of the images of the two basic
vectors is not real. -/
theorem injective_iff_im_div_ne_zero (A : ℝ × ℝ →L[ℝ] ℂ) :
    Function.Injective A ↔ (A (0, 1) / A (1, 0)).im ≠ 0 := by
  have hA : ∀ p : ℝ × ℝ, A p = p.1 • A (1, 0) + p.2 • A (0, 1) := fun p => by
    rw [← A.map_smul, ← A.map_smul, ← A.map_add]
    congr 1
    ext <;> simp
  rw [injective_iff_map_eq_zero]
  refine ⟨fun h him => ?_, fun him p hp => ?_⟩
  · have hv : A (1, 0) ≠ 0 := fun hv => by simpa using congrArg Prod.fst (h _ hv)
    have hX : A (0, 1) = (A (0, 1) / A (1, 0)).re • A (1, 0) := by
      rw [Complex.real_smul, show ((A (0, 1) / A (1, 0)).re : ℂ) = A (0, 1) / A (1, 0) from
        Complex.ext rfl (by simp [him]), div_mul_cancel₀ _ hv]
    have := h (-(A (0, 1) / A (1, 0)).re, 1) (by rw [hA, neg_smul, one_smul, ← hX, neg_add_cancel])
    simpa using congrArg Prod.snd this
  · have hv : A (1, 0) ≠ 0 := fun hv => him (by simp [hv])
    rw [hA, Complex.real_smul, Complex.real_smul] at hp
    have h1 : (p.1 : ℂ) + p.2 * (A (0, 1) / A (1, 0)) = 0 := by
      field_simp
      linear_combination hp
    have h2 : p.2 = 0 := by
      have := congrArg Complex.im h1
      simpa [him] using this
    rw [h2] at h1
    exact Prod.ext (by simpa using h1) h2

/-- What is positive at the time `c` is positive near it, uniformly on a compact set. -/
theorem exists_pos_near {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {J : Set ℝ} (hJ : IsCompact J) {c : ℝ} {f : X × ℝ → ℝ} (hf : ContinuousOn f (K ×ˢ J))
    (h : ∀ x ∈ K, c ∈ J → 0 < f (x, c)) :
    ∃ η > 0, ∀ x ∈ K, ∀ s ∈ J, |s - c| ≤ η → 0 < f (x, s) := by
  obtain ⟨O, hO, hfO⟩ := (continuousOn_iff'.1 hf) (Ioi 0) isOpen_Ioi
  obtain ⟨η, hη, hη'⟩ := exists_pos_forall_mem (hK.prod hJ) hO
    (g := fun p : X × ℝ => |p.2 - c|) (by fun_prop) (fun _ _ => abs_nonneg _) fun p hp hp0 => by
      have hpc : p.2 = c := sub_eq_zero.1 (abs_eq_zero.1 hp0)
      have : p ∈ f ⁻¹' Ioi 0 ∩ K ×ˢ J := ⟨by
        show 0 < f (p.1, p.2)
        rw [hpc]
        exact h p.1 hp.1 (hpc ▸ hp.2), hp⟩
      exact (hfO ▸ this : p ∈ O ∩ K ×ˢ J).1
  refine ⟨η, hη, fun x hx s hs hsη => ?_⟩
  have : (x, s) ∈ O ∩ K ×ˢ J := ⟨hη' (x, s) ⟨hx, hs⟩ hsη, hx, hs⟩
  exact (hfO.symm ▸ this : (x, s) ∈ f ⁻¹' Ioi 0 ∩ K ×ˢ J).1

/-- A path with velocity near a non-zero vector is injective. -/
theorem injOn_of_deriv_near {q v : ℝ → ℂ} {J : Set ℝ} (hJ : Convex ℝ J)
    (hq : ∀ s ∈ J, HasDerivWithinAt q (v s) J s) {w : ℂ} (hw : w ≠ 0)
    (h : ∀ s ∈ J, ‖v s - w‖ ≤ ‖w‖ / 2) : InjOn q J := by
  intro x hx y hy hxy
  have hd : ∀ s ∈ J, HasDerivWithinAt (fun r => q r - r • w) (v s - w) J s := fun s hs => by
    have := (hq s hs).sub ((hasDerivWithinAt_id s J).smul_const w)
    rwa [one_smul] at this
  have hle := hJ.norm_image_sub_le_of_norm_hasDerivWithin_le hd h hx hy
  rw [hxy, show q y - y • w - (q y - x • w) = (x - y) • w by rw [sub_smul]; abel, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm y x] at hle
  have hwp : 0 < ‖w‖ := norm_pos_iff.2 hw
  exact sub_eq_zero.1 (abs_eq_zero.1 (by nlinarith [abs_nonneg (x - y)]))

/-- A real function with the sign of `s - c` does not decrease at `c`. -/
theorem deriv_nonneg_of_sign {f : ℝ → ℝ} {v c : ℝ} {J : Set ℝ}
    (hd : HasDerivWithinAt f v J c) (h0 : f c = 0)
    (hne : (𝓝[J \ {c}] c).NeBot) (h : ∀ s ∈ J, s ≠ c → 0 ≤ (s - c) * f s) : 0 ≤ v := by
  refine ge_of_tendsto (hasDerivWithinAt_iff_tendsto_slope.1 hd) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hsc : s - c ≠ 0 := sub_ne_zero.2 hs.2
  rw [slope_def_field, h0, sub_zero,
    show f s / (s - c) = (s - c) * f s / ((s - c) * (s - c)) by field_simp]
  exact div_nonneg (h s hs.1 hs.2) (mul_self_nonneg _)

/-- Interpolation of smooth maps is smooth. -/
theorem contDiffOn_interp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    {a : E → ℝ} (ha : ContDiff ℝ ∞ a) {f g : E → ℂ} (hf : ContDiffOn ℝ ∞ f S)
    (hg : ContDiffOn ℝ ∞ g S) : ContDiffOn ℝ ∞ (fun x => (1 - a x) • f x + a x • g x) S :=
  ((contDiff_const.sub ha).contDiffOn.smul hf).add (ha.contDiffOn.smul hg)

variable {c δ : ℝ} {e : ℝ → ℝ × ℝ → ℂ}

/-- **A family of bands through a gate.** -/
theorem exists_gateZone (hδ : 0 < δ)
    (he : ∀ j ∈ ({0, 1} : Set ℝ),
      ContDiffOn ℝ ∞ (e j) (Icc (c - δ) (c + δ) ×ˢ Icc (-1) 1))
    (h0 : ∀ j ∈ ({0, 1} : Set ℝ), e j (c, 0) = 0)
    (hside : ∀ j ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (c - δ) (c + δ), s ≠ c →
      0 < (s - c) * (e j (s, 0)).re)
    (hsame : 0 < (derivWithin (fun t => e 0 (c, t)) (Icc (-1) 1) 0 /
        derivWithin (fun r => e 0 (r, 0)) (Icc (c - δ) (c + δ)) c).im *
      (derivWithin (fun t => e 1 (c, t)) (Icc (-1) 1) 0 /
        derivWithin (fun r => e 1 (r, 0)) (Icc (c - δ) (c + δ)) c).im) :
    ∃ (δ' : ℝ) (G : ℝ × ℝ × ℝ → ℂ), 0 < δ' ∧ δ' ≤ δ ∧
      ContDiffOn ℝ ∞ G (Icc 0 1 ×ˢ (Icc (c - δ') (c + δ') ×ˢ Icc (-1) 1)) ∧
      (∀ j ∈ ({0, 1} : Set ℝ), ∀ p ∈ Icc (c - δ') (c + δ') ×ˢ Icc (-1 : ℝ) 1, G (j, p) = e j p) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, G (u, c, 0) = 0) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (c - δ') (c + δ'), s ≠ c →
        0 < (s - c) * (G (u, s, 0)).re) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, InjOn (fun s => G (u, s, 0)) (Icc (c - δ') (c + δ'))) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (c - δ') (c + δ'),
        (derivWithin (fun t => G (u, s, t)) (Icc (-1) 1) 0 /
          derivWithin (fun r => G (u, r, 0)) (Icc (c - δ') (c + δ')) s).im ≠ 0 := by
  let I : Set ℝ := Icc 0 1
  let T : Set ℝ := Icc (-1) 1
  let J : Set ℝ := Icc (c - δ) (c + δ)
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_Icc (by linarith)
  have hT : UniqueDiffOn ℝ T := uniqueDiffOn_Icc (by norm_num)
  have hcJ : c ∈ J := ⟨by linarith, by linarith⟩
  have h0T : (0 : ℝ) ∈ T := ⟨by norm_num, by norm_num⟩
  let v : ℝ → ℝ → ℂ := fun j s => derivWithin (fun r => e j (r, 0)) J s
  let X : ℝ → ℝ → ℂ := fun j s => derivWithin (fun t => e j (s, t)) T 0
  have hin : MapsTo (fun r : ℝ => (r, (0 : ℝ))) J (J ×ˢ T) := fun r hr => ⟨hr, h0T⟩
  have hcore : ∀ j ∈ ({0, 1} : Set ℝ), ContDiffOn ℝ ∞ (fun r => e j (r, 0)) J :=
    fun j hj => (he j hj).comp (by fun_prop) hin
  have hvd : ∀ j ∈ ({0, 1} : Set ℝ), ∀ s ∈ J, HasDerivWithinAt (fun r => e j (r, 0)) (v j s) J s :=
    fun j hj s hs => ((hcore j hj).differentiableOn (by simp) s hs).hasDerivWithinAt
  have hv : ∀ j ∈ ({0, 1} : Set ℝ), ContDiffOn ℝ ∞ (v j) J := fun j hj =>
    (hcore j hj).derivWithin hJ (by simp)
  have hX : ∀ j ∈ ({0, 1} : Set ℝ), ContDiffOn ℝ ∞ (X j) J := fun j hj =>
    (contDiffOn_derivWithin_fiber hJ hT (he j hj)).1.comp (f := fun s : ℝ => (s, (0 : ℝ)))
      (by fun_prop) hin
  have hXd : ∀ j ∈ ({0, 1} : Set ℝ), ∀ s ∈ J,
      HasDerivWithinAt (fun t => e j (s, t)) (X j s) T 0 := fun j hj s hs =>
    (contDiffOn_derivWithin_fiber hJ hT (he j hj)).2 s hs 0 h0T
  have m0 : (0 : ℝ) ∈ ({0, 1} : Set ℝ) := by simp
  have m1 : (1 : ℝ) ∈ ({0, 1} : Set ℝ) := by simp
  have hr0 : (X 0 c / v 0 c).im ≠ 0 := left_ne_zero_of_mul hsame.ne'
  have hr1 : (X 1 c / v 1 c).im ≠ 0 := right_ne_zero_of_mul hsame.ne'
  have hv0 : v 0 c ≠ 0 := fun h => hr0 (by simp [h])
  have hv1 : v 1 c ≠ 0 := fun h => hr1 (by simp [h])
  have hne : (𝓝[J \ {c}] c).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    refine closure_mono (show Ioo c (c + δ) ⊆ J \ {c} from
      fun x hx => ⟨⟨by linarith [hx.1], hx.2.le⟩, hx.1.ne'⟩) ?_
    rw [closure_Ioo (by linarith : c ≠ c + δ)]
    exact left_mem_Icc.2 (by linarith)
  have hvre : ∀ j ∈ ({0, 1} : Set ℝ), 0 ≤ (v j c).re := fun j hj =>
    deriv_nonneg_of_sign
      (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt c (hvd j hj c hcJ))
      (by simp [h0 j hj]) hne fun s hs hsc => (hside j hj s hs hsc).le
  -- the velocity of the interpolated cores
  let vu : ℝ × ℝ → ℂ := fun p => (1 - p.1) • v 0 p.2 + p.1 • v 1 p.2 + ((p.1 * (1 - p.1) : ℝ) : ℂ)
  have hvu : ContDiffOn ℝ ∞ vu (univ ×ˢ J) := by
    refine (contDiffOn_interp contDiff_fst
      ((hv 0 m0).comp contDiff_snd.contDiffOn fun p hp => hp.2)
      ((hv 1 m1).comp contDiff_snd.contDiffOn fun p hp => hp.2)).add ?_
    exact (Complex.ofRealCLM.contDiff.comp
      (contDiff_fst.mul (contDiff_const.sub contDiff_fst))).contDiffOn
  have hvu0 : ∀ u ∈ I, vu (u, c) ≠ 0 := by
    intro u hu h
    have hre := congrArg Complex.re h
    simp [vu] at hre
    rcases eq_or_lt_of_le hu.1 with h' | h'
    · subst h'
      exact hv0 (by simpa [vu] using h)
    rcases eq_or_lt_of_le hu.2 with h'' | h''
    · subst h''
      exact hv1 (by simpa [vu] using h)
    have := mul_nonneg (sub_nonneg.2 hu.2) (hvre 0 m0)
    have := mul_nonneg hu.1 (hvre 1 m1)
    have := mul_pos h' (sub_pos.2 h'')
    linarith
  -- the zone
  obtain ⟨η₁, hη₁, hnear⟩ := exists_pos_near (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (isCompact_Icc (a := c - δ) (b := c + δ)) (c := c)
    (f := fun p => ‖vu (p.1, c)‖ / 2 - ‖vu p - vu (p.1, c)‖)
    (by
      have h1 : ContinuousOn vu (Icc 0 1 ×ˢ J) :=
        hvu.continuousOn.mono (prod_mono_left (subset_univ _))
      have h2 : ContinuousOn (fun p : ℝ × ℝ => vu (p.1, c)) (Icc 0 1 ×ˢ J) :=
        h1.comp (by fun_prop) fun p hp => ⟨hp.1, hcJ⟩
      exact (h2.norm.div_const 2).sub (h1.sub h2).norm)
    fun u hu _ => by simpa using hvu0 u hu
  have hrat : ∀ j ∈ ({0, 1} : Set ℝ), (X j c / v j c).im ≠ 0 → v j c ≠ 0 → ∃ η > 0,
      ∀ s ∈ J, |s - c| ≤ η → 0 < (X j c / v j c).im * (X j s / v j s).im ∧ v j s ≠ 0 := by
    intro j hj hr hv'
    have hev : ∀ᶠ s in 𝓝[J] c, 0 < (X j c / v j c).im * (X j s / v j s).im ∧ v j s ≠ 0 := by
      refine Filter.Eventually.and ?_ (((hv j hj).continuousOn c hcJ).eventually_ne hv')
      have hc' : ContinuousWithinAt (fun s => (X j c / v j c).im * (X j s / v j s).im) J c :=
        continuousWithinAt_const.mul (Complex.continuous_im.continuousAt.comp_continuousWithinAt
          (((hX j hj).continuousOn c hcJ).div ((hv j hj).continuousOn c hcJ) hv'))
      exact hc'.tendsto.eventually (lt_mem_nhds (mul_self_pos.2 hr))
    obtain ⟨η, hη, hη'⟩ := Metric.mem_nhdsWithin_iff.1 hev
    refine ⟨η / 2, half_pos hη, fun s hs hsη => hη' ⟨?_, hs⟩⟩
    rw [Metric.mem_ball, Real.dist_eq]
    linarith
  obtain ⟨η₂, hη₂, h2⟩ := hrat 0 m0 hr0 hv0
  obtain ⟨η₃, hη₃, h3⟩ := hrat 1 m1 hr1 hv1
  set δ' := min δ (min η₁ (min η₂ η₃))
  have hδ' : 0 < δ' := lt_min hδ (lt_min hη₁ (lt_min hη₂ hη₃))
  let J' : Set ℝ := Icc (c - δ') (c + δ')
  have hJ' : J' ⊆ J := Icc_subset_Icc (by linarith [min_le_left δ (min η₁ (min η₂ η₃))])
    (by linarith [min_le_left δ (min η₁ (min η₂ η₃))])
  have habs : ∀ s ∈ J', |s - c| ≤ η₁ ∧ |s - c| ≤ η₂ ∧ |s - c| ≤ η₃ := fun s hs => by
    have : |s - c| ≤ δ' := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    simpa [δ', le_min_iff] using (le_min_iff.1 this).2
  have hIJ : ∀ u ∈ I, ∀ s ∈ J', vu (u, s) ≠ 0 := by
    intro u hu s hs h
    have := hnear u hu s (hJ' hs) (habs s hs).1
    have hpos : 0 < ‖vu (u, c)‖ := norm_pos_iff.2 (hvu0 u hu)
    simp [h] at this
    linarith
  have hX0 : ∀ j ∈ ({0, 1} : Set ℝ), ∀ s ∈ J', X j s ≠ 0 ∧ v j s ≠ 0 := by
    rintro j (rfl | rfl) s hs
    · exact ⟨fun h => by have := (h2 s (hJ' hs) (habs s hs).2.1).1; simp [h] at this,
        (h2 s (hJ' hs) (habs s hs).2.1).2⟩
    · exact ⟨fun h => by have := (h3 s (hJ' hs) (habs s hs).2.2).1; simp [h] at this,
        (h3 s (hJ' hs) (habs s hs).2.2).2⟩
  let r : ℝ × ℝ → ℂ := fun p => (1 - p.1) • (X 0 p.2 / v 0 p.2) + p.1 • (X 1 p.2 / v 1 p.2)
  have hrim : ∀ u ∈ I, ∀ s ∈ J', (r (u, s)).im ≠ 0 := by
    intro u hu s hs h
    have a2 := (h2 s (hJ' hs) (habs s hs).2.1).1
    have a3 := (h3 s (hJ' hs) (habs s hs).2.2).1
    set α := (X 0 c / v 0 c).im
    set β := (X 1 c / v 1 c).im
    set γ := (X 0 s / v 0 s).im
    set ε := (X 1 s / v 1 s).im
    have hge : 0 < γ * ε := by
      have hsame' : 0 < α * β := hsame
      by_contra hn
      nlinarith [mul_pos a2 a3, mul_nonneg hsame'.le (neg_nonneg.2 (not_lt.1 hn))]
    have h' : (1 - u) * γ + u * ε = 0 := by simpa [r, γ, ε] using h
    have hγ2 : 0 < γ * γ := mul_self_pos.2 (left_ne_zero_of_mul hge.ne')
    have hkey : (1 - u) * (γ * γ) + u * (γ * ε) = 0 := by linear_combination γ * h'
    rcases eq_or_lt_of_le hu.1 with hu0 | hu0
    · subst hu0; linarith
    · have := mul_pos hu0 hge
      have := mul_nonneg (sub_nonneg.2 hu.2) hγ2.le
      linarith
  -- the family
  let q : ℝ × ℝ → ℂ := fun p =>
    (1 - p.1) • e 0 (p.2, 0) + p.1 • e 1 (p.2, 0) + ((p.1 * (1 - p.1) * (p.2 - c) : ℝ) : ℂ)
  let Xu : ℝ × ℝ → ℂ := fun p => vu p * r p
  let G : ℝ × ℝ × ℝ → ℂ := fun p => q (p.1, p.2.1) +
    ((1 - p.1) • ((e 0 p.2 - e 0 (p.2.1, 0)) * (Xu (p.1, p.2.1) / X 0 p.2.1)) +
      p.1 • ((e 1 p.2 - e 1 (p.2.1, 0)) * (Xu (p.1, p.2.1) / X 1 p.2.1)))
  have hG0 : ∀ u s, G (u, s, 0) = q (u, s) := fun u s => by simp [G]
  have hqd : ∀ u s, s ∈ J → HasDerivWithinAt (fun x => q (u, x)) (vu (u, s)) J s := by
    intro u s hs
    have h1 : HasDerivWithinAt (fun x : ℝ => ((u * (1 - u) * (x - c) : ℝ) : ℂ))
        ((u * (1 - u) : ℝ) : ℂ) J s := by
      simpa using (((hasDerivWithinAt_id s J).sub_const c).const_mul (u * (1 - u))).ofReal_comp
    exact (((hvd 0 m0 s hs).const_smul (1 - u)).add ((hvd 1 m1 s hs).const_smul u)).add h1
  have hq : ContDiffOn ℝ ∞ q (univ ×ˢ J) := by
    refine (contDiffOn_interp contDiff_fst
      ((hcore 0 m0).comp contDiff_snd.contDiffOn fun p hp => hp.2)
      ((hcore 1 m1).comp contDiff_snd.contDiffOn fun p hp => hp.2)).add ?_
    exact (Complex.ofRealCLM.contDiff.comp (by fun_prop :
      ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 * (1 - p.1) * (p.2 - c))).contDiffOn
  refine ⟨δ', G, hδ', min_le_left _ _, ?_, ?_, fun u hu => ?_, fun u hu s hs hsc => ?_,
    fun u hu => ?_, fun u hu s hs => ?_⟩
  · let D : Set (ℝ × ℝ × ℝ) := I ×ˢ (J' ×ˢ T)
    let pr : ℝ × ℝ × ℝ → ℝ × ℝ := fun p => (p.1, p.2.1)
    have hpr : ContDiff ℝ ∞ pr := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
    have hs' : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := contDiff_fst.comp contDiff_snd
    have hXu : ContDiffOn ℝ ∞ Xu (I ×ˢ J') := by
      refine (hvu.mono (prod_mono (subset_univ _) hJ')).mul (contDiffOn_interp contDiff_fst ?_ ?_)
      · exact (contDiffOn_div ((hX 0 m0).mono hJ') ((hv 0 m0).mono hJ')
          fun s hs => (hX0 0 m0 s hs).2).comp contDiff_snd.contDiffOn fun p hp => hp.2
      · exact (contDiffOn_div ((hX 1 m1).mono hJ') ((hv 1 m1).mono hJ')
          fun s hs => (hX0 1 m1 s hs).2).comp contDiff_snd.contDiffOn fun p hp => hp.2
    have hterm : ∀ j ∈ ({0, 1} : Set ℝ), ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ =>
        (e j p.2 - e j (p.2.1, 0)) * (Xu (p.1, p.2.1) / X j p.2.1)) D := fun j hj =>
      (((he j hj).comp contDiff_snd.contDiffOn fun p hp => ⟨hJ' hp.2.1, hp.2.2⟩).sub
        ((hcore j hj).comp hs'.contDiffOn fun p hp => hJ' hp.2.1)).mul
        (contDiffOn_div (hXu.comp hpr.contDiffOn fun p hp => ⟨hp.1, hp.2.1⟩)
          ((hX j hj).comp hs'.contDiffOn fun p hp => hJ' hp.2.1)
          fun p hp => (hX0 j hj _ hp.2.1).1)
    exact (hq.comp hpr.contDiffOn fun p hp => ⟨mem_univ _, hJ' hp.2.1⟩).add
      (contDiffOn_interp contDiff_fst (hterm 0 m0) (hterm 1 m1))
  · rintro j hj ⟨s, t⟩ ⟨hs, -⟩
    have hXj : Xu (j, s) / X j s = 1 := by
      obtain ⟨hXs, hvs⟩ := hX0 j hj s hs
      rcases hj with rfl | rfl <;>
        (simp [Xu, vu, r]; field_simp)
    rcases hj with rfl | rfl <;> simp [G, q, hXj]
  · rw [hG0]
    simp [q, h0 0 m0, h0 1 m1]
  · rw [hG0]
    have a0 := hside 0 m0 s (hJ' hs) hsc
    have a1 := hside 1 m1 s (hJ' hs) hsc
    have h2' : 0 ≤ u * (1 - u) * ((s - c) * (s - c)) :=
      mul_nonneg (mul_nonneg hu.1 (sub_nonneg.2 hu.2)) (mul_self_nonneg _)
    have h3' : 0 < (1 - u) * ((s - c) * (e 0 (s, 0)).re) + u * ((s - c) * (e 1 (s, 0)).re) := by
      rcases eq_or_lt_of_le hu.1 with h | h
      · subst h; simpa using a0
      · have := mul_pos h a1
        have := mul_nonneg (sub_nonneg.2 hu.2) a0.le
        linarith
    have he' : (s - c) * (q (u, s)).re = ((1 - u) * ((s - c) * (e 0 (s, 0)).re) +
        u * ((s - c) * (e 1 (s, 0)).re)) + u * (1 - u) * ((s - c) * (s - c)) := by
      simp [q]; ring
    linarith
  · simp only [hG0]
    refine injOn_of_deriv_near (convex_Icc _ _) (fun x hx => (hqd u x (hJ' hx)).mono hJ')
      (hvu0 u hu) fun x hx => ?_
    exact (sub_pos.1 (hnear u hu x (hJ' hx) (habs x hx).1)).le
  · have hd1 : derivWithin (fun x => G (u, x, 0)) J' s = vu (u, s) := by
      simp only [hG0]
      exact ((hqd u s (hJ' hs)).mono hJ').derivWithin (uniqueDiffOn_Icc (by linarith) s hs)
    have hd2 : derivWithin (fun t => G (u, s, t)) T 0 = Xu (u, s) := by
      have hterm : ∀ j ∈ ({0, 1} : Set ℝ), HasDerivWithinAt
          (fun t => (e j (s, t) - e j (s, 0)) * (Xu (u, s) / X j s)) (Xu (u, s)) T 0 := fun j hj => by
        have := ((hXd j hj s (hJ' hs)).sub_const (e j (s, 0))).mul_const (Xu (u, s) / X j s)
        rwa [mul_div_cancel₀ _ (hX0 j hj s hs).1] at this
      have h := ((hasDerivWithinAt_const (0 : ℝ) T (q (u, s))).add
        (((hterm 0 m0).const_smul (1 - u)).add ((hterm 1 m1).const_smul u))).congr_deriv
        (show (0 : ℂ) + ((1 - u) • Xu (u, s) + u • Xu (u, s)) = Xu (u, s) by simp; ring)
      exact h.derivWithin (hT 0 h0T)
    rw [hd1, hd2, show Xu (u, s) / vu (u, s) = r (u, s) from mul_div_cancel_left₀ _ (hIJ u hu s hs)]
    exact hrim u hu s hs

/-- **A family of bands at a common end.** -/
theorem exists_endZone (hδ : 0 < δ)
    (he : ∀ j ∈ ({0, 1} : Set ℝ), ContDiffOn ℝ ∞ (e j) (Icc c (c + δ) ×ˢ Icc (-1) 1))
    (hend : ∀ t ∈ Icc (-1 : ℝ) 1, e 0 (c, t) = e 1 (c, t) ∧ (e 0 (c, t)).re = 0)
    (hside : ∀ j ∈ ({0, 1} : Set ℝ), ∀ s ∈ Ioc c (c + δ), ∀ t ∈ Icc (-1 : ℝ) 1,
      0 < (e j (s, t)).re)
    (himm : ∀ j ∈ ({0, 1} : Set ℝ), ∀ t ∈ Icc (-1 : ℝ) 1,
      (derivWithin (fun r => e j (c, r)) (Icc (-1) 1) t /
        derivWithin (fun r => e j (r, t)) (Icc c (c + δ)) c).im ≠ 0) :
    ∃ (δ' : ℝ) (G : ℝ × ℝ × ℝ → ℂ), 0 < δ' ∧ δ' ≤ δ ∧
      ContDiffOn ℝ ∞ G (Icc 0 1 ×ˢ (Icc c (c + δ') ×ˢ Icc (-1) 1)) ∧
      (∀ j ∈ ({0, 1} : Set ℝ), ∀ p ∈ Icc c (c + δ') ×ˢ Icc (-1 : ℝ) 1, G (j, p) = e j p) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, G (u, c, t) = e 0 (c, t)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioc c (c + δ'), ∀ t ∈ Icc (-1 : ℝ) 1, 0 < (G (u, s, t)).re) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, InjOn (fun s => G (u, s, 0)) (Icc c (c + δ'))) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc c (c + δ'), ∀ t ∈ Icc (-1 : ℝ) 1,
        (derivWithin (fun r => G (u, s, r)) (Icc (-1) 1) t /
          derivWithin (fun r => G (u, r, t)) (Icc c (c + δ')) s).im ≠ 0 := by
  let I : Set ℝ := Icc 0 1
  let T : Set ℝ := Icc (-1) 1
  let J : Set ℝ := Icc c (c + δ)
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_Icc (by linarith)
  have hT : UniqueDiffOn ℝ T := uniqueDiffOn_Icc (by norm_num)
  have hcJ : c ∈ J := left_mem_Icc.2 (by linarith)
  have h0T : (0 : ℝ) ∈ T := ⟨by norm_num, by norm_num⟩
  have m0 : (0 : ℝ) ∈ ({0, 1} : Set ℝ) := by simp
  have m1 : (1 : ℝ) ∈ ({0, 1} : Set ℝ) := by simp
  let X : ℝ → ℝ × ℝ → ℂ := fun j p => derivWithin (fun r => e j (p.1, r)) T p.2
  let v : ℝ → ℝ × ℝ → ℂ := fun j p => derivWithin (fun r => e j (r, p.2)) J p.1
  have hX : ∀ j ∈ ({0, 1} : Set ℝ), ContDiffOn ℝ ∞ (X j) (J ×ˢ T) ∧
      ∀ p ∈ J ×ˢ T, HasDerivWithinAt (fun r => e j (p.1, r)) (X j p) T p.2 := fun j hj =>
    ⟨(contDiffOn_derivWithin_fiber hJ hT (he j hj)).1,
      fun p hp => (contDiffOn_derivWithin_fiber hJ hT (he j hj)).2 p.1 hp.1 p.2 hp.2⟩
  have hswap : ∀ j ∈ ({0, 1} : Set ℝ),
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => e j (p.2, p.1)) (T ×ˢ J) := fun j hj =>
    (he j hj).comp (by fun_prop) fun p hp => ⟨hp.2, hp.1⟩
  have hv : ∀ j ∈ ({0, 1} : Set ℝ), ContDiffOn ℝ ∞ (v j) (J ×ˢ T) ∧
      ∀ p ∈ J ×ˢ T, HasDerivWithinAt (fun r => e j (r, p.2)) (v j p) J p.1 := fun j hj =>
    ⟨(contDiffOn_derivWithin_fiber hT hJ (hswap j hj)).1.comp (f := Prod.swap)
        (contDiff_snd.prodMk contDiff_fst).contDiffOn
        fun p hp => ⟨hp.2, hp.1⟩,
      fun p hp => (contDiffOn_derivWithin_fiber hT hJ (hswap j hj)).2 p.2 hp.2 p.1 hp.1⟩
  have hXc : ∀ t ∈ T, X 1 (c, t) = X 0 (c, t) ∧ (X 0 (c, t)).re = 0 := fun t ht => by
    refine ⟨derivWithin_congr (fun r hr => (hend r hr).1.symm) (hend t ht).1.symm, ?_⟩
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t ((hX 0 m0).2 (c, t) ⟨hcJ, ht⟩)
    have h0 : HasDerivWithinAt (fun r => (e 0 (c, r)).re) 0 T t :=
      (hasDerivWithinAt_const t T (0 : ℝ)).congr (fun r hr => (hend r hr).2) (hend t ht).2
    exact (h.derivWithin (hT t ht)).symm.trans (h0.derivWithin (hT t ht))
  have hne : (𝓝[J \ {c}] c).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    refine closure_mono (show Ioo c (c + δ) ⊆ J \ {c} from
      fun x hx => ⟨⟨hx.1.le, hx.2.le⟩, hx.1.ne'⟩) ?_
    rw [closure_Ioo (by linarith : c ≠ c + δ)]
    exact left_mem_Icc.2 (by linarith)
  have hvre : ∀ j ∈ ({0, 1} : Set ℝ), ∀ t ∈ T, 0 < (v j (c, t)).re := by
    intro j hj t ht
    have hre0 : (e j (c, t)).re = 0 := by
      rcases hj with rfl | rfl
      · exact (hend t ht).2
      · rw [← (hend t ht).1]; exact (hend t ht).2
    have hge := deriv_nonneg_of_sign
      (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt c ((hv j hj).2 (c, t) ⟨hcJ, ht⟩))
      (by simpa using hre0) hne fun s hs hsc => (mul_pos (sub_pos.2 (lt_of_le_of_ne hs.1 (Ne.symm hsc)))
        (hside j hj s ⟨lt_of_le_of_ne hs.1 (Ne.symm hsc), hs.2⟩ t ht)).le
    refine hge.lt_of_ne fun h => himm j hj t ht ?_
    have hX' : (X j (c, t)).re = 0 := by
      rcases hj with rfl | rfl
      · exact (hXc t ht).2
      · rw [(hXc t ht).1]; exact (hXc t ht).2
    have h' : (v j (c, t)).re = 0 := h.symm
    show (X j (c, t) / v j (c, t)).im = 0
    simp [Complex.div_im, hX', h']
  have hX0 : ∀ t ∈ T, (X 0 (c, t)).im ≠ 0 := fun t ht h => by
    refine himm 0 m0 t ht ?_
    show (X 0 (c, t) / v 0 (c, t)).im = 0
    rw [show X 0 (c, t) = 0 from Complex.ext (hXc t ht).2 h, zero_div, Complex.zero_im]
  let Xu : ℝ × ℝ × ℝ → ℂ := fun p => (1 - p.1) • X 0 p.2 + p.1 • X 1 p.2
  let vu : ℝ × ℝ × ℝ → ℂ := fun p => (1 - p.1) • v 0 p.2 + p.1 • v 1 p.2
  have hXu : ∀ u t, t ∈ T → Xu (u, c, t) = X 0 (c, t) := fun u t ht => by
    simp [Xu, (hXc t ht).1]; ring
  have hvu : ∀ u ∈ I, ∀ t ∈ T, 0 < (vu (u, c, t)).re := fun u hu t ht => by
    have a0 := hvre 0 m0 t ht
    have a1 := hvre 1 m1 t ht
    simp [vu]
    rcases eq_or_lt_of_le hu.1 with h | h
    · subst h; simpa using a0
    · have := mul_pos h a1
      have := mul_nonneg (sub_nonneg.2 hu.2) a0.le
      linarith
  -- the zone
  let K : Set (ℝ × ℝ) := I ×ˢ T
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hj2 : ∀ f : ℝ → ℝ × ℝ → ℂ, (∀ j ∈ ({0, 1} : Set ℝ), ContDiffOn ℝ ∞ (f j) (J ×ˢ T)) →
      ContinuousOn (fun q : (ℝ × ℝ) × ℝ =>
        (1 - q.1.1) • f 0 (q.2, q.1.2) + q.1.1 • f 1 (q.2, q.1.2)) (K ×ˢ J) := fun f hf =>
    ((continuous_const.sub (continuous_fst.comp continuous_fst)).continuousOn.smul
      ((hf 0 m0).continuousOn.comp (f := fun q : (ℝ × ℝ) × ℝ => (q.2, q.1.2)) (by fun_prop)
        fun q hq => ⟨hq.2, hq.1.2⟩)).add
    ((continuous_fst.comp continuous_fst).continuousOn.smul
      ((hf 1 m1).continuousOn.comp (f := fun q : (ℝ × ℝ) × ℝ => (q.2, q.1.2)) (by fun_prop)
        fun q hq => ⟨hq.2, hq.1.2⟩))
  have hvuc : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => vu (q.1.1, q.2, q.1.2)) (K ×ˢ J) :=
    hj2 v fun j hj => (hv j hj).1
  have hXuc : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => Xu (q.1.1, q.2, q.1.2)) (K ×ˢ J) :=
    hj2 X fun j hj => (hX j hj).1
  obtain ⟨η₁, hη₁, h1⟩ := exists_pos_near hK (isCompact_Icc (a := c) (b := c + δ)) (c := c)
    (f := fun q => (Xu (q.1.1, q.2, q.1.2) * (starRingEnd ℂ) (vu (q.1.1, q.2, q.1.2))).im *
      (Xu (q.1.1, c, q.1.2) * (starRingEnd ℂ) (vu (q.1.1, c, q.1.2))).im)
    (by
      have hA : ContinuousOn (fun q : (ℝ × ℝ) × ℝ =>
          (Xu (q.1.1, q.2, q.1.2) * (starRingEnd ℂ) (vu (q.1.1, q.2, q.1.2))).im) (K ×ˢ J) :=
        Complex.continuous_im.comp_continuousOn
          (hXuc.mul (Complex.continuous_conj.comp_continuousOn hvuc))
      exact hA.mul (hA.comp (f := fun q : (ℝ × ℝ) × ℝ => (q.1, c)) (by fun_prop)
        fun q hq => ⟨hq.1, hcJ⟩))
    fun x hx _ => by
      refine mul_self_pos.2 ?_
      rw [hXu _ _ hx.2]
      simp [(hXc x.2 hx.2).2, hX0 x.2 hx.2, (hvu x.1 hx.1 x.2 hx.2).ne']
  obtain ⟨η₂, hη₂, h2⟩ := exists_pos_near (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (isCompact_Icc (a := c) (b := c + δ)) (c := c)
    (f := fun p => ‖vu (p.1, c, 0)‖ / 2 - ‖vu (p.1, p.2, 0) - vu (p.1, c, 0)‖)
    (by
      have ha : ContinuousOn (fun p : ℝ × ℝ => vu (p.1, p.2, 0)) (I ×ˢ J) :=
        hvuc.comp (f := fun p : ℝ × ℝ => ((p.1, (0 : ℝ)), p.2)) (by fun_prop)
          fun p hp => ⟨⟨hp.1, h0T⟩, hp.2⟩
      have hb : ContinuousOn (fun p : ℝ × ℝ => vu (p.1, c, 0)) (I ×ˢ J) :=
        ha.comp (f := fun p : ℝ × ℝ => (p.1, c)) (by fun_prop) fun p hp => ⟨hp.1, hcJ⟩
      exact (hb.norm.div_const 2).sub (ha.sub hb).norm)
    fun u hu _ => by
      have h := hvu u hu 0 h0T
      have : vu (u, c, 0) ≠ 0 := fun h' => by simp [h'] at h
      simpa using this
  set δ' := min δ (min η₁ η₂)
  have hδ' : 0 < δ' := lt_min hδ (lt_min hη₁ hη₂)
  let J' : Set ℝ := Icc c (c + δ')
  have hJ' : J' ⊆ J := Icc_subset_Icc_right (by linarith [min_le_left δ (min η₁ η₂)])
  have habs : ∀ s ∈ J', |s - c| ≤ η₁ ∧ |s - c| ≤ η₂ := fun s hs => by
    have : |s - c| ≤ δ' := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact le_min_iff.1 (le_min_iff.1 this).2
  let G : ℝ × ℝ × ℝ → ℂ := fun p => (1 - p.1) • e 0 p.2 + p.1 • e 1 p.2
  have hGs : ∀ u s t, s ∈ J → t ∈ T →
      HasDerivWithinAt (fun x => G (u, x, t)) (vu (u, s, t)) J s := fun u s t hs ht =>
    (((hv 0 m0).2 (s, t) ⟨hs, ht⟩).const_smul (1 - u)).add
      (((hv 1 m1).2 (s, t) ⟨hs, ht⟩).const_smul u)
  refine ⟨δ', G, hδ', min_le_left _ _, ?_, ?_, fun u hu t ht => ?_, fun u hu s hs t ht => ?_,
    fun u hu => ?_, fun u hu s hs t ht => ?_⟩
  · exact contDiffOn_interp contDiff_fst
      ((he 0 m0).comp contDiff_snd.contDiffOn fun p hp => ⟨hJ' hp.2.1, hp.2.2⟩)
      ((he 1 m1).comp contDiff_snd.contDiffOn fun p hp => ⟨hJ' hp.2.1, hp.2.2⟩)
  · rintro j (rfl | rfl) p - <;> simp [G]
  · simp [G, ← (hend t ht).1]; ring
  · have hs' : s ∈ Ioc c (c + δ) := ⟨hs.1, (hJ' ⟨hs.1.le, hs.2⟩).2⟩
    have a0 := hside 0 m0 s hs' t ht
    have a1 := hside 1 m1 s hs' t ht
    simp [G]
    rcases eq_or_lt_of_le hu.1 with h | h
    · subst h; simpa using a0
    · have := mul_pos h a1
      have := mul_nonneg (sub_nonneg.2 hu.2) a0.le
      linarith
  · refine injOn_of_deriv_near (w := vu (u, c, 0)) (convex_Icc _ _)
      (fun x hx => (hGs u x 0 (hJ' hx) h0T).mono hJ') ?_
      fun x hx => (sub_pos.1 (h2 u hu x (hJ' hx) (habs x hx).2)).le
    intro h
    have := hvu u hu 0 h0T
    simp [h] at this
  · have hd1 : derivWithin (fun x => G (u, x, t)) J' s = vu (u, s, t) :=
      ((hGs u s t (hJ' hs) ht).mono hJ').derivWithin (uniqueDiffOn_Icc (by linarith) s hs)
    have hd2 : derivWithin (fun r => G (u, s, r)) T t = Xu (u, s, t) :=
      ((((hX 0 m0).2 (s, t) ⟨hJ' hs, ht⟩).const_smul (1 - u)).add
        (((hX 1 m1).2 (s, t) ⟨hJ' hs, ht⟩).const_smul u)).derivWithin (hT t ht)
    rw [hd1, hd2, div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.im_mul_ofReal]
    have hp := h1 (u, t) ⟨hu, ht⟩ s (hJ' hs) (habs s hs).1
    refine mul_ne_zero (left_ne_zero_of_mul hp.ne') (inv_ne_zero ?_)
    intro h0
    simp [Complex.normSq_eq_zero.1 h0] at hp

end FurtherTheory.ColouredRelUnique

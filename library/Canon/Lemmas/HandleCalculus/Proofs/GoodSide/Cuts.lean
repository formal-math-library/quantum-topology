/-
Cuts through given points above a backward invariant set.
-/
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.Uniqueness

/-!
# Cuts through given points above a good domain

A cut with a closed backward invariant set below is retimed along the orbits near a crossed point
outside the set so as to pass through it, keeping its level off the set: the new level meets an
orbit between two of its points outside the set, and the points after those are outside too. So
through every crossed point outside a good domain passes a splitting with the domain below which
near the point is a level of the function.

## Main results

* `HandleCalculus.exists_retimed_off`: the retimed cut;
* `HandleCalculus.exists_blend_sign`: blending without changing the signs;
* `HandleCalculus.IsGoodDomain.exists_eq_sub_nhds`: the splitting through the point.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace HandleCalculus

open Canon

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M] {X : M → EuclideanSpace ℝ (Fin n)}
  {φ : ℝ → M → M} {h k : M → ℝ} {N : Set M}

/-- A cut above a closed backward invariant set is changed along the orbits near a crossed point
outside it, on a compact set only, so as to have there the signs of another cut through the point,
its level staying off the set. -/
theorem exists_retimed_off (hh : IsFlowCut X h) (hk : IsFlowCut X k)
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    (hφ : IsFlowOf φ X) {p : M} (hp : p ∈ IsFlowCut.crossed φ h) (hp' : k p = 0) (hNc : IsClosed N)
    (hinv : ∀ x ∈ N, ∀ t ≤ 0, φ t x ∈ N) (hN : ∀ x ∈ N, h x < 0) (hpN : p ∉ N) :
    ∃ h', IsFlowCut X h' ∧ (∀ q, X q = 0 → h' q = h q) ∧ (∀ x, h' x = 0 → x ∉ N) ∧
      (∃ K, IsCompact K ∧ ∀ x ∉ K, h' x = h x) ∧
      ∀ᶠ x in 𝓝 p, (0 < h' x ↔ 0 < k x) ∧ (h' x = 0 ↔ k x = 0) := by
  set D := IsFlowCut.crossed φ h
  set T₀ := IsFlowCut.crossTime φ h
  set T₁ := IsFlowCut.crossTime φ k
  have hafter : ∀ x, x ∉ N → ∀ t, 0 ≤ t → φ t x ∉ N := fun x hx t ht hm => hx <| by
    have := hinv _ hm (-t) (neg_nonpos.2 ht)
    rwa [hφ.neg_apply] at this
  have hpE : p ∈ IsFlowCut.crossed φ k := ⟨0, by rwa [hφ.map_zero]⟩
  have hT₁ : T₁ p = 0 := (hk.eq_zero_iff hφ hpE).1 hp'
  have hDo : IsOpen D := isOpen_iff_mem_nhds.2 fun x hx => (hh.contMDiffAt_crossTime hφ hx).1
  set y₀ : M := φ (-T₀ p) p
  have hy₀E := hk.crossTime_flow hφ hpE (-T₀ p)
  have hT₁y : T₁ y₀ = -T₀ p := by simp [y₀, T₁, hy₀E.2, show IsFlowCut.crossTime φ k p = 0 from hT₁]
  set C : ℝ := |T₀ p| + 1
  have hC : 0 < C := by positivity
  let θ : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  obtain ⟨B, hB⟩ := θ.hasCompactSupport.deriv.exists_bound_of_continuous
    ((θ.contDiff (n := 1)).continuous_deriv le_rfl)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  set Λ : ℝ := C * (B + 1)
  have hΛ : 0 < Λ := by positivity
  have hCΛ : C ≤ Λ := le_mul_of_one_le_right hC.le (by linarith)
  -- the orbits on which the crossing point of `k` is near `p`
  have hgood : ∀ᶠ y in 𝓝 y₀, y ∈ D ∧ y ∈ IsFlowCut.crossed φ k ∧ |T₁ y| < C ∧
      φ (-T₁ y) y ∉ N := by
    have hc := (hk.contMDiffAt_crossTime hφ hy₀E.1).2
    have hft : ContinuousAt (fun y => φ (-T₁ y) y) y₀ :=
      hφ.continuous.continuousAt.comp (hc.continuousAt.neg.prodMk continuousAt_id)
    have hp₀ : φ (-T₁ y₀) y₀ = p := by
      rw [hT₁y, neg_neg]
      simpa using (hφ.neg_apply (-T₀ p) p)
    filter_upwards [hDo.mem_nhds (hh.crossTime_flow hφ hp _).1,
      (hk.contMDiffAt_crossTime hφ hy₀E.1).1,
      hc.continuousAt.abs.eventually (eventually_lt_nhds (show |T₁ y₀| < C by
        rw [hT₁y, abs_neg]; exact lt_add_one _)),
      hft.eventually (hNc.isOpen_compl.mem_nhds (x := φ (-T₁ y₀) y₀) (by rwa [hp₀]))]
      with y a b c d using ⟨a, b, c, d⟩
  have := Manifold.locallyCompact_of_finiteDimensional (I := 𝓡 n) (M := M)
  obtain ⟨S, hS, hyS⟩ := exists_compact_mem_nhds y₀
  obtain ⟨W, hWS, hWo, hyW⟩ := eventually_nhds_iff.1 (hgood.and hyS)
  have hW := fun y hy => (hWS y hy).1
  obtain ⟨η, hη0, hη1, hη01⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 n)
    (n := (⊤ : ℕ∞)) hWo.isClosed_compl (isClosed_singleton (x := y₀))
    (disjoint_singleton_right.2 fun h' => h' hyW)
  have hηW : tsupport (η : M → ℝ) ⊆ W := fun y hy => by
    by_contra hyW'
    exact (notMem_tsupport_iff_eventuallyEq.2
      (eventually_nhdsSet_iff_forall.1 hη0 y hyW')) hy
  set w : M → ℝ := fun y => η y * -T₁ y
  have hws : tsupport w ⊆ W := (tsupport_mul_subset_left).trans hηW
  have hw : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w := contMDiff_of_tsupport fun y hy =>
    η.contMDiff.contMDiffAt.mul (hk.contMDiffAt_crossTime hφ (hW y (hws hy)).2.1).2.neg
  have hwb : ∀ y, |w y| ≤ C := fun y => by
    by_cases hy : w y = 0
    · rw [hy, abs_zero]; exact hC.le
    · have hyW' := hW y (hws (subset_tsupport _ hy))
      simp only [w, abs_mul, abs_neg]
      refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans hyW'.2.2.1.le
      exact abs_le.2 ⟨by linarith [(hη01 y).1], (hη01 y).2⟩
  set foot : M → M := fun x => φ (-T₀ x) x
  classical
  set γ : M → ℝ := fun x => if x ∈ D then w (foot x) * θ (T₀ x / Λ) else 0
  have hγD : ∀ x ∈ D, ∀ s, γ (φ s x) = w (foot x) * θ ((T₀ x + s) / Λ) := fun x hx s => by
    have hc := hh.crossTime_flow hφ hx s
    simp only [γ, D, hc.1, if_true, foot, T₀, hc.2]
    rw [← hφ.map_add,
      show -(IsFlowCut.crossTime φ h x + s) + s = -IsFlowCut.crossTime φ h x by ring]
  have hinvD : ∀ x, x ∉ D → ∀ s, φ s x ∉ D := fun x hx s hs => hx <| by
    have := (hh.crossTime_flow hφ hs (-s)).1
    rwa [hφ.neg_apply] at this
  set K : Set M := (fun q : ℝ × M => φ q.1 q.2) '' (Icc (-(2 * Λ)) (2 * Λ) ×ˢ tsupport w)
  have hKc : IsCompact K := (isCompact_Icc.prod (hS.of_isClosed_subset (isClosed_tsupport _)
    fun y hy => (hWS y (hws hy)).2)).image hφ.continuous
  have hK : IsClosed K := hKc.isClosed
  have hKD : K ⊆ D := by
    rintro _ ⟨⟨s, y⟩, ⟨-, hy⟩, rfl⟩
    exact (hh.crossTime_flow hφ (hW y (hws hy)).1 s).1
  have hγK : ∀ x ∉ K, γ x = 0 := fun x hx => by
    by_contra hne
    by_cases hxD : x ∈ D
    · simp only [γ, hxD, if_true] at hne
      refine hx ⟨(T₀ x, foot x), ⟨?_, subset_tsupport _ (left_ne_zero_of_mul hne)⟩,
        hφ.apply_neg _ _⟩
      have h2 : T₀ x / Λ ∈ support (θ : ℝ → ℝ) := right_ne_zero_of_mul hne
      rw [θ.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero, abs_div, abs_of_pos hΛ,
        div_lt_iff₀ hΛ] at h2
      exact ⟨(abs_lt.1 h2).1.le, (abs_lt.1 h2).2.le⟩
    · simp [γ, hxD] at hne
  have hγ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ γ := fun x => by
    by_cases hxD : x ∈ D
    · refine ContMDiffAt.congr_of_eventuallyEq ?_
        (show γ =ᶠ[𝓝 x] fun y => w (foot y) * θ (T₀ y / Λ) by
          filter_upwards [hDo.mem_nhds hxD] with y hy using if_pos hy)
      have hT := (hh.contMDiffAt_crossTime hφ hxD).2
      exact (hw.contMDiffAt.comp x (hφ.contMDiff.contMDiffAt.comp x
        (hT.neg.prodMk contMDiffAt_id))).mul
        ((θ.contDiff.comp (contDiff_id.div_const Λ)).contMDiff.contMDiffAt.comp x hT)
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isOpen_compl.mem_nhds fun h' => hxD (hKD h')] with y hy using hγK y hy
  have hγd : ∀ x, ∃ d, HasDerivAt (fun s => γ (φ s x)) d 0 ∧ d < 1 := fun x => by
    by_cases hxD : x ∈ D
    · refine ⟨w (foot x) * (deriv θ (T₀ x / Λ) * Λ⁻¹), ?_, ?_⟩
      · simp only [hγD x hxD]
        have h1 : HasDerivAt (fun s : ℝ => (T₀ x + s) / Λ) Λ⁻¹ 0 := by
          simpa [one_div] using ((hasDerivAt_id' (0 : ℝ)).const_add (T₀ x)).div_const Λ
        exact ((((θ.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt).comp_of_eq 0 h1
          (by simp)).const_mul _
      · refine lt_of_le_of_lt (le_abs_self _) ?_
        rw [abs_mul, abs_mul (deriv θ (T₀ x / Λ)), abs_inv, abs_of_pos hΛ]
        calc |w (foot x)| * (|deriv θ (T₀ x / Λ)| * Λ⁻¹) ≤ C * (B * Λ⁻¹) := by
              gcongr
              · exact hwb _
              · exact hB _
          _ < 1 := by
              rw [← mul_assoc, ← div_eq_mul_inv, div_lt_one hΛ]
              simp only [Λ]
              nlinarith
    · refine ⟨0, ?_, one_pos⟩
      rw [show (fun s => γ (φ s x)) = fun _ => 0 from funext fun s => if_neg (hinvD x hxD s)]
      exact hasDerivAt_const 0 0
  set h' : M → ℝ := fun x => h (φ (-γ x) x)
  have hh' : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ h' :=
    hh.contMDiff.comp (hφ.contMDiff.comp (hγ.neg.prodMk contMDiff_id))
  refine ⟨h', ⟨hh', fun x hx => ?_⟩, fun q hq => ?_, fun x hx => ?_,
    ⟨K, hKc, fun x hx => by simp [h', hγK x hx, hφ.map_zero]⟩, ?_⟩
  · obtain ⟨d, hd, hd1⟩ := hγd x
    have h1 := hφ.hasDerivAt_comp (hh.contMDiff.mdifferentiable (by simp)) x (-γ x)
    have h2 : HasDerivAt (fun s => -γ (φ s x) + s) (-d + 1) 0 := hd.neg.add (hasDerivAt_id' 0)
    have h3 := h1.comp_of_eq (0 : ℝ) h2 (by simp [hφ.map_zero])
    have e : (fun s => h' (φ s x)) = (fun s => h (φ s x)) ∘ fun s => -γ (φ s x) + s :=
      funext fun s => by simp only [h', comp_apply, hφ.map_add]
    rw [← e] at h3
    rw [hφ.differential_eq_of_hasDerivAt hh' h3]
    exact mul_pos (hh.pos _ hx) (by linarith)
  · show h (φ (-γ q) q) = h q
    rw [hφ.eq_self_of_field_eq_zero hX hq]
  · -- the new level lies between the two old ones
    have hy : φ (-γ x) x ∉ N := fun hm => (hN _ hm).ne hx
    rcases le_or_gt 0 (γ x) with h0 | h0
    · simpa [hφ.apply_neg] using hafter _ hy (γ x) h0
    have hxD : x ∈ D := ⟨-γ x, hx⟩
    have hT : T₀ x = γ x := hh.crossTime_eq hφ hx
    have hne : w (foot x) * θ (T₀ x / Λ) < 0 := by simpa [γ, hxD] using h0
    have hfW := hW _ (hws (subset_tsupport _ (left_ne_zero_of_mul hne.ne)))
    have hle : -T₁ (foot x) ≤ γ x := by
      have hγx : γ x = η (foot x) * θ (T₀ x / Λ) * -T₁ (foot x) := by
        simp only [γ, hxD, if_true, w]; ring
      have hu0 : 0 ≤ η (foot x) * θ (T₀ x / Λ) := mul_nonneg (hη01 _).1 θ.nonneg
      have hu1 : η (foot x) * θ (T₀ x / Λ) ≤ 1 :=
        mul_le_one₀ (hη01 _).2 θ.nonneg θ.le_one
      rcases le_or_gt 0 (-T₁ (foot x)) with hb | hb
      · linarith [mul_nonneg hu0 hb]
      · linarith [mul_le_mul_of_nonpos_right hu1 hb.le]
    have hfx : φ (γ x) (foot x) = x := by
      simp only [foot, hT]
      exact hφ.apply_neg _ _
    have := hafter _ hfW.2.2.2 (γ x - -T₁ (foot x)) (sub_nonneg.2 hle)
    rwa [← hφ.map_add, sub_add_cancel, hfx] at this
  · have hfoot : ContinuousAt foot p :=
      ((hφ.contMDiff.contMDiffAt.comp p ((hh.contMDiffAt_crossTime hφ hp).2.neg.prodMk
        contMDiffAt_id))).continuousAt
    have hη : ∀ᶠ x in 𝓝 p, η (foot x) = 1 :=
      hfoot.eventually (eventually_nhdsSet_iff_forall.1 hη1 y₀ rfl)
    have hT : ∀ᶠ x in 𝓝 p, |T₀ x| < C :=
      (hh.contMDiffAt_crossTime hφ hp).2.continuousAt.abs.eventually
      (eventually_lt_nhds (lt_add_one _))
    filter_upwards [hη, hT, hDo.mem_nhds hp, (hk.contMDiffAt_crossTime hφ hpE).1]
      with x hx1 hx2 hxD hxE
    have hT₁x : T₁ (foot x) = T₁ x + -T₀ x := (hk.crossTime_flow hφ hxE _).2
    have hγx : γ x = T₀ x - T₁ x := by
      simp only [γ, hxD, if_true, w, hx1, hT₁x,
        θ.one_of_mem_closedBall (x := T₀ x / Λ) (by
          rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos hΛ,
            div_le_one hΛ]
          linarith)]
      ring
    obtain ⟨hy, hyT⟩ := hh.crossTime_flow hφ hxD (-γ x)
    rw [hh.pos_iff hφ hy, hh.eq_zero_iff hφ hy, hk.pos_iff hφ hxE, hk.eq_zero_iff hφ hxE, hyT,
      hγx]
    simp [T₀, T₁]

/-- Two cuts of the same signs near a point blend to a cut which has the signs of the first and
is the second one near the point. -/
theorem exists_blend_sign (hh : IsFlowCut X h) (hk : IsFlowCut X k) (hφ : IsFlowOf φ X)
    {p : M} (hp : ∀ᶠ x in 𝓝 p, (0 < h x ↔ 0 < k x) ∧ (h x = 0 ↔ k x = 0)) :
    ∃ h', IsFlowCut X h' ∧ (∀ x, (h' x < 0 ↔ h x < 0) ∧ (h' x = 0 ↔ h x = 0)) ∧ h' =ᶠ[𝓝 p] k := by
  obtain ⟨W, hW, hWo, hpW⟩ := eventually_nhds_iff.1 hp
  have := Manifold.locallyCompact_of_finiteDimensional (I := 𝓡 n) (M := M)
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 n)
    (n := (⊤ : ℕ∞)) hWo.isClosed_compl (isClosed_singleton (x := p))
    (disjoint_singleton_right.2 fun h' => h' hpW)
  set h' : M → ℝ := fun x => χ x * k x + (1 - χ x) * h x
  have hout : ∀ x ∉ W, h' x = h x := fun x hx => by
    simp [h', (eventually_nhdsSet_iff_forall.1 hχ0 x hx).self_of_nhds]
  have hsign : ∀ x, (h' x < 0 ↔ h x < 0) ∧ (h' x = 0 ↔ h x = 0) := fun x => by
    by_cases hxW : x ∈ W
    swap
    · simp [hout x hxW]
    obtain ⟨hsgn, hzero⟩ := hW x hxW
    obtain ⟨hc0, hc1⟩ := hχI x
    rcases lt_trichotomy (h x) 0 with hl | he | hg
    · have hkx : k x < 0 := lt_of_le_of_ne
        (not_lt.1 fun h1 => (hsgn.2 h1).not_gt hl) fun h1 => hl.ne (hzero.2 h1)
      have : h' x < 0 := convex_Iio (0 : ℝ) hkx hl hc0 (sub_nonneg.2 hc1) (by ring)
      simp [this, this.ne, hl, hl.ne]
    · simp [h', he, hzero.1 he]
    · have : 0 < h' x := convex_Ioi (0 : ℝ) (hsgn.1 hg) hg hc0 (sub_nonneg.2 hc1) (by ring)
      simp [this.ne', this.not_gt, hg.ne', hg.not_gt]
  have hsm : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ h' :=
    (χ.contMDiff.mul hk.contMDiff).add ((contMDiff_const.sub χ.contMDiff).mul hh.contMDiff)
  refine ⟨h', ⟨hsm, fun x hx => ?_⟩, hsign, ?_⟩
  · have hh0 := (hsign x).2.1 hx
    have d1 := hφ.hasDerivAt_comp (χ.contMDiff.mdifferentiable (by simp)) x 0
    have d2 := hφ.hasDerivAt_comp (hk.contMDiff.mdifferentiable (by simp)) x 0
    have d3 := hφ.hasDerivAt_comp (hh.contMDiff.mdifferentiable (by simp)) x 0
    rw [hφ.map_zero] at d1 d2 d3
    by_cases hxW : x ∈ W
    · have hk0 := (hW x hxW).2.1 hh0
      rw [hφ.differential_eq_of_hasDerivAt hsm ((d1.fun_mul d2).fun_add
        ((d1.const_sub 1).fun_mul d3)), hφ.map_zero, hh0, hk0]
      simp only [mul_zero, zero_add]
      exact convex_Ioi (0 : ℝ) (hk.pos x hk0) (hh.pos x hh0) (hχI x).1
        (sub_nonneg.2 (hχI x).2) (by ring)
    · have he : h' =ᶠ[𝓝 x] h :=
        (eventually_nhdsSet_iff_forall.1 hχ0 x hxW).mono fun y hy => by simp [h', hy]
      rw [show differential (𝓡 n) 𝓘(ℝ, ℝ) h' x = differential (𝓡 n) 𝓘(ℝ, ℝ) h x from
        he.mfderiv_eq]
      exact hh.pos x hh0
  · filter_upwards [eventually_nhdsSet_iff_forall.1 hχ1 p rfl] with y hy
    simp [h', hy]

end HandleCalculus

namespace HandleCalculus.IsGoodDomain

open Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {g f : M → ℝ} {N : Set M}
  {X : M → EuclideanSpace ℝ (Fin 3)} {k : M → ℝ} {φ : ℝ → M → M}

/-- A splitting whose level misses a good domain has it below. -/
theorem neg_of_level_disjoint (h : IsGoodDomain g N) (hfm : IsMorseFunction (𝓡 3) f)
    (hf : ∀ x ∈ N, f =ᶠ[𝓝 x] g) (hs : IsSplitting f X k) (hφ : IsFlowOf φ X)
    (hlev : ∀ x, k x = 0 → x ∉ N) : ∀ x ∈ N, k x < 0 := fun x hx => by
  by_contra! hge
  obtain ⟨a, ha, hal⟩ := (hs.pseudoGradient.isLyapunovFlow hfm hφ).reverse.exists_tendsto x
  have hbot : Tendsto (fun t => φ t x) atBot (𝓝 a) := by
    simpa [comp_def] using hal.comp tendsto_neg_atBot_atTop
  have haN := h.mem_of_tendsto_atBot hf hs.pseudoGradient hφ hx hbot
  have hac := hs.pseudoGradient.eq_zero_iff.1 ha
  have hneg := (hs.neg_iff a hac).2 (h.isLowCritical_of_mem hf haN hac)
  obtain ⟨t, ht, ht0⟩ := ((((hs.cut.contMDiff.continuous.tendsto a).comp hbot).eventually
    (eventually_lt_nhds hneg)).and (eventually_le_atBot 0)).exists
  have hc : Continuous fun u => k (φ u x) :=
    hs.cut.contMDiff.continuous.comp (hφ.continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc ht0 hc.continuousOn
    (show (0 : ℝ) ∈ Icc (k (φ t x)) (k (φ 0 x)) from ⟨ht.le, by rwa [hφ.map_zero]⟩)
  exact hlev _ hu0 (h.flow_mem hf hs.pseudoGradient hφ hx hu.2)

/-- Through a crossed point outside a good domain passes a splitting with the domain below which
near the point is the function less its value there. -/
theorem exists_eq_sub_nhds (h : IsGoodDomain g N) (hfm : IsMorseFunction (𝓡 3) f)
    (hf : ∀ x ∈ N, f =ᶠ[𝓝 x] g) (hs : IsSplitting f X k) (hφ : IsFlowOf φ X)
    (hN : ∀ x ∈ N, k x < 0) {p : M} (hp : p ∈ IsFlowCut.crossed φ k) (hpN : p ∉ N) :
    ∃ k', IsSplitting f X k' ∧ (∀ x ∈ N, k' x < 0) ∧ k' =ᶠ[𝓝 p] fun x => f x - f p := by
  have hX := hs.pseudoGradient
  have hpc : ¬IsCriticalPoint (𝓡 3) f p := fun hc =>
    hs.cut.field_ne_zero hX.contMDiff_field hφ hp (hX.eq_zero p hc)
  obtain ⟨l, hl, hlf⟩ := hX.exists_isFlowCut_eq_sub hfm hpc
  obtain ⟨k₁, hk₁, hq₁, hlev, -, hev⟩ := exists_retimed_off hs.cut hl hX.contMDiff_field hφ hp
    (hlf.eq_of_nhds.trans (sub_self _)) h.isClosed
    (fun x hx t ht => h.flow_mem hf hX hφ hx ht) hN hpN
  obtain ⟨k', hk', hsgn, he⟩ := exists_blend_sign hk₁ hl hφ hev
  have hs' : IsSplitting f X k' := ⟨hX, hk', fun q hc => by
    rw [(hsgn q).1, hq₁ q (hX.eq_zero q hc), hs.neg_iff q hc]⟩
  exact ⟨k', hs', h.neg_of_level_disjoint hfm hf hs' hφ fun x hx => hlev x ((hsgn x).2.1 hx),
    he.trans hlf⟩

end HandleCalculus.IsGoodDomain

end

/-
Following a path of straight balls by an isotopy which is a product near the levels.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Levels.Open
import Canon.Lemmas.HandleCalculus.Gamma4.LevelTransport

/-!
# Steady paths of balls

A path of balls is steady when they are admissible and vertical in one width near the levels. It
is followed by an isotopy of space which, near each level, moves all heights alike: first the
sections at the levels are followed in their planes, then what is left is moved away from the
levels only.

## Main definitions and results

* `HandleCalculus.Gamma4.IsSteady`
* `HandleCalculus.Gamma4.exists_steady_isotopy`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

/-- The balls are admissible and vertical in one width near the levels. -/
def IsSteady (A : Finset ℝ) (Φ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) 1, IsAdmissible A (Φ t '' unitBall)) ∧
    ∃ w > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ a ∈ A, ∀ (x : ℂ) (z : ℝ), |z - a| ≤ w →
      ((x, z) ∈ frontier (Φ t '' unitBall) ↔ (x, a) ∈ frontier (Φ t '' unitBall))

/-- Finitely many reals are separated. -/
theorem exists_separation (A : Finset ℝ) :
    ∃ r > 0, ∀ a ∈ A, ∀ b ∈ A, a ≠ b → r < |a - b| := by
  have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a ∈ A, ∀ b ∈ A, a ≠ b → r < |a - b| := by
    refine (Finset.eventually_all A).2 fun a _ => (Finset.eventually_all A).2 fun b _ => ?_
    by_cases hab : a = b
    · exact Eventually.of_forall fun r h => absurd hab h
    · exact ((eventually_lt_nhds (abs_pos.2 (sub_ne_zero.2 hab))).filter_mono
        nhdsWithin_le_nhds).mono fun r hr _ => hr
  obtain ⟨r, hr, hr0⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨r, hr0, hr⟩

/-- Along a segment on which zeros come all at once the sign is constant. -/
theorem neg_iff_of_segment {f : ℝ → ℝ} (hf : Continuous f) {a w : ℝ}
    (h : ∀ z, |z - a| ≤ w → (f z = 0 ↔ f a = 0)) {z : ℝ} (hz : |z - a| ≤ w) :
    f z < 0 ↔ f a < 0 := by
  have hcross : ∀ x y, x ∈ uIcc a z → y ∈ uIcc a z → f x < 0 → 0 ≤ f y → False := by
    intro x y hx hy hfx hfy
    obtain ⟨u, hu, hu0⟩ := intermediate_value_uIcc (a := x) (b := y) hf.continuousOn
      (mem_uIcc.2 (.inl ⟨hfx.le, hfy⟩))
    have hmem : ∀ {v}, v ∈ uIcc a z → |v - a| ≤ w := fun hv =>
      (abs_sub_left_of_mem_uIcc hv).trans hz
    exact hfx.ne ((h x (hmem hx)).2 ((h u (hmem (uIcc_subset_uIcc hx hy hu))).1 hu0))
  exact ⟨fun h1 => not_le.1 fun h2 => hcross z a right_mem_uIcc left_mem_uIcc h1 h2,
    fun h1 => not_le.1 fun h2 => hcross a z left_mem_uIcc right_mem_uIcc h1 h2⟩

/-- **A regular family is followed by an isotopy which rests where the family does.** -/
theorem exists_isotopy_resting {G : ℝ × (ℂ × ℝ) → ℝ} (hG : ContDiff ℝ ∞ G)
    {K : Set (ℝ × (ℂ × ℝ))} (hK : IsCompact K)
    (hout : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, G (s, p) = 0 → (s, p) ∈ K)
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : ℂ × ℝ, G (s, p) = 0 →
      ∃ v : ℂ × ℝ, fderiv ℝ G (s, p) (0, v) ≠ 0) :
    ∃ θ θi : ℝ → ℂ × ℝ → ℂ × ℝ, ContDiff ℝ ∞ (fun q : ℝ × (ℂ × ℝ) => θ q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × (ℂ × ℝ) => θi q.1 q.2) ∧ (∀ s p, θi s (θ s p) = p) ∧
      (∀ s p, θ s (θi s p) = p) ∧ (∀ p, θ 0 p = p) ∧
      (∀ p, (∀ s, fderiv ℝ G (s, p) (1, 0) = 0) → ∀ s, θ s p = p) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ p,
        (G (0, p) = 0 ↔ G (s, θ s p) = 0) ∧ (G (0, p) < 0 ↔ G (s, θ s p) < 0) := by
  set d := fderiv ℝ G
  have hd1 : ∀ v, ContDiff ℝ ∞ fun q => d q v := fun v =>
    (hG.fderiv_right (by simp)).clm_apply contDiff_const
  let P3 : ℝ × (ℂ × ℝ) → ℝ := fun q => d q (0, (0, 1))
  let den : ℝ × (ℂ × ℝ) → ℝ := fun q => horizSq G q + P3 q ^ 2
  have hden : ContDiff ℝ ∞ den := (((hd1 _).pow 2).add ((hd1 _).pow 2)).add ((hd1 _).pow 2)
  set Z : Set (ℝ × (ℂ × ℝ)) := (K ∩ Prod.fst ⁻¹' Icc (0 : ℝ) 1) ∩ {q | G q = 0}
  have hZ : IsCompact Z := (hK.inter_right (isClosed_Icc.preimage continuous_fst)).inter_right
    (isClosed_eq hG.continuous continuous_const)
  have hW : IsOpen {q | den q ≠ 0} := isOpen_ne_fun hden.continuous continuous_const
  have hZW : Z ⊆ {q | den q ≠ 0} := by
    rintro ⟨s, p⟩ ⟨⟨-, hs⟩, h0⟩ hd0
    obtain ⟨v, hv⟩ := hreg s hs p h0
    have hd0' : horizPartial G (s, p) ^ 2 + horizPartial' G (s, p) ^ 2 + P3 (s, p) ^ 2 = 0 := hd0
    obtain ⟨h1, h2, h3⟩ : horizPartial G (s, p) = 0 ∧ horizPartial' G (s, p) = 0 ∧
        P3 (s, p) = 0 := by
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (horizPartial G (s, p)),
        sq_nonneg (horizPartial' G (s, p)), sq_nonneg (P3 (s, p))]
    refine hv ?_
    rw [show ((0 : ℝ), v) = v.1.re • ((0 : ℝ), ((1 : ℂ), (0 : ℝ))) +
      v.1.im • ((0 : ℝ), (Complex.I, (0 : ℝ))) + v.2 • ((0 : ℝ), ((0 : ℂ), (1 : ℝ))) by simp,
      map_add, map_add, map_smul, map_smul, map_smul]
    simp only [horizPartial, horizPartial', P3, d] at h1 h2 h3
    simp [d, h1, h2, h3]
  obtain ⟨η, hη, -, hη1, C, hC, hCW, hη0⟩ := Manifold.exists_contDiff_eq_one_near hZ hW hZW
  let w : ℝ × (ℂ × ℝ) → ℂ × ℝ := fun q => (-(η q * timePartial G q / den q)) •
    (horizPartial G q • ((1, 0) : ℂ × ℝ) + horizPartial' G q • (Complex.I, 0) +
      P3 q • ((0 : ℂ), (1 : ℝ)))
  have hcoef : ContDiff ℝ ∞ fun q => η q * timePartial G q / den q := by
    refine contDiff_iff_contDiffAt.2 fun q => ?_
    by_cases hq : den q = 0
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun h => hCW h hq] with r hr
      simp [hη0 r hr]
    · exact ((hη.mul (hd1 _)).contDiffAt).div hden.contDiffAt hq
  have hw : ContDiff ℝ ∞ w := hcoef.neg.smul ((((hd1 _).smul contDiff_const).add
    ((hd1 _).smul contDiff_const)).add ((hd1 _).smul contDiff_const))
  have hwc : HasCompactSupport w := HasCompactSupport.intro hC fun q hq => by simp [w, hη0 q hq]
  obtain ⟨θ, θi, hθ, hθi, hl, hr, h0, -, -, hfix, hsign⟩ := exists_isotopy_keeping_sign hw hwc
  refine ⟨θ, θi, hθ, hθi, hl, hr, h0,
    fun p hp => hfix p fun s => by simp [w, timePartial, hp s, d], fun s hs p => ?_⟩
  suffices hz : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : ℂ × ℝ, G (s, p) = 0 →
      ∀ᶠ q in 𝓝 (s, p), fderiv ℝ G q (1, w q) = 0 by
    simpa [h0] using hsign G (hG.differentiable (by simp)) univ (fun _ _ _ => mem_univ _) 0 1
      (fun s hs p _ => hz s hs p) 0 ⟨le_rfl, zero_le_one⟩ s hs p (mem_univ _)
  clear hs s p
  intro s hs p hz
  have key : ∀ q, fderiv ℝ G q (1, w q) =
      timePartial G q - η q * timePartial G q / den q * den q := fun q => by
    have e : ((1 : ℝ), w q) = (1, 0) + (-(η q * timePartial G q / den q)) •
        (horizPartial G q • ((0 : ℝ), ((1 : ℂ), (0 : ℝ))) +
          horizPartial' G q • ((0 : ℝ), (Complex.I, (0 : ℝ))) +
          P3 q • ((0 : ℝ), ((0 : ℂ), (1 : ℝ)))) := by
      ext <;> simp [w]
    rw [e]
    simp only [map_add, map_smul, smul_eq_mul, timePartial, den, P3, d, horizSq, horizPartial,
      horizPartial']
    ring
  have hq : (s, p) ∈ Z := ⟨⟨hout s hs p hz, hs⟩, hz⟩
  filter_upwards [hη1.filter_mono (nhds_le_nhdsSet hq), hW.mem_nhds (hZW hq)] with r h1 h2
  rw [key, h1, one_mul, div_mul_cancel₀ _ h2, sub_self]

variable {A : Finset ℝ} {Φ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}

/-- Following the sections at the levels of a steady path in their planes. -/
theorem exists_section_isotopy (hΦ : IsDiffeoPath Φ) (hst : IsSteady A Φ) :
    ∃ Q : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), IsDiffeoPath Q ∧ (∀ p, Q 0 p = p) ∧
      (∀ t p, (Q t p).2 = p.2) ∧
      ∃ δ > 0, ∀ a ∈ A, ∀ (x : ℂ) (z : ℝ), |z - a| ≤ δ →
        (∀ t, Q t (x, z) = ((Q t (x, a)).1, z)) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
          (ballFun (Φ t) (Q t (x, z)) = 0 ↔ ballFun (Φ 0) (x, a) = 0) ∧
            (ballFun (Φ t) (Q t (x, z)) < 0 ↔ ballFun (Φ 0) (x, a) < 0) := by
  obtain ⟨hadm, w, hw, hwa⟩ := hst
  obtain ⟨K, hK, hKmem⟩ := hΦ.exists_compact (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  set F : ℝ × (ℂ × ℝ) → ℝ := fun q => ballFun (Φ q.1) q.2
  have hF : ContDiff ℝ ∞ F := hΦ.contDiff_ballFun
  obtain ⟨θ, θi, hθ, hθi, hl, hr, h0, hlev, -, hsign⟩ :=
    exists_horizontal_isotopy hF A.finite_toSet.isClosed hK
      (fun s hs p _ hp => hKmem s hs p hp.le) fun s hs p hpA hp => Or.inl fun hsq => by
        obtain ⟨a, ha⟩ := isRegularLevel_image_iff.1 ((hadm s hs).1 _ hpA) p.1 hp
        refine ha ?_
        rw [← fderiv_ballFun_path hΦ, show ((0 : ℝ), ((a, 0) : ℂ × ℝ)) =
          a.re • ((0 : ℝ), ((1 : ℂ), (0 : ℝ))) + a.im • ((0 : ℝ), (Complex.I, (0 : ℝ))) by simp,
          map_add, map_smul, map_smul]
        have h' : horizPartial F (s, p) ^ 2 + horizPartial' F (s, p) ^ 2 = 0 := hsq
        have h1 : horizPartial F (s, p) = 0 := by
          nlinarith [sq_nonneg (horizPartial F (s, p)), sq_nonneg (horizPartial' F (s, p))]
        have h2 : horizPartial' F (s, p) = 0 := by
          nlinarith [sq_nonneg (horizPartial F (s, p)), sq_nonneg (horizPartial' F (s, p))]
        simp only [horizPartial, horizPartial'] at h1 h2
        simp [F] at h1 h2 ⊢
        simp [h1, h2]
  obtain ⟨r, hr0, hrA⟩ := exists_separation A
  obtain ⟨σ, hσ, hσa, -⟩ := exists_levelShift A hr0 hrA
  have hσ' : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => q.2.2 + σ q.2.2 :=
    (contDiff_snd.comp contDiff_snd).add (hσ.comp (contDiff_snd.comp contDiff_snd))
  have harg : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => (q.1, (q.2.1, q.2.2 + σ q.2.2)) :=
    contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk hσ')
  have hl1 : ∀ s (x : ℂ) (m : ℝ), θ s (x, m) = ((θ s (x, m)).1, m) := fun s x m =>
    Prod.ext rfl (hlev s (x, m))
  have hl2 : ∀ s (x : ℂ) (m : ℝ), θi s (x, m) = ((θi s (x, m)).1, m) := fun s x m =>
    Prod.ext rfl ((hlev s _).symm.trans (by rw [hr]))
  have hA : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => ((θ q.1 (q.2.1, q.2.2 + σ q.2.2)).1, q.2.2) :=
    (contDiff_fst.comp (hθ.comp harg)).prodMk (contDiff_snd.comp contDiff_snd)
  have hAi : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => ((θi q.1 (q.2.1, q.2.2 + σ q.2.2)).1, q.2.2) :=
    (contDiff_fst.comp (hθi.comp harg)).prodMk (contDiff_snd.comp contDiff_snd)
  let Q : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) := fun s =>
    { toFun := fun p => ((θ s (p.1, p.2 + σ p.2)).1, p.2)
      invFun := fun p => ((θi s (p.1, p.2 + σ p.2)).1, p.2)
      left_inv := fun p => by simp only [← hl1, hl]
      right_inv := fun p => by simp only [← hl2, hr]
      contMDiff_toFun := (hA.comp (contDiff_const.prodMk contDiff_id)).contMDiff
      contMDiff_invFun := (hAi.comp (contDiff_const.prodMk contDiff_id)).contMDiff }
  have hband : ∀ a ∈ A, ∀ s (x : ℂ) z, |z - a| ≤ min w (r / 4) →
      Q s (x, z) = ((θ s (x, a)).1, z) := by
    intro a ha s x z hz
    show ((θ s (x, z + σ z)).1, z) = _
    rw [hσa a ha z (hz.trans (min_le_right _ _)), add_sub_cancel]
  refine ⟨Q, ⟨hA, hAi⟩, fun p => ?_, fun t p => rfl, min w (r / 4), lt_min hw (by linarith),
    fun a ha x z hz => ⟨fun t => ?_, fun t ht => ?_⟩⟩
  · show ((θ 0 (p.1, p.2 + σ p.2)).1, p.2) = p
    rw [h0]
  · rw [hband a ha t x z hz, hband a ha t x a (by rw [sub_self, abs_zero]; exact (lt_min hw (by
      linarith)).le)]
  · have hseg : ∀ z, |z - a| ≤ w → (F (t, ((θ t (x, a)).1, z)) = 0 ↔
        F (t, ((θ t (x, a)).1, a)) = 0) := fun z hz => by
      simpa [F, frontier_image_unitBall] using hwa t ht a ha (θ t (x, a)).1 z hz
    have h2 := neg_iff_of_segment (f := fun z => F (t, ((θ t (x, a)).1, z)))
      (hF.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
      hseg (hz.trans (min_le_left _ _))
    have h3 := hsign t ht (x, a) ha
    rw [hl1 t x a] at h3
    rw [hband a ha t x z hz]
    exact ⟨(hseg z (hz.trans (min_le_left _ _))).trans h3.1.symm, h2.trans h3.2.symm⟩

/-- The differential of a function takes a negative value when it is not zero. -/
theorem exists_fderiv_neg {f : ℂ × ℝ → ℝ} {p : ℂ × ℝ} (hf : fderiv ℝ f p ≠ 0) :
    ∃ v, fderiv ℝ f p v < 0 := by
  obtain ⟨v, hv⟩ := ContinuousLinearMap.exists_ne_zero hf
  rcases hv.lt_or_gt with h | h
  · exact ⟨v, h⟩
  · exact ⟨-v, by simpa using h⟩

/-- A blend of two regular functions with the same negative side is regular where both vanish. -/
theorem exists_blend_ne_zero {f g γ : ℂ × ℝ → ℝ} {p : ℂ × ℝ} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) (hγ : DifferentiableAt ℝ γ p) (h0 : 0 ≤ γ p) (h1 : γ p ≤ 1)
    (hfp : f p = 0) (hgp : g p = 0) (hdf : fderiv ℝ f p ≠ 0) (hdg : fderiv ℝ g p ≠ 0)
    (hs : ∀ᶠ y in 𝓝 p, f y < 0 → g y ≤ 0) :
    ∃ v, fderiv ℝ (fun y => γ y * f y + (1 - γ y) * g y) p v ≠ 0 := by
  have hder : ∀ v, fderiv ℝ (fun y => γ y * f y + (1 - γ y) * g y) p v =
      γ p * fderiv ℝ f p v + (1 - γ p) * fderiv ℝ g p v := fun v => by
    rw [fderiv_fun_add (hγ.fun_mul hf) (((differentiableAt_const 1).fun_sub hγ).fun_mul hg),
      fderiv_fun_mul hγ hf, fderiv_fun_mul ((differentiableAt_const 1).fun_sub hγ) hg]
    simp [hfp, hgp]
  rcases h0.lt_or_eq with hpos | hzero
  · obtain ⟨v, hv⟩ := exists_fderiv_neg hdf
    refine ⟨v, ne_of_lt ?_⟩
    have hle : fderiv ℝ g p v ≤ 0 := by
      by_contra! hgt
      have e1 := eventually_neg_of_fderiv_neg (F := fun q => -g q) hg.neg (by simp [hgp])
        (v := v) (by rw [fderiv_fun_neg]; simpa using hgt)
      have e2 := eventually_neg_of_fderiv_neg hf hfp hv
      have e3 : Tendsto (fun u : ℝ => p + u • v) (𝓝[>] 0) (𝓝 p) :=
        (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
      obtain ⟨u, ⟨u1, u2⟩, u3⟩ := ((e1.and e2).and (e3.eventually hs)).exists
      linarith [u3 u2]
    rw [hder]
    nlinarith
  · obtain ⟨v, hv⟩ := exists_fderiv_neg hdg
    exact ⟨v, ne_of_lt (by rw [hder, ← hzero]; simpa using hv)⟩

/-- **A steady path is followed by an isotopy which is a product near the levels.** -/
theorem exists_steady_isotopy (hΦ : IsDiffeoPath Φ) (hst : IsSteady A Φ) :
    ∃ E : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), IsDiffeoPath E ∧ (∀ p, E 0 p = p) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, E t '' (Φ 0 '' unitBall) = Φ t '' unitBall) ∧
      ∃ δ > 0, ∀ a ∈ A, ∀ (t : ℝ) (x : ℂ) (z : ℝ), |z - a| ≤ δ →
        E t (x, z) = ((E t (x, a)).1, z) ∧ (E t).symm (x, z) = (((E t).symm (x, a)).1, z) := by
  obtain ⟨K, hK, hKmem⟩ := hΦ.exists_compact (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  obtain ⟨Q, hQ, hQ0, hQlev, δ₁, hδ₁0, hQband⟩ := exists_section_isotopy hΦ hst
  set F : ℝ × (ℂ × ℝ) → ℝ := fun q => ballFun (Φ q.1) q.2
  have hF : ContDiff ℝ ∞ F := hΦ.contDiff_ballFun
  set F' : ℝ × (ℂ × ℝ) → ℝ := fun q => F (q.1, Q q.1 q.2)
  have hF' : ContDiff ℝ ∞ F' := hF.comp (contDiff_fst.prodMk hQ.contDiff)
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hF0 : ∀ p, F' (0, p) = F (0, p) := fun p => by simp only [F', hQ0]
  -- near a level the moved balls agree with the first
  have hband : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ A, ∀ p : ℂ × ℝ, |p.2 - a| ≤ δ₁ →
      (F' (s, p) = 0 ↔ F (0, p) = 0) ∧ (F' (s, p) < 0 ↔ F (0, p) < 0) := by
    intro s hs a ha p hp
    have e := (hQband a ha p.1 p.2 hp).2 s hs
    have e0 := (hQband a ha p.1 p.2 hp).2 0 h01
    rw [hQ0] at e0
    exact ⟨e.1.trans e0.1.symm, e.2.trans e0.2.symm⟩
  -- the blend
  let γ : ℝ → ℝ := fun z => ∏ a ∈ A, Real.smoothTransition (4 * (z - a) ^ 2 / δ₁ ^ 2 - 1)
  have hγ : ContDiff ℝ ∞ γ := contDiff_prod fun a _ => Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2)).div_const _).sub
      contDiff_const)
  have hγ01 : ∀ z, 0 ≤ γ z ∧ γ z ≤ 1 := fun z =>
    ⟨Finset.prod_nonneg fun a _ => Real.smoothTransition.nonneg _,
      Finset.prod_le_one (fun a _ => Real.smoothTransition.nonneg _)
        fun a _ => Real.smoothTransition.le_one _⟩
  have hγ0 : ∀ a ∈ A, ∀ z, |z - a| < δ₁ / 2 → γ z = 0 := fun a ha z hz => by
    refine Finset.prod_eq_zero ha (Real.smoothTransition.zero_of_nonpos ?_)
    rw [sub_nonpos, div_le_one (by positivity), ← sq_abs]
    nlinarith [abs_nonneg (z - a)]
  have hγ1 : ∀ z, (∀ a ∈ A, 3 / 4 * δ₁ < |z - a|) → γ z = 1 := fun z hz =>
    Finset.prod_eq_one fun a ha => Real.smoothTransition.one_of_one_le <| by
      rw [le_sub_iff_add_le, le_div_iff₀ (by positivity), ← sq_abs (z - a)]
      nlinarith [hz a ha]
  set G : ℝ × (ℂ × ℝ) → ℝ := fun q => γ q.2.2 * F' q + (1 - γ q.2.2) * F (0, q.2) with hGdef
  have hγc : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => γ q.2.2 :=
    hγ.comp (contDiff_snd.comp contDiff_snd)
  have hG : ContDiff ℝ ∞ G := (hγc.mul hF').add
    ((contDiff_const.sub hγc).mul (hF.comp (contDiff_const.prodMk contDiff_snd)))
  have hGs : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : ℂ × ℝ,
      (G (s, p) = 0 ↔ F' (s, p) = 0) ∧ (G (s, p) < 0 ↔ F' (s, p) < 0) := by
    intro s hs p
    by_cases hp : ∃ a ∈ A, |p.2 - a| ≤ δ₁
    · obtain ⟨a, ha, hz⟩ := hp
      obtain ⟨h1, h2⟩ := hband s hs a ha p hz
      obtain ⟨g0, g1⟩ := hγ01 p.2
      have hGv : G (s, p) = γ p.2 * F' (s, p) + (1 - γ p.2) * F (0, p) := rfl
      rcases lt_trichotomy (F' (s, p)) 0 with hlt | heq | hgt
      · have hlt' := h2.1 hlt
        have : G (s, p) < 0 := by rcases g0.lt_or_eq with h | h <;> nlinarith
        exact ⟨iff_of_false this.ne hlt.ne, iff_of_true this hlt⟩
      · have : G (s, p) = 0 := by simp [hGv, heq, h1.1 heq]
        exact ⟨iff_of_true this heq, iff_of_false (by linarith) (by linarith)⟩
      · have hgt' : 0 < F (0, p) := lt_of_le_of_ne
          (not_lt.1 fun h => lt_asymm hgt (h2.2 h)) fun h => hgt.ne' (h1.2 h.symm)
        have : 0 < G (s, p) := by rcases g0.lt_or_eq with h | h <;> nlinarith
        exact ⟨iff_of_false this.ne' hgt.ne', iff_of_false (by linarith) (by linarith)⟩
    · push Not at hp
      have : γ p.2 = 1 := hγ1 _ fun a ha => by linarith [hp a ha]
      simp [G, this]
  have hG0 : ∀ p, G (0, p) = F (0, p) := fun p => by simp only [G, hF0]; ring
  have hreg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : ℂ × ℝ, G (s, p) = 0 →
      ∃ v : ℂ × ℝ, fderiv ℝ G (s, p) (0, v) ≠ 0 := by
    intro s hs p hp
    have hsl : ∀ v, fderiv ℝ G (s, p) (0, v) = fderiv ℝ (fun y => G (s, y)) p v := fun v => by
      have h : HasFDerivAt (fun y => G (s, y)) _ p :=
        (hG.differentiable (by simp) (s, p)).hasFDerivAt.comp p
          (hasFDerivAt_prodMk_right (𝕜 := ℝ) s p)
      rw [h.fderiv]
      rfl
    have hne : fderiv ℝ (fun y => F' (s, y)) p ≠ 0 :=
      fderiv_ballFun_ne_zero ((Φ s).trans (Q s).symm) ((hGs s hs p).1.1 hp)
    simp only [hsl]
    by_cases hband' : ∃ a ∈ A, |p.2 - a| < δ₁
    · obtain ⟨a, ha, hz⟩ := hband'
      have hnear : ∀ᶠ y : ℂ × ℝ in 𝓝 p, |y.2 - a| < δ₁ :=
        (Continuous.continuousAt (by fun_prop)).eventually_lt continuousAt_const hz
      have hp' := (hGs s hs p).1.1 hp
      have hp0 : ballFun (Φ 0) p = 0 := (hband s hs a ha p hz.le).1.1 hp'
      exact exists_blend_ne_zero (f := fun y => F' (s, y)) (g := ballFun (Φ 0))
        (γ := fun y => γ y.2) ((hF'.comp (contDiff_const.prodMk contDiff_id)).differentiable
          (by simp) p) ((contDiff_ballFun (Φ 0)).differentiable (by simp) p)
        ((hγ.comp contDiff_snd).differentiable (by simp) p) (hγ01 p.2).1 (hγ01 p.2).2 hp' hp0
        hne (fderiv_ballFun_ne_zero _ hp0)
        (hnear.mono fun y hy h => ((hband s hs a ha y hy.le).2.1 h).le)
    · push Not at hband'
      have hev : (fun y => G (s, y)) =ᶠ[𝓝 p] fun y => F' (s, y) := by
        have hopen : ∀ᶠ q : ℂ × ℝ in 𝓝 p, ∀ a ∈ A, 3 / 4 * δ₁ < |q.2 - a| :=
          (Finset.eventually_all A).2 fun a ha => continuousAt_const.eventually_lt
            (Continuous.continuousAt (by fun_prop)) (by linarith [hband' a ha])
        filter_upwards [hopen] with q hq
        simp [G, hγ1 _ hq]
      rw [hev.fderiv_eq]
      obtain ⟨v, hv⟩ := exists_fderiv_neg hne
      exact ⟨v, hv.ne⟩
  obtain ⟨ρ, ρi, hρ, hρi, hρl, hρr, hρ0, hρfix, hρsign⟩ := exists_isotopy_resting hG
    ((isCompact_Icc.prod hK).image (f := fun q : ℝ × (ℂ × ℝ) => (q.1, (Q q.1).symm q.2))
      (continuous_fst.prodMk hQ.contDiff_symm.continuous))
    (fun s hs p hp => ⟨(s, Q s p), ⟨hs, hKmem s hs _ ((hGs s hs p).1.1 hp).le⟩, by simp⟩) hreg
  let R : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) := fun s =>
    { toEquiv := ⟨ρ s, ρi s, hρl s, hρr s⟩
      contMDiff_toFun := (hρ.comp (contDiff_const.prodMk contDiff_id)).contMDiff
      contMDiff_invFun := (hρi.comp (contDiff_const.prodMk contDiff_id)).contMDiff }
  refine ⟨fun s => (R s).trans (Q s), (IsDiffeoPath.mk hρ hρi : IsDiffeoPath R).trans hQ,
    fun p => ?_, fun s hs => ?_, δ₁ / 4, by linarith, fun a ha s x z hz => ?_⟩
  · show Q 0 (ρ 0 p) = p
    rw [hρ0, hQ0]
  · have hiff : ∀ p, ballFun (Φ 0) p ≤ 0 ↔ ballFun (Φ s) (Q s (ρ s p)) ≤ 0 := fun p => by
      obtain ⟨e1, e2⟩ := hρsign s hs p
      rw [hG0] at e1 e2
      obtain ⟨g1, g2⟩ := hGs s hs (ρ s p)
      exact le_iff_lt_or_eq.trans
        ((or_congr (e2.trans g2) (e1.trans g1)).trans le_iff_lt_or_eq.symm)
    rw [image_unitBall_eq, image_unitBall_eq]
    refine Set.ext fun p => ⟨?_, fun hp => ⟨((R s).trans (Q s)).symm p, (hiff _).2 ?_, ?_⟩⟩
    · rintro ⟨q, hq, rfl⟩
      exact (hiff q).1 hq
    · have e : Q s (ρ s (((R s).trans (Q s)).symm p)) = p :=
        ((R s).trans (Q s)).apply_symm_apply p
      rw [e]
      exact hp
    · exact ((R s).trans (Q s)).apply_symm_apply p
  · have hfixR : ∀ y : ℂ × ℝ, |y.2 - a| ≤ δ₁ / 4 → ρ s y = y := fun y hy => by
      refine hρfix y (fun u => ?_) s
      have hev : G =ᶠ[𝓝 (u, y)] fun q => F (0, q.2) := by
        have hopen : ∀ᶠ q : ℝ × (ℂ × ℝ) in 𝓝 (u, y), |q.2.2 - a| < δ₁ / 2 :=
          (Continuous.continuousAt (by fun_prop)).eventually_lt continuousAt_const
            (by dsimp only; linarith)
        filter_upwards [hopen] with q hq
        simp [G, hγ0 a ha _ hq]
      rw [hev.fderiv_eq]
      have hd : HasFDerivAt (fun q : ℝ × (ℂ × ℝ) => F (0, q.2)) _ (u, y) :=
        (hF.differentiable (by simp) (0, y)).hasFDerivAt.comp
          (f := fun q : ℝ × (ℂ × ℝ) => ((0 : ℝ), q.2)) (u, y)
          ((hasFDerivAt_const (0 : ℝ) (u, y)).prodMk hasFDerivAt_snd)
      rw [hd.fderiv]
      simp [show ((0 : ℝ), (0 : ℂ × ℝ)) = 0 from rfl]
    have haz : |(x, a).2 - a| ≤ δ₁ / 4 := by rw [sub_self, abs_zero]; linarith
    have hband' : ∀ (x : ℂ) (z : ℝ), |z - a| ≤ δ₁ / 4 → Q s (ρ s (x, z)) = ((Q s (x, a)).1, z) :=
      fun x z hz => by rw [hfixR _ hz, (hQband a ha x z (by linarith)).1 s]
    refine ⟨by
      show Q s (ρ s (x, z)) = ((Q s (ρ s (x, a))).1, z)
      rw [hband' x z hz, hfixR (x, a) haz], ?_⟩
    -- the inverse does the same
    show ρi s ((Q s).symm (x, z)) = ((ρi s ((Q s).symm (x, a))).1, z)
    have hQi : ∀ z, |z - a| ≤ δ₁ / 4 → (Q s).symm (x, z) = (((Q s).symm (x, a)).1, z) := by
      intro z hz
      set y := (Q s).symm (x, a)
      have hy : Q s y = (x, a) := (Q s).apply_symm_apply _
      have hy2 : y.2 = a := by
        rw [← hQlev s y, hy]
      refine EquivLike.injective (Q s) ?_
      rw [(Q s).apply_symm_apply, (hQband a ha y.1 z (by linarith)).1 s,
        show ((y.1, a) : ℂ × ℝ) = y from Prod.ext rfl hy2.symm, hy]
    have hρi : ∀ y : ℂ × ℝ, |y.2 - a| ≤ δ₁ / 4 → ρi s y = y := fun y hy => by
      conv_lhs => rw [← hfixR y hy]
      exact hρl s y
    rw [hQi z hz, hρi (_, z) hz, hρi ((Q s).symm (x, a)) (by rw [hQi a haz]; exact haz)]

end HandleCalculus.Gamma4

end

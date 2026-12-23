/-
The bigons of two steps at a lens of their strands.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.TranslateTop
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepLensBands

/-!
# The bigons of two steps

At a lens of two steps, with the circles of both families run from generic points over the lens
and the tunnels, the second family lies beside the first as bigons: at the meridian the bigon is
the lens, over a tunnel it is between the crossings of the two waves, and the ends of the band
over the lens are seen from the basepoint.

## Main results

* `KnotFloer.SurgeryFormula.IsStepLens.exists_seen`: the ends are seen.
* `KnotFloer.SurgeryFormula.IsStepLens.exists_isBigonSystem`: the bigons.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Diag HeegaardFloer
open FloerAnalysis.Isotopy (IsBand IsPositiveAt IsBandFamily wave waveArg waveNorm abs_wave_le
  periodic_wave wave_sub_eq_sin waveNorm_pos)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- The turned parameters between the ends and the corners of a lens. -/
private theorem turn_angles {κ θm φ : ℝ} (hκ : 0 < κ) (r : Bool) {θlo θ₁ θ₂ θhi : ℝ}
    (h0 : θlo < θ₁) (h1 : θ₁ < θm) (h2 : θm < θ₂) (h3 : θ₂ < θhi) :
    let f : ℝ → ℝ := fun θ => φ + turnSign r * (θm - θ) / κ
    let g : ℝ → ℝ := fun s => θm - turnSign r * κ * (s - φ)
    (∀ θ, g (f θ) = θ) ∧
    (f (cond r θlo θhi) < f (cond r θ₁ θ₂) ∧ f (cond r θ₁ θ₂) < φ ∧ φ < f (cond r θ₂ θ₁) ∧
      f (cond r θ₂ θ₁) < f (cond r θhi θlo)) ∧
    (∀ s ∈ Icc (f (cond r θlo θhi)) (f (cond r θhi θlo)), g s ∈ Icc θlo θhi) ∧
    (∀ s ∈ Ioo (f (cond r θ₁ θ₂)) (f (cond r θ₂ θ₁)), g s ∈ Ioo θ₁ θ₂) ∧
    ∀ s ∈ Ioo (f (cond r θlo θhi)) (f (cond r θ₁ θ₂)), g s ∈ Ioo θlo θ₁ ∪ Ioo θ₂ θhi := by
  intro f g
  have hgf : ∀ θ, g (f θ) = θ := fun θ => by
    cases r <;> simp only [f, g, turnSign, cond_true, cond_false] <;> field_simp <;> ring
  have hanti : ∀ a b, turnSign r * a < turnSign r * b → g b < g a := fun a b h => by
    simp only [g]
    nlinarith [mul_lt_mul_of_pos_left h hκ]
  have hmono : ∀ a b, turnSign r * a ≤ turnSign r * b → g b ≤ g a := fun a b h => by
    simp only [g]
    nlinarith [mul_le_mul_of_nonneg_left h hκ.le]
  refine ⟨hgf, ?_, ?_, ?_, ?_⟩
  · have hfg : ∀ θ θ', turnSign r * θ' < turnSign r * θ → f θ < f θ' := fun θ θ' h => by
      simp only [f, add_lt_add_iff_left]
      exact div_lt_div_of_pos_right (by linarith) hκ
    have hφ : f θm = φ := by simp [f]
    cases r <;> simp only [cond_true, cond_false] <;>
      refine ⟨hfg _ _ ?_, (hfg _ θm ?_).trans_eq hφ, hφ.ge.trans_lt (hfg θm _ ?_), hfg _ _ ?_⟩ <;>
      simp [turnSign] <;> assumption
  all_goals
    intro s hs
    cases r <;> simp only [cond_true, cond_false] at hs
  · exact ⟨(hgf θlo).ge.trans (hmono _ _ (by simpa [turnSign] using hs.2)),
      (hmono _ _ (by simpa [turnSign] using hs.1)).trans (hgf θhi).le⟩
  · exact ⟨(hgf θlo).ge.trans (hmono _ _ (by simpa [turnSign] using hs.1)),
      (hmono _ _ (by simpa [turnSign] using hs.2)).trans (hgf θhi).le⟩
  · exact ⟨(hgf θ₁).ge.trans_lt (hanti _ _ (by simpa [turnSign] using hs.2)),
      (hanti _ _ (by simpa [turnSign] using hs.1)).trans_le (hgf θ₂).le⟩
  · exact ⟨(hgf θ₁).ge.trans_lt (hanti _ _ (by simpa [turnSign] using hs.1)),
      (hanti _ _ (by simpa [turnSign] using hs.2)).trans_le (hgf θ₂).le⟩
  · exact Or.inr ⟨(hgf θ₂).ge.trans_lt (hanti _ _ (by simpa [turnSign] using hs.2)),
      (hanti _ _ (by simpa [turnSign] using hs.1)).trans_le (hgf θhi).le⟩
  · exact Or.inl ⟨(hgf θlo).ge.trans_lt (hanti _ _ (by simpa [turnSign] using hs.1)),
      (hanti _ _ (by simpa [turnSign] using hs.2)).trans_le (hgf θ₁).le⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1} {t : ℕ}
  {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ}
  {q : ℕ} {N : ℤ} {ε b' b η : ℝ} {L' L : ℤ → ℝ → ℝ} {v' v : ℝ × ℝ} {γ' γ : Circle → S}
  {d r₀ : ℤ} {l₁ h₁ l₂ h₂ : ℝ}

namespace IsStepLens

variable {γ₀ ρ δ : ℝ} {x : S} {i j : ℤ} {r : Bool} {θlo θ₁ θ₂ θhi : ℝ}
  {G₀ : ℝ × ℝ → S} {n₁ k₁ : ℤ} {θm φ : ℝ}

omit [RiemannSurface S] in
/-- **The ends over the lens are seen from the basepoint.** -/
theorem exists_seen (H : IsStepLens F L' L v' v γ' γ γ₀ δ x i j r θlo θ₁ θ₂ θhi)
    (D : IsStepSystem T φT ι F a₀ δ₀ σ q N ε b' b η L' L v' v γ' γ d r₀ l₁ h₁ l₂ h₂)
    (hW : IsBandWidth σ γ₀ ρ δ)
    (hG₀ : IsCurveBand T ι q (stackedLevel N a₀ δ₀ (angleStrands σ L')) ρ G₀)
    (hi : i = N * n₁ + k₁ * q) {w lo hi' u : ℝ}
    (hw : 1 / 2 < w ∧ w < 1) (hu : u ∈ Icc lo hi')
    (hin : ∀ s ∈ Icc lo hi', lensAngle q δ₀ θm φ r s ∈ Icc θlo θhi)
    (hθu : lensAngle q δ₀ θm φ r u = cond r θ₁ θ₂) :
    ∃ R : Set S, IsCompact R ∧ IsPreconnected R ∧ x ∈ R ∧
      Disjoint R (circleSet (waveFamily F v' γ')) ∧ Disjoint R (circleSet (waveFamily F v γ)) ∧
      ∀ s ∈ Icc lo hi', ∀ z, |z| = w →
        G₀ (lensShift q a₀ δ₀ n₁ θm φ r + turnSign r * s, turnSign r * z) ∈ R := by
  have W := D.upper.frame
  have hι := D.upper.injective
  have hL' := D.upper.strands
  have hL := D.lower.strands
  set y : ℝ → ℝ := fun s => lensShift q a₀ δ₀ n₁ θm φ r + turnSign r * s
  set side : ℝ → Set S := fun z => (fun s => G₀ (y s, turnSign r * z)) '' Icc lo hi'
  set θu := cond r θ₁ θ₂ with hθu'
  have hwin : ∀ s ∈ Icc lo hi', ∀ z, |z| = w → ∃ s', σ (s', lensAngle q δ₀ θm φ r s) =
      σ (L' i (lensAngle q δ₀ θm φ r s), lensAngle q δ₀ θm φ r s) + ρ * (turnSign r * z) ∧
      G₀ (y s, turnSign r * z) = F.band F.μ (s', lensAngle q δ₀ θm φ r s) := fun s hs z hz =>
    exists_lens_point W hι hL' hG₀ hi (mul_lensShift_add hL.pos W.pos n₁ θm φ r s)
      (H.abs_lt_of_mem (hin s hs)).le (by rw [abs_turnSign_mul, hz]; exact hw.2)
  -- points of the band at the meridian near the lens on neither family
  have hoff : ∀ {θ s : ℝ}, θ ∈ Icc θlo θhi → (∀ k, s ≠ L' k θ ∧ s ≠ L k θ) →
      F.band F.μ (s, θ) ∉ circleSet (waveFamily F v' γ') ∪ circleSet (waveFamily F v γ) := by
    intro θ s hθ hfree
    have h34 := H.abs_lt_of_mem hθ
    have hk : ∀ (u : ℝ × ℝ) (c : Circle → S), |u.1| + |u.2| ≤ 1 / 4 →
        F.band F.μ (s, θ) ∈ circleSet (waveFamily F u c) → F.band F.μ (s, θ) ∈ range c := by
      intro u c hu hmem
      obtain ⟨l, o, ho⟩ := mem_iUnion.1 hmem
      rcases eq_or_ne l F.μ with rfl | hl
      · exact ⟨o, by rwa [waveFamily_self] at ho⟩
      · obtain ⟨o', rfl⟩ := Circle.exp_surjective o
        rw [waveFamily_exp u c hl] at ho
        exact absurd (F.band_disjoint l F.μ _ _ (((abs_wave_le u o').trans hu).trans_lt
          (by norm_num)) (h34.trans (by norm_num)) ho) hl
    rintro (hmem | hmem)
    · obtain ⟨k, e⟩ := (D.upper.curve.band_mem_middle_iff hL' W hι h34.le).1
        (hk _ _ D.waves.small' hmem)
      exact (hfree k).1 e
    · obtain ⟨k, e⟩ := (D.lower.curve.band_mem_middle_iff hL W hι h34.le).1
        (hk _ _ D.waves.small hmem)
      exact (hfree k).2 e
  have hρw : ∀ z, |z| = w → |ρ * (turnSign r * z)| = ρ * w := fun z hz => by
    rw [abs_mul, abs_of_pos hW.pos, abs_turnSign_mul, hz]
  have hρw1 : ρ * w < 8 * ρ := by linarith [mul_lt_of_lt_one_right hW.pos hw.2, hW.pos]
  have hside : ∀ z, |z| = w → Disjoint (side z)
      (circleSet (waveFamily F v' γ') ∪ circleSet (waveFamily F v γ)) := fun z hz => by
    refine disjoint_left.2 ?_
    rintro _ ⟨s, hs, rfl⟩ hmem
    have hθ := hin s hs
    obtain ⟨s', hs', hG'⟩ := hwin s hs z hz
    set θ := lensAngle q δ₀ θm φ r s
    refine hoff hθ (fun k => ⟨fun e => ?_, fun e => ?_⟩) (by rw [← hG']; exact hmem)
    all_goals
      have hlt : |σ (s', θ) - σ (L' i θ, θ)| < 8 * ρ := by
        rw [hs', add_sub_cancel_left, hρw z hz]; exact hρw1
      have habs : |σ (s', θ) - σ (L' i θ, θ)| = ρ * w := by
        rw [hs', add_sub_cancel_left, hρw z hz]
    · rw [H.eq_first hW hL' (H.abs_lt_of_mem hθ).le hlt e, sub_self, abs_zero] at habs
      linarith [mul_pos hW.pos (show 0 < w by linarith [hw.1])]
    · rw [H.eq_second hW hθ hlt e] at habs
      have hnear := (hW.near θ _ _ ((H.abs_lt_of_mem hθ).le.trans (by norm_num)) (H.near θ hθ))
      rw [habs] at hnear
      linarith [mul_lt_mul_of_pos_left hw.1 hW.pos]
  obtain ⟨R, sₗ, sᵤ, hRc, hR, hxR, hR1, hR2, hml, hmu, hbet, hfree⟩ := H.seen
  have hu' : θu ∈ Icc θlo θhi := by rw [← hθu]; exact hin u hu
  have hσc : StrictMono fun s => σ (s, θu) :=
    strictMono_angle W hι ((H.abs_lt_of_mem hu').trans (by norm_num))
  -- the connectors
  have hconn : ∀ z, |z| = w → ∃ C : Set S, IsCompact C ∧ IsPreconnected C ∧
      G₀ (y u, turnSign r * z) ∈ C ∧ (C ∩ R).Nonempty ∧
      Disjoint C (circleSet (waveFamily F v' γ') ∪ circleSet (waveFamily F v γ)) := by
    intro z hz
    obtain ⟨s, hs, hGs⟩ := hwin u hu z hz
    rw [hθu] at hs hGs
    have hne0 : ρ * (turnSign r * z) ≠ 0 := fun e => by
      have := hρw z hz
      rw [e, abs_zero] at this
      linarith [mul_pos hW.pos (show 0 < w by linarith [hw.1])]
    obtain ⟨hz1, hz2⟩ := abs_lt.1 ((hρw z hz).trans_lt hρw1)
    obtain ⟨S₀, hS₀, hseg⟩ : ∃ S₀, F.band F.μ (S₀, θu) ∈ R ∧ ∀ s' ∈ uIcc s S₀, s' ≠ L' i θu ∧
        (s' ∈ Icc sₗ sᵤ ∨ |σ (s', θu) - σ (L' i θu, θu)| < 8 * ρ) := by
      rcases lt_or_gt_of_ne hne0 with hneg | hpos
      · have hlt : s < L' i θu := hσc.lt_iff_lt.1 (by linarith)
        refine ⟨sₗ, hml, fun s' hs' => ⟨(hs'.2.trans_lt (max_lt hlt hbet.1)).ne, ?_⟩⟩
        rcases le_total s sₗ with h | h
        · rw [uIcc_of_le h] at hs'
          refine Or.inr (abs_lt.2 ⟨?_, ?_⟩)
          · linarith [hσc.monotone hs'.1]
          · linarith [hσc.monotone (hs'.2.trans hbet.1.le), hW.pos]
        · rw [uIcc_of_ge h] at hs'
          exact Or.inl ⟨hs'.1, hs'.2.trans (hlt.trans hbet.2).le⟩
      · have hlt : L' i θu < s := hσc.lt_iff_lt.1 (by linarith)
        refine ⟨sᵤ, hmu, fun s' hs' => ⟨((lt_min hlt hbet.2).trans_le hs'.1).ne', ?_⟩⟩
        rcases le_total s sᵤ with h | h
        · rw [uIcc_of_le h] at hs'
          exact Or.inl ⟨(hbet.1.trans hlt).le.trans hs'.1, hs'.2⟩
        · rw [uIcc_of_ge h] at hs'
          refine Or.inr (abs_lt.2 ⟨?_, ?_⟩)
          · linarith [hσc.monotone (hbet.2.le.trans hs'.1), hW.pos]
          · linarith [hσc.monotone hs'.2]
    have hcont : Continuous fun s' => F.band F.μ (s', θu) :=
      (F.isBand F.μ).contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
    refine ⟨(fun s' => F.band F.μ (s', θu)) '' uIcc s S₀, isCompact_uIcc.image hcont,
      isPreconnected_uIcc.image _ hcont.continuousOn, ⟨s, left_mem_uIcc, hGs.symm⟩,
      ⟨_, ⟨S₀, right_mem_uIcc, rfl⟩, hS₀⟩, disjoint_left.2 ?_⟩
    rintro _ ⟨s', hs', rfl⟩
    obtain ⟨hne, hcase⟩ := hseg s' hs'
    refine hoff hu' fun k => ?_
    rcases hcase with hc | hc
    · exact hfree s' hc hne k
    · exact ⟨fun e => hne (H.eq_first hW hL' (H.abs_lt_of_mem hu').le hc e),
        fun e => hne ((H.eq_second hW hu' hc e).trans
          (H.zero θu (by cases r <;> simp [hθu'])))⟩
  have hw0 : 0 < w := by linarith [hw.1]
  obtain ⟨C₁, hc₁, hC₁, hu₁, hR₁, h₁⟩ := hconn w (abs_of_pos hw0)
  obtain ⟨C₂, hc₂, hC₂, hu₂, hR₂, h₂⟩ := hconn (-w) (by rw [abs_neg, abs_of_pos hw0])
  have hcn : ∀ z, Continuous fun s => G₀ (y s, turnSign r * z) := fun z =>
    hG₀.isBand.contMDiff.continuous.comp
      ((continuous_const.add (continuous_const.mul continuous_id)).prodMk continuous_const)
  refine ⟨R ∪ C₁ ∪ C₂ ∪ side w ∪ side (-w),
    (((hRc.union hc₁).union hc₂).union (isCompact_Icc.image (hcn _))).union
      (isCompact_Icc.image (hcn _)), ?_, Or.inl (Or.inl (Or.inl (Or.inl hxR))), ?_, ?_,
    fun s hs z hz => ?_⟩
  · obtain ⟨p₁, hp₁, hp₁'⟩ := hR₁
    obtain ⟨p₂, hp₂, hp₂'⟩ := hR₂
    refine IsPreconnected.union (G₀ (y u, turnSign r * -w)) (Or.inl (Or.inr hu₂))
      ⟨u, hu, rfl⟩ ?_ (isPreconnected_Icc.image _ (hcn _).continuousOn)
    refine IsPreconnected.union (G₀ (y u, turnSign r * w)) (Or.inl (Or.inr hu₁))
      ⟨u, hu, rfl⟩ ?_ (isPreconnected_Icc.image _ (hcn _).continuousOn)
    exact IsPreconnected.union p₂ (Or.inl hp₂') hp₂
      (IsPreconnected.union p₁ hp₁' hp₁ hR hC₁) hC₂
  · simp only [disjoint_union_left]
    exact ⟨⟨⟨⟨hR1, (disjoint_union_right.1 h₁).1⟩, (disjoint_union_right.1 h₂).1⟩,
      (disjoint_union_right.1 (hside w (abs_of_pos hw0))).1⟩,
      (disjoint_union_right.1 (hside (-w) (by rw [abs_neg, abs_of_pos hw0]))).1⟩
  · simp only [disjoint_union_left]
    exact ⟨⟨⟨⟨hR2, (disjoint_union_right.1 h₁).2⟩, (disjoint_union_right.1 h₂).2⟩,
      (disjoint_union_right.1 (hside w (abs_of_pos hw0))).2⟩,
      (disjoint_union_right.1 (hside (-w) (by rw [abs_neg, abs_of_pos hw0]))).2⟩
  · rcases (abs_eq hw0.le).1 hz with rfl | rfl
    exacts [Or.inl (Or.inr ⟨s, hs, rfl⟩), Or.inr ⟨s, hs, rfl⟩]

/-- **Generic phases** over the tunnels and the lens. -/
theorem exists_phases [Nonempty S]
    (D : IsStepSystem T φT ι F a₀ δ₀ σ q N ε b' b η L' L v' v γ' γ d r₀ l₁ h₁ l₂ h₂)
    (hx : ∀ k, x ∉ circleSet (stepFamilies F v' v γ' γ k)) (n : ℤ) (hθ : θ₁ < θ₂) :
    ∃ φ θm : ℝ, φ ∈ Ioo (waveArg v' v) (waveArg v' v + π) ∧ θm ∈ Ioo θ₁ θ₂ ∧
      ∀ (k : Fin (t + 1)) (m : ℤ),
        waveFamily F v' γ' k (Circle.exp (if k = F.μ then
          (a₀ + n * (2 * π) - δ₀ * θm) / q + m * π else φ + m * π)) ∉
          circleSet F.lower ∪ circleSet (waveFamily F v γ) := by
  set Q := D.quadruple x hx
  have hfin : ∀ k, {s : ℝ | waveFamily F v' γ' k (Circle.exp s) ∈
      circleSet F.lower ∪ circleSet (waveFamily F v γ)}.Countable :=
    fun k => countable_exp_mem (Q.curve_isSmoothEmbedding 1 k).isEmbedding.injective (by
      refine ((Q.finite_inter (i := 1) (j := 0) (by decide)).union
        (Q.finite_inter (i := 1) (j := 2) (by decide))).subset ?_
      rintro y ⟨hy | hy, hy'⟩
      exacts [Or.inl ⟨mem_iUnion.2 ⟨k, hy'⟩, hy⟩, Or.inr ⟨mem_iUnion.2 ⟨k, hy'⟩, hy⟩])
  have hq : (0 : ℝ) < q := by exact_mod_cast D.lower.strands.pos
  have hδ := D.upper.frame.pos
  obtain ⟨φ, hφI, hφ⟩ := exists_avoiding_phases (countable_iUnion hfin)
    (lt_add_of_pos_right (waveArg v' v) Real.pi_pos)
  obtain ⟨ym, ⟨hy₁, hy₂⟩, hym⟩ := exists_avoiding_phases (hfin F.μ)
    (show (a₀ + n * (2 * π) - δ₀ * θ₂) / q < (a₀ + n * (2 * π) - δ₀ * θ₁) / q from
      div_lt_div_of_pos_right (by linarith [mul_lt_mul_of_pos_left hθ hδ]) hq)
  refine ⟨φ, (a₀ + n * (2 * π) - q * ym) / δ₀, hφI, ⟨?_, ?_⟩, fun k m => ?_⟩
  · rw [lt_div_iff₀ hq] at hy₂
    rw [lt_div_iff₀ hδ]
    linarith
  · rw [div_lt_iff₀ hq] at hy₁
    rw [div_lt_iff₀ hδ]
    linarith
  · split_ifs with hk
    · rw [show (a₀ + n * (2 * π) - δ₀ * ((a₀ + n * (2 * π) - q * ym) / δ₀)) / q = ym by
        field_simp [hδ.ne', hq.ne']
        ring, hk]
      exact hym m
    · exact fun hmem => hφ m (mem_iUnion.2 ⟨k, hmem⟩)

/-- **The bigons of a lens.** -/
theorem exists_isBigonSystem [Nonempty S]
    (H : IsStepLens F L' L v' v γ' γ γ₀ δ x i j r θlo θ₁ θ₂ θhi)
    (D : IsStepSystem T φT ι F a₀ δ₀ σ q N ε b' b η L' L v' v γ' γ d r₀ l₁ h₁ l₂ h₂)
    (hW : IsBandWidth σ γ₀ ρ δ)
    (hG₀ : IsCurveBand T ι q (stackedLevel N a₀ δ₀ (angleStrands σ L')) ρ G₀)
    (hb : ∀ k, ∃ l : ℤ, |b' + slotLevel q ε k - l * (2 * π) - F.s₀| + ρ ≤ η)
    (hx : ∀ k, x ∉ circleSet (stepFamilies F v' v γ' γ k))
    (hxt : ∀ k, k ≠ F.μ → ∀ p : ℝ × ℝ, |p.2| ≤ 3 / 4 → x ≠ F.band k p)
    (hxs : ∀ y w, |w| < ρ →
      ι x ≠ torusPoint T y (stackedLevel N a₀ δ₀ (angleStrands σ L') y + w)) :
    ∃ (a : Fin 3 → Fin (t + 1) → ℝ) (rr : Fin 3 → Fin (t + 1) → Bool)
      (G : Fin (t + 1) → ℝ × ℝ → S) (φ m ρ' : ℝ) (lo hi u w : Fin (t + 1) → ℝ)
      (g : Fin (t + 1) → ℝ → ℝ),
      let T' := (D.quadruple x hx).reparam (by norm_num : 2 ≤ 3)
        (f := ![0, 1, 2]) (by decide) a rr
      IsBigonSystem T' G F.μ φ m ρ' lo hi u w g ∧
        (∀ l ≠ 1, ∀ k s, Real.sin (s - φ) = 0 → G k (s, 0) ∉ circleSet (T'.curve l)) ∧
        ∀ k, G k (u k, 0) = stepCorner F L' v' v i (cond r θ₁ θ₂) k := by
  obtain ⟨ho0, ho1, ho2, ho3, ho4⟩ := H.order
  have W := D.upper.frame
  have hι := D.upper.injective
  have hL' := D.upper.strands
  have hL := D.lower.strands
  have hA' := hL'.isAngleStrands W hι
  obtain ⟨n₁, k₁, ei⟩ := hA'.exists_window i
  obtain ⟨n₂, k₂, ej⟩ := (hL.isAngleStrands W hι).exists_window j
  obtain ⟨φ, θm, ⟨hφ₁, hφ₂⟩, ⟨hm₁, hm₂⟩, hgen⟩ := exists_phases D hx n₁ ho2
  set φ₀ := waveArg v' v
  set c := lensShift q a₀ δ₀ n₁ θm φ r with hc
  set G := lensBands F v' G₀ c r
  set gμ := lensGraph q N a₀ δ₀ σ L' L ρ n₁ k₁ n₂ k₂ θm φ r
  set g : Fin (t + 1) → ℝ → ℝ :=
    update (fun _ s => 2 * (waveNorm v' v * Real.sin (s - φ₀))) F.μ gμ
  have hκ : 0 < (q : ℝ) / δ₀ := div_pos (by exact_mod_cast hL.pos) W.pos
  obtain ⟨hθf, ⟨ht₀, ht₁, ht₂, ht₃⟩, hin, hmid, hout⟩ :=
    turn_angles (φ := φ) hκ r ho1 hm₁ hm₂ ho3
  set tf : ℝ → ℝ := fun θ => φ + turnSign r * (θm - θ) / ((q : ℝ) / δ₀)
  replace hθf : ∀ θ, lensAngle q δ₀ θm φ r (tf θ) = θ := hθf
  set θu := cond r θ₁ θ₂
  set θw := cond r θ₂ θ₁
  set m := max (1 / 2) (2 * waveNorm v' v) with hm
  have hm1 : m < 1 := max_lt (by norm_num) (by linarith [D.waves.waveNorm_lt_half])
  have hmh : 1 / 2 ≤ m := le_max_left _ _
  have hρ'm : m < (m + 1) / 2 := by linarith
  have hN := waveNorm_pos D.waves.ne
  have hgk : ∀ {k}, k ≠ F.μ → g k = fun s => 2 * (waveNorm v' v * Real.sin (s - φ₀)) :=
    fun hk => update_of_ne hk ..
  have hlow : ∀ k ≠ F.μ, ∀ s, |g k s| ≤ m := fun k hk s => by
    rw [hgk hk]
    simp only
    rw [abs_mul, abs_mul, abs_of_pos hN, abs_two, hm]
    exact le_max_of_le_right (by
      nlinarith [mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (s - φ₀)) hN.le])
  obtain ⟨hfam, hpos⟩ :=
    isBandFamily_lensBands W hι hL' hG₀ D.waves.small' D.upper.gap hb hxt hxs c r
  set u : Fin (t + 1) → ℝ := update (fun _ => φ₀) F.μ (tf θu)
  set lo : Fin (t + 1) → ℝ := update (fun _ => φ₀ - 1) F.μ (tf (cond r θlo θhi))
  set hi : Fin (t + 1) → ℝ := update (fun _ => φ₀ + π + 1) F.μ (tf (cond r θhi θlo))
  set w : Fin (t + 1) → ℝ := update (fun _ => φ₀ + π) F.μ (tf θw)
  set a : Fin 3 → Fin (t + 1) → ℝ := fun l k =>
    if k = F.μ then ![0, c, lensShift q a₀ δ₀ n₂ θm φ r] l else 0
  set rr : Fin 3 → Fin (t + 1) → Bool := fun l k => if k = F.μ then ![false, r, r] l else false
  refine ⟨a, rr, G, φ, m, (m + 1) / 2, lo, hi, u, w, g, ?_⟩
  intro T'
  have hcs : ∀ l, circleSet (T'.curve l) = circleSet (stepFamilies F v' v γ' γ (![0, 1, 2] l)) :=
    fun l => iUnion_congr fun k => range_turnCircle _ _ _
  have hfirst : ∀ (k : Fin (t + 1)) (s : ℝ),
      waveFamily F v' γ' k (Circle.exp (a 1 k + turnSign (rr 1 k) * s)) = G k (s, 0) :=
    fun k s => by
    rcases eq_or_ne k F.μ with rfl | hk
    · rw [waveFamily_self, show G F.μ (s, 0) = _ from lensBands_self G₀ c r (s, 0), mul_zero,
        ← hG₀.apply_zero hι (hA'.isSlopeLevel W.pos W.le_one) D.upper.curve.apply_eq]
      simp [a, rr]
    · rw [waveFamily_exp v' γ' hk, show G k = _ from lensBands_of_ne G₀ c r hk]
      simp [a, rr, hk, turnSign]
  have hcore : ∀ (k : Fin (t + 1)) (s : ℝ), T'.curve 1 k (Circle.exp s) = G k (s, 0) :=
    fun k s => (turnCircle_exp _ _ _ _).trans (hfirst k s)
  have hparam : ∀ (k : Fin (t + 1)) (s : ℝ), |g k s| < 1 →
      T'.curve 2 k (Circle.exp s) = G k (s, g k s) := fun k s hs => by
    refine (turnCircle_exp _ _ _ _).trans ?_
    show waveFamily F v γ k (Circle.exp (a 2 k + turnSign (rr 2 k) * s)) = _
    rcases eq_or_ne k F.μ with rfl | hk
    · rw [show g F.μ = gμ from update_self ..] at hs ⊢
      rw [waveFamily_self, show G F.μ (s, gμ s) = _ from lensBands_self G₀ c r (s, gμ s),
        ← apply_exp_lensGraph W hι hG₀ hL D.lower.curve hs]
      simp [a, rr]
    · rw [waveFamily_exp v γ hk, show G k = _ from lensBands_of_ne G₀ c r hk, hgk hk]
      simp [a, rr, hk, turnSign]
      rw [← wave_sub_eq_sin, add_sub_cancel]
  have hθin : ∀ s ∈ Icc (lo F.μ) (hi F.μ), lensAngle q δ₀ θm φ r s ∈ Icc θlo θhi := by
    simpa [lo, hi, lensAngle] using hin
  have honly : ∀ k (z : ℝ × ℝ), z.1 ∈ Icc (lo k) (hi k) → |z.2| < 1 →
      G k z ∈ circleSet (T'.curve 2) → z.2 = g k z.1 := by
    rintro k ⟨s, y⟩ hz hy hmem
    rw [hcs] at hmem
    rcases eq_or_ne k F.μ with rfl | hk
    · rw [show g F.μ = gμ from update_self ..]
      exact H.eq_lensGraph hW D hG₀ ei ej (hθin s hz) hy
        (lensBands_self (v' := v') G₀ c r (s, y) ▸ hmem)
    · obtain ⟨l, o, ho⟩ := mem_iUnion.1 hmem
      replace ho : waveFamily F v γ l o = F.band k (s, wave v' s + 1 / 2 * y) :=
        ho.trans (congrFun (lensBands_of_ne G₀ c r hk) (s, y))
      have hh := abs_sheared_le D.waves.small' (s := s) hy
      rcases eq_or_ne l F.μ with rfl | hl
      · rw [waveFamily_self] at ho
        exact absurd ho.symm (D.lower.curve.band_ne hL W hι D.lower.gap D.lower.slots hk hh o)
      obtain ⟨o', rfl⟩ := Circle.exp_surjective o
      rw [waveFamily_exp v γ hl] at ho
      have h4 : |wave v o'| < 1 :=
        ((abs_wave_le v o').trans D.waves.small).trans_lt (by norm_num)
      obtain rfl := F.band_disjoint l k _ _ h4 (hh.trans_lt (by norm_num)) ho
      obtain ⟨e1, n, hn⟩ := (F.isBand l).injective (o', wave v o') (s, _) h4
        (hh.trans_lt (by norm_num)) ho
      simp only at e1 hn
      rw [show o' = s + n * (2 * π) by linarith, (periodic_wave v).int_mul n] at e1
      rw [hgk hk]
      simp only
      rw [← wave_sub_eq_sin]
      linarith
  have hval : ∀ {θ}, θ ∈ Icc θlo θhi →
      gμ (tf θ) = turnSign r * (σ (L j θ, θ) - σ (L' i θ, θ)) / ρ := fun hθ => by
    have h := lensGraph_window (ρ := ρ) (θm := θm) (φ := φ) (r := r) W hL' hL ei ej (s := tf _)
      (by rw [hθf]; exact (H.abs_lt_of_mem hθ).le)
    rwa [hθf] at h
  have hsign : ∀ s ∈ Icc (lo F.μ) (hi F.μ),
      (0 < turnSign r * (L j (lensAngle q δ₀ θm φ r s) - L' i (lensAngle q δ₀ θm φ r s)) →
        0 < gμ s) ∧
      (turnSign r * (L j (lensAngle q δ₀ θm φ r s) - L' i (lensAngle q δ₀ θm φ r s)) < 0 →
        gμ s < 0) := fun s hs => by
    have h34 := H.abs_lt_of_mem (hθin s hs)
    have hmono := strictMono_angle W hι (h34.trans (by norm_num))
    rw [show gμ s = _ from lensGraph_window W hL' hL ei ej h34.le]
    cases r <;> simp only [turnSign, cond_true, cond_false, one_mul, neg_one_mul, neg_sub,
      sub_pos, sub_neg]
    · exact ⟨fun h => div_pos (sub_pos.2 (hmono h)) hW.pos,
        fun h => div_neg_of_neg_of_pos (sub_neg.2 (hmono h)) hW.pos⟩
    · exact ⟨fun h => div_pos (sub_pos.2 (hmono h)) hW.pos,
        fun h => div_neg_of_neg_of_pos (sub_neg.2 (hmono h)) hW.pos⟩
  have hu' : θu ∈ Icc θlo θhi ∧ θw ∈ Icc θlo θhi ∧ θu ∈ ({θ₁, θ₂} : Set ℝ) ∧
      θw ∈ ({θ₁, θ₂} : Set ℝ) := by
    cases r <;> simp [θu, θw] <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  refine ⟨⟨rfl, ?_, hpos, hcore, ⟨by linarith, hρ'm, by linarith⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hparam, hlow, honly, ?_⟩, ?_, ?_⟩
  · show IsBandFamily (range fun _ : Fin 1 => x) G
    rwa [range_const]
  · intro (k : Fin (t + 1))
    rcases eq_or_ne k F.μ with rfl | hk
    · rw [show g F.μ = gμ from update_self ..]
      exact (contDiff_lensGraph W hι hL' hL ρ n₁ k₁ n₂ k₂ θm φ r).of_le (by simp)
    · rw [hgk hk]
      fun_prop
  · intro (k : Fin (t + 1))
    rcases eq_or_ne k F.μ with rfl | hk
    · simp only [lo, hi, u, w, update_self]
      have hb1 : ∀ θ ∈ ({θ₁, θ₂} : Set ℝ), |tf θ - φ| < π := fun θ hθ => by
        simp only [tf, add_sub_cancel_left, abs_div, abs_turnSign_mul, abs_of_pos W.pos,
          Nat.abs_cast]
        rw [div_lt_iff₀ hκ]
        have h1 : |θm - θ| ≤ 3 / 2 := by
          rcases hθ with rfl | rfl <;> exact abs_le.2 ⟨by linarith, by linarith⟩
        have h2 : 1 ≤ (q : ℝ) / δ₀ := by
          rw [le_div_iff₀ W.pos, one_mul]
          exact W.le_one.trans (by exact_mod_cast hL.pos)
        nlinarith [Real.pi_gt_three]
      have h1 := abs_lt.1 (hb1 θu hu'.2.2.1)
      have h2 := abs_lt.1 (hb1 θw hu'.2.2.2)
      exact ⟨ht₀, ht₁, ht₂, ht₃, by linarith, by linarith⟩
    · simp only [lo, hi, u, w, update_of_ne hk]
      exact ⟨by linarith, hφ₁, hφ₂, by linarith, by linarith, by linarith⟩
  · intro (k : Fin (t + 1))
    rcases eq_or_ne k F.μ with rfl | hk
    · rw [show g F.μ = gμ from update_self .., show u F.μ = tf θu from update_self .., hval hu'.1,
        H.zero θu hu'.2.2.1]
      simp
    · simp [hgk hk, u, update_of_ne hk]
  · intro (k : Fin (t + 1))
    rcases eq_or_ne k F.μ with rfl | hk
    · rw [show g F.μ = gμ from update_self .., show w F.μ = tf θw from update_self ..,
        hval hu'.2.1, H.zero θw hu'.2.2.2]
      simp
    · simp [hgk hk, w, update_of_ne hk]
  · intro (k : Fin (t + 1)) s hs
    rcases eq_or_ne k F.μ with rfl | hk
    · simp only [u, w, update_self] at hs
      rw [show g F.μ = gμ from update_self ..]
      refine (hsign s ?_).1 (H.sign _ (hmid s hs))
      simp only [lo, hi, update_self]
      exact ⟨(ht₀.trans hs.1).le, (hs.2.trans ht₃).le⟩
    · simp only [u, w, update_of_ne hk] at hs
      rw [hgk hk]
      exact mul_pos two_pos (mul_pos hN
        (Real.sin_pos_of_pos_of_lt_pi (by linarith [hs.1]) (by linarith [hs.2])))
  · intro (k : Fin (t + 1))
    rcases eq_or_ne k F.μ with rfl | hk
    · rw [show g F.μ = gμ from update_self .., show u F.μ = tf θu from update_self ..]
      filter_upwards [Ioo_mem_nhdsLT ht₀] with s hs
      refine (hsign s ?_).2 (H.outside _ (hout s hs))
      simp only [lo, hi, update_self]
      exact ⟨hs.1.le, (hs.2.trans (ht₁.trans (ht₂.trans ht₃))).le⟩
    · simp only [u, update_of_ne hk, hgk hk]
      filter_upwards [Ioo_mem_nhdsLT (sub_lt_self φ₀ Real.pi_pos)] with s hs
      exact mul_neg_of_pos_of_neg two_pos (mul_neg_of_pos_of_neg hN
        (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hs.2]) (by linarith [hs.1])))
  · intro (k : Fin (t + 1)) s hs
    rcases eq_or_ne k F.μ with rfl | hk
    · simp only [u, w, update_self] at hs
      rw [show g F.μ = gμ from update_self ..]
      refine (H.abs_lensGraph_le W hW hL' hL ei ej ?_).trans hmh
      exact hin s ⟨ht₀.le.trans hs.1, hs.2.trans ht₃.le⟩
    · exact hlow k hk s
  · obtain ⟨R, hRc, hR, hxR, hR1, hR2, hends⟩ := H.exists_seen D hW hG₀ ei
      (w := (m + 1) / 2) (lo := lo F.μ) (hi' := hi F.μ) (u := u F.μ)
      ⟨by linarith, by linarith⟩ (by
        simp only [lo, hi, u, update_self]
        exact ⟨ht₀.le, (ht₁.trans (ht₂.trans ht₃)).le⟩) hθin
      (by simp only [u, update_self, hθf]; rfl)
    refine ⟨R, hRc, hR, ⟨⟨0, Nat.one_pos⟩, hxR⟩, by rwa [hcs], by rwa [hcs], fun s hs => ⟨?_, ?_⟩⟩
    · rw [show G F.μ (s, (m + 1) / 2) = _ from lensBands_self G₀ c r (s, (m + 1) / 2)]
      exact hends s hs _ (abs_of_pos (by linarith))
    · rw [show G F.μ (s, -((m + 1) / 2)) = _ from lensBands_self G₀ c r (s, -((m + 1) / 2))]
      exact hends s hs _ (by rw [abs_neg, abs_of_pos]; linarith)
  -- generic zeros
  · intro l hl (k : Fin (t + 1)) s hs
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hs
    obtain rfl : s = φ + n * π := by linarith
    rw [← hfirst, hcs]
    have hkey : waveFamily F v' γ' k (Circle.exp (a 1 k + turnSign (rr 1 k) * (φ + n * π))) ∉
        circleSet F.lower ∪ circleSet (waveFamily F v γ) := by
      rcases eq_or_ne k F.μ with rfl | hk
      · obtain ⟨n', hn'⟩ : ∃ n' : ℤ, turnSign r * (n * π) = n' * π := by
          cases r
          exacts [⟨n, by simp [turnSign]⟩, ⟨-n, by simp [turnSign]⟩]
        have := hgen F.μ n'
        rw [if_pos rfl] at this
        have e1 : a 1 F.μ + turnSign (rr 1 F.μ) * (φ + n * π) =
            (a₀ + n₁ * (2 * π) - δ₀ * θm) / q + n' * π := by
          simp [a, rr, hc, lensShift, ← hn']
          ring
        rwa [e1]
      · have := hgen k n
        rw [if_neg hk] at this
        simpa [a, rr, hk, turnSign] using this
    fin_cases l
    · exact fun hmem => hkey (Or.inl hmem)
    · exact absurd rfl hl
    · exact fun hmem => hkey (Or.inr hmem)
  -- the corners
  · intro (k : Fin (t + 1))
    rcases eq_or_ne k F.μ with rfl | hk
    · rw [show u F.μ = tf θu from update_self ..,
        show G F.μ (tf θu, 0) = _ from lensBands_self G₀ c r (tf θu, 0), stepCorner, if_pos rfl]
      have h34 := H.abs_lt_of_mem hu'.1
      obtain ⟨s, hs, hGs⟩ := exists_lens_point W hι hL' hG₀ ei
        ((mul_lensShift_add hL.pos W.pos n₁ θm φ r (tf θu)).trans (by rw [hθf]))
        h34.le (show |(0 : ℝ)| < 1 by simp)
      rw [mul_zero, add_zero] at hs
      rw [mul_zero, hGs, (strictMono_angle W hι (h34.trans (by norm_num))).injective hs]
    · simp [u, stepCorner, hk, show G k = _ from lensBands_of_ne G₀ c r hk, φ₀]

end IsStepLens

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end

/-
The strips of an open book after a half twist.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.ChordStrip
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.StripTubes

/-!
# The strips of an open book after a half twist

* `HalfTwist.IsTwistTube.exists_isStripSystem`: the old strips, with other parameters near their
  ends, and the strip of the half twist are strips of the new book.
-/

open Set Function Filter Topology FarFloer.Contact
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass.HalfTwist

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {s : M → ℂ} {Φ : ℝ × ℂ → M}
  {ε θ : ℝ} {χ a : ℝ → ℝ} {n n' : ℕ} {L : Knot.Link (𝓡 3) M n} {L' : Knot.Link (𝓡 3) M n'}
  {ρ : M → ℂ} {T : Knot.Tube L} {T' : Knot.Tube L'} {Ψ : ℝ × ℂ → M} {κ : Type*} {δ₁ l δ e β : ℝ}
  {F : κ → ℝ × ℝ → M} {G : ℝ × ℝ → ℝ × ℂ} {r φ : ℝ → ℝ}

/-- **The strips after a half twist.** -/
theorem IsTwistTube.exists_isStripSystem [T2Space M]
    (hT' : IsTwistTube o (twist χ a s Φ ε) ε θ Ψ F T' l δ) (hΦ : IsTwistBox o s Φ ε)
    (h : IsTwist 1 ε χ a) (hθ : |θ| + ε < Real.pi)
    (hs : IsBookFunction L (fun x => -(Complex.exp (θ * Complex.I) * ρ x)) s)
    (hΨ : IsPageScrew o (twist χ a s Φ ε) Φ ε θ Ψ) (hF : IsStripSystem ρ T δ₁ F)
    (hdisj : ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, F i p ∉ Φ '' box ε)
    (hG : IsChordStrip δ e G r φ) (he : 0 < e) (heε : e ≤ ε) (hβ : 0 < β) (hβ' : β ≤ 1 / 2) :
    ∃ q : κ → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (q i) ∧ StrictMono (q i) ∧ q i 0 = 0 ∧ q i 1 = 1 ∧
        ∀ s ∈ Icc (β / 2) (1 - β / 2), q i s = s) ∧
      IsStripSystem (pageFunction θ fun x => twist χ a s Φ ε x / (‖twist χ a s Φ ε x‖ : ℂ)) T'
        (β / 4) fun i : Option κ => i.elim (Ψ ∘ G) fun i p => F i (q i p.1, p.2) := by
  choose j₁ t₁ c₁ η₁ hc₁ hη₁ hη₁' he₁ using hT'.exists_end_one
  choose j₀ t₀ c₀ η₀ hc₀ hη₀ hη₀' he₀ using hT'.exists_end_zero
  choose q hq hqd hq0 hq1 hqi using fun i =>
    exists_climb (hη₀ i) (hη₀' i) (hη₁ i) (hη₁' i) hβ (by linarith)
  have hmono : ∀ i, StrictMono (q i) := fun i => strictMono_of_deriv_pos fun s => by
    obtain ⟨d, hd, h⟩ := hqd i s
    rwa [h.deriv]
  have hq00 : ∀ i, q i 0 = 0 := fun i => by rw [hq0 i 0 (by linarith), endRate_zero]
  have hq11 : ∀ i, q i 1 = 1 := fun i => by
    rw [hq1 i 1 (by linarith), sub_self, endRate_zero, sub_zero]
  refine ⟨q, fun i => ⟨hq i, hmono i, hq00 i, hq11 i, hqi i⟩, ?_⟩
  have hθ' := abs_le.1 (le_sub_iff_add_le.2 hθ.le)
  have hε := hΦ.pos
  -- the new strip lies in the screw
  have hreg : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      G p ∈ screwRegion (-(Real.pi + θ) - ε) (Real.pi - θ + ε) 3 := fun p hp => by
    obtain ⟨h1, h2⟩ := hG.near p hp
    have h3 := abs_le.1 h1
    exact ⟨⟨by linarith, by linarith⟩, (show ‖_‖ < _ from h2).trans (by norm_num)⟩
  have hwin : ∀ u ∈ Icc (-1 : ℝ) 1,
      e * u ∈ Icc (-(Real.pi + θ) - 3 * ε / 4) (Real.pi - θ + 3 * ε / 4) := fun u hu =>
    ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  -- the old strips keep their boxes
  have hmaps : ∀ i, MapsTo (fun p : ℝ × ℝ => (q i p.1, p.2)) (Icc 0 1 ×ˢ Icc (-1) 1)
      (Icc 0 1 ×ˢ Icc (-1) 1) := fun i p hp =>
    ⟨⟨(hq00 i).ge.trans ((hmono i).monotone hp.1.1), ((hmono i).monotone hp.1.2).trans (hq11 i).le⟩,
      hp.2⟩
  have hmaps' : ∀ i, ∀ s ∈ Ioo (0 : ℝ) 1, q i s ∈ Ioo (0 : ℝ) 1 := fun i s hs =>
    ⟨(hq00 i).ge.trans_lt (hmono i hs.1), (hmono i hs.2).trans_le (hq11 i).le⟩
  have hq2 : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (q i p.1, p.2) := fun i =>
    ((hq i).comp contDiff_fst).prodMk contDiff_snd
  have hopen : IsOpen (Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) := isOpen_Ioo.prod isOpen_Ioo
  have hsub : Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ⊆ Icc 0 1 ×ˢ Icc (-1) 1 :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  -- the points where the function is negative
  have hneg : ∀ {x : M} {c : ℝ}, 0 < c →
      pageFunction θ (twist χ a s Φ ε) x = ((-c : ℝ) : ℂ) →
        pageFunction θ (fun x => twist χ a s Φ ε x / (‖twist χ a s Φ ε x‖ : ℂ)) x = -1 ∧
          x ∉ ⋃ j, range (L' j) := fun {x c} hc h1 => by
    refine ⟨?_, fun h2 => ?_⟩
    · rw [pageFunction_div, h1, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hc,
        Complex.ofReal_neg, neg_div, div_self (Complex.ofReal_ne_zero.2 hc.ne')]
    · have h3 : twist χ a s Φ ε x = 0 := hT'.carrier_eq.le h2
      rw [pageFunction, h3, mul_zero, neg_zero, eq_comm, Complex.ofReal_eq_zero] at h1
      linarith
  constructor
  · linarith
  · linarith
  · rintro (_ | i)
    · exact fun p hp => (hΨ.isLocalDiffeomorphAt _
        (hreg p hp)).contMDiffAt.continuousAt.comp_continuousWithinAt (hG.continuousOn p hp)
    · exact (hF.continuousOn i).comp (hq2 i).continuous.continuousOn (hmaps i)
  · rintro (_ | i) p hp p' hp' h1
    · exact hG.injOn hp hp' (hΨ.injOn (hreg p hp) (hreg p' hp') h1)
    · have h2 := Prod.ext_iff.1 (hF.injOn i (hmaps i hp) (hmaps i hp') h1)
      exact Prod.ext ((hmono i).injective h2.1) h2.2
  · have hmix : ∀ i, Disjoint ((Ψ ∘ G) '' (Icc 0 1 ×ˢ Icc (-1) 1))
        ((fun p : ℝ × ℝ => F i (q i p.1, p.2)) '' (Icc 0 1 ×ˢ Icc (-1) 1)) := fun i =>
      disjoint_left.2 (by
        rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', h1⟩
        exact hdisj i _ (hmaps i hp') (mem_of_eq_of_mem h1 (hΨ.mem_image _ (hreg p hp))))
    rintro (_ | i) (_ | j) hij
    · exact absurd rfl hij
    · exact hmix j
    · exact (hmix i).symm
    · refine disjoint_left.2 ?_
      rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', h1⟩
      exact hij (congrArg some (hF.eq_of_apply_eq (hmaps j hp') (hmaps i hp) h1).1.symm)
  · rintro (_ | i) p hp
    · obtain ⟨c, hc, h1⟩ := hG.mem_page p hp
      exact hneg hc ((hΨ.apply_eq _ (hreg p ⟨Ioo_subset_Icc_self hp.1, hp.2⟩)).trans h1)
    · have hp' : (q i p.1, p.2) ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨hmaps' i _ hp.1, hp.2⟩
      obtain ⟨h1, h2⟩ := hF.mem_page i _ hp'
      have h3 : s (F i (q i p.1, p.2)) ≠ 0 := fun h3 => h2 ((hs.eq_zero_iff _).1 h3)
      refine hneg (norm_pos_iff.2 h3) ?_
      have h4 : Complex.exp (-(θ * Complex.I)) * Complex.exp (θ * Complex.I) = 1 := by
        rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      have h5 : F i (q i p.1, p.2) ∉ Φ '' twistCore ε := fun h5 =>
        hdisj i _ ⟨Ioo_subset_Icc_self hp'.1, hp'.2⟩ (image_mono (twistCore_subset_box hε) h5)
      show pageFunction θ (twist χ a s Φ ε) (F i (q i p.1, p.2)) = _
      rw [pageFunction, hΦ.twist_of_notMem h h5]
      nth_rw 1 [hs.eq_mul _ h2]
      rw [h1]
      push_cast
      linear_combination -‖s (F i (q i p.1, p.2))‖ * h4
  · rintro (_ | i)
    · exact fun p hp =>
        (hΨ.isLocalDiffeomorphAt _ (hreg p (hsub hp))).contMDiffAt.comp_contMDiffWithinAt p
          (hG.contDiffOn p hp).contMDiffWithinAt
    · exact (hF.contMDiffOn i).comp (hq2 i).contMDiff.contMDiffOn
        fun p hp => ⟨hmaps' i _ hp.1, hp.2⟩
  · rintro (_ | i) p hp
    · have h1 := hΨ.isLocalDiffeomorphAt _ (hreg p (hsub hp))
      have h2 : DifferentiableAt ℝ G p :=
        (hG.contDiffOn.contDiffAt (hopen.mem_nhds hp)).differentiableAt (by simp)
      change Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (Ψ ∘ G) p)
      rw [mfderiv_comp p (h1.mdifferentiableAt (by simp)) h2.mdifferentiableAt, mfderiv_eq_fderiv]
      exact (h1.mfderivToContinuousLinearEquiv (by simp)).injective.comp (hG.fderiv_injective p hp)
    · obtain ⟨d, hd, hqd'⟩ := hqd i p.1
      have h1 : HasFDerivAt (fun p : ℝ × ℝ => (q i p.1, p.2))
          ((d • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
        (hqd'.comp_hasFDerivAt p hasFDerivAt_fst).prodMk hasFDerivAt_snd
      have h2 : (q i p.1, p.2) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := ⟨hmaps' i _ hp.1, hp.2⟩
      change Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (F i ∘ fun p : ℝ × ℝ => (q i p.1, p.2)) p)
      rw [mfderiv_comp p (((hF.contMDiffOn i).contMDiffAt
        (hopen.mem_nhds h2)).mdifferentiableAt (by simp)) h1.differentiableAt.mdifferentiableAt,
        mfderiv_eq_fderiv, h1.fderiv]
      refine (hF.mfderiv_injective i _ h2).comp fun v w h3 => ?_
      obtain ⟨h4, h5⟩ := Prod.ext_iff.1 h3
      exact Prod.ext (mul_left_cancel₀ hd.ne' h4) h5
  · rintro (_ | i)
    · obtain ⟨j, t, c, hc, h1⟩ := hT'.exists_strand 1 (Or.inl rfl)
      refine ⟨j, t, c * e, 1, mul_pos hc he, one_pos, le_rfl, fun s hs u hu => ?_⟩
      have h2 := h1 (e * u) (hwin u hu) ((-(1 * (1 - s)) : ℝ) : ℂ)
      rw [← mul_assoc, univBall_ofReal hT'.pos, endRate_neg, one_mul] at h2
      show Ψ (G (s, u)) = _
      rw [hG.eq_screwCoord_one s ⟨by linarith [hs.1], hs.2⟩ u hu,
        hG.end_eq s ⟨by linarith [hs.1], hs.2⟩, one_mul, h2]
    · refine ⟨j₁ i, t₁ i, c₁ i, 1, hc₁ i, one_pos, le_rfl, fun s hs u hu => ?_⟩
      show F i (q i s, u) = _
      rw [hq1 i s hs.1, he₁ i (1 - s) (by linarith [hs.2]) u hu, one_mul]
  · rintro (_ | i)
    · obtain ⟨j, t, c, hc, h1⟩ := hT'.exists_strand (-1) (Or.inr rfl)
      refine ⟨j, t, c * e, 1, mul_pos hc he, one_pos, le_rfl, fun s hs u hu => ?_⟩
      have h2 := h1 (e * -u) (hwin (-u) ⟨neg_le_neg hu.2, neg_le.1 hu.1⟩) ((-(1 * s) : ℝ) : ℂ)
      rw [← mul_assoc, univBall_ofReal hT'.pos, endRate_neg, one_mul, mul_neg, mul_neg,
        ← sub_eq_add_neg] at h2
      show Ψ (G (s, u)) = _
      rw [hG.eq_screwCoord_neg_one s ⟨hs.1, by linarith [hs.2]⟩ u hu,
        hG.end_eq (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩, one_mul, h2, sub_sub_cancel]
    · refine ⟨j₀ i, t₀ i, c₀ i, 1, hc₀ i, one_pos, le_rfl, fun s hs u hu => ?_⟩
      show F i (q i s, u) = _
      rw [hq0 i s hs.2, he₀ i s hs.1 u hu, one_mul]

end FurtherProofs.ContactClass.HalfTwist

/-
An open book with its strips after a half twist.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.ScrewStrip
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.TwistPageCut
import Canon.Lemmas.FurtherProofs.ContactClass.Untwist.TurnedBook

/-!
# An open book with its strips after a half twist

A half twist in a box off the strips of an open book adds one strip.  The old strips change only the
parameter near their ends.

## Main definitions

* `HalfTwist.IsTwistStrip`: the place of the new strip in the box.

## Main results

* `HalfTwist.IsTwistBox.exists_twistedPages`: the new book.
-/

open Set Function Filter Topology FarFloer.Contact
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass.HalfTwist

variable {M : Type} [TopologicalSpace M]

/-- The strip `f` of a half twist by the angles `a` in the box `Φ`, for the page of angle `θ`. -/
structure IsTwistStrip (Φ : ℝ × ℂ → M) (ε θ : ℝ) (a : ℝ → ℝ) (f : ℝ × ℝ → M) : Prop where
  /-- The strip lies in the box. -/
  mem_image : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, f p ∈ Φ '' box ε
  /-- The cross section in the middle of the strip. -/
  exists_apply_half : ∃ e ∈ Ioc (0 : ℝ) 1, ∀ t, t + a t = Real.pi + θ → ∀ u ∈ Icc (-1 : ℝ) 1,
    f (1 / 2, u) = Φ (t, (Real.tan (e * u / 2) : ℝ) * Complex.I * Complex.exp (a t / 2 * Complex.I))
  /-- Only this cross section is in the middle between the strands. -/
  eq_half : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ q ∈ box ε, f p = Φ q →
    (q.2 * Complex.exp (-(a q.1 / 2 * Complex.I))).re = 0 → p.1 = 1 / 2

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {s : M → ℂ} {Φ : ℝ × ℂ → M} {ε θ : ℝ} {χ a : ℝ → ℝ} {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {ρ : M → ℂ} {T : Knot.Tube L} {κ : Type*} {δ₁ β : ℝ}
  {F : κ → ℝ × ℝ → M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The turned angle is as regular as the angle. -/
theorem pageFunction_regular (θ : ℝ) {u : M → ℂ} {x : M}
    (h : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ u x ∧ ‖u x‖ = 1 ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℂ) u x ≠ 0) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (pageFunction θ u) x ∧ ‖pageFunction θ u x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (pageFunction θ u) x ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  have h4 : Complex.exp (θ * Complex.I) * Complex.exp (-(θ * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  let m (c : ℂ) : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ c
  have hm : pageFunction θ u = m (-Complex.exp (-(θ * Complex.I))) ∘ u := funext fun x =>
    (neg_mul _ _).symm
  have hsm : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (pageFunction θ u) x :=
    hm ▸ (m _).contMDiff.contMDiffAt.comp x h1
  refine ⟨hsm, ?_, fun h0 => h3 ?_⟩
  · rw [pageFunction, norm_neg, norm_mul, ← neg_mul, ← Complex.ofReal_neg,
      Complex.norm_exp_ofReal_mul_I, one_mul, h2]
  · have hm' : u = m (-Complex.exp (θ * Complex.I)) ∘ pageFunction θ u := funext fun x => by
      show u x = -Complex.exp (θ * Complex.I) * -(Complex.exp (-(θ * Complex.I)) * u x)
      linear_combination -(u x) * h4
    rw [hm', mfderiv_comp x (m _).differentiableAt.mdifferentiableAt
      (hsm.mdifferentiableAt (by simp)), h0]
    exact ContinuousLinearMap.comp_zero _

/-- A thin strip and a thin tube. -/
theorem exists_width {ε : ℝ} (hε : 0 < ε) : ∃ e k : ℝ, e ∈ Ioc (0 : ℝ) (1 / 3) ∧ e ≤ ε ∧
    15 / 17 ≤ k ∧ k < 1 ∧ 10 * e + 4 * (Real.pi * √(1 - k)) < ε := by
  have hp := Real.pi_pos
  have hy : 0 < min (1 / 4) (ε / (16 * Real.pi)) := by positivity
  have hy1 := min_le_left (1 / 4) (ε / (16 * Real.pi))
  have hy2 := (le_div_iff₀ (by positivity)).1 (min_le_right (1 / 4) (ε / (16 * Real.pi)))
  have he1 := min_le_left (1 / 3) (ε / 40)
  have he2 := min_le_right (1 / 3) (ε / 40)
  refine ⟨min (1 / 3) (ε / 40), 1 - min (1 / 4) (ε / (16 * Real.pi)) ^ 2,
    ⟨by positivity, he1⟩, by linarith, by nlinarith, by nlinarith, ?_⟩
  rw [sub_sub_cancel, Real.sqrt_sq hy.le]
  linarith

/-- **The open book after a half twist, with its strips.** -/
theorem IsTwistBox.exists_twistedPages [CompactSpace M] [T2Space M] [Finite κ]
    (hΦ : IsTwistBox o s Φ ε) (h : IsTwist 1 ε χ a) (hθ : |θ| + ε < Real.pi)
    (hs : IsBookFunction L (fun x => -(Complex.exp (θ * Complex.I) * ρ x)) s)
    (hT : T.PreservesOrientation o)
    (hρ : ∀ i t (w : ℂ), w ≠ 0 → ρ (T i (t, w)) = w / (‖w‖ : ℂ)) (hF : IsStripSystem ρ T δ₁ F)
    (hdisj : ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, F i p ∉ Φ '' box ε) {Q : ℂ → M}
    {b : κ × Bool → ℝ → ℂ}
    (hQ : IsPageCut (⋃ i, range (L i)) ρ Q b fun i σ => F i ((σ + 1) / 2, 0)) {u : M → ℂ}
    (hu : u = fun x => twist χ a s Φ ε x / (‖twist χ a s Φ ε x‖ : ℂ))
    (hreg : ∀ x, twist χ a s Φ ε x ≠ 0 →
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ u x ∧ ‖u x‖ = 1 ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℂ) u x ≠ 0)
    (hβ : 0 < β) (hβ' : β ≤ 1 / 2) :
    ∃ (n' : ℕ) (L' : Knot.Link (𝓡 3) M n') (T' : Knot.Tube L') (H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M)
      (f : ℝ × ℝ → M) (q : κ → ℝ → ℝ) (Q' : ℂ → M) (b' : Option κ × Bool → ℝ → ℂ),
      L'.carrier = {x | twist χ a s Φ ε x = 0} ∧ IsTurnedBook o T' (pageFunction θ u) H ∧
      IsStripSystem (pageFunction θ u) T' (β / 4)
        (fun i : Option κ => i.elim f fun i p => F i (q i p.1, p.2)) ∧
      IsPageCut (⋃ i, range (L' i)) (pageFunction θ u) Q' b'
        (fun i σ => (i.elim f fun i p => F i (q i p.1, p.2)) ((σ + 1) / 2, 0)) ∧
      (∀ i, ContDiff ℝ ∞ (q i) ∧ StrictMono (q i) ∧ q i 0 = 0 ∧ q i 1 = 1 ∧
        ∀ s ∈ Icc (β / 2) (1 - β / 2), q i s = s) ∧
      IsTwistStrip Φ ε θ a f ∧
      ∀ c, |c| < 1 / 4 → ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
        H (2 * Real.pi) (f (s, climb s)) ≠ f (t, stripHeight c) := by
  have hε := hΦ.pos
  obtain ⟨e, k, he, heε, hk, hk1, hek⟩ := exists_width hε
  obtain ⟨Ψ, hΨ, hΨt⟩ := hΦ.exists_pageScrew h θ
  obtain ⟨n', L', T', δ, hδ1, hT'⟩ := hΦ.exists_stripTube h hs hT hρ hΨ hF hdisj
    (by linarith : 0 ≤ k) hk1 one_pos
  obtain ⟨G, r, φ, hG⟩ := exists_chordStrip hT'.pos hδ1.le he.1 (he.2.trans (by norm_num))
  obtain ⟨q, hq, hF'⟩ := hT'.exists_isStripSystem hΦ h hθ hs hΨ hF hdisj hG he.1 heε hβ hβ'
  obtain ⟨Q', b', hQ'⟩ := hT'.exists_isPageCut hΦ h hθ hs hΨt hdisj hG
    (fun i => (hq i).1.continuous) (fun i => (hq i).2.1) (fun i => (hq i).2.2.1)
    (fun i => (hq i).2.2.2.1) hQ
  rw [← hu] at hF' hQ'
  have hsm : ∀ x ∉ ⋃ i, range (L' i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (pageFunction θ u) x ∧
      ‖pageFunction θ u x‖ = 1 ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (pageFunction θ u) x ≠ 0 := fun x hx =>
    pageFunction_regular θ (hreg x fun h0 => hx (hT'.carrier_eq.symm.subset h0))
  have hρ' : ∀ i t (w : ℂ), w ≠ 0 → pageFunction θ u (T' i (t, w)) = w / (‖w‖ : ℂ) :=
    fun i t w hw => by
      obtain ⟨c, hc, h1⟩ := hT'.exists_apply_eq i (t, w)
      rw [hu, pageFunction_div, h1, norm_smul, Real.norm_of_nonneg hc.le, Complex.real_smul,
        Complex.ofReal_mul, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 hc.ne')]
  have hscrew := hT'.isScrewBox
  rw [← hu] at hscrew
  have hθ' := abs_le.1 (le_sub_iff_add_le.2 hθ.le)
  have hk0 : 0 ≤ Real.pi * √(1 - k) := by positivity
  have he0 := he.1
  have hr1 : r 1 = 0 := by rw [hG.end_eq 1 (by norm_num), sub_self, endRate_zero]
  have ha : -(Real.pi + θ) - ε / 2 < -(5 * e + 2 * (Real.pi * √(1 - k))) := by linarith
  have hb : 5 * e + 2 * (Real.pi * √(1 - k)) < Real.pi - θ + ε / 2 := by linarith
  obtain ⟨H, hH, hadd, hturn, htube, hret⟩ := hscrew.exists_pageTurn_strip (e := e) (r := r)
    (f := Ψ ∘ G) hsm hρ' hk he ha hb (by linarith) hG.antitoneOn
    (fun s hs => ⟨hr1.symm.le.trans (hG.antitoneOn hs ⟨by norm_num, le_rfl⟩ hs.2),
      (hG.antitoneOn ⟨le_rfl, by norm_num⟩ hs hs.1).trans hG.half_eq.le⟩)
    (by nlinarith [hG.half_le])
    (fun s hs u hu => (congrArg Ψ (hG.eq_screwCoord_one s hs u hu)).trans
      (by rw [Complex.ofReal_neg]))
    (fun s hs u hu => (congrArg Ψ (hG.eq_screwCoord_neg_one s hs u hu)).trans
      (by rw [Complex.ofReal_neg]))
  refine ⟨n', L', T', H, Ψ ∘ G, q, Q', b', hT'.carrier_eq, ⟨fun x hx => (hsm x hx).1,
    fun x hx => (hsm x hx).2.1, hT'.preservesOrientation, hρ', hH, hadd, hturn, htube⟩, hF', hQ',
    hq, ?_, hret⟩
  have hreg : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      G p ∈ screwRegion (-(Real.pi + θ) - ε) (Real.pi - θ + ε) 3 := fun p hp => by
    obtain ⟨h1, h2⟩ := hG.near p hp
    have h3 := abs_le.1 h1
    exact ⟨⟨by linarith, by linarith⟩, (show ‖_‖ < _ from h2).trans (by norm_num)⟩
  refine ⟨fun p hp => hΨ.mem_image _ (hreg p hp),
    ⟨e, ⟨he0, by linarith [he.2]⟩, fun t ht v hv => ?_⟩, fun p hp q hq hpq h0 => ?_⟩
  · have h1 := hΨt (t, (Real.tan (e * v / 2) : ℝ) * Complex.I)
    rw [ht, sub_self, ← hG.apply_half v hv, strandTurn] at h1
    refine h1.trans ?_
    push_cast
    rfl
  · obtain ⟨t, ht, ht'⟩ := h.exists_time hε (hreg p hp)
    have h1 := hΨt (t, (G p).2)
    rw [ht'] at h1
    have h2 := hΦ.injOn hq (strandTurn_mem_box a ht) (hpq.symm.trans h1)
    rw [h2, strandTurn, mul_assoc, ← Complex.exp_add] at h0
    refine hG.eq_half p hp (Eq.trans ?_ h0)
    push_cast
    rw [add_neg_cancel, Complex.exp_zero, mul_one]

end FurtherProofs.ContactClass.HalfTwist

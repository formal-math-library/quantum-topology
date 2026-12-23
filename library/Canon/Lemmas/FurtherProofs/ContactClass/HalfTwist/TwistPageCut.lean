/-
The page of an open book after a half twist is cut into a disc.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.ClosedPage
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.TwistStrips
import Canon.Lemmas.FurtherProofs.ContactClass.PageCutChange
import Canon.Lemmas.FurtherProofs.ContactClass.PageGluing

/-!
# The page after a half twist is cut into a disc

## Main results

* `HalfTwist.IsTwistTube.exists_isPageCut`: if the old strips cut the old page into a disc, the old
  strips and the new one cut the new page into a disc.
-/

open Set Function Filter Topology FarFloer.Contact
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Contact.IsPageCut

/-- Only the arcs themselves matter. -/
theorem congr_arc {M κ : Type*} [TopologicalSpace M] {B : Set M} {π : M → ℂ} {Q : ℂ → M}
    {a : κ × Bool → ℝ → ℂ} {α β : κ → ℝ → M} (h : IsPageCut B π Q a α)
    (he : ∀ i, EqOn (α i) (β i) (Icc (-1) 1)) : IsPageCut B π Q a β :=
  { h with apply_side := fun i b s hs => (h.apply_side i b s hs).trans (he i hs) }

end FarFloer.Contact.IsPageCut

namespace FurtherProofs.ContactClass.HalfTwist

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {s : M → ℂ} {Φ : ℝ × ℂ → M}
  {ε θ : ℝ} {χ a : ℝ → ℝ} {n n' : ℕ} {L : Knot.Link (𝓡 3) M n} {L' : Knot.Link (𝓡 3) M n'}
  {ρ : M → ℂ} {T : Knot.Tube L} {T' : Knot.Tube L'} {Ψ : ℝ × ℂ → M} {κ : Type*} {δ₁ l δ e : ℝ}
  {F : κ → ℝ × ℝ → M} {G : ℝ × ℝ → ℝ × ℂ} {r φ : ℝ → ℝ}

/-- **The page after a half twist is cut into a disc.** -/
theorem IsTwistTube.exists_isPageCut [T2Space M]
    (hT' : IsTwistTube o (twist χ a s Φ ε) ε θ Ψ F T' l δ) (hΦ : IsTwistBox o s Φ ε)
    (h : IsTwist 1 ε χ a) (hθ : |θ| + ε < Real.pi)
    (hs : IsBookFunction L (fun x => -(Complex.exp (θ * Complex.I) * ρ x)) s)
    (hΨ : ∀ p, Ψ (p.1 + a p.1 - (Real.pi + θ), p.2) = Φ (strandTurn a p))
    (hdisj : ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, F i p ∉ Φ '' box ε)
    (hG : IsChordStrip δ e G r φ) {q : κ → ℝ → ℝ} (hq : ∀ i, Continuous (q i))
    (hmono : ∀ i, StrictMono (q i)) (hq₀ : ∀ i, q i 0 = 0) (hq₁ : ∀ i, q i 1 = 1) {Q : ℂ → M}
    {b : κ × Bool → ℝ → ℂ}
    (hQ : IsPageCut (⋃ i, range (L i)) ρ Q b fun i σ => F i ((σ + 1) / 2, 0)) :
    ∃ (Q' : ℂ → M) (b' : Option κ × Bool → ℝ → ℂ), IsPageCut (⋃ i, range (L' i))
      (pageFunction θ fun x => twist χ a s Φ ε x / (‖twist χ a s Φ ε x‖ : ℂ)) Q' b'
      fun i σ => (i.elim (Ψ ∘ G) fun i p => F i (q i p.1, p.2)) ((σ + 1) / 2, 0) := by
  have hε := hΦ.pos
  have hhalf : ∀ σ ∈ Icc (-1 : ℝ) 1, (σ + 1) / 2 ∈ Icc (0 : ℝ) 1 := fun σ hσ =>
    ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  obtain ⟨t₁, K, ht₁, hπ, hK, himage, hid, hedge, hinj, hzero⟩ := hΦ.exists_pageMap h hθ
  have hebox : ∀ b, ∀ σ ∈ Icc (-1 : ℝ) 1, edgePoint ε t₁ b σ ∈ box ε := fun b σ hσ =>
    (edgePoint_mem_oldPage (θ := θ) hε ht₁ b hσ).1
  have hold := hs.closedPage_eq
  have hnew : closedPage θ (twist χ a s Φ ε) = (⋃ i, range (L' i)) ∪
      {x | pageFunction θ (fun x => twist χ a s Φ ε x / (‖twist χ a s Φ ε x‖ : ℂ)) x = -1} := by
    rw [closedPage_eq_pageFunction]
    exact congrArg (· ∪ _) hT'.carrier_eq.symm
  rw [hold] at hK himage hinj hzero
  rw [hnew] at himage
  -- the two edges
  have hsq : ∀ b σ, (edgePoint ε t₁ b σ).2 = cond b 1 (-1) := by
    rintro (_ | _) σ <;> rfl
  have hcont : ∀ b, Continuous (edgePoint ε t₁ b) := by
    rintro (_ | _)
    · show Continuous fun σ : ℝ => (t₁ + ε / 8 * (σ * |σ|), (-1 : ℂ))
      fun_prop
    · show Continuous fun σ : ℝ => (t₁ - ε / 8 * (σ * |σ|), (1 : ℂ))
      fun_prop
  have hedgeinj : ∀ b, Injective (edgePoint ε t₁ b) := fun b σ σ' he => by
    have h1 : σ * |σ| = σ' * |σ'| := by
      have h1 := congrArg Prod.fst he
      cases b <;> simp only [edgePoint, cond] at h1 <;> nlinarith
    rcases le_total 0 σ with h2 | h2 <;> rcases le_total 0 σ' with h3 | h3
    · rw [abs_of_nonneg h2, abs_of_nonneg h3] at h1
      exact (mul_self_inj h2 h3).1 h1
    · rw [abs_of_nonneg h2, abs_of_nonpos h3] at h1
      have h4 : σ = 0 := mul_self_eq_zero.1 (by nlinarith)
      have h5 : σ' = 0 := mul_self_eq_zero.1 (by nlinarith)
      rw [h4, h5]
    · rw [abs_of_nonpos h2, abs_of_nonneg h3] at h1
      have h4 : σ = 0 := mul_self_eq_zero.1 (by nlinarith)
      have h5 : σ' = 0 := mul_self_eq_zero.1 (by nlinarith)
      rw [h4, h5]
    · rw [abs_of_nonpos h2, abs_of_nonpos h3] at h1
      nlinarith
  have hpc : ∀ b, ContinuousOn (fun σ => Φ (edgePoint ε t₁ b σ)) (Icc (-1) 1) := fun b σ hσ =>
    ((hΦ.isLocalDiffeomorphAt _ (hebox b σ hσ)).contMDiffAt.continuousAt.comp
      (hcont b).continuousAt).continuousWithinAt
  obtain ⟨b', -, hcut⟩ := hQ.glue (p := fun b σ => Φ (edgePoint ε t₁ b σ)) hK himage hpc
    (fun b σ hσ σ' hσ' he => hedgeinj b (hΦ.injOn (hebox b σ hσ) (hebox b σ' hσ') he))
    (fun b σ hσ => by
      rw [← hs.eq_zero_iff, hΦ.apply_eq _ (hebox b σ hσ), edgePoint_sq, sub_self, mul_zero])
    (disjoint_left.2 (by
      rintro _ ⟨σ, hσ, rfl⟩ ⟨σ', hσ', he⟩
      have := congrArg Prod.snd (hΦ.injOn (hebox _ σ' hσ') (hebox _ σ hσ) he)
      rw [hsq, hsq] at this
      norm_num at this))
    (fun b i => disjoint_left.2 (by
      rintro _ ⟨σ, hσ, rfl⟩ ⟨σ', hσ', he⟩
      exact hdisj i _ ⟨hhalf σ' hσ', by norm_num⟩ ⟨_, hebox b σ hσ, he.symm⟩))
    (fun σ hσ => (hedge true σ hσ).trans (hedge false σ hσ).symm)
    (fun {x y} hx hy => hinj x hx y hy)
    (fun {x} hx => by
      rw [← hs.eq_zero_iff, ← hzero x hx]
      exact (iff_of_eq (congrArg (K x ∈ ·) hT'.carrier_eq)))
  have hφ : ∀ σ ∈ Icc (-1 : ℝ) 1, φ ((σ + 1) / 2) ∈ Icc (-1 : ℝ) 1 := fun σ hσ => by
    have h1 := hhalf σ hσ
    have h2 := hG.strictMonoOn_middle.monotoneOn
    exact ⟨hG.middle_zero.symm.le.trans (h2 ⟨le_rfl, zero_le_one⟩ h1 h1.1),
      (h2 h1 ⟨zero_le_one, le_rfl⟩ h1.2).trans hG.middle_one.le⟩
  have hcut' := hcut.comp (Equiv.refl _)
    (φ := fun i σ => i.elim (φ ((σ + 1) / 2)) fun i => 2 * q i ((σ + 1) / 2) - 1) ?_ ?_ ?_ ?_
  · refine ⟨_, _, hcut'.congr_arc ?_⟩
    rintro (_ | i) σ hσ
    · have h1 := hΨ (t₁, (φ ((σ + 1) / 2) : ℂ))
      rw [hπ, sub_self] at h1
      show K (Φ (edgePoint ε t₁ true (φ ((σ + 1) / 2)))) = Ψ (G ((σ + 1) / 2, 0))
      rw [hedge true _ (hφ σ hσ), hG.middle_eq _ (hhalf σ hσ), h1, strandTurn, mul_comm]
      push_cast
      rfl
    · show K (F i ((2 * q i ((σ + 1) / 2) - 1 + 1) / 2, 0)) = F i (q i ((σ + 1) / 2), 0)
      have h1 : q i ((σ + 1) / 2) ∈ Icc (0 : ℝ) 1 :=
        ⟨(hq₀ i).symm.le.trans ((hmono i).monotone (hhalf σ hσ).1),
          ((hmono i).monotone (hhalf σ hσ).2).trans (hq₁ i).le⟩
      rw [sub_add_cancel, mul_div_cancel_left₀ _ two_ne_zero]
      exact hid _ (hdisj i _ ⟨h1, by norm_num⟩)
  · rintro (_ | i)
    · exact hG.continuousOn_middle.comp (by fun_prop) hhalf
    · exact (((hq i).comp (by fun_prop : Continuous fun σ : ℝ => (σ + 1) / 2)).const_mul 2).sub
        continuous_const |>.continuousOn
  · rintro (_ | i) σ hσ σ' hσ' hlt
    · exact hG.strictMonoOn_middle (hhalf σ hσ) (hhalf σ' hσ') (by linarith)
    · have := hmono i (show (σ + 1) / 2 < (σ' + 1) / 2 by linarith)
      show 2 * q i ((σ + 1) / 2) - 1 < 2 * q i ((σ' + 1) / 2) - 1
      linarith
  · rintro (_ | i)
    · simpa using hG.middle_zero
    · simp [hq₀]
  · rintro (_ | i)
    · simpa using hG.middle_one
    · norm_num [hq₁]

end FurtherProofs.ContactClass.HalfTwist

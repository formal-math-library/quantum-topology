/-
The region of the basepoint in the diagrams of an open book with a twisted page turn.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Special.PageEnds
import Canon.Lemmas.FurtherProofs.ContactClass.Special.ThinTube
import Canon.Lemmas.FurtherProofs.ContactClass.Special.TwistedRegion

/-!
# Diagrams of open books with a twist

If the page turn of an open book with strips twists thin tubes about the binding by more than a half
turn, then in its diagrams the region of the basepoint lies on one side of the upper circles at all
crossings but the points of the distinguished generator.

## Main results

* `FurtherProofs.ContactClass.IsStripBook.exists_radius`: the radius of the twist.
-/

open Set Function Filter Topology FarFloer.Contact HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

/-- The climbing arc passes small heights in the middle third of the strip. -/
theorem crossTime_mem_third {c : ℝ} (hc : |c| < 1 / 4) : crossTime c ∈ Icc (1 / 3 : ℝ) (2 / 3) := by
  have hp := Real.pi_pos
  obtain ⟨h1, h2⟩ := abs_lt.1 hc
  have h3 : Real.arcsin (2 * c) ≤ π / 6 := by
    rw [Real.arcsin_le_iff_le_sin' ⟨by linarith, by linarith⟩, Real.sin_pi_div_six]
    linarith
  have h4 : -(π / 6) ≤ Real.arcsin (2 * c) := by
    rw [Real.le_arcsin_iff_sin_le' ⟨by linarith, by linarith⟩, Real.sin_neg, Real.sin_pi_div_six]
    linarith
  have h5 : Real.arcsin (2 * c) / π ≤ 1 / 6 := by
    rw [div_le_iff₀ hp]
    linarith
  have h6 : -(1 / 6) ≤ Real.arcsin (2 * c) / π := by
    rw [le_div_iff₀ hp]
    linarith
  rw [crossTime]
  constructor <;> linarith

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {n d : ℕ} {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L}
  {ρ : M → ℂ} {δ : ℝ} {F : Fin d → ℝ × ℝ → M} {o : Manifold.Orientation (𝓡 3) M}

/-- **Diagrams of open books with a twist.**  There is a radius such that in every diagram of the
open book for a page turn that twists the tubes of this radius by more than a half turn the region
of the basepoint is one-sided at all crossings but the distinguished ones. -/
theorem IsStripBook.exists_radius (hB : IsStripBook o T ρ δ F) :
    ∃ r ∈ Ioo (0 : ℝ) 1, ∀ e ∈ Ioc (0 : ℝ) 1, ∀ f : ℝ → ℝ, Continuous f → (∀ x, 0 ≤ f x) →
      f 0 = 0 → 1 < f r → ∀ H : ℝ → M ≃ₜ M, IsContactDiagram.IsPageTurn L ρ H →
      (∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → H π (T i p) = T i (p.1 + π * f ‖p.2‖, -p.2)) →
      ∀ (T₁ : Knot.Tube L) (δ₁ c : ℝ) (D : AnalyticDiagram (-o)) (x : D.Generator),
        IsBookGenerator T₁ ρ δ₁ (fun i p => F i (slowEnds e p.1, p.2)) H c D x →
        ∃ p : Fin (D.genus + 1 - 1) → D.Surface, SymmetricProductSpace.mk p = x.1 ∧
          ∀ i, ∀ q ∈ range (D.lower i) ∩ range (D.upper i), q ≠ p i →
            IsOneSidedAt (⋃ k, range (D.upper k))
              (connectedComponentIn ((⋃ k, range (D.lower k)) ∪ ⋃ k, range (D.upper k))ᶜ
                D.basepoint) q := by
  obtain ⟨m, hm, hslow⟩ := exists_slowEnds_mem
  obtain ⟨r, hr, hr1, hray⟩ := exists_hasRays hB.isStripSystem (half_pos hm)
  refine ⟨r, ⟨hr, hr1⟩, ?_⟩
  rintro e ⟨he0, he1⟩ f hf hf0 hf1 hfr H hH hHT T₁ δ₁ c D x ⟨E, p, hD, hx, hp⟩
  refine ⟨p, hx, ?_⟩
  have hc := hD.abs_lt
  have hS := hB.isStripSystem
  obtain ⟨τ, hτ, hτs, hsτ⟩ := exists_inverse_slowEnds he0 he1
  have hmono := strictMono_slowEnds he0 he1
  have hmaps := (slowEnds_mem he0 he1).1
  have hτI : MapsTo τ (Icc 0 1) (Icc 0 1) := fun s hs => by
    have h0 : slowEnds e 0 = 0 := by rw [slowEnds_of_le (by norm_num), mul_zero]
    have h1 : slowEnds e 1 = 1 := by
      rw [slowEnds_of_ge (by norm_num), sub_self, mul_zero, sub_zero]
    exact ⟨hmono.le_iff_le.1 (by rw [hsτ, h0]; exact hs.1), hmono.le_iff_le.1 (by
      rw [hsτ, h1]; exact hs.2)⟩
  have hct := hslow e ⟨he0, he1⟩ _ (crossTime_mem_third hc)
  have hct1 : crossTime c ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [(crossTime_mem_third hc).1], by linarith [(crossTime_mem_third hc).2]⟩
  have hθ := D.isDiagram.complexStructure
  set F₁ : Fin (D.genus + 1 - 1) → ℝ × ℝ → M := F ∘ E with hF₁def
  have hF₁ : IsStripSystem ρ T δ F₁ := ⟨hS.pos, hS.le_quarter, fun _ => hS.continuousOn _,
    fun _ => hS.injOn _, fun _ _ h => hS.disjoint (E.injective.ne h), fun _ => hS.mem_page _,
    fun _ => hS.contMDiffOn _, fun _ => hS.mfderiv_injective _, fun _ => hS.exists_end_one _,
    fun _ => hS.exists_end_zero _⟩
  -- the climbing arcs as graphs
  set g : ℝ → ℝ := fun s => climb (τ s) with hgdef
  have hg : Continuous g := continuous_climb.comp hτ
  have hg1 : ∀ s, |g s| < 1 := fun s => (abs_climb_lt _).trans (by norm_num)
  have hc1 := abs_stripHeight_lt c
  have harc : ∀ i, ∀ k : ℝ → ℝ, (fun s => F i (slowEnds e s, k s)) '' Icc 0 1 =
      (fun s => F i (s, k (τ s))) '' Icc 0 1 := fun i k => by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨slowEnds e s, hmaps hs, by simp only [hτs]⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨τ s, hτI hs, by simp only [hsτ]⟩
  have hR : HasRays T F₁ g (stripHeight c) r := fun i => hray g _ (fun s hs hsm => by
    rw [← climb_crossTime hc]
    refine strictMonoOn_climb (hτI hs) hct1 (hmono.lt_iff_lt.1 ?_)
    rw [hsτ]
    linarith [hct.1]) (fun s hs hsm => by
    rw [← climb_crossTime hc]
    refine strictMonoOn_climb hct1 (hτI hs) (hmono.lt_iff_lt.1 ?_)
    rw [hsτ]
    linarith [hct.2]) (E i)
  have hρ1 : ∀ q ∉ ⋃ i, range (L i), ‖ρ q‖ = 1 := fun q hq => (hB.isOpenBook.1 q hq).2.1
  have hmem : ∀ {γ : Circle → D.Surface} {y : D.Surface},
      y ∈ range γ ↔ D.inclusion y ∈ range (D.inclusion ∘ γ) := fun {γ y} => by
    rw [range_comp, hθ.isEmbedding.injective.mem_set_image]
  have hdouble : IsTwistedDouble ρ T F₁ g (stripHeight c) (fun x => π * f (max x 0)) (H π)
      D.inclusion (fun i => range (D.lower i)) (fun i => range (D.upper i)) := by
    refine ⟨hθ.isEmbedding, ?_, hB.apply_tube, fun i p hp => ?_, fun i y => ?_, fun i y => ?_⟩
    · rw [hθ.range_eq, hD.lowerBody_eq, hD.upperBody_eq, halfBook_inter hρ1]
    · rw [hHT i p hp, max_eq_left (norm_nonneg _)]
    · rw [hmem, hD.range_lower i, climbingArc]
      simp only [comp_apply, harc (E i) climb]
      rfl
    · rw [hmem, hD.range_upper i, levelArc]
      simp only [comp_apply, harc (E i) fun _ => stripHeight c]
      rfl
  intro i q hq hne
  have hcbox : ∀ s, uIcc (g s) (stripHeight c) ⊆ Icc (-1 / 2) (1 / 2) := fun s => by
    refine ordConnected_Icc.uIcc_subset ?_ ?_
    · obtain ⟨h1, h2⟩ := abs_lt.1 (abs_climb_lt (τ s))
      exact ⟨by linarith, h2.le⟩
    · obtain ⟨h1, h2⟩ := abs_lt.1 (abs_stripHeight_lt_half (hc.trans (by norm_num)))
      exact ⟨by linarith, h2.le⟩
  by_cases h1 : ρ (D.inclusion q) = 1 ∧ D.inclusion q ∉ ⋃ i, range (L i)
  · obtain ⟨Q, a, hQ⟩ := hB.exists_isPageCut
    have : Nonempty (Fin d) := ⟨E i⟩
    refine hdouble.isOneSidedAt
      (fun q hq => (hB.isOpenBook.1 q hq).1.continuousAt.continuousWithinAt) hF₁ hR hr1.le hg hg1
      hc1 (by fun_prop) (fun x => mul_nonneg Real.pi_pos.le (hf0 _))
      (fun x hx => by rw [max_eq_right hx, hf1, mul_zero]) ?_ (fun j => ?_) hD.basepoint_mem.1.1
      (fun h => hD.basepoint_mem.2 ?_) h1.1 h1.2 (mem_iUnion.2 ⟨i, hq.2⟩)
    · rw [max_eq_left hr.le]
      exact lt_mul_of_one_lt_right Real.pi_pos hfr
    · obtain ⟨k, s, hs, h⟩ := exists_mem_range_of_isPageCut hS hQ j
      refine ⟨E.symm k, s, hs, ?_⟩
      rw [hF₁def, comp_apply, E.apply_symm_apply]
      exact h _ (abs_le.1 hc1.le)
    · obtain ⟨k, ⟨s, u⟩, ⟨hs, hu⟩, h⟩ := mem_iUnion.1 h
      refine mem_iUnion.2 ⟨k, (τ s, u), ⟨hτI hs, hcbox s hu⟩, ?_⟩
      rw [← h]
      simp only [comp_apply, hsτ, hF₁def]
  · -- the crossings on the page of angle `π`
    have hfix : ∀ y ∈ ⋃ i, range (L i), H π y = y := hH.2.2.1 π
    have hturn : ∀ y, ρ y = -1 → y ∉ ⋃ i, range (L i) →
        ρ (H π y) = 1 ∧ H π y ∉ ⋃ i, range (L i) := fun y h2 h3 =>
      ⟨by rw [hH.2.2.2 π y h3, h2, Circle.coe_exp, Complex.exp_pi_mul_I, neg_mul_neg, one_mul],
        fun h4 => h3 ((H π).injective (hfix _ h4) ▸ h4)⟩
    have hlow : D.inclusion q ∈ (fun s => F₁ i (s, g s)) '' Icc 0 1 := by
      rcases (hdouble.lower i q).1 hq.1 with h2 | ⟨y, ⟨s, hs, rfl⟩, h2⟩
      · exact h2
      · rcases IsTwistedDouble.strip_mem_page hF₁ (i := i) (p := (s, g s))
          ⟨hs, abs_le.1 (hg1 s).le⟩ with h3 | ⟨h3, -⟩
        · exact ⟨s, hs, (hfix _ h3).symm.trans h2⟩
        · exact absurd (h2 ▸ hturn _ h3.1 h3.2) h1
    have hup : D.inclusion q ∈ (fun s => F₁ i (s, stripHeight c)) '' Icc 0 1 := by
      rcases (hdouble.upper i q).1 hq.2 with h2 | h2
      · exact h2
      by_cases hqL : D.inclusion q ∈ ⋃ i, range (L i)
      · rwa [mem_preimage, hfix _ hqL] at h2
      · have h3 := hturn _ (((hdouble.range_eq.le (mem_range_self q)).resolve_left hqL).resolve_left
          fun h => h1 ⟨h, hqL⟩) hqL
        obtain ⟨s, hs, h2⟩ := h2
        rcases IsTwistedDouble.strip_mem_page hF₁ (i := i) (p := (s, stripHeight c))
          ⟨hs, abs_le.1 hc1.le⟩ with h4 | ⟨h4, -⟩
        · exact absurd (h2 ▸ h4) h3.2
        · have h5 : (1 : ℂ) = -1 := h3.1.symm.trans ((congrArg ρ h2).symm.trans h4.1)
          norm_num at h5
    obtain ⟨s, hs, h2⟩ := hlow
    obtain ⟨s', hs', h3⟩ := hup
    obtain ⟨h4, h5⟩ := Prod.ext_iff.1 (hF₁.injOn i ⟨hs, abs_le.1 (hg1 s).le⟩
      ⟨hs', abs_le.1 hc1.le⟩ (h2.trans h3.symm))
    have h6 : τ s = crossTime c := strictMonoOn_climb.injOn (hτI hs) hct1
      (h5.trans (climb_crossTime hc).symm)
    refine absurd (hθ.isEmbedding.injective ?_) hne
    rw [hp i, ← h6, ← h2]
    simp only [comp_apply, hsτ, hF₁def]
    rw [show g s = stripHeight c from h5]

end FurtherProofs.ContactClass

end

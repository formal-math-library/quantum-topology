/-
Two late sections moved apart and added on the strip of a long neck.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.GluedCutSection
import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.SectionEmbedding
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.GluedStrip
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.Readings
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedEnds
import Canon.Lemmas.FloerAnalysis.TRI.RectangleSectionDecay

/-!
# Glued late sections

Two sections of triangles that vanish late, moved apart and added, are the glued values of the
two.  If the two are good, the sum is a decaying section on the strip of the long neck, and so
are the convex combinations of decaying sections.

## Main results

* `FloerTheory.RectangleSigns.rep_shiftPair_late`: the values.
* `FloerTheory.RectangleSigns.isDecayingSection_glued`: the decay.
* `FloerTheory.RectangleSigns.IsDecayingSection.combination`: convex combinations.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Punctured
open FarFloer.ContactIndependence (triangleSections)
open FarFloer.Signs (shiftPair cornerZone cornerZone_subset)

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {N T : ℝ}

/-- **The values of two late sections moved apart and added** are the glued values. -/
theorem rep_shiftPair_late (hN : 1 ≤ N) (hT : N + 2 ≤ T)
    (hL : IsLongNeck (fun _ : Bool => ({0} : Finset ℝ)) T)
    (η₁ η₂ : PuncturedSections d isSpaced_zero p)
    (h₁ : ∀ q : ℝ × ℝ, N ≤ |q.2| → rep η₁ q = 0) (h₂ : ∀ q : ℝ × ℝ, N ≤ |q.2| → rep η₂ q = 0) :
    rep (shiftPair (hC := fun _ : Bool => isSpaced_zero) hL η₁ η₂) =
      glueField T (rep η₁) (rep η₂) := by
  have hmove : ∀ q : ℝ × ℝ, moveTime (glueShift T true) q = (q.1, q.2 - 2 * T) := fun q => by
    simp [moveTime, glueShift]
  have hsum : ∀ q, glueField T (rep η₁) (rep η₂) q =
      rep η₁ q + rep η₂ (moveTime (glueShift T true) q) := fun q => by
    unfold glueField
    split_ifs with h
    · rw [h₂ _ (by rw [hmove, abs_of_nonpos (by simp only; linarith)]; simp only; linarith),
        add_zero]
    · rw [h₁ q (by rw [abs_of_nonneg (by linarith)]; linarith), zero_add]
  funext q
  by_cases hq : q ∈ puncturedStrip (gluePunctures (fun _ : Bool => ({0} : Finset ℝ)) T)
  · have hpair : ∀ x, x ∈ puncturedStrip (gluePunctures (fun _ : Bool => ({0} : Finset ℝ)) T) →
        x ∈ puncturedStrip ({0, 2 * T} : Finset ℝ) := fun x hx => gluePunctures_pair T ▸ hx
    rw [hsum]
    revert hq q
    refine eqOn_puncturedStrip_of_ae ?_ (continuousOn_rep _) (ContinuousOn.add ?_ ?_)
    · filter_upwards [rep_shiftSections_ae (hC' := hL.isSpaced fun _ => isSpaced_zero)
        (hL.isShiftCut_splice false) η₁, rep_shiftSections_ae
        (hC' := hL.isSpaced fun _ => isSpaced_zero) (hL.isShiftCut_splice true) η₂] with x h h'
      simp only [shiftPair, map_add, Pi.add_apply, h, h']
      simp only [spliceCut, cond_false, cond_true, moveTime_glueShift_false]
      congr 1
      · rcases le_or_gt N |x.2| with hx | hx
        · rw [h₁ x hx, smul_zero]
        · rw [GLUA.leftCutoff_eq_one (by linarith [(abs_lt.1 hx).2]), one_smul]
      · rcases le_or_gt N |(moveTime (glueShift T true) x).2| with hx | hx
        · rw [h₂ _ hx, smul_zero]
        · rw [GLUA.rightCutoff_eq_one (by
            rw [hmove] at hx
            linarith [(abs_lt.1 hx).1]), one_smul]
    · exact (continuousOn_rep η₁).mono fun x hx => by
        simpa [moveTime_glueShift_false] using moveTime_mem_piece (hpair x hx) false
    · exact (continuousOn_rep η₂).comp
        (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn
        fun x hx => moveTime_mem_piece (hpair x hx) true
  · rw [rep_of_notMem _ hq, hsum]
    rw [gluePunctures_pair] at hq
    have hz : ∀ (η : PuncturedSections d isSpaced_zero p) (k : Bool),
        (∀ a : ℝ × ℝ, N ≤ |a.2| → rep η a = 0) →
        rep η (moveTime (glueShift T k) q) = 0 := fun η k hη => by
      by_cases hm : moveTime (glueShift T k) q ∈ puncturedStrip ({0} : Finset ℝ)
      · refine hη _ ?_
        by_contra hlt
        refine hq ⟨⟨hm.1.1, mem_univ _⟩, fun c hc h0 => ?_⟩
        have hsame : c = glueShift T k ∨ c = glueShift T !k := by
          cases k <;> simp [glueShift] at hc ⊢ <;> tauto
        rcases hsame with rfl | rfl
        · exact hm.2 0 (Finset.mem_singleton_self _) ((cornerSize_piece T k q).trans h0)
        · have h1 := abs_sub_lt_of_cornerSize_lt (h0.trans_lt (by norm_num : (0 : ℝ) < 1 / 4))
          simp only [Complex.equivRealProdCLM_symm_apply] at h1
          simp at h1
          have h3 := (abs_lt.1 (not_le.1 hlt))
          obtain ⟨h4, h5⟩ := abs_lt.1 h1
          cases k <;> simp [moveTime, glueShift] at h3 h4 h5 <;> linarith [h3.1, h3.2]
      · exact rep_of_notMem _ hm
    rw [hz η₂ true h₂]
    have := hz η₁ false h₁
    rw [moveTime_glueShift_false] at this
    rw [this, add_zero]

/-- **The glued values of good late sections decay.** -/
theorem isDecayingSection_glued {h ρ r : ℝ} (hh : 1 / 5 ≤ h) (hh2 : h = 2 * T) (hN : 1 ≤ N)
    (hT : N + 2 ≤ T) {f₁ f₂ : ℝ × ℝ → Fin d → ℂ} (hf₁ : f₁ ∈ triangleSections d)
    (hf₂ : f₂ ∈ triangleSections d)
    (h₁ : ∀ q : ℝ × ℝ, (N ≤ |q.2| ∨ (cornerCoord q).2 ≤ -N) → f₁ q = 0)
    (h₂ : ∀ q : ℝ × ℝ, (N ≤ |q.2| ∨ (cornerCoord q).2 ≤ -N) → f₂ q = 0)
    (hr : r < ρ) (hle : ∀ q, ‖f₁ q‖ ≤ r ∧ ‖f₂ q‖ ≤ r) {ξ : RectangleW d hh}
    (hξ : rep ξ = glueField T f₁ f₂) : IsDecayingSection hh ρ ξ := by
  subst hh2
  set g := glueField T f₁ f₂
  have hmove : ∀ q : ℝ × ℝ, moveTime (glueShift T true) q = q + (0, -(2 * T)) := fun q => by
    ext <;> simp [moveTime, glueShift, sub_eq_add_neg]
  have hlow : ∀ q : ℝ × ℝ, q.2 < 2 * T - N → g q = f₁ q := fun q hq => by
    simp only [g, glueField]
    split_ifs with h
    · rfl
    · rw [h₁ q (Or.inl (le_abs.2 (Or.inl (by linarith)))),
        h₂ _ (Or.inl (le_abs.2 (Or.inr (by rw [hmove]; simp only [Prod.snd_add]; linarith))))]
  have hup : ∀ q : ℝ × ℝ, N < q.2 → g q = f₂ (moveTime (glueShift T true) q) := fun q hq => by
    simp only [g, glueField]
    split_ifs with h
    · rw [h₁ q (Or.inl (le_abs.2 (Or.inl hq.le))),
        h₂ _ (Or.inl (le_abs.2 (Or.inr (by rw [hmove]; simp only [Prod.snd_add]; linarith))))]
    · rfl
  have hsm : ContDiffOn ℝ ∞ g (rectangleStrip (2 * T)) := by
    refine contDiffOn_of_locally_contDiffOn fun q hq => ?_
    rcases lt_or_ge q.2 (2 * T - N) with hlt | hge
    · refine ⟨{a | a.2 < 2 * T - N}, isOpen_lt continuous_snd continuous_const, hlt, ?_⟩
      exact (hf₁.1.2.1.mono fun a ha => (mem_triangleStrip_of_rectangleStrip ha.1).1).congr
        fun a ha => hlow a ha.2
    · refine ⟨{a | N < a.2}, isOpen_lt continuous_const continuous_snd,
        show N < q.2 by linarith, ?_⟩
      exact (hf₂.1.2.1.comp (f := moveTime (glueShift T true))
        (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contDiffOn fun a ha =>
          hmove a ▸ (mem_triangleStrip_of_rectangleStrip ha.1).2).congr fun a ha => hup a ha.2
  have hgle : ∀ q, ‖g q‖ ≤ r := fun q => by
    simp only [g, glueField]
    split_ifs
    exacts [(hle _).1, (hle _).2]
  refine ⟨hξ ▸ hsm, ⟨r, hr, fun q => hξ ▸ hgle q⟩, ?_⟩
  have hC := isSpaced_pair hh
  set R₀ := 2 * T + N + 1
  have hdeep : ∀ c ∈ ({0, 2 * T} : Finset ℝ), ∀ w ∈ strip, w.2 ≤ -N - (1 / 2) →
      g (holoMap (cornerInv c) w) = 0 := fun c hc w hw hwN => by
    obtain ⟨e₁, e₂, -⟩ := cornerInv_point hw.1 (show w.2 < 0 by linarith)
    have hz := abs_lt.1 (cornerZone_subset hN
      (show holoMap (cornerInv 0) w ∈ cornerZone N from ⟨e₁, by rw [e₂]; linarith⟩)).2
    rcases Finset.mem_insert.1 hc with rfl | hc
    · rw [hlow _ (by linarith), h₁ _ (Or.inr (by rw [e₂]; linarith))]
    · rw [Finset.mem_singleton.1 hc]
      have e : moveTime (glueShift T true) (holoMap (cornerInv (2 * T)) w) =
          holoMap (cornerInv 0) w := by
        simpa [glueShift] using holoMap_cornerInv_glueShift T true w
      have e' := congrArg Prod.snd e
      simp only [moveTime, glueShift, cond_true] at e'
      rw [hup _ (by linarith), e, h₂ _ (Or.inr (by rw [e₂]; linarith))]
  have hmem : ∀ q ∈ puncturedStrip ({0, 2 * T} : Finset ℝ), q ∈ rectangleStrip (2 * T) :=
    fun q hq => (rectangleStrip_eq (2 * T)).symm ▸ hq
  have hvan : ∀ q : ℝ × ℝ, R₀ - (1 / 2) ≤ |q.2| → g q = 0 := fun q hq => by
    rcases le_abs.1 hq with h | h
    · rw [hup q (by linarith), h₂ _ (Or.inl (le_abs.2 (Or.inl (by
        rw [hmove]; simp only [Prod.snd_add]; linarith))))]
    · rw [hlow q (by linarith), h₁ _ (Or.inl (le_abs.2 (Or.inr (by linarith))))]
  refine (exists_hasPuncturedDecay_of_ends hC
    ((hsm.of_le (by simp)).mono hmem)
    (fun q hq he => hξ ▸ rep_mem_edge ξ he) (δ := 1) (R₀ := R₀) (K₀ := 0) one_pos
    ?_ ?_).elim fun K hK => ⟨K, 1, one_pos, hξ ▸ hK.2⟩
  · intro q hq hR
    have hev : g =ᶠ[𝓝[strip] q] fun _ => (0 : Fin d → ℂ) := by
      filter_upwards [nhdsWithin_le_nhds ((continuous_snd.abs).continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds (show R₀ - 1 / 2 < |q.2| by linarith)))] with a ha
      exact hvan a (le_of_lt ha)
    rw [hev.fderivWithin_eq (hvan q (by linarith)), hvan q (by linarith)]
    simp
  · intro c hc w hw hR
    have hev : (fun a => g (holoMap (cornerInv c) a)) =ᶠ[𝓝[strip] w]
        fun _ => (0 : Fin d → ℂ) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (continuous_snd.continuousAt.preimage_mem_nhds (Iio_mem_nhds
          (show w.2 < -N - 1 / 2 by linarith)))] with a ha ha'
      exact hdeep c hc a ha (le_of_lt ha')
    rw [hev.fderivWithin_eq (hdeep c hc w hw (by linarith)), hdeep c hc w hw (by linarith)]
    simp

/-- **Convex combinations of decaying sections decay.** -/
theorem IsDecayingSection.combination {h ρ : ℝ} {hh : 1 / 5 ≤ h} {ξ η : RectangleW d hh}
    (hξ : IsDecayingSection hh ρ ξ) (hη : IsDecayingSection hh ρ η) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : IsDecayingSection hh ρ ((1 - s) • ξ + s • η) := by
  obtain ⟨r₁, hr₁, hle₁⟩ := hξ.norm_le
  obtain ⟨r₂, hr₂, hle₂⟩ := hη.norm_le
  obtain ⟨K₁, κ₁, hκ₁, hd₁⟩ := hξ.decay
  obtain ⟨K₂, κ₂, hκ₂, hd₂⟩ := hη.decay
  have hC := isSpaced_pair hh
  have e : rep ((1 - s) • ξ + s • η) = fun q => (1 - s) • rep ξ q + s • rep η q := by
    rw [map_add, map_smul, map_smul]
    rfl
  have hs0 : 0 ≤ 1 - s := by linarith [hs.2]
  have hcomb : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {a b : V} {M M' : ℝ},
      ‖a‖ ≤ M → ‖b‖ ≤ M' → ‖(1 - s) • a + s • b‖ ≤ (1 - s) * M + s * M' :=
    fun ha hb => (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hs0, Real.norm_of_nonneg hs.1]
      exact add_le_add (mul_le_mul_of_nonneg_left ha hs0) (mul_le_mul_of_nonneg_left hb hs.1))
  set κ := min κ₁ κ₂
  set K := |K₁| + |K₂|
  have hbound : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → (1 - s) * (K₁ * Real.exp (-κ₁ * a)) +
      s * (K₂ * Real.exp (-κ₂ * b)) ≤ K * Real.exp (-κ * min a b) := by
    intro a b ha hb
    have key : ∀ {K' κ' t : ℝ}, K' ≤ K → κ ≤ κ' → 0 ≤ t → min a b ≤ t →
        K' * Real.exp (-κ' * t) ≤ K * Real.exp (-κ * min a b) := fun {K' κ' t} hK' hκ' ht hab =>
      mul_le_mul hK' (Real.exp_le_exp.2 (by
        nlinarith [lt_min hκ₁ hκ₂, le_min ha hb]))
        (Real.exp_nonneg _) (by positivity)
    have h₁ := key (K' := K₁) (κ' := κ₁) (t := a)
      ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))) (min_le_left _ _) ha
      (min_le_left _ _)
    have h₂ := key (K' := K₂) (κ' := κ₂) (t := b)
      ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))) (min_le_right _ _) hb
      (min_le_right _ _)
    calc _ ≤ (1 - s) * (K * Real.exp (-κ * min a b)) + s * (K * Real.exp (-κ * min a b)) :=
          add_le_add (mul_le_mul_of_nonneg_left h₁ hs0) (mul_le_mul_of_nonneg_left h₂ hs.1)
      _ = _ := by ring
  refine ⟨e ▸ ((hξ.smooth.const_smul (1 - s)).add (hη.smooth.const_smul s)),
    ⟨max r₁ r₂, max_lt hr₁ hr₂, fun q => ?_⟩, K, κ, lt_min hκ₁ hκ₂, e ▸ ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [e]
    refine (hcomb ((hle₁ q).trans (le_max_left r₁ r₂)) ((hle₂ q).trans (le_max_right r₁ r₂))).trans
      (le_of_eq ?_)
    ring
  · exact (hd₁.contDiffOn.const_smul (1 - s)).add (hd₂.contDiffOn.const_smul s)
  · exact fun q hq he => Submodule.add_mem _ (Submodule.smul_mem _ _ (hd₁.edge_mem q hq he))
      (Submodule.smul_mem _ _ (hd₂.edge_mem q hq he))
  · intro q hq hfar
    obtain ⟨a₁, b₁⟩ := hd₁.main_le q hq hfar
    obtain ⟨a₂, b₂⟩ := hd₂.main_le q hq hfar
    have hdiff : ∀ {f : ℝ × ℝ → Fin d → ℂ}, ContDiffOn ℝ 1 f (puncturedStrip ({0, h} : Finset ℝ)) →
        DifferentiableWithinAt ℝ f strip q := fun hf =>
      ((hf.differentiableOn (by simp)) q hq).mono_of_mem_nhdsWithin
        (puncturedStrip_mem_nhdsWithin hq)
    have hu := TR.uniqueDiffOn_strip q hq.1
    have hb := hbound (abs_nonneg q.2) (abs_nonneg q.2)
    rw [min_self] at hb
    refine ⟨(hcomb a₁ a₂).trans hb, ?_⟩
    rw [show (fun q => (1 - s) • rep ξ q + s • rep η q) = (1 - s) • rep ξ + s • rep η from rfl,
      fderivWithin_add hu ((hdiff hd₁.contDiffOn).const_smul _)
        ((hdiff hd₂.contDiffOn).const_smul _),
      fderivWithin_const_smul hu (hdiff hd₁.contDiffOn),
      fderivWithin_const_smul hu (hdiff hd₂.contDiffOn)]
    exact (hcomb b₁ b₂).trans hb
  · intro c hc y hy hexp
    have hy0 : y.2 < 0 := by
      have h' := hexp.trans_lt (by norm_num : (1 / 16 : ℝ) < 1)
      rw [Real.exp_lt_one_iff] at h'
      nlinarith [Real.pi_pos]
    have hlt : Real.exp (2 * π * y.2) < 1 / 12 := hexp.trans_lt (by norm_num)
    obtain ⟨a₁, b₁⟩ := hd₁.corner_le c hc y hy hexp
    obtain ⟨a₂, b₂⟩ := hd₂.corner_le c hc y hy hexp
    have hdiff : ∀ {f : ℝ × ℝ → Fin d → ℂ}, ContDiffOn ℝ 1 f (puncturedStrip ({0, h} : Finset ℝ)) →
        DifferentiableWithinAt ℝ (fun a => f (holoMap (cornerInv c) a)) strip y := fun hf =>
      (((hf _ (cornerInv_mem hC hc hy hlt).1).differentiableWithinAt (by simp)).comp
        y ((contDiffAt_cornerInv (n := 1) hy0).differentiableAt
          (by simp)).differentiableWithinAt
        (t := puncturedStrip ({0, h} : Finset ℝ))
        (s := strip ∩ {a | Real.exp (2 * π * a.2) < 1 / 12})
        fun a ha => (cornerInv_mem hC hc ha.1 ha.2).1).mono_of_mem_nhdsWithin
          (inter_mem_nhdsWithin _ (isOpen_deep.mem_nhds hlt))
    have hb := hbound (neg_nonneg.2 hy0.le) (neg_nonneg.2 hy0.le)
    simp only [min_self, neg_mul_neg] at hb
    refine ⟨(hcomb a₁ a₂).trans hb, ?_⟩
    have hu := TR.uniqueDiffOn_strip y hy
    rw [show (fun a => (1 - s) • rep ξ (holoMap (cornerInv c) a) +
        s • rep η (holoMap (cornerInv c) a)) =
      (1 - s) • (fun a => rep ξ (holoMap (cornerInv c) a)) +
        s • fun a => rep η (holoMap (cornerInv c) a) from rfl,
      fderivWithin_add hu ((hdiff hd₁.contDiffOn).const_smul _)
        ((hdiff hd₂.contDiffOn).const_smul _),
      fderivWithin_const_smul hu (hdiff hd₁.contDiffOn),
      fderivWithin_const_smul hu (hdiff hd₂.contDiffOn)]
    exact (hcomb b₁ b₂).trans hb

end FloerTheory.RectangleSigns

end

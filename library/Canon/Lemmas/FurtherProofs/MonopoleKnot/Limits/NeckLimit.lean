/-
Monopoles on a neck have local limits after gauge transformations.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.LocalLimit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Trajectories
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.NeckFamily
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.NeckFlow
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.NeckGauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.NeckSections
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.NeckSpeed
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.GaugeLimits

/-!
# Local limits on necks

On a neck of a four-manifold monopoles of bounded energy are trajectories on the slice, up to gauge
transformations.  So a subsequence converges near every point of the neck after gauge
transformations, also for equations with perturbations of the slices.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.hasLocalLimit`: local limits.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

namespace SpincBundle.Neck

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {S : SpincBundle T} (N : S.Neck) {a b : ℝ}

/-- **Local limits on necks**: monopoles of bounded energy converge near the points of a neck, after
gauge transformations and for a subsequence. -/
theorem hasLocalLimit (hN : Icc a b ⊆ N.times) {ι : Type*} [Fintype ι]
    {q : ι → MonopoleFloer.Field N.datum.Slice → MonopoleFloer.Field N.datum.Slice}
    (hq : ∀ i, IsTame N.datum.isLocalFrameOn N.datum.field (q i)) {β : ι → Λ → ℝ → ℝ}
    (hβ : ∀ i, ContDiff ℝ ∞ fun z : Λ × ℝ => β i z.1 z.2) {l : ℕ → Λ} {l₀ : Λ}
    (hl : Tendsto l atTop (𝓝 l₀)) {r : Λ → M → PairSpace}
    (hr : ∀ k : T.Index, ContMDiffOn (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, PairSpace) ∞
      (fun z : Λ × M => S.targets.read k (r z.1) z.2) (univ ×ˢ T.source k))
    (hr' : ∀ l x, (r l x).fst 0 = 0 ∧ (r l x).snd = 0) {v : ℕ → M → PairSpace}
    (hv : ∀ n, S.pairs.IsSmooth (v n)) (heq : ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ∀ y,
      S.equation (v n) (N.map (t, y)) + r (l n) (N.map (t, y)) +
        ∑ i, (N.perturb (hq i)).term (β i (l n)) (v n) (N.map (t, y)) = 0) {B : ℝ}
    (hB : ∀ᶠ n in atTop, ∫ x in N.map '' (Icc a b ×ˢ univ),
      (S.energyDensity (fun y => (v n y).fst) x + ‖(v n x).snd‖ ^ 4) ∂T.volume ≤ B)
    {t : ℝ} (ht : t ∈ Ioo a b) (y : N.datum.Slice) : S.HasLocalLimit v (N.map (t, y)) := by
  obtain ⟨m, hm⟩ := eventually_atTop.1 (heq.and hB)
  obtain ⟨a₂, ha, ha₂⟩ := exists_between ht.1
  obtain ⟨a₁, ha₁, ha₁₂⟩ := exists_between ha
  obtain ⟨a₃, ha₂₃, ha₃⟩ := exists_between ha₂
  obtain ⟨b₂, hb₂, hb⟩ := exists_between ht.2
  obtain ⟨b₁, hb₁₂, hb₁⟩ := exists_between hb
  obtain ⟨b₃, hb₃, hb₂₃⟩ := exists_between hb₂
  obtain ⟨p, hp, hpr⟩ := N.exists_isTameFamily hq hN hβ (hl.comp (tendsto_add_atTop_nat m)) hr hr'
    ha₁ hb₁
  have hI₁ : Icc a₁ b₁ ⊆ Icc a b := Icc_subset_Icc ha₁.le hb₁.le
  have hI₂ : Icc a₂ b₂ ⊆ Ioo a₁ b₁ := Icc_subset_Ioo ha₁₂ hb₁₂
  have hI₃ : Ioo a₃ b₃ ⊆ Icc a₂ b₂ := Ioo_subset_Icc_self.trans (Icc_subset_Icc ha₂₃.le hb₂₃.le)
  have h1 (n : ℕ) (t : ℝ) (ht : t ∈ Icc a₁ b₁) (y : N.datum.Slice) :
      S.equation (v (n + m)) (N.map (t, y)) +
        N.datum.pathEquiv (0, fun t => p n t (N.slice (v (n + m)) t)) (t, y) = 0 := by
    rw [← hpr n (v (n + m)) t ht y, ← add_assoc]
    exact (hm (n + m) le_add_self).1 t (hI₁ ht) y
  -- the trajectories
  have hδ (t : ℝ) (ht : t ∈ Icc a₁ b₁) :
      Icc (t - min (a₁ - a) (b - b₁)) (t + min (a₁ - a) (b - b₁)) ⊆ N.times := fun s hs => by
    have h3 := min_le_left (a₁ - a) (b - b₁)
    have h4 := min_le_right (a₁ - a) (b - b₁)
    exact hN ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩
  choose θ z hθ hz hθz using fun n => N.exists_isFlowOn (hv (n + m)) (lt_min (sub_pos.2 ha₁)
    (sub_pos.2 hb₁)) hδ (hp.apply_gaugeField n) (h1 n)
  have he := N.datum.isLocalFrameOn
  have hu := N.datum.contMDiff_field
  have h0 := N.datum.field_ne_zero
  have hone : (1 : N.datum.Slice → ℂ) ∈ gaugeGroup N.datum.Slice :=
    ⟨contMDiff_const, fun _ => norm_one⟩
  obtain ⟨C, hC⟩ := exists_integral_speed_le (hI₁.trans hN) hp ha₁₂ hb₁₂ B
  have h2 (n : ℕ) : ∫ t in a₂..b₂, fieldNorm N.datum.frame 0 (timeDeriv 1 (z n) t) ^ 2 ≤ C := by
    refine (intervalIntegral.integral_congr fun t ht' => ?_).trans_le
      (hC n (v (n + m)) (hv _) (h1 n) (le_trans ?_ (hm (n + m) le_add_self).2))
    · rw [uIcc_of_le (ha₂.trans hb₂).le] at ht'
      have ht₁ := hI₂ ht'
      have h3 := gaugeVelocity_congr he N.datum.field (c := phaseTime (θ n))
        (c' := fun t y => 2 * N.time (v (n + m)) t y) (w := turnPath he N.datum.field (θ n) 1 (z n))
        (w' := N.slice (v (n + m))) (hθz n t (Ioo_subset_Icc_self ht₁)).1 (by
          filter_upwards [Ioo_mem_nhds ht₁.1 ht₁.2] with s hs
          exact (hθz n s (Ioo_subset_Icc_self hs)).2)
      rw [gaugeVelocity_turnPath he h0 (hθ n) hone (hz n).1] at h3
      simp only [← h3, fieldNorm_zero_turnField h0 (phaseTurn_mem_gaugeGroup (hθ n) hone t)]
    · obtain ⟨c1, c2⟩ := MetricBundle.isSmooth_prod.1 (hv (n + m))
      have hs : Icc a b ×ˢ univ ⊆ N.map.source := N.source_map ▸ prod_mono hN subset_rfl
      have hQ : IsCompact (N.map '' (Icc a b ×ˢ univ)) :=
        (isCompact_Icc.prod isCompact_univ).image_of_continuousOn (N.map.continuousOn.mono hs)
      refine setIntegral_mono_set (((continuous_energyDensity c1).add
        (c2.continuous_norm.pow 4)).continuousOn.integrableOn_compact hQ)
        (ae_of_all _ fun x => ?_) (image_mono (prod_mono hI₁ subset_rfl)).eventuallyLE
      exact add_nonneg (Finset.sum_nonneg fun i _ => by positivity) (by positivity)
  obtain ⟨φ, hφ, g, θ', hg, hθ', hlim⟩ := hp.exists_subseq_coulomb he hu h0 C ha₂₃
    (ha₃.trans hb₃).le hb₂₃ (fun n => ⟨(hz n).1, fun t ht => (hz n).2 t
      (Ioo_subset_Icc_self (hI₂ ht))⟩) h2
  -- the gauge transformations
  let G (n : ℕ) : M → ℂ := (fun q => phaseTurn (θ' n - θ (φ n)) (g n) q.1 q.2) ∘ N.map.symm
  have hd (n : ℕ) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
    fun p : ℝ × N.datum.Slice => (θ' n - θ (φ n)) p.1 p.2 := (hθ' n).sub (hθ (φ n))
  have hG (n : ℕ) : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (G n) N.map.target :=
    (contMDiff_phaseTurn (hd n) (hg n)).comp_contMDiffOn
      N.isIdentification_plus.toIsIdentification.contMDiffOn_symm
  have hG1 (n : ℕ) (x : M) : ‖G n x‖ = 1 := (phaseTurn_mem_gaugeGroup (hd n) (hg n) _).2 _
  have hI : Ioo a₃ b₃ ⊆ Icc a₁ b₁ := hI₃.trans (hI₂.trans Ioo_subset_Icc_self)
  have hs : Ioo a₃ b₃ ×ˢ univ ⊆ N.map.source :=
    N.source_map ▸ prod_mono (hI.trans (hI₁.trans hN)) subset_rfl
  have hst : N.map '' (Ioo a₃ b₃ ×ˢ univ) ⊆ N.map.target :=
    (image_mono hs).trans N.map.image_source_eq_target.subset
  have hsm (n : ℕ) (x : M) (hx : x ∈ N.map '' (Ioo a₃ b₃ ×ˢ univ)) :
      S.pairs.IsSmoothAt (gauge T (G n) (v (φ n + m))) x :=
    isSmoothAt_gauge ((hG n).contMDiffAt (N.map.open_target.mem_nhds (hst hx)))
      (norm_ne_zero_iff.1 (by simp [hG1])) ((hv _).isSmoothAt x)
  have hw (n : ℕ) : EqOn
      (slabField (phaseTime (θ' n)) (turnPath he N.datum.field (θ' n) (g n) (z (φ n))))
      (slabField (fun t y => 2 * N.time (gauge T (G n) (v (φ n + m))) t y)
        (N.slice (gauge T (G n) (v (φ n + m))))) (Ioo a₃ b₃ ×ˢ univ) := fun q hq =>
    (N.slabField_turnPath (hθ (φ n)) (hθ' n) (hg n) (hN (hI₁ (hI hq.1))) (hθz _ _ (hI hq.1)).1
      (hθz _ _ (hI hq.1)).2 q.2).symm
  obtain ⟨v₀, hv₀⟩ := exists_tendstoSmoothlyAt (N := N) (hI.trans (hI₁.trans hN))
    (fun n t ht y => hsm n _ (mem_image_of_mem _ ⟨ht, trivial⟩)) fun k K hK hKc =>
      (hlim k (by simp) K hK hKc).congr fun q => sobolevSize_congr_of_subset hKc.measurableSet
        (isOpen_Ioo.prod isOpen_univ) hK (fun x hx => congrArg₂ (· - ·) (hw q.1 hx) (hw q.2 hx)) k
  have hv₁ (x : M) (hx : x ∈ N.map '' (Ioo a₃ b₃ ×ˢ univ)) :
      S.pairs.TendstoSmoothlyAt atTop (fun n => gauge T (G n) (v (φ n + m))) v₀ x := by
    obtain ⟨q, hq, rfl⟩ := hx
    exact hv₀ q.1 hq.1 q.2
  have hO := N.map.isOpen_image_of_subset_source
    (isOpen_Ioo.prod (isOpen_univ (X := N.datum.Slice))) hs
  exact ⟨_, fun n => φ n + m, G, v₀, hO, mem_image_of_mem _ ⟨⟨ha₃, hb₃⟩, trivial⟩,
    fun i j hij => Nat.add_lt_add_right (hφ hij) m, fun n => ⟨(hG n).mono hst, fun x _ => hG1 n x⟩,
    fun x hx => (hv₁ x hx).isSmoothAt, (MetricBundle.convergesSmoothly_iff hO hsm
      fun x hx => (hv₁ x hx).isSmoothAt).2 hv₁⟩

end SpincBundle.Neck

end FurtherProofs.MonopoleKnot

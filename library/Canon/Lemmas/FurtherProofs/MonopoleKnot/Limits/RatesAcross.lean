/-
Bounds for the rates pass from the incoming to the outgoing end of a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Connected
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.WeightedEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.NeckRates
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.SmallSpinors

/-!
# Rates across four-manifolds

Let a four-manifold have one incoming and one outgoing end.  The perturbations on the ends have
weights, which vanish near the compact part and are constant far out.  A solution of bounded energy
whose rate at a slice of the incoming end is small has a small rate at the slices of the outgoing
end: the rates are small along the incoming end, so a part of the mass of the spinor lies in the
compact part; by unique continuation a part of it lies beyond, and this bounds the rate there.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.exists_rate_le`: **bounds for the rates pass across the
  four-manifold**, for all perturbations near tame ones and all small forms.
-/

open scoped ContDiff Manifold Quaternion Topology
open Filter Manifold MeasureTheory MonopoleFloer Set

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {κ : Type*} {Φ : κ → S.End} {τ : M → ℝ} (hΦ : IsEndSystem τ fun k => (Φ k).toMetricEnd)
include hΦ

private theorem apply_map (k : κ) {t : ℝ} (ht : 0 < (Φ k).sign * t)
    (y : (Φ k).datum.Slice) :
    (t, y) ∈ (Φ k).map.source ∧ τ ((Φ k).map (t, y)) = (Φ k).sign * t := by
  have h3 : (t, y) ∈ (Φ k).map.source := (Φ k).source_map ▸ ⟨((Φ k).mem_times t).2 ht, mem_univ _⟩
  exact ⟨h3, hΦ.apply_map k (t, y) h3⟩

private theorem image_subset (k : κ) {J : Set ℝ} {R : ℝ}
    (hJ : ∀ t ∈ J, 0 < (Φ k).sign * t ∧ (Φ k).sign * t ≤ R) :
    (Φ k).map '' (J ×ˢ univ) ⊆ {x | τ x ≤ R} := by
  rintro _ ⟨⟨t, y⟩, ht, rfl⟩
  exact (apply_map hΦ k (hJ t ht.1).1 y).2.trans_le (hJ t ht.1).2

omit hΦ in
private theorem isCompact_slab (N : S.Neck) {s t : ℝ} (hN : Icc s t ⊆ N.times) :
    IsCompact (N.map '' (Icc s t ×ˢ univ)) :=
  (isCompact_Icc.prod isCompact_univ).image_of_continuousOn
    (N.map.continuousOn.mono (N.source_map ▸ prod_mono hN subset_rfl))

end Ends

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4}
  {S : SpincBundle T} {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

private theorem setIntegral_le_add {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) {A B C : Set α} (hB : IntegrableOn f B μ) (hC : IntegrableOn f C μ)
    (h : A ⊆ B ∪ C) : ∫ x in A, f x ∂μ ≤ ∫ x in B, f x ∂μ + ∫ x in C, f x ∂μ :=
  (integral_mono_measure ((Measure.restrict_mono h le_rfl).trans (Measure.restrict_union_le B C))
    (ae_of_all _ hf) (Integrable.add_measure hB hC)).trans_eq (integral_add_measure hB hC)

/-- **Bounds for the rates pass across a four-manifold** with one incoming and one outgoing end. -/
theorem SpincBundle.exists_rate_le [ConnectedSpace M] {Φ : Unit ⊕ Unit → S.End} {τ : M → ℝ}
    (hΦ : IsEndSystem τ fun k => (Φ k).toMetricEnd)
    (hsign : (Φ (.inl ())).sign = -1 ∧ (Φ (.inr ())).sign = 1)
    {c : ∀ k, (Φ k).datum.Slice → Fin 3 → ℝ}
    (hc : ∀ k, IsTame (Φ k).datum.isLocalFrameOn (Φ k).datum.field fun _ => (c k, 0))
    {q : ∀ k, MonopoleFloer.Field (Φ k).datum.Slice → MonopoleFloer.Field (Φ k).datum.Slice}
    (hq : ∀ k, IsTame (Φ k).datum.isLocalFrameOn (Φ k).datum.field (q k))
    (ha : ∀ k x, IsCriticalPoint (Φ k).datum.isLocalFrameOn (Φ k).datum.field
        ((fun _ => (c k, 0)) + q k) x → MonopoleFloer.IsNondegenerate
          (Φ k).datum.isLocalFrameOn (Φ k).datum.field ((fun _ => (c k, 0)) + q k) x)
    (P : S.Family Λ) {Z : Set Λ} (hZ : IsCompact Z) {r : ℝ} (hr : 0 < r)
    (hPr : ∀ l ∈ Z, ∀ x, r ≤ τ x → (P.metric l).toFun x = 1) {β : Unit ⊕ Unit → Λ × ℝ → ℝ}
    (hβ : ∀ k, ContDiff ℝ ∞ (β k)) (hβ1 : ∀ k z, β k z ∈ Icc 0 1)
    (h0 : ∀ k, ∀ l ∈ Z, ∀ t ≤ r + 20, β k (l, t) = 0) {t₁ : ℝ}
    (h1 : ∀ k, ∀ l ∈ Z, ∀ t ≥ t₁, β k (l, t) = β k (l, t₁)) (t₂ E L : ℝ) :
    ∃ (L' : ℝ) (A : Set (M → PairSpace)), Convex ℝ A ∧
      (∀ η, S.IsForm η → ∀ᶠ a in 𝓝 (0 : ℝ), a • η ∈ A) ∧ (∀ η ∈ A, ∀ x, ‖η x‖ ≤ 1) ∧
      ∀ᶠ p in Filter.pi fun k => nearHills (Φ k).datum.isLocalFrameOn (Φ k).datum.field (q k),
        ∀ η ∈ A, ∀ l ∈ Z, ∀ v, S.pairs.IsSmooth v →
          (∀ x, τ x ≤ r + 20 → S.theory.equation (P.metric l) v x + P.form l x + η x = 0) →
          ∀ b : Unit ⊕ Unit → ℝ, (∀ k, r + 20 ≤ b k ∧ (β k (l, t₁) = 1 ∨ b k ≤ t₂)) →
            (∀ k, (Φ k).SolvesOn (fun t => (fun _ => (c k, 0)) + β k (l, (Φ k).sign * t) • p k)
              {t | (Φ k).sign * t ∈ Icc r (b k + 5)} v) →
            -E ≤ ∑ k, (Φ k).sign * perturbedValue (Φ k).datum.isLocalFrameOn (Φ k).datum.field
              ((fun _ => (c k, 0)) + β k (l, b k + 4) • p k)
                ((Φ k).slice v ((Φ k).sign * (b k + 4))) →
            let R k := rate (Φ k).datum.isLocalFrameOn (Φ k).datum.field 0
              (blowUp (Φ k).datum.frame ((Φ k).slice v ((Φ k).sign * b k)))
            ((Φ (.inl ())).slice v (-b (.inl ()))).2 ≠ 0 ∧ R (.inl ()) ≤ L →
              ((Φ (.inr ())).slice v (b (.inr ()))).2 ≠ 0 ∧ R (.inr ()) ≤ L' := by
  obtain ⟨C₁, h₁⟩ := SpincBundle.exists_energy_le_of_weights hΦ hc hq P hZ hr (R := r + 4)
    (by linarith) hPr hβ hβ1 (fun k l hl t ht => h0 k l hl t (by linarith)) h1
  obtain ⟨C₂, h₂⟩ := SpincBundle.exists_energy_le_of_weights hΦ hc hq P hZ hr (R := r + 14)
    (by linarith) hPr hβ hβ1 (fun k l hl t ht => h0 k l hl t (by linarith)) h1
  obtain ⟨A₁, hA₁⟩ := h₁ E
  obtain ⟨A₂, hA₂⟩ := h₂ E
  obtain ⟨M₁, hM₁⟩ := Neck.exists_rate_le_add_of_weight (N := (Φ (.inl ())).toNeck) (hc _) (hq _)
    (ha (.inl ())) hZ (β := fun z => β (.inl ()) (z.1, -z.2))
    ((hβ _).comp (contDiff_fst.prodMk contDiff_snd.neg)) (fun z => hβ1 _ _) (max t₁ (t₂ + 5)) A₁
  obtain ⟨M₂, hM₂⟩ := Neck.exists_rate_le_add_of_weight (N := (Φ (.inr ())).toNeck) (hc _) (hq _)
    (ha (.inr ())) hZ (hβ (.inr ())) (fun z => hβ1 _ _) (max t₁ (t₂ + 5)) A₁
  have hτ := hΦ.contMDiff.continuous
  have hW : {x | τ x ≤ r + 12} ⊆ interior {x | τ x ≤ r + 13} := by
    refine Subset.trans ?_ (interior_maximal (?_ : {x | τ x < r + 13} ⊆ _)
      (isOpen_lt hτ continuous_const)) <;> intro x hx <;> rw [mem_ofPred_eq] at hx ⊢ <;> linarith
  have hpre : IsPreconnected (interior {x | τ x ≤ r + 13}) := by
    have hr13 : 0 < r + 13 := by linarith
    exact FurtherProofs.MonopoleKnot.isPreconnected_interior_time_le hΦ hr13
  set W := (Φ (.inr ())).map '' (Icc (r + 12) (r + 13) ×ˢ univ)
  have hWK : W ⊆ {x | τ x ≤ r + 13} := image_subset hΦ _ fun t ht => by
    rw [hsign.2, one_mul]
    exact ⟨by linarith [ht.1], ht.2⟩
  have hWc : IsCompact W := isCompact_slab (Φ (.inr ())).toNeck fun t ht =>
    ((Φ (.inr ())).mem_times t).2 (by rw [hsign.2]; linarith [ht.1])
  have hW0 : (interior W).Nonempty := by
    obtain ⟨y⟩ : Nonempty (Φ (.inr ())).datum.Slice := inferInstance
    refine ⟨_, interior_maximal (image_mono (prod_mono_left Ioo_subset_Icc_self))
      ((Φ (.inr ())).map.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_univ) fun z hz => ?_)
        (mem_image_of_mem _ (⟨⟨by dsimp only; linarith, by dsimp only; linarith⟩, mem_univ y⟩ :
          (r + 12 + 1 / 2, y) ∈ Ioo (r + 12) (r + 13) ×ˢ univ))⟩
    have ht : z.1 ∈ Ioo (r + 12) (r + 13) := hz.1
    exact (apply_map hΦ (.inr ()) (by rw [hsign.2]; linarith [ht.1]) z.2).1
  obtain ⟨δ, hδ, A, hA, hA', h⟩ := SpincBundle.exists_integral_norm_spinor_le P hZ
    (hΦ.isCompact_le (r + 13)) hpre
    (hΦ.isCompact_le (r + 12)) hW hWK hW0 A₂ (1 + Real.exp (2 * (L + M₁)))
  set L₂ := (1 - Real.log δ) / 2
  refine ⟨L₂ + M₂, A ∩ {η | ∀ x, ‖η x‖ ≤ 1}, hA.inter ?_, fun η hη => ?_, fun η hη => hη.2, ?_⟩
  · intro η hη η' hη' a b ha hb hab x
    refine (norm_add_le _ _).trans (le_trans (add_le_add ?_ ?_) hab.le)
    · rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg ha]
      exact mul_le_of_le_one_right ha (hη x)
    · rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hb]
      exact mul_le_of_le_one_right hb (hη' x)
  · obtain ⟨F, hF⟩ := hη.isSmooth.continuous_norm.bddAbove_range_of_hasCompactSupport
      hη.hasCompactSupport.norm
    have h3 : Tendsto (fun a : ℝ => |a| * F) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_abs.tendsto (0 : ℝ)).mul_const F
    filter_upwards [hA' η hη, h3.eventually_le_const one_pos] with a ha ha'
    refine ⟨ha, fun x => ?_⟩
    rw [Pi.smul_apply, norm_smul]
    exact (mul_le_mul_of_nonneg_left (hF (mem_range_self x)) (norm_nonneg a)).trans ha'
  have hT (k) : ∀ᶠ p in nearHills (Φ k).datum.isLocalFrameOn (Φ k).datum.field (q k),
      IsTame (Φ k).datum.isLocalFrameOn (Φ k).datum.field p := eventually_nearHills_iff.2
    fun Q κ ε δ q' h => .of_forall (h.isTameFamily (Φ k).datum.contMDiff_field
      (Φ k).datum.field_ne_zero (hq k)).2
  filter_upwards [hA₁, hA₂, (tendsto_eval_pi _ (.inl ())).eventually (hM₁ L),
    (tendsto_eval_pi _ (.inr ())).eventually (hM₂ L₂), eventually_pi hT] with p h₃ h₄ h₅ h₆ hp η hη
      l hl v hv hv₁ b hb hv₂ hE R hR
  clear hM₁ hM₂ h₁ h₂ hA₁ hA₂
  have h7 := (h₃ l hl η v hη.2 hv (fun x hx => hv₁ x (by linarith)) (fun k => b k + 4)
    (fun k => by linarith [(hb k).1]) fun k => (hv₂ k).mono fun t ht =>
      ⟨ht.1, ht.2.trans (by linarith)⟩).2 hE
  have h8 := (h₄ l hl η v hη.2 hv (fun x hx => hv₁ x (by linarith)) (fun k => b k + 4)
    (fun k => by linarith [(hb k).1]) fun k => (hv₂ k).mono fun t ht =>
      ⟨ht.1, ht.2.trans (by linarith)⟩).2 hE
  clear h₃ h₄
  -- the incoming end
  have hb₁ := (hb (.inl ())).1
  have hb₂ := (hb (.inr ())).1
  have hw (k) {t : ℝ} (ht : max t₁ (t₂ + 5) ≤ t) (ht' : t ≤ b k + 4) : β k (l, t) = 1 := by
    rw [h1 k l hl t ((le_max_left _ _).trans ht)]
    refine (hb k).2.resolve_right fun h => ?_
    linarith [(le_max_right t₁ _).trans ht]
  have n1 (t : ℝ) (ht : t < 0) : t ∈ (Φ (.inl ())).times :=
    ((Φ (.inl ())).mem_times t).2 (by rw [hsign.1]; linarith)
  have n2 (t : ℝ) (ht : 0 < t) : t ∈ (Φ (.inr ())).times :=
    ((Φ (.inr ())).mem_times t).2 (by rw [hsign.2]; linarith)
  have s1 := hv₂ (.inl ())
  have s2 := hv₂ (.inr ())
  have e1 := h7.2 (.inl ())
  have e2 := h7.2 (.inr ())
  simp only [hsign.1, hsign.2, neg_mul, one_mul] at s1 s2 e1 e2
  have hR' : ((Φ (.inl ())).slice v (-b (.inl ()))).2 ≠ 0 ∧ rate (Φ (.inl ())).datum.isLocalFrameOn
      (Φ (.inl ())).datum.field 0 (blowUp (Φ (.inl ())).datum.frame
        ((Φ (.inl ())).slice v (-b (.inl ())))) ≤ L := by
    simpa only [R, hsign.1, neg_mul, one_mul] using hR
  have r1 (t : ℝ) (ht : t ∈ Icc (-(r + 13)) (-(r + 13) + 2)) :=
    h₅ l hl v (-(b (.inl ()) + 4)) (-(r + 7)) (1 / 2) (by norm_num)
      (fun s hs => n1 s (by linarith [hs.2])) hv
      (s1.mono fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      (fun s hs hs' => hw (.inl ()) (by rwa [abs_of_neg (by linarith [hs.2])] at hs')
        (by linarith [hs.1]))
      (by
        refine Eq.trans_le ?_ e1
        rw [← intervalIntegral.integral_comp_neg]
        simp only [neg_neg]
        norm_num [add_assoc]) (-b (.inl ())) t (by linarith) (by linarith [ht.1])
      (by linarith [ht.2]) hR'.1 hR'.2
  have k1 : (Φ (.inl ())).SolvesOn (fun _ _ => (c (.inl ()), 0))
      (Icc (-(r + 13) - 1 / 2) (-(r + 13) + 2 + 1 / 2)) v :=
    (s1.mono fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩).congr fun s hs => by
      rw [h0 _ l hl _ (by linarith [hs.1]), zero_smul, add_zero]
  have k2 : (Φ (.inr ())).SolvesOn (fun _ _ => (c (.inr ()), 0))
      (Icc (r + 11 - 1 / 2) (r + 11 + 2 + 1 / 2)) v :=
    (s2.mono fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩).congr fun s hs => by
      rw [h0 _ l hl _ (by linarith [hs.2]), zero_smul, add_zero]
  have r0 := (r1 _ ⟨le_rfl, by linarith⟩).1
  have m1 := k1.setIntegral_le_of_rate_le (hc _) (by norm_num)
    (fun s hs => n1 s (by linarith [hs.2])) hv ⟨le_rfl, by linarith⟩ r0 fun t ht => (r1 t ht).2
  set f : M → ℝ := fun x => ‖(v x).snd‖ ^ 2
  have hf : Continuous f := (MetricBundle.isSmooth_prod.1 hv).2.continuous_norm.pow 2
  have hf0 (x : M) : 0 ≤ f x := by positivity
  have hfi {K : Set M} (hK : IsCompact K) : IntegrableOn f K T.volume :=
    hf.continuousOn.integrableOn_compact hK
  have hk := hΦ.isCompact_le
  have hmass : ∫ x in {x | τ x ≤ r + 13} \ W, f x ∂T.volume ≤
      (1 + Real.exp (2 * (L + M₁))) * ∫ x in {x | τ x ≤ r + 12}, f x ∂T.volume := by
    have hV := isCompact_slab (Φ (.inl ())).toNeck (s := -(r + 13)) (t := -(r + 13) + 1)
      fun s hs => n1 s (by linarith [hs.2])
    refine le_trans ?_ ((add_le_add le_rfl (m1.trans (mul_le_mul_of_nonneg_left ?_
      (Real.exp_pos _).le))).trans_eq (one_add_mul _ _).symm)
    · refine setIntegral_le_add hf0 (hfi (hk _)) (hfi hV) fun x hx => ?_
      rcases le_or_gt (τ x) (r + 12) with h9 | h9
      · exact .inl h9
      have h10 : τ x ≤ r + 13 := hx.1
      obtain ⟨k | k, p, hp, rfl⟩ := hΦ.exists_map_eq (show 0 < τ x by linarith)
      · have h11 : τ _ = (Φ (.inl ())).sign * p.1 := hΦ.apply_map (.inl ()) p hp
        rw [h11, hsign.1] at h9 h10
        exact .inr ⟨p, ⟨⟨by linarith, by linarith⟩, mem_univ _⟩, rfl⟩
      · have h11 : τ _ = (Φ (.inr ())).sign * p.1 := hΦ.apply_map (.inr ()) p hp
        rw [h11, hsign.2] at h9 h10
        exact absurd ⟨p, ⟨⟨by linarith, by linarith⟩, mem_univ _⟩, rfl⟩ hx.2
    · exact setIntegral_mono_set (hfi (hk _)) (ae_of_all _ hf0) (image_subset hΦ _ fun t ht => by
        rw [hsign.1]
        exact ⟨by linarith [ht.2], by linarith [ht.1]⟩).eventuallyLE
  have hpos : 0 < ∫ x in {x | τ x ≤ r + 12}, f x ∂T.volume := by
    refine lt_of_lt_of_le ?_ (setIntegral_mono_set (hfi (hk _)) (ae_of_all _ hf0)
      (image_subset hΦ (.inl ()) (J := Icc (-(r + 13) + 1) (-(r + 13) + 2)) fun t ht => by
        rw [hsign.1]
        exact ⟨by linarith [ht.2], by linarith [ht.1]⟩).eventuallyLE)
    refine lt_of_lt_of_eq ?_ ((Φ (.inl ())).toNeck.setIntegral_norm_spinor hv (by linarith)
      fun t ht => n1 t (by linarith [ht.2])).symm
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (ContinuousOn.intervalIntegrable_of_Icc (by linarith) fun t ht => ?_) (fun t ht => ?_)
      (by linarith)
    · exact ((k1.hasDerivAt_radius (hc _) (by norm_num) (fun s hs => n1 s (by linarith [hs.2])) hv
        ⟨le_rfl, by linarith⟩ r0 ⟨by linarith [ht.1], ht.2⟩).continuousAt.pow 2).continuousWithinAt
    · exact pow_pos (isConfiguration_blowUp (Φ (.inl ())).datum.isLocalFrameOn
        (Neck.isSmoothField_slice hv (n1 t (by linarith [ht.2])))
          (r1 t ⟨by linarith [ht.1], ht.2.le⟩).1).2 2
  have h9 := h η hη.1 l hl v hv (fun x hx => hv₁ x (le_trans hx (by linarith)))
    ((setIntegral_mono_set (((SpincBundle.continuous_energyDensity
      (MetricBundle.isSmooth_prod.1 hv).1).add ((MetricBundle.isSmooth_prod.1
        hv).2.continuous_norm.pow 4)).continuousOn.integrableOn_compact (hk _))
          (ae_of_all _ fun x => add_nonneg (Finset.sum_nonneg fun i _ => by positivity)
            (pow_nonneg (norm_nonneg _) 4))
      (show {x | τ x ≤ r + 13} ⊆ {x | τ x ≤ r + 14} from fun x hx =>
        (show τ x ≤ r + 13 from hx).trans (by linarith)).eventuallyLE).trans h8.1) hmass
  obtain ⟨t₀, ht₀, h10⟩ : ∃ t ∈ Icc (r + 12) (r + 13), ((Φ (.inr ())).slice v t).2 ≠ 0 := by
    by_contra! h10
    have h11 : ∫ x in W, f x ∂T.volume = 0 := by
      refine ((Φ (.inr ())).toNeck.setIntegral_norm_spinor hv (by linarith)
        fun t ht => n2 t (by linarith [ht.1])).trans ?_
      refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
      rw [uIcc_of_le (by linarith)] at ht
      simp [blowUp, h10 t ht]
    exact absurd (h9.trans_eq h11) (not_le.2 (mul_pos hδ hpos))
  obtain ⟨_, _, h11⟩ := Neck.SolvesOn.exists_isTrajectoryOn (hc (.inr ())) (hp (.inr ()))
    (β := fun t => β (.inr ()) (l, t)) ((hβ _).comp (contDiff_const.prodMk contDiff_id))
    (a := r + 7) (b := b (.inr ()) + 4) (δ := 1 / 2) (by norm_num)
    (fun s hs => n2 s (by linarith [hs.1])) hv
    (s2.mono fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩) (t₀ := t₀)
    ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩ h10
  obtain ⟨s, hs, h12⟩ : ∃ s ∈ Icc (r + 11) (r + 11 + 2), rate (Φ (.inr ())).datum.isLocalFrameOn
      (Φ (.inr ())).datum.field 0 (blowUp (Φ (.inr ())).datum.frame
        ((Φ (.inr ())).slice v s)) ≤ L₂ := by
    by_contra! h12
    have h13 := k2.setIntegral_le_of_le_rate (hc _) (by norm_num)
      (fun s hs => n2 s (by linarith [hs.1])) hv ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩ h10
        fun t ht => (h12 t ht).le
    have h14 := setIntegral_mono_set (hfi (hk _)) (ae_of_all _ hf0)
      (image_subset hΦ (.inr ()) (J := Icc (r + 11) (r + 11 + 1)) (R := r + 12) fun t ht => by
        rw [hsign.2]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩).eventuallyLE
    have h15 : Real.exp (-(2 * L₂)) < δ := by
      rw [show -(2 * L₂) = Real.log δ - 1 by simp only [L₂]; ring, ← Real.lt_log_iff_exp_lt hδ]
      linarith
    have h16 : r + 11 + 1 = r + 12 ∧ r + 11 + 2 = r + 13 := ⟨by ring, by ring⟩
    rw [h16.1, h16.2] at h13
    rw [h16.1] at h14
    have h17 := h9.trans (h13.trans (mul_le_mul_of_nonneg_left h14 (Real.exp_pos _).le))
    exact absurd (le_of_mul_le_mul_right h17 hpos) (not_le.2 h15)
  have h13 := h₆ l hl v (r + 7) (b (.inr ()) + 4) (1 / 2) (by norm_num)
    (fun s hs => n2 s (by linarith [hs.1])) hv
    (s2.mono fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    (fun s hs hs' => hw (.inr ()) (by rwa [abs_of_pos (by linarith [hs.1])] at hs') hs.2)
    (by convert e2 using 2; ring) s (b (.inr ())) (by linarith [hs.1]) (by linarith [hs.2]) le_rfl
    (h11 s ⟨by linarith [hs.1], by linarith [hs.2]⟩).1 h12
  simpa only [R, hsign.2, one_mul] using h13

end FurtherProofs.MonopoleKnot

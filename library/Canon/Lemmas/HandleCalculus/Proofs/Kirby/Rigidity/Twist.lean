/-
Product maps twisted in a collar of the level by an isotopy of tubes.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.Defs
import Canon.Lemmas.HandleCalculus.Proofs.Morse.LevelIsotopy

/-!
# Twisting a product map in a collar

An isotopy of tubes in the level of a cut is followed by an isotopy of the level, which is run off
in a collar of the level as thin as wished.  Composed with a product map it gives one which agrees
with it near a prescribed closed set below the level and takes the first tubes where it took the
last.

## Main results

* `HandleCalculus.IsCutParam.exists_collarTwist`: an isotopy of the level run off in a collar.
* `HandleCalculus.IsProductMap.exists_carried`: the twisted product map.
-/

noncomputable section

open Set Filter Function Canon Manifold HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M}
  {b : M → ℝ}

section Collar

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [CompactSpace N] {j : N → M}

omit [T2Space M] [IsManifold (𝓡 3) ∞ N] [CompactSpace N] in
/-- A point crossing the level lies below it exactly for negative times. -/
theorem IsCutParam.apply_flow_nonpos_iff (H : IsCutParam X φ b j) (y : N) (t : ℝ) :
    (b (φ t (j y)) ≤ 0 ↔ t ≤ 0) ∧ (b (φ t (j y)) = 0 ↔ t = 0) := by
  have h0 : b (φ 0 (j y)) = 0 := by rw [H.isFlow.map_zero, H.apply_eq]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => H.isFlowCut.eq_of_zero H.isFlow h h0,
    fun h => h ▸ h0⟩
  · by_contra! hlt
    exact h.not_gt (H.isFlowCut.pos_of_lt H.isFlow h0.ge hlt)
  · by_contra! hlt
    rcases h.eq_or_lt with rfl | ht
    · exact hlt.ne' h0
    · exact (H.isFlowCut.pos_of_lt H.isFlow hlt.le ht).ne' h0

/-- An isotopy of the level is run off in every thin collar: the diffeomorphism keeps the lower
side and the level, is the end of the isotopy along the flow near the level and the identity near
every closed set off the level. -/
theorem IsCutParam.exists_collarTwist (H : IsCutParam X φ b j) (Φ : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N)
    (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × N => Φ q.1 q.2)
    (hΦ' : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × N => (Φ q.1).symm q.2)
    (hΦ0 : ∀ y, Φ 0 y = y) {C : Set M} (hC : IsClosed C) (hCb : ∀ x ∈ C, b x ≠ 0) :
    ∃ K : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M, (∀ x, (b (K x) ≤ 0 ↔ b x ≤ 0) ∧ (b (K x) = 0 ↔ b x = 0)) ∧
      (∃ ε > 0, ∀ y t, |t| < ε → K (φ t (j y)) = φ t (j (Φ 1 y))) ∧
      ∀ x ∈ C, ⇑K =ᶠ[𝓝 x] id := by
  classical
  set Q : N × ℝ → M := fun p => φ p.2 (j p.1)
  have hQ : IsLocalDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞ Q := H.isLocalDiffeomorph_flow
  have hQi : Injective Q := H.injective_flow
  -- the collar misses the closed set
  obtain ⟨δ, hδ, hδC⟩ : ∃ δ > 0, ∀ y t, |t| < δ → Q (y, t) ∉ C := by
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y ∈ (univ : Set N), Q (y, t) ∉ C := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
      have hswap : Continuous fun z : ℝ × N => Q (z.2, z.1) :=
        hQ.contMDiff.continuous.comp continuous_swap
      refine (hswap.tendsto (0, y)).eventually (hC.isOpen_compl.mem_nhds fun hy => hCb _ hy ?_)
      show b (φ 0 (j y)) = 0
      rw [H.isFlow.map_zero, H.apply_eq]
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    exact ⟨δ, hδ, fun y t ht => hball (by rwa [Real.dist_0_eq_abs]) y (mem_univ y)⟩
  -- the cut-off in the time
  set β : ℝ → ℝ := fun t => Real.smoothTransition (2 - (4 * t / δ) ^ 2)
  have hβ : ContDiff ℝ ∞ β := Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (((contDiff_const.mul contDiff_id).div_const _).pow 2))
  have hβone : ∀ t, |t| < δ / 4 → β t = 1 := fun t ht => by
    refine Real.smoothTransition.one_of_one_le ?_
    have : |4 * t / δ| ≤ 1 := by
      rw [abs_div, abs_of_pos hδ, div_le_one hδ, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    nlinarith [sq_abs (4 * t / δ), abs_nonneg (4 * t / δ)]
  have hβzero : ∀ t, δ / 2 < |t| → β t = 0 := fun t ht => by
    refine Real.smoothTransition.zero_of_nonpos ?_
    have : 2 < |4 * t / δ| := by
      rw [abs_div, abs_of_pos hδ, lt_div_iff₀ hδ, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    nlinarith [sq_abs (4 * t / δ)]
  -- the collar
  set B : Set M := Q '' (univ ×ˢ Icc (-(δ / 2)) (δ / 2))
  have hBc : IsClosed B :=
    ((isCompact_univ.prod isCompact_Icc).image hQ.contMDiff.continuous).isClosed
  have hBC : ∀ x ∈ C, x ∉ B := by
    rintro _ hx ⟨⟨y, t⟩, ⟨-, ht⟩, rfl⟩
    exact hδC y t (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]) hx
  let mk : (ℝ → N → N) → M → M := fun G => extend Q (fun p => Q (G (β p.2) p.1, p.2)) id
  have hmk : ∀ G p, mk G (Q p) = Q (G (β p.2) p.1, p.2) := fun G p => hQi.extend_apply _ _ p
  have hmkout : ∀ G, (∀ y, G 0 y = y) → ∀ x ∉ B, mk G x = x := fun G hG0 x hx => by
    by_cases hr : x ∈ range Q
    · obtain ⟨⟨y, t⟩, rfl⟩ := hr
      have ht : δ / 2 < |t| := by
        by_contra! hle
        exact hx ⟨(y, t), ⟨mem_univ _, abs_le.1 hle⟩, rfl⟩
      rw [hmk, hβzero t ht, hG0]
    · exact extend_apply' _ _ _ fun ⟨p, hp⟩ => hr ⟨p, hp⟩
  have hsmooth : ∀ G : ℝ → N → N, (∀ y, G 0 y = y) →
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × N => G q.1 q.2) →
      ContMDiff (𝓡 4) (𝓡 4) ∞ (mk G) := fun G hG0 hG x => by
    by_cases hx : x ∈ B
    · obtain ⟨p, -, rfl⟩ := hx
      have : Nonempty (N × ℝ) := ⟨p⟩
      have hinv : ContMDiffAt (𝓡 4) ((𝓡 3).prod 𝓘(ℝ)) ∞ (invFun Q) (Q p) :=
        (hQ p).localInverse_contMDiffAt.congr_of_eventuallyEq <| by
          filter_upwards [(hQ p).localInverse_eventuallyEq_right] with z hz
          exact hQi ((invFun_eq (f := Q) (b := z) ⟨_, hz⟩).trans hz.symm)
      have hg : ContMDiff ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞ fun p : N × ℝ =>
          Q (G (β p.2) p.1, p.2) :=
        hQ.contMDiff.comp ((hG.comp ((hβ.contMDiff.comp contMDiff_snd).prodMk
          contMDiff_fst)).prodMk contMDiff_snd)
      refine (hg.contMDiffAt.comp (Q p) hinv).congr_of_eventuallyEq ?_
      filter_upwards [hQ.isOpen_range.mem_nhds (mem_range_self p)] with z ⟨q, hq⟩
      rw [← hq, hmk, comp_apply, leftInverse_invFun hQi]
    · exact contMDiffAt_id.congr_of_eventuallyEq
        (eventually_of_mem (hBc.isOpen_compl.mem_nhds hx) fun z hz => hmkout G hG0 z hz)
  have hinv : ∀ G G' : ℝ → N → N, (∀ s y, G' s (G s y) = y) → ∀ x, mk G' (mk G x) = x :=
    fun G G' hGG x => by
      by_cases hr : x ∈ range Q
      · obtain ⟨p, rfl⟩ := hr
        rw [hmk, hmk]
        simp only [hGG, Prod.mk.eta]
      · have : mk G x = x := extend_apply' _ _ _ fun ⟨p, hp⟩ => hr ⟨p, hp⟩
        rw [this]
        exact extend_apply' _ _ _ fun ⟨p, hp⟩ => hr ⟨p, hp⟩
  have hΦ0' : ∀ y, (Φ 0).symm y = y := fun y => by
    conv_lhs => rw [← hΦ0 y]
    exact (Φ 0).symm_apply_apply y
  let K : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M :=
    { toFun := mk fun s => Φ s
      invFun := mk fun s => (Φ s).symm
      left_inv := hinv _ _ fun s y => (Φ s).symm_apply_apply y
      right_inv := hinv _ _ fun s y => (Φ s).apply_symm_apply y
      contMDiff_toFun := hsmooth (fun s => Φ s) hΦ0 hΦ
      contMDiff_invFun := hsmooth (fun s => (Φ s).symm) hΦ0' hΦ' }
  refine ⟨K, fun x => ?_, ⟨δ / 4, by positivity, fun y t ht => ?_⟩, fun x hx =>
    eventually_of_mem (hBc.isOpen_compl.mem_nhds (hBC x hx)) fun z hz =>
      hmkout (fun s => Φ s) hΦ0 z hz⟩
  · show (b (mk (fun s => Φ s) x) ≤ 0 ↔ _) ∧ (b (mk (fun s => Φ s) x) = 0 ↔ _)
    by_cases hr : x ∈ range Q
    · obtain ⟨⟨y, t⟩, rfl⟩ := hr
      rw [hmk (fun s => Φ s) (y, t)]
      exact ⟨(H.apply_flow_nonpos_iff _ t).1.trans (H.apply_flow_nonpos_iff _ t).1.symm,
        (H.apply_flow_nonpos_iff _ t).2.trans (H.apply_flow_nonpos_iff _ t).2.symm⟩
    · rw [show mk (fun s => Φ s) x = x from extend_apply' _ _ _ fun ⟨p, hp⟩ => hr ⟨p, hp⟩]
      exact ⟨Iff.rfl, Iff.rfl⟩
  · show mk (fun s => Φ s) (Q (y, t)) = _
    rw [hmk (fun s => Φ s) (y, t), hβone t ht]

end Collar

variable [CompactSpace M] {M' : Type*} [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M'] {φ' : ℝ → M' → M'} {b' : M' → ℝ} {F : M → M'}

/-- **A product map twisted by an isotopy of tubes in the level.** -/
theorem IsProductMap.exists_carried (hφ : IsFlowOf φ X) (hb : IsFlowCut X b)
    (hF : IsProductMap φ b φ' b' F) {C : Set M} (hC : IsClosed C) (hCb : ∀ x ∈ C, b x < 0)
    {m : ℕ} {T T' : Fin m → ℝ × ℂ → M} (hT : AreIsotopicTubes {x | b x = 0} T T') :
    ∃ F', IsProductMap φ b φ' b' F' ∧ (∀ x ∈ C, F' =ᶠ[𝓝 x] F) ∧
      ∀ i s w, ‖w‖ ≤ 1 → F' (T i (s, w)) = F (T' i (s, w)) := by
  -- the level as a three-manifold
  have hZ : IsRegularZeroSet (𝓡 4) 3 (levelFun b 0) :=
    isRegularZeroSet_levelFun hb.contMDiff fun x hx h0 =>
      (hb.pos x hx).ne' (DFunLike.congr_fun h0 (X x))
  let _ := hZ.chartedSpace
  have := hZ.isManifold
  have : CompactSpace (zeroSet (levelFun b 0)) :=
    isCompact_iff_compactSpace.1 hZ.isClosed.isCompact
  have hlev : b ⁻¹' {0} = {x | b x = 0} := rfl
  have H : IsCutParam X φ b (Subtype.val : zeroSet (levelFun b 0) → M) :=
    ⟨hφ, hb, hZ.contMDiff_val, Subtype.val_injective, injective_mfderiv_val hZ,
      by ext x; simp [mem_zeroSet_levelFun]⟩
  obtain ⟨Hf, hHs, hHt, rfl, rfl⟩ := hT
  have hcores : tubeCores (fun i : Fin 0 => (i.elim0 : ℝ × ℂ → M)) = ∅ := by
    simp [tubeCores]
  obtain ⟨-, G, -, -, hG, hGt, -, -, hG0, hG1⟩ := exists_levelTubes hZ
    (K := fun i : Fin 0 => i.elim0) (T := Hf 0) (T' := Hf 1)
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    (by rw [hcores, sdiff_empty, hlev]; exact hHt 0)
    (by rw [hcores, sdiff_empty, hlev]; exact hHt 1) ⟨Hf, hHs, hHt, rfl, rfl⟩
  obtain ⟨Φ, hΦ, hΦ', hΦ0, hΦt⟩ := exists_isotopy_tubes hG hGt
  obtain ⟨K, hKb, ⟨ε₁, hε₁, hKflow⟩, hKC⟩ :=
    H.exists_collarTwist Φ hΦ hΦ' hΦ0 hC fun x hx => (hCb x hx).ne
  have hKlevel : ∀ z : zeroSet (levelFun b 0), K z = (Φ 1 z : M) := fun z => by
    have h := hKflow z 0 (by rwa [abs_zero])
    rwa [hφ.map_zero, hφ.map_zero] at h
  have himage : ∀ P : M → Prop, (∀ x, P (K x) ↔ P x) → K '' {x | P x} = {x | P x} := fun P hP => by
    ext x
    exact ⟨by rintro ⟨z, hz, rfl⟩; exact (hP z).2 hz,
      fun hx => ⟨K.symm x, (hP _).1 (by rwa [K.apply_symm_apply]), K.apply_symm_apply x⟩⟩
  obtain ⟨ε, hε, hflow⟩ := hF.exists_flow
  refine ⟨F ∘ K, ⟨fun x hx => (K.isLocalDiffeomorph x).comp (K := 𝓡 4) (P := M')
      (hF.isLocalDiffeomorphAt _ ((hKb x).1.2 hx)),
    hF.injOn.comp K.injective.injOn fun x hx => (hKb x).1.2 hx, ?_, ?_,
    ⟨min ε ε₁, lt_min hε hε₁, fun x t hx ht => ?_⟩⟩, fun x hx => (hKC x hx).mono fun z hz => ?_,
    fun i s w hw => ?_⟩
  · rw [image_comp, himage _ fun x => (hKb x).1, hF.image_lower]
  · rw [image_comp, himage _ fun x => (hKb x).2, hF.image_level]
  · lift x to zeroSet (levelFun b 0) using mem_zeroSet_levelFun.2 hx
    rw [comp_apply, comp_apply, hKflow _ t (ht.trans_le (min_le_right _ _)), hKlevel]
    exact hflow _ t (H.apply_eq (Φ 1 x)) (ht.trans_le (min_le_left _ _))
  · rw [comp_apply, hz]
    rfl
  · have e₀ : (G 0 i (s, w) : M) = Hf 0 i (s, w) := congrFun (congrFun hG0 i) (s, w)
    have e₁ : (G 1 i (s, w) : M) = Hf 1 i (s, w) := congrFun (congrFun hG1 i) (s, w)
    rw [comp_apply, ← e₀, hKlevel, hΦt i s w hw, e₁]

end HandleCalculus

end

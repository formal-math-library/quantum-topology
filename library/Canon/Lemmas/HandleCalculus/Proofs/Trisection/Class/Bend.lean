/-
Bends of sides are stabilisations.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.GoodSide
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.LocalModels.CollarBox
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.LocalModels.Relabel
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.LocalModels.ShiftedLevel
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.LocalModels.SideFunction

/-!
# Bends

Seen from a shifted level, built pieces are near a bend off the orbits to zeros of index two those
of linear model walls, and bending the side puts the model walls of a bend in their place.  So
bends give stably equivalent pieces.

## Main results

* `HandleCalculus.Trisect.bendsAreStable`: bends off a domain give stably equivalent pieces.
-/

noncomputable section

open Set Filter Function Metric Canon Canon.BirthModel HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

/-- The bend lives well inside the box. -/
theorem norm_pairs_lt_of_bendDefect {x : EuclideanSpace ℝ (Fin 4)} (hx : bendDefect x ≠ 0) :
    ‖frontPair x‖ < 46 ∧ ‖backPair x‖ < 50000 := by
  refine ⟨?_, ?_⟩
  · by_contra! hc
    refine hx ?_
    rw [bendDefect, bendBump, height_zero_eq_flat _ _ ?_, flat_bendPoint, sub_self, zero_mul]
    have h2 : 46 ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 := by rw [← norm_frontPair_sq]; gcongr
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [bendPoint]
    nlinarith [sq_nonneg (cubicRoot (x 2 - (x 0 ^ 2 + -x 1 ^ 2)))]
  · have h2 : |x 2| ≤ 40000 := not_lt.1 fun h => hx (bendDefect_eq_zero (.inr (.inr (.inl h))))
    have h3 : |x 3| < 2 := not_le.1 fun h => hx (bendDefect_eq_zero (.inr (.inr (.inr h))))
    refine (pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 ?_
    rw [norm_backPair_sq]
    nlinarith [sq_abs (x 2), sq_abs (x 3), abs_nonneg (x 2), abs_nonneg (x 3)]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [T2Space M]
    [CompactSpace M] in
/-- In coordinates in which the level and the side are linear and the top is not rounded, the
shifted pieces are those of model walls. -/
theorem preimage_shifted_piece {Φ : EuclideanSpace ℝ (Fin 4) → M} {h w v : M → ℝ} {δ η m : ℝ}
    (hδ : 0 < δ) (hm : 0 < m) (hη : 0 < η) {E : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hw : ∀ x, ∃ t, 0 < t ∧ h (Φ x) = -(t * x 3) / m ∧ w (Φ x) = t * (x 2 + E x) ∧
      h (Φ x) + δ * w (Φ x) ≤ v (Φ x) - η / 16) (c : Fin 3) :
    Φ ⁻¹' (((Corner.mk h w v).shifted δ).walls δ η).piece (c + 1) =
      (modelWalls (δ * m)⁻¹ E).piece c := by
  ext x
  obtain ⟨t, ht, hhx, hwx, hv⟩ := hw x
  obtain ⟨e1, e2, e3⟩ := Corner.walls_shifted (Corner.mk h w v) δ η
  have htop := roundMin_eq_left hη hv
  set W := modelWalls (δ * m)⁻¹ E
  have hd : δ * m ≠ 0 := (mul_pos hδ hm).ne'
  have k1 : h (Φ x) = -(δ * t / 2) * W.top x := by
    rw [hhx]; simp [W, modelWalls, pairWalls]; field_simp
  have k2 : h (Φ x) - δ * w (Φ x) = -(δ * t) * W.left x := by
    rw [hhx, hwx]; simp [W, modelWalls, pairWalls]; field_simp; ring
  have k3 : h (Φ x) + δ * w (Φ x) = δ * t * W.right x := by
    rw [hhx, hwx]; simp [W, modelWalls, pairWalls]; field_simp; ring
  have hp : 0 < δ * t := mul_pos hδ ht
  have hp' : 0 < δ * t / 2 := half_pos hp
  have P : ∀ {k a : ℝ}, 0 < k → (-k * a ≤ 0 ↔ 0 ≤ a) ∧ (0 ≤ -k * a ↔ a ≤ 0) ∧
      (k * a ≤ 0 ↔ a ≤ 0) ∧ (0 ≤ k * a ↔ 0 ≤ a) := fun hk => by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> intro <;> nlinarith
  have hl : (((Corner.mk h w v).shifted δ).walls δ η).left (Φ x) = -(δ * t / 2) * W.top x :=
    (congrFun e1 _).trans k1
  have hr : (((Corner.mk h w v).shifted δ).walls δ η).right (Φ x) = -(δ * t) * W.left x :=
    (congrFun e2 _).trans k2
  have ht' : (((Corner.mk h w v).shifted δ).walls δ η).top (Φ x) = δ * t * W.right x :=
    ((congrFun e3 _).trans htop).trans k3
  fin_cases c <;> simp only [WallTriple.piece, mem_preimage] <;>
    simp [hl, hr, ht', (P hp).2.2.1, (P hp).2.2.2, (P hp').2.2.1, (P hp').2.2.2, and_comm]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M] [CompactSpace M] in
open scoped Classical in
/-- The change of the function of a bent side. -/
def bendChange {N : ClosedOrientedManifold 3} (ψ : OpenPartialHomeomorph N.carrier Space)
    (q : N.carrier) : ℝ :=
  if q ∈ ψ.source then height 1 (-1) 0 (ψ q) - flat 1 (-1) (ψ q) else 0

/-- A regular function of a side with the bend added cuts out the bent side regularly. -/
theorem bent_side {N : ClosedOrientedManifold 3} {U V : Set N.carrier}
    {ψ : OpenPartialHomeomorph N.carrier Space}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N.carrier) (hball : closedBall 0 128 ⊆ ψ.target)
    (hUV : ∀ x ∈ ψ.source, (x ∈ U ↔ flat 1 (-1) (ψ x) < 0) ∧ (x ∈ V ↔ height 1 (-1) 0 (ψ x) < 0))
    (hout : ∀ x ∉ ψ.source, x ∈ V ↔ x ∈ U) {k : N.carrier → ℝ}
    (hk : ∀ q, k q = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k q ≠ 0) (hkU : {q | k q < 0} = U)
    (hkval : ∀ y ∈ closedBall (0 : Space) 128, k (ψ.symm y) = flat 1 (-1) y)
    {k' : N.carrier → ℝ} (hk's : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k')
    (hk' : ∀ q, k' q = k q + bendChange ψ q) :
    (∀ q, k' q = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k' q ≠ 0) ∧ ∀ q, k' q < 0 ↔ q ∈ V := by
  set K : Set N.carrier := ψ.symm '' closedBall 0 50
  have hsub : closedBall (0 : Space) 50 ⊆ ψ.target :=
    (closedBall_subset_closedBall (by norm_num)).trans hball
  have hK : IsClosed K :=
    ((isCompact_closedBall 0 50).image_of_continuousOn (ψ.continuousOn_symm.mono hsub)).isClosed
  have hzero : ∀ q ∉ K, bendChange ψ q = 0 := fun q hq => by
    unfold bendChange
    split_ifs with hs
    · rw [height_zero_eq_flat _ _ ?_, sub_self]
      by_contra! hn
      refine hq ⟨ψ q, mem_closedBall_zero_iff.2 ?_, ψ.left_inv hs⟩
      nlinarith [norm_nonneg (ψ q)]
    · rfl
  have hval : ∀ y : Space, ‖y‖ ≤ 128 → k' (ψ.symm y) = height 1 (-1) 0 y := fun y hy => by
    have hy' : y ∈ ψ.target := hball (mem_closedBall_zero_iff.2 hy)
    rw [hk', hkval y (mem_closedBall_zero_iff.2 hy), bendChange, if_pos (ψ.map_target hy'),
      ψ.right_inv hy']
    ring
  refine ⟨fun q hq => ?_, fun q => ?_⟩
  · by_cases hqK : q ∈ K
    swap
    · have he : k' =ᶠ[𝓝 q] k := by
        filter_upwards [hK.isOpen_compl.mem_nhds hqK] with z hz
        rw [hk', hzero z hz, add_zero]
      rw [he.mfderiv_eq]
      exact hk q (by rw [← he.self_of_nhds]; exact hq)
    obtain ⟨y, hy, rfl⟩ := hqK
    rw [mem_closedBall_zero_iff] at hy
    intro he
    have hev : k' ∘ ψ.symm =ᶠ[𝓝 y] height 1 (-1) 0 := by
      filter_upwards [(continuous_norm.tendsto y).eventually
        (eventually_le_nhds (show ‖y‖ < 128 by linarith))] with z hz
      exact hval z hz
    refine Bridge.Stable.fderiv_height_ne_zero (p := y) ?_ ?_
    · rw [← hval y (by linarith)]; exact hq
    · have h1 := mfderiv_comp (g := k') y (hk's.mdifferentiableAt (by simp))
        (((contMDiffOn_symm_of_mem_maximalAtlas hψ).contMDiffAt
          (ψ.open_target.mem_nhds (hsub (mem_closedBall_zero_iff.2 hy)))).mdifferentiableAt
            (by simp))
      rw [he, mfderiv_eq_fderiv, hev.fderiv_eq] at h1
      exact h1.trans (ContinuousLinearMap.zero_comp _)
  · have hkmem : k q < 0 ↔ q ∈ U := Set.ext_iff.1 hkU q
    by_cases hq : q ∈ ψ.source
    swap
    · rw [hk', bendChange, if_neg hq, add_zero, hkmem, hout q hq]
    obtain ⟨hU', hV'⟩ := hUV q hq
    rw [hV']
    by_cases hqK : q ∈ K
    · obtain ⟨y, hy, rfl⟩ := hqK
      rw [hval y ((mem_closedBall_zero_iff.1 hy).trans (by norm_num)), ψ.right_inv (hsub hy)]
    · have h0 := hzero q hqK
      rw [hk', h0, add_zero, hkmem, hU']
      rw [bendChange, if_pos hq, sub_eq_zero] at h0
      rw [h0]

/-- **Bends are stable.**  Bends of a regular side off a set holding the orbits to zeros of index
two give stably equivalent built pieces. -/
theorem bendsAreStable (o : Manifold.Orientation (𝓡 4) M) : BendsAreStable o := by
  intro X φ A N κ D U V hN hA hκ hK hDU hDV hU _ hb
  obtain ⟨ψ, hψ, hdisj, hball, hUV, hout⟩ := hb
  have hflow := hA.flow ()
  have hφ := hflow.isFlow
  set h := A.level
  have hh : IsFlowCut X h := hA.cut_level.isFlowCut ()
  set r : M → N.carrier := fun p => invFun κ (crossPoint φ h p) with hrdef
  have hfix : ∀ {p : M}, h p = 0 → crossPoint φ h p = p := fun {p} hp =>
    (crossPoint_eq_of_flow_eq hh hφ (hφ.map_zero p) hp).2
  have hκr : ∀ q, r (κ q) = q := fun q => by
    rw [hrdef]
    simp only [hfix (hκ.apply_eq_zero q), hκ.invFun_apply]
  -- the side and its extension along the orbits
  obtain ⟨k, hk, hkreg, hkU, hkval⟩ := exists_side_fun hU hψ (fun q hq => (hUV q hq).1)
    (isCompact_closedBall 0 128) hball
  obtain ⟨C, ε, hC, hCc, hlevC, hε, hbox⟩ := exists_collarBox hflow hh hκ hψ hball
  obtain ⟨ν₀, hν₀s, hν₀⟩ := hκ.exists_extension hh hφ (u := fun _ => k) (hk.comp contMDiff_snd)
  obtain ⟨ν, hν, hνe⟩ := exists_invariant_extension hh hφ hC hCc (u := ν₀ 0)
    (hν₀s.comp (contMDiff_const.prodMk contMDiff_id))
  have hνC : ∀ p ∈ C, ν p = k (r p) := fun p hp => by
    rw [(hνe p hp).self_of_nhds, ← hν₀ 0 (r p), hrdef]
    simp only [hκ.apply_invFun (apply_crossPoint (hCc hp))]
  have hνκ : ∀ q, ν (κ q) = k q := fun q => by
    rw [hνC _ (hlevC (hκ.apply_eq_zero q)), hκr]
  -- the upper cut above the box and above the side
  set K₀ : Set N.carrier := ψ.symm '' closedBall 0 128
  have hK₀ : IsCompact K₀ :=
    (isCompact_closedBall 0 128).image_of_continuousOn (ψ.continuousOn_symm.mono hball)
  have hK₀D : ∀ q ∈ K₀, q ∉ D := by
    rintro _ ⟨y, hy, rfl⟩
    exact disjoint_left.1 hdisj (ψ.map_target (hball hy))
  set Cb : Set M := C ∩ r ⁻¹' K₀
  have hrc : ContinuousOn r C := fun p hp =>
    ((hκ.contMDiffOn_invFun hh (fun z hz => (contMDiffAt_crossPoint hh hφ hz).contMDiffWithinAt)
      fun z hz => apply_crossPoint hz).continuousOn p (hCc hp)).mono hCc
  have hCb : IsCompact Cb :=
    hC.of_isClosed_subset (hrc.preimage_isClosed_of_isClosed hC.isClosed hK₀.isClosed)
      inter_subset_left
  set S : Set M := Cb ∪ {p | h p = 0 ∧ 0 ≤ ν p}
  have hS : IsCompact S := hCb.union ((isClosed_eq hh.contMDiff.continuous continuous_const).inter
    (isClosed_le continuous_const hν.continuous)).isCompact
  have hSD : ∀ p ∈ S, p ∈ IsFlowCut.crossed φ h ∧ r p ∉ D := by
    rintro p (⟨hp, hp'⟩ | ⟨hp, hp'⟩)
    · exact ⟨hCc hp, hK₀D _ hp'⟩
    · refine ⟨hCc (hlevC hp), fun hD => hp'.not_gt ?_⟩
      rw [hνC p (hlevC hp)]
      exact Set.ext_iff.1 hkU _ |>.2 (hDU hD)
  have hpos : ∀ p ∈ S, ∀ b, X b = 0 → Tendsto (fun t => φ t p) atTop (𝓝 b) → 0 < A.upper b := by
    intro p hp b hb0 htb
    obtain ⟨hpc, hpD⟩ := hSD p hp
    obtain ⟨i, hi⟩ := hflow.isLinearZero b hb0
    set q := crossPoint φ h p
    have hq : h q = 0 := apply_crossPoint hpc
    have htq : Tendsto (fun t => φ t q) atTop (𝓝 b) := by
      have e : (fun t => φ t q) = (fun t => φ t p) ∘ fun t => t + -IsFlowCut.crossTime φ h p :=
        funext fun t => (hφ.map_add t _ p).symm
      rw [e]
      exact htb.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
    have hbpos : 0 < h b := hflow.pos_of_tendsto hh hq.ge hb0 htq
    have h2 : i ≠ 2 := fun e => hpD (hK _ (by
      show κ (r p) ∈ twoSet X φ h
      have e' : κ (r p) = q := hκ.apply_invFun hq
      rw [e']
      exact ⟨hq, b, e ▸ hi, htq⟩))
    refine ((hA.cut_top.isFlowCut ()).ne_zero_of_field_eq_zero hb0).lt_or_gt.resolve_left
      fun hlt => hbpos.not_gt ((hA.level_neg_iff () b i hi).2 ?_)
    have := (hA.top_neg_iff () b i hi).1 hlt
    omega
  obtain ⟨s, hs⟩ := hflow.exists_forall_pos (hA.cut_top.isFlowCut ()) hS hpos
  set v : M → ℝ := fun p => A.upper (φ s p)
  have hv : ∀ p ∈ S, 0 < v p := fun p hp => hs s le_rfl p hp
  have hvc : IsFlowCut X v := (hA.cut_top.isFlowCut ()).comp_flow hφ s
  obtain ⟨c, hc, hcb⟩ := hCb.exists_forall_le' (a := 0) hvc.contMDiff.continuous.continuousOn
    fun p hp => hv p (.inl hp)
  -- the box
  set m : ℝ := max (100000 / ε) (300000 / c)
  have hm : 0 < m := lt_max_of_lt_left (by positivity)
  obtain ⟨Φ, hΦe, hΦd, hΦ⟩ := hbox m hm
    (by rw [← div_le_iff₀ hε]; exact le_max_left _ _)
  have hΦi : Injective Φ := hΦe.injective
  have hΦC : ∀ x, Φ x ∈ Cb := fun x => ⟨(hΦ x).1, by
    show r (Φ x) ∈ K₀
    rw [hrdef]
    simp only [(hΦ x).2.2]
    exact mem_image_of_mem _ (bendPoint_mem_closedBall (boxShrink_mem x).1 (boxShrink_mem x).2)⟩
  have hνΦ : ∀ x, ν (Φ x) = boxShrink x 2 := fun x => by
    rw [hνC _ (hΦ x).1, hrdef]
    simp only [(hΦ x).2.2]
    rw [hkval _ (bendPoint_mem_closedBall (boxShrink_mem x).1 (boxShrink_mem x).2), flat_bendPoint]
  have hsupp : HasCompactSupport bendDefect :=
    HasCompactSupport.intro (isCompact_closedBall 0 50000) fun x hx =>
      bendDefect_eq_zero_of_lt (by simpa using hx)
  set f : M → ℝ := extend Φ bendDefect fun _ => 0
  have hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f :=
    contMDiff_extend_zero hΦd hΦi contDiff_bendDefect hsupp
  have hfΦ : ∀ x, f (Φ x) = bendDefect x := fun x => hΦi.extend_apply _ _ _
  have hfout : ∀ p, p ∉ range Φ → f p = 0 := fun p hp => extend_apply' _ _ _ fun ⟨x, e⟩ => hp ⟨x, e⟩
  set μ : M → ℝ := fun p => ν p + f p
  have hμ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ μ := hν.add hf
  -- the bent function on the level
  have hslice : ∀ y : Space, ‖frontPair (slicePoint y)‖ < 46 → ‖backPair (slicePoint y)‖ < 50000 →
      y ∈ ψ.target ∧ κ (ψ.symm y) = Φ (slicePoint y) := fun y h1 h2 => by
    have hy := bendPoint_mem_closedBall (x := slicePoint y) (h1.trans (by norm_num))
      (h2.trans (by norm_num))
    rw [bendPoint_slicePoint] at hy
    obtain ⟨hxC, hx1, hx2⟩ := hΦ (slicePoint y)
    rw [boxShrink_eq h1.le h2.le] at hx1 hx2
    have h0 : h (Φ (slicePoint y)) = 0 := by rw [hx1]; simp [slicePoint]
    rw [hfix h0, bendPoint_slicePoint] at hx2
    exact ⟨hball hy, by rw [← hx2, hκ.apply_invFun h0]⟩
  have hfκ : ∀ q, f (κ q) ≠ 0 → ∃ y, ‖frontPair (slicePoint y)‖ < 46 ∧
      ‖backPair (slicePoint y)‖ < 50000 ∧ q = ψ.symm y := fun q hq => by
    obtain ⟨x, hx⟩ : κ q ∈ range Φ := not_not.1 fun hn => hq (hfout _ hn)
    rw [← hx, hfΦ] at hq
    obtain ⟨h1, h2⟩ := norm_pairs_lt_of_bendDefect hq
    obtain ⟨-, hx1, hx2⟩ := hΦ x
    rw [boxShrink_eq h1.le h2.le] at hx1 hx2
    rw [hx, hκ.apply_eq_zero] at hx1
    have hx3 : x 3 = 0 := by simpa [hm.ne'] using hx1.symm
    rw [hx] at hx2
    refine ⟨bendPoint x, by rwa [slicePoint_bendPoint hx3], by rwa [slicePoint_bendPoint hx3], ?_⟩
    rw [← hx2, hfix (hκ.apply_eq_zero q), hκ.invFun_apply]
  have hfκ' : ∀ q, f (κ q) = bendChange ψ q := fun q => by
    have key : ∀ y, ‖frontPair (slicePoint y)‖ < 46 → ‖backPair (slicePoint y)‖ < 50000 →
        f (κ (ψ.symm y)) = bendChange ψ (ψ.symm y) := fun y h1 h2 => by
      obtain ⟨hy, e⟩ := hslice y h1 h2
      rw [e, hfΦ, bendDefect_eq_bendBump (by simp [slicePoint]), bendBump, bendPoint_slicePoint,
        bendChange, if_pos (ψ.map_target hy), ψ.right_inv hy]
      simp [slicePoint]
    by_cases h0 : f (κ q) = 0
    · by_contra hne
      rw [h0] at hne
      by_cases hq : q ∈ ψ.source
      · have hd : bendDefect (slicePoint (ψ q)) ≠ 0 := by
          rw [bendChange, if_pos hq] at hne
          rw [bendDefect_eq_bendBump (by simp [slicePoint]), bendBump, bendPoint_slicePoint]
          simpa [slicePoint] using Ne.symm hne
        obtain ⟨h1, h2⟩ := norm_pairs_lt_of_bendDefect hd
        have := key (ψ q) h1 h2
        rw [ψ.left_inv hq] at this
        exact hne (h0.symm.trans this)
      · exact hne (by rw [bendChange, if_neg hq])
    · obtain ⟨y, h1, h2, rfl⟩ := hfκ q h0
      exact key y h1 h2
  set k' : N.carrier → ℝ := fun q => μ (κ q)
  obtain ⟨hk'reg, hk'V⟩ := bent_side hψ hball hUV hout hkreg hkU hkval (k' := k')
    (hμ.comp hκ.contMDiff) fun q => by
      show ν (κ q) + f (κ q) = _
      rw [hνκ, hfκ']
  -- the two corners
  have hcorner : ∀ {w : M → ℝ} {u : N.carrier → ℝ}, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ w →
      (∀ q, w (κ q) = u q) → (∀ q, u q = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u q ≠ 0) →
      (∀ p, h p = 0 → 0 ≤ w p → p ∈ S) → (Corner.mk h w v).IsOf X φ := fun {w u} hw he hreg hwS =>
    { flow := hA.flow
      cut_level := hA.cut_level
      rated_side := isRatedFamily_const hflow.contMDiff_field hw
      cut_top := isCutFamily_const hflow.contMDiff_field hvc
      level_neg_iff := hA.level_neg_iff
      top_neg_iff := fun _ q i hq => by
        show v q < 0 ↔ _
        simp only [v, hφ.eq_self_of_field_eq_zero hflow.contMDiff_field hq.field_eq_zero]
        exact hA.top_neg_iff () q i hq
      indep := fun _ x hx hx0 => hκ.linearIndependent_extension hh hw he hreg hx hx0
      top_pos := fun _ p hp hp' => hv p (hwS p hp hp') }
  have hAU := hcorner hν hνκ hkreg fun p hp hp' => .inr ⟨hp, hp'⟩
  have hAV := hcorner hμ (fun _ => rfl) hk'reg fun p hp hp' => by
    by_cases hpr : p ∈ range Φ
    · obtain ⟨x, rfl⟩ := hpr; exact .inl (hΦC x)
    · exact .inr ⟨hp, by simpa [μ, hfout p hpr] using hp'⟩
  -- the scale and the radius
  obtain ⟨b₀, hb₀, hblock⟩ := exists_bend_block
  obtain ⟨Cd, hCd⟩ := contDiff_bendDefect.continuous.bounded_above_of_compact_support hsupp
  have hCd0 : 0 ≤ Cd := (norm_nonneg _).trans (hCd 0)
  obtain ⟨δ, hUδ, hVδ, hδ⟩ := ((eventually_isCarried_shifted hAU o).and
    ((eventually_isCarried_shifted hAV o).and
      (Ioo_mem_nhdsGT (lt_min (inv_pos.2 (mul_pos hb₀ hm))
        (show (0 : ℝ) < c / (3 * (100000 + Cd)) by positivity))))).exists
  obtain ⟨η, ⟨hbU, hWU, hcU⟩, ⟨hbV, -, hcV⟩, hη⟩ :=
    (hUδ.and (hVδ.and (Ioo_mem_nhdsGT hc))).exists
  set b : ℝ := (δ * m)⁻¹
  have hb : b₀ ≤ b := by
    have h1 := hδ.2.trans_le (min_le_left _ _)
    rw [le_inv_comm₀ hb₀ (mul_pos hδ.1 hm), mul_comm]
    rw [mul_inv, mul_comm] at h1
    calc m * δ ≤ m * (m⁻¹ * b₀⁻¹) := by nlinarith
      _ = b₀⁻¹ := by field_simp
  have hb0 : 0 < b := hb₀.trans_le hb
  obtain ⟨hreg, htri⟩ := hblock b hb
  -- in the box the shifted pieces are those of model walls
  set TU := (((Corner.mk h ν v).shifted δ).walls δ η).piece
  set TV := (((Corner.mk h μ v).shifted δ).walls δ η).piece
  have hmodel : ∀ (E : EuclideanSpace ℝ (Fin 4) → ℝ) (w : M → ℝ),
      (∀ x, ∃ t, 0 < t ∧ boxShrink x 3 = t * x 3 ∧ w (Φ x) = t * (x 2 + E x) ∧
        |w (Φ x)| ≤ 100000 + Cd) →
      ∀ c', Φ ⁻¹' (((Corner.mk h w v).shifted δ).walls δ η).piece (c' + 1) =
        (modelWalls b E).piece c' := fun E w hw => preimage_shifted_piece hδ.1 hm hη.1 fun x => by
    obtain ⟨t, ht, ht3, hwx, hwb⟩ := hw x
    obtain ⟨-, hx, -⟩ := hΦ x
    refine ⟨t, ht, by rw [hx, ht3], hwx, ?_⟩
    have hh3 : |h (Φ x)| ≤ c / 3 := by
      rw [hx, abs_div, abs_neg, abs_of_pos hm, div_le_iff₀ hm]
      have h1 : 300000 ≤ c * m := by
        rw [← div_le_iff₀' hc]; exact le_max_right _ _
      have h2 : |boxShrink x 3| ≤ 100000 := by
        refine abs_le_of_sq_le_sq ?_ (by norm_num)
        have := norm_backPair_sq (boxShrink x)
        nlinarith [norm_nonneg (backPair (boxShrink x)), (boxShrink_mem x).2,
          sq_nonneg (boxShrink x 2)]
      nlinarith
    have hδw : |δ * w (Φ x)| ≤ c / 3 := by
      rw [abs_mul, abs_of_pos hδ.1]
      have h1 := (lt_div_iff₀ (by positivity)).1 (hδ.2.trans_le (min_le_right _ _))
      nlinarith [abs_nonneg (w (Φ x)), hδ.1]
    linarith [le_abs_self (h (Φ x)), le_abs_self (δ * w (Φ x)), hcb _ (hΦC x), hη.1, hη.2]
  have hb2 : ∀ x, |boxShrink x 2| ≤ 100000 := fun x => by
    refine abs_le_of_sq_le_sq ?_ (by norm_num)
    have := norm_backPair_sq (boxShrink x)
    nlinarith [norm_nonneg (backPair (boxShrink x)), (boxShrink_mem x).2,
      sq_nonneg (boxShrink x 3)]
  have hTU : ∀ c', Φ ⁻¹' TU (c' + 1) = (modelWalls b fun _ => 0).piece c' :=
    hmodel (fun _ => 0) ν fun x => by
      obtain ⟨t, ht, ht2, ht3⟩ := exists_boxShrink_factor x
      exact ⟨t, ht, ht3, by rw [hνΦ, ht2]; ring, by rw [hνΦ]; linarith [hb2 x]⟩
  have hTV : ∀ c', Φ ⁻¹' TV (c' + 1) = (modelWalls b bendDefect).piece c' :=
    hmodel bendDefect μ fun x => by
      have hμx : μ (Φ x) = boxShrink x 2 + bendDefect x := by
        show ν (Φ x) + f (Φ x) = _; rw [hνΦ, hfΦ]
      have habs : |μ (Φ x)| ≤ 100000 + Cd := by
        rw [hμx]
        exact (abs_add_le _ _).trans (add_le_add (hb2 x) ((Real.norm_eq_abs _).symm ▸ hCd x))
      rcases eq_or_ne (bendDefect x) 0 with h0 | h0
      · obtain ⟨t, ht, ht2, ht3⟩ := exists_boxShrink_factor x
        exact ⟨t, ht, ht3, by rw [hμx, ht2, h0]; ring, habs⟩
      · obtain ⟨h1, h2⟩ := norm_pairs_lt_of_bendDefect h0
        exact ⟨1, one_pos, by rw [boxShrink_eq h1.le h2.le, one_mul],
          by rw [hμx, boxShrink_eq h1.le h2.le, one_mul], habs⟩
  -- bending is a stabilisation of the relabelled pieces
  have hstab := isStabilisation_localReplace_modelWalls (o := o) hb0 contDiff_bendDefect
    (fun x hx => bendDefect_eq_zero_of_lt hx) bendDefect_reflect hreg htri
    (T := fun c' => TU (c' + 1)) hΦe hΦd hTU
  have hrep : (localReplace (fun c' => TU (c' + 1)) Φ fun c' =>
      (modelWalls b bendDefect).piece c') =
      fun c' => TV (c' + 1) := by
    funext c'
    ext p
    by_cases hp : p ∈ range Φ
    · obtain ⟨x, rfl⟩ := hp
      rw [apply_mem_localReplace_iff hΦi, ← hTV c']
      rfl
    · rw [mem_localReplace_iff_of_notMem hp]
      obtain ⟨a1, a2, a3⟩ := Corner.walls_shifted (Corner.mk h ν v) δ η
      obtain ⟨d1, d2, d3⟩ := Corner.walls_shifted (Corner.mk h μ v) δ η
      have : μ p = ν p := by show ν p + f p = ν p; rw [hfout p hp, add_zero]
      fin_cases c' <;> simp [TU, TV, WallTriple.piece, a1, a2, a3, d1, d2, d3, this]
  rw [hrep] at hstab
  have hshift : IsStabilisation o TU TV := by
    have h3 := hstab.succ.succ
    simpa [show ∀ c' : Fin 3, c' + 1 + 1 + 1 = c' from by decide] using h3
  -- back to built pieces
  obtain ⟨F, hF, hFe⟩ := hcU.symm
  obtain ⟨G, hG, hGe⟩ := hcV
  refine ⟨_, _, ⟨ν, v, hbU, fun q => by rw [hνκ]; exact Set.ext_iff.1 hkU q⟩,
    ⟨μ, v, hbV, hk'V⟩, ?_⟩
  have hst := hshift.image hF
  rw [show (fun c' => F '' TU c') = _ from funext hFe] at hst
  exact ⟨_, _, .single hst, .refl,
      IsCarried.symm (IsCarried.trans ⟨G, hG, hGe⟩ ⟨F, hF, fun _ => rfl⟩)⟩

end HandleCalculus.Trisect

end

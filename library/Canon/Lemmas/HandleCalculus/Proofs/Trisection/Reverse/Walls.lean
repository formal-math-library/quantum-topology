/-
Walls of the reversed flow.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.Side
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Faces.Belt
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Normalise.Built
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Reverse.Pieces

/-!
# Walls turned upside down

For the opposite field the third wall of a wall system, with the opposite sign, has the zeros of
index at most one below it, and the second has those of index at most two.  The first wall is
replaced by its rounded minimum with an upper cut which is positive where the third is not
negative.  The new walls have the pieces in the opposite order.  Built pieces are carried to those
of straight walls rising at the rate one, so that the new walls may be rebuilt from a corner.

## Main results

* `HandleCalculus.Trisect.IsWallSystem.exists_reversed`: the reversed walls.
* `HandleCalculus.Trisect.IsBuilt.exists_straight_walls`: straight walls of rate one.
-/

noncomputable section

open Set Filter Function Canon HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] {X : M → EuclideanSpace ℝ (Fin 4)}
  {φ : ℝ → M → M} {W : WallTriple M}

omit [T2Space M] [CompactSpace M] in
/-- The opposite of a convergent flow converges. -/
theorem IsConvergentFlow.reverse (h : IsConvergentFlow X φ) :
    IsConvergentFlow (fun x => -X x) fun t => φ (-t) where
  contMDiff_field := h.contMDiff_field.neg_section
  isFlow := h.isFlow.reverse
  isLinearZero p hp :=
    let ⟨i, hi⟩ := h.isLinearZero p (neg_eq_zero.1 hp)
    ⟨4 - i, hi.neg⟩
  exists_tendsto_atBot x :=
    let ⟨p, hp, hl⟩ := h.exists_tendsto_atTop x
    ⟨p, neg_eq_zero.2 hp, hl.comp tendsto_neg_atBot_atTop⟩
  exists_tendsto_atTop x :=
    let ⟨p, hp, hl⟩ := h.exists_tendsto_atBot x
    ⟨p, neg_eq_zero.2 hp, hl.comp tendsto_neg_atTop_atBot⟩

/-- **The reversed walls.** -/
theorem IsWallSystem.exists_reversed (h : IsWallSystem X φ W) :
    ∃ u : M → ℝ,
      IsWallSystem (fun x => -X x) (fun t => φ (-t))
        ⟨fun x => -u x, fun x => -W.top x, fun x => -W.right x⟩ ∧
      (WallTriple.mk (fun x => -u x) (fun x => -W.top x) fun x => -W.right x).piece =
        reversedPieces W.piece ∧
      (∀ x, 0 ≤ W.top x → (u x < 0 ↔ W.left x < 0) ∧ (u x = 0 ↔ W.left x = 0) ∧
        (0 < u x ↔ 0 < W.left x)) ∧
      ∀ x ∈ W.surface, ∀ᶠ y in 𝓝 x, u y = W.left y := by
  have hX := h.contMDiff_field
  have hφ := h.isFlow
  set v : M → ℝ := fun x => W.top (φ 1 x)
  have hv : IsFlowCut X v := h.cut_top.comp_flow hφ 1
  obtain ⟨a, ha, hav⟩ := ((isClosed_le continuous_const h.cut_top.contMDiff.continuous).isCompact
    (X := M)).exists_forall_le' hv.contMDiff.continuous.continuousOn (a := 0)
      fun x (hx : 0 ≤ W.top x) => h.cut_top.pos_of_lt hφ (s := 0) (by rwa [hφ.map_zero]) one_pos
  obtain ⟨η, hη, ⟨hη0, hηa⟩⟩ := (((isCutFamily_const (P := Unit) hX h.cut_left).eventually_roundMin
    (isCutFamily_const hX hv) fun _ => hφ).and (Ioo_mem_nhdsGT ha)).exists
  set u : M → ℝ := fun x => roundMin η (W.left x) (v x)
  obtain ⟨hu, huz⟩ : IsFlowCut X u ∧ ∀ x, X x = 0 → (u x < 0 ↔ W.left x < 0 ∨ v x < 0) := hη ()
  have hpos : ∀ {x}, 0 ≤ W.top x → 0 < W.left x → 0 < u x := fun {x} hx hl =>
    roundMin_pos_left hη0 hl (hηa.trans_le (hav x hx))
  have heq : ∀ {x}, 0 ≤ W.top x → W.left x ≤ 0 → u x = W.left x := fun {x} hx hl =>
    roundMin_eq_left hη0 (by linarith [hav x hx])
  have hsign : ∀ x, 0 ≤ W.top x → (u x < 0 ↔ W.left x < 0) ∧ (u x = 0 ↔ W.left x = 0) ∧
      (0 < u x ↔ 0 < W.left x) := fun x hx => by
    rcases le_or_gt (W.left x) 0 with hl | hl
    · rw [heq hx hl]
      exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
    · exact ⟨iff_of_false (hpos hx hl).not_gt hl.not_gt,
        iff_of_false (hpos hx hl).ne' hl.ne', iff_of_true (hpos hx hl) hl⟩
  have hle : ∀ x, u x ≤ W.left x := fun x => roundMin_le_left hη0
  have hlow : ∀ {x}, W.right x ≤ 0 → (u x ≤ 0 ↔ W.left x ≤ 0) := fun {x} hx =>
    ⟨fun hu => not_lt.1 fun hl => hu.not_gt (hpos (h.top_pos hl hx).le hl), (hle x).trans⟩
  have hK : ∀ {x}, x ∈ W.surface → 0 ≤ W.top x := fun {x} hx =>
    ((h.isRegular.top_eq_zero_iff hx.1).2 hx.2).ge
  have hnear : ∀ x ∈ W.surface, ∀ᶠ y in 𝓝 x, u y = W.left y := fun x hx => by
    filter_upwards [((h.cut_left.contMDiff.continuous.sub hv.contMDiff.continuous).tendsto
      x).eventually (eventually_lt_nhds (b := -(η / 16))
        (by simp only [Pi.sub_apply]; linarith [hx.1, hav x (hK hx)]))] with y hy
    exact roundMin_eq_left hη0 (by simp only [Pi.sub_apply] at hy; linarith)
  have hsurf : ∀ {x}, u x = 0 → W.top x = 0 → x ∈ W.surface := fun {x} hux hx =>
    have hl := ((hsign x hx.ge).2.1).1 hux
    ⟨hl, (h.isRegular.top_eq_zero_iff hl).1 hx⟩
  refine ⟨u, ?_, ?_, hsign, hnear⟩
  swap
  · funext k
    fin_cases k <;> ext x
    · show -u x ≤ 0 ∧ -W.top x ≤ 0 ↔ 0 ≤ W.left x ∧ 0 ≤ W.top x
      simp only [Left.neg_nonpos_iff]
      refine and_congr_left fun hx => ?_
      rw [← not_lt, ← not_lt, (hsign x hx).1]
    · show 0 ≤ -W.top x ∧ -W.right x ≤ 0 ↔ 0 ≤ W.right x ∧ W.top x ≤ 0
      simp only [Left.neg_nonpos_iff, Left.nonneg_neg_iff]
      exact and_comm
    · show 0 ≤ -u x ∧ 0 ≤ -W.right x ↔ W.left x ≤ 0 ∧ W.right x ≤ 0
      simp only [Left.nonneg_neg_iff]
      exact and_congr_left hlow
  refine
    { IsConvergentFlow.reverse h.toIsConvergentFlow with
      cut_left := isFlowCut_neg hu
      cut_right := isFlowCut_neg h.cut_top
      cut_top := isFlowCut_neg h.cut_right
      left_neg_iff := fun p i hp => ?_
      right_neg_iff := fun p i hp => ?_
      top_neg_iff := fun p i hp => ?_
      top_pos_of_neg := fun x hx hn => ?_
      top_neg_of_pos := fun x hx hn => ?_
      top_eq_near := fun x hx hy => ?_
      indep_left_right := fun x hx hy => ?_ }
  iterate 3
    · obtain ⟨hi4, hp'⟩ : i ≤ 4 ∧ IsLinearZero X p (4 - i) :=
        ⟨hp.1, by simpa using hp.neg⟩
      have hX0 := hp'.field_eq_zero
      have e1 := h.left_neg_iff p _ hp'
      have e2 := h.right_neg_iff p _ hp'
      have e3 := h.top_neg_iff p _ hp'
      have e4 : v p = W.top p := by simp only [v, hφ.eq_self_of_field_eq_zero hX hX0]
      simp only [Left.neg_neg_iff]
      rw [lt_iff_le_and_ne, and_iff_left, ← not_lt]
      · first
          | rw [huz p hX0, e1, e4, e3]; omega
          | rw [e3]; omega
          | rw [e2]; omega
      · first
          | exact (hu.ne_zero_of_field_eq_zero hX0).symm
          | exact (h.cut_top.ne_zero_of_field_eq_zero hX0).symm
          | exact (h.cut_right.ne_zero_of_field_eq_zero hX0).symm
  · have hux : u x = 0 := neg_eq_zero.1 hx
    have htop : 0 < W.top x := neg_lt_zero.1 hn
    have hl := ((hsign x htop.le).2.1).1 hux
    refine neg_pos.2 (lt_of_not_ge fun hr => ?_)
    exact htop.not_ge (h.top_nonpos hl.le hr)
  · have hux : u x = 0 := neg_eq_zero.1 hx
    have htop : W.top x < 0 := neg_pos.1 hn
    refine neg_lt_zero.2 (lt_of_not_ge fun hr => ?_)
    have hl := (hlow hr).1 hux.le
    have hl0 : W.left x = 0 := le_antisymm hl (hux.ge.trans (hle x))
    rcases hr.eq_or_lt with e | e
    · exact htop.ne ((h.isRegular.top_eq_zero_iff hl0).2 e)
    · exact htop.not_gt (h.top_pos_of_neg x hl0 e)
  · have hS := hsurf (neg_eq_zero.1 hx) (neg_eq_zero.1 hy)
    filter_upwards [h.top_eq_near x hS.1 hS.2, hnear x hS] with y hy huy h0
    have := hy (huy ▸ neg_eq_zero.1 h0)
    show -W.right y = - -W.top y
    rw [neg_neg, this]
  · have hS := hsurf (neg_eq_zero.1 hx) (neg_eq_zero.1 hy)
    have eu : differential (𝓡 4) 𝓘(ℝ, ℝ) (fun z => -u z) x =
        -differential (𝓡 4) 𝓘(ℝ, ℝ) W.left x := by
      have e : differential (𝓡 4) 𝓘(ℝ, ℝ) u x = differential (𝓡 4) 𝓘(ℝ, ℝ) W.left x :=
        Filter.EventuallyEq.mfderiv_eq (hnear x hS)
      rw [← e]
      exact mfderiv_neg
    show LinearIndependent ℝ ![differential (𝓡 4) 𝓘(ℝ, ℝ) (fun z => -u z) x,
      differential (𝓡 4) 𝓘(ℝ, ℝ) (fun z => -W.top z) x]
    rw [eu, show differential (𝓡 4) 𝓘(ℝ, ℝ) (fun z => -W.top z) x =
      -differential (𝓡 4) 𝓘(ℝ, ℝ) W.top x from mfderiv_neg, LinearIndependent.pair_iff]
    obtain ⟨-, w, -, -, hw, hw1⟩ :=
      exists_dual_of_linearIndependent_pair (h.indep_left_right x hS.1 hS.2)
    have ht := differential_add_eq_zero_of_eq_neg h.cut_left.contMDiff h.cut_right.contMDiff
      h.cut_top.contMDiff (h.top_eq_near x hS.1 hS.2) hS.1 (h.cut_left.pos x hS.1).ne' hw
    intro s t hst
    have ht0 : t = 0 := by
      have := DFunLike.congr_fun hst w
      simp only [add_apply, smul_apply, neg_apply, smul_eq_mul, zero_apply, hw] at this
      nlinarith
    subst ht0
    have := DFunLike.congr_fun hst (X x)
    simp only [add_apply, smul_apply, neg_apply, smul_eq_mul, zero_apply, zero_mul, mul_neg,
      neg_zero, add_zero, neg_eq_zero] at this
    exact ⟨(mul_eq_zero.1 this).resolve_right (h.cut_left.pos x hS.1).ne', rfl⟩

/-- **Straight walls of rate one**: built pieces are carried to the pieces of straight walls of rate
one near the surface, with the same level and side. -/
theorem IsBuilt.exists_straight_walls {A : Corner M} {T : Fin 3 → Set M} (hT : IsBuilt X φ A T)
    (o : Manifold.Orientation (𝓡 4) M) :
    ∃ W : WallTriple M, IsWallSystem X φ W ∧ W.IsStraight ∧
      (∀ x ∈ W.surface, ∀ᶠ y in 𝓝 x, differential (𝓡 4) 𝓘(ℝ, ℝ) W.right y (X y) = 1 ∧
        differential (𝓡 4) 𝓘(ℝ, ℝ) W.top y (X y) = 1) ∧
      (∀ x, W.right x = 0 ↔ A.level x = 0) ∧
      (∀ x, A.level x = 0 → (W.left x < 0 ↔ A.side x < 0)) ∧ IsCarried o T W.piece := by
  have hA := hT.1
  have hflow := hA.flow ()
  have hφ := hflow.isFlow
  have hh : IsFlowCut X A.level := hA.cut_level.isFlowCut ()
  have hS : IsTimeShift φ A.level fun _ => (0 : ℝ) :=
    ⟨fun _ _ => contMDiffAt_const, fun _ _ _ => rfl⟩
  set h₁ : M → ℝ := timeCut φ A.level (fun _ => 0) 0
  have hsgn := fun y => timeCut_sign_iff (a := A.level) (S := fun _ => (0 : ℝ)) (s := (0 : ℝ)) hh hφ
    rfl (fun y _ => by simp) (fun y _ => Iff.rfl) y
  have hz : ∀ x, h₁ x = 0 ↔ A.level x = 0 := fun x => by
    rw [le_antisymm_iff, le_antisymm_iff, (hsgn x).1, (hsgn x).2]
  have hsm : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h₁ :=
    (hS.contMDiff_timeCut hh hφ).comp (contMDiff_const.prodMk contMDiff_id)
  have hrate : ∀ y ∈ IsFlowCut.crossed φ A.level, |IsFlowCut.crossTime φ A.level y| < 3 / 4 →
      differential (𝓡 4) 𝓘(ℝ, ℝ) h₁ y (X y) = 1 := fun y hy hlt => by
    refine hφ.differential_eq_of_hasDerivAt hsm
      (((hasDerivAt_id (0 : ℝ)).const_add
        (IsFlowCut.crossTime φ A.level y)).congr_of_eventuallyEq ?_)
    filter_upwards [((continuous_abs.comp (continuous_const.add continuous_id)).tendsto' (0 : ℝ) _
      rfl).eventually (eventually_lt_nhds (b := 3 / 4) (by simpa using hlt))] with t ht
    obtain ⟨hyt, e⟩ := hh.crossTime_flow hφ hy t
    simp only [h₁, timeCut_of_mem hyt, zero_mul, add_zero, e]
    exact clampTime_eq_self ht.le
  have hmem : ∀ {x}, A.level x = 0 → x ∈ IsFlowCut.crossed φ A.level := fun hx =>
    ⟨0, by rwa [hφ.map_zero]⟩
  have hτ : ∀ {x}, A.level x = 0 → IsFlowCut.crossTime φ A.level x = 0 := fun hx =>
    hh.crossTime_eq hφ (by rwa [neg_zero, hφ.map_zero])
  have hh₁ : IsFlowCut X h₁ := ⟨hsm, fun x hx => by
    have hx' := (hz x).1 hx
    rw [hrate x (hmem hx') (by rw [hτ hx']; norm_num)]
    exact one_pos⟩
  have hneg : ∀ q i, IsLinearZero X q i → (h₁ q < 0 ↔ i ≤ 1) := fun q i hq => by
    rw [← not_le, (hsgn q).2, not_le]
    exact hA.level_neg_iff () q i hq
  obtain ⟨ν₁, hν₁, hνe⟩ := exists_invariant_extension hh hφ
    ((isClosed_eq hh.contMDiff.continuous continuous_const).isCompact (X := M))
    (fun x hx => hmem hx)
    (hA.rated_side.contMDiff ())
  have hν0 : ∀ x, A.level x = 0 → ν₁ x = A.side x := fun x hx => by
    rw [(hνe x hx).self_of_nhds]
    simp only [crossPoint, hτ hx, neg_zero, hφ.map_zero]
  obtain ⟨v, T₁, hT₁⟩ := exists_isBuilt_of_side hA hh₁ hν₁ hneg (fun x hx hn => by
      have hx' := (hz x).1 hx
      refine linearIndependent_of_invariant hh hh₁ hφ (hA.rated_side.contMDiff ()) hν₁ (hmem hx')
        hx (hνe x hx') (hA.indep () _ (apply_crossPoint (hmem hx')) ?_)
      exact ((hνe x hx').self_of_nhds).symm.trans hn)
    fun y q hy hq ht => by
      rw [hν0 y ((hz y).1 hy)]
      exact hA.side_neg ((hz y).1 hy) hq ht
  have hc₁ := hT.isCarried_of_hasOrbitSide hT₁ (fun x hx => by
    show (ν₁ x < 0 ↔ _) ∧ (ν₁ x = 0 ↔ _)
    rw [(hνe x ((hz x).1 hx)).self_of_nhds]
    exact ⟨Iff.rfl, Iff.rfl⟩) o
  have hB := hT₁.1
  obtain ⟨δ, hδ, hex⟩ := hB.exists_isBuilt
  obtain ⟨η₀, hs, -⟩ := hex δ ⟨hδ, le_rfl⟩
  obtain ⟨a, ha, hav⟩ := (((isClosed_eq hsm.continuous continuous_const).inter
    (isClosed_le continuous_const hν₁.continuous)).isCompact (X := M)).exists_forall_le'
      (hB.cut_top.contMDiff ()).continuous.continuousOn (a := 0)
      fun x hx => hB.top_pos () x hx.1 hx.2
  obtain ⟨η, ⟨hη, hηa⟩, hηs⟩ := Filter.Eventually.exists (f := 𝓝[>] (0 : ℝ))
    (Filter.inter_mem (Ioo_mem_nhdsGT ha) (Ioc_mem_nhdsGT hs.pos))
  have h' : IsWallSystem X φ (builtWalls h₁ ν₁ v δ η) := hs.walls η hηs
  have hc₂ := hT₁.isCarried_self (T' := (builtWalls h₁ ν₁ v δ η).piece)
    ⟨hB, δ, η, ⟨hη, hδ, hs.thin, fun η' h'' => hs.walls η' ⟨h''.1, h''.2.trans hηs.2⟩⟩, rfl⟩ o
  set W : WallTriple M := ⟨fun x => 2 * (h₁ x + δ * ν₁ x), h₁, (builtWalls h₁ ν₁ v δ η).top⟩
  have hleft : ∀ x, differential (𝓡 4) 𝓘(ℝ, ℝ) W.left x =
      (2 : ℝ) • differential (𝓡 4) 𝓘(ℝ, ℝ) (builtWalls h₁ ν₁ v δ η).left x := fun x =>
    (((h'.cut_left.contMDiff x).mdifferentiableAt (by simp)).hasMFDerivAt.const_smul 2).mfderiv
  have hsurf : ∀ x ∈ W.surface, A.level x = 0 ∧ h₁ x = 0 ∧ ν₁ x = 0 := fun x hx => by
    obtain ⟨hxl, hxr⟩ := hx
    have hxl' : 2 * (h₁ x + δ * ν₁ x) = 0 := hxl
    have hxr' : h₁ x = 0 := hxr
    rw [hxr', zero_add] at hxl'
    exact ⟨(hz x).1 hxr', hxr', by simpa [hδ.ne'] using hxl'⟩
  have hnear : ∀ x ∈ W.surface, ∀ᶠ y in 𝓝 x, W.top y = h₁ y + 2 * δ * ν₁ y := fun x hx => by
    obtain ⟨-, hx1, hxn⟩ := hsurf x hx
    filter_upwards [((((hsm.continuous.add (continuous_const.mul hν₁.continuous)).sub
      (hB.cut_top.contMDiff ()).continuous).tendsto x).eventually
        (eventually_lt_nhds (b := -(η / 16)) (by
          simp only [Pi.sub_apply]
          rw [hx1, hxn]
          linarith [hav x ⟨hx1, hxn.ge⟩] :
            ((fun y => h₁ y + 2 * δ * ν₁ y) - v) x < -(η / 16))))] with y hy
    refine roundMin_eq_left hη ?_
    simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply] at hy
    linarith
  refine ⟨W, ?_, ?_, fun x hx => ?_, hz, fun x hx => ?_, hc₁.trans (hc₂.trans ?_)⟩
  · refine
      { h'.toIsConvergentFlow with
        cut_left := ⟨contMDiff_const.mul h'.cut_left.contMDiff, fun x hx => ?_⟩
        cut_right := h'.cut_right
        cut_top := h'.cut_top
        left_neg_iff := fun p i hp => by
          show 2 * _ < 0 ↔ _
          rw [← h'.left_neg_iff p i hp]
          exact smul_neg_iff_of_pos_left (two_pos : (0 : ℝ) < 2)
        right_neg_iff := h'.right_neg_iff
        top_neg_iff := h'.top_neg_iff
        top_pos_of_neg := fun x hx => h'.top_pos_of_neg x (by simpa [W, builtWalls] using hx)
        top_neg_of_pos := fun x hx => h'.top_neg_of_pos x (by simpa [W, builtWalls] using hx)
        top_eq_near := fun x hx hy =>
          (h'.top_eq_near x (by simpa [W, builtWalls] using hx) hy).mono fun y hy' h0 =>
            hy' (by simpa [W, builtWalls] using h0)
        indep_left_right := fun x hx hy => ?_ }
    · rw [hleft, smul_apply, smul_eq_mul]
      exact mul_pos two_pos (h'.cut_left.pos x (by simpa [W, builtWalls] using hx))
    · rw [hleft, LinearIndependent.pair_iff]
      intro s t hst
      obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1
        (h'.indep_left_right x (by simpa [W, builtWalls] using hx) hy) (2 * s) t
        (by rw [← hst]; simp [smul_smul, mul_comm]; rfl)
      exact ⟨by linarith, h2⟩
  · rw [WallTriple.IsStraight, eventually_nhdsSet_iff_forall]
    intro x hx
    filter_upwards [hnear x hx] with y hy
    show 2 * (h₁ y + δ * ν₁ y) = W.top y + h₁ y
    rw [hy]
    ring
  · obtain ⟨hx0, -, -⟩ := hsurf x hx
    have hc := hh.contMDiffAt_crossTime hφ (hmem hx0)
    have hlt : ∀ᶠ y in 𝓝 x, |IsFlowCut.crossTime φ A.level y| < 3 / 4 :=
      hc.2.continuousAt.abs.eventually_lt continuousAt_const (by rw [hτ hx0]; norm_num)
    filter_upwards [hc.1, hlt, (hnear x hx).eventually_nhds, (hνe x hx0).eventually_nhds]
      with y hy hyt hyn hyν
    refine ⟨hrate y hy hyt, ?_⟩
    rw [show differential (𝓡 4) 𝓘(ℝ, ℝ) W.top y = differential (𝓡 4) 𝓘(ℝ, ℝ)
        (fun z => h₁ z + 2 * δ * ν₁ z) y from Filter.EventuallyEq.mfderiv_eq hyn,
      differential_add_const_mul hsm hν₁, add_apply, smul_apply, hrate y hy hyt,
      differential_invariant_apply hh hφ hν₁ hy hyν, smul_zero, add_zero]
  · show 2 * (h₁ x + δ * ν₁ x) < 0 ↔ _
    rw [(hz x).2 hx, zero_add, ← hν0 x hx]
    exact (smul_neg_iff_of_pos_left (two_pos : (0 : ℝ) < 2) (b := δ * ν₁ x)).trans
      (smul_neg_iff_of_pos_left hδ)
  · have e : (builtWalls h₁ ν₁ v δ η).piece = W.piece := by
      funext c
      fin_cases c <;> ext x <;> simp [WallTriple.piece, W, builtWalls, mul_nonpos_iff]
    exact e ▸ IsCarried.refl o _

end HandleCalculus.Trisect

end

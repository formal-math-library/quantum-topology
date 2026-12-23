/-
The values of the faces at blocks of legs.
-/
import Canon.Lemmas.Jacobi.Invariance.BlockWeight
import Canon.Lemmas.Jacobi.Invariance.FaceValue

/-!
# The values of the faces at blocks of legs

The weight of the cyclic order vanishes on a face unless the colliding legs follow one another,
so the value of a face is that of a block of legs, with the screens in the order of the block.
When the block belongs to a component this is the number of the component on the line times the
integral of the rest over its configurations and the last gap.

## Main definitions

* `Jacobi.Invariance.blockFace`, `Jacobi.Invariance.blockTerm`

## Main results

* `Jacobi.Invariance.blockTerm_insertBlock`
* `Jacobi.Invariance.faceValue_blockSet`
* `Jacobi.Invariance.faceValue_eq_zero_of_not_block`

This file contains lemmas and auxiliary definitions only.
-/

open Set MeasureTheory
open scoped Classical

noncomputable section

namespace Jacobi.Invariance

open Diagram
open Convergence (Config)

variable {t s t₁ t₂ m s₂ : ℕ} {Γ : CurveFamily} {u₀ : ℝ}

/-- The legs of a block. -/
def blockLeg (j : Fin s) (hm : m + 2 ≤ s) (i : Fin (m + 2)) : Fin s := Fin.castLE hm i + j

theorem blockEquiv_inl (j : Fin s) (hs : m + 2 + s₂ = s) (i : Fin (m + 2)) :
    blockEquiv j hs (Sum.inl i) = blockLeg j (by omega) i := by
  simp [blockEquiv, blockLeg, finCycle, Fin.castLE, Fin.castAdd, Fin.cast]

theorem blockLeg_zero (j : Fin s) (hm : m + 2 ≤ s) : blockLeg j hm 0 = j := by
  have := NeZero.of_pos j.pos
  show Fin.castLE hm 0 + j = j
  rw [show Fin.castLE hm 0 = (0 : Fin s) from Fin.ext rfl, zero_add]

theorem blockLeg_injective (j : Fin s) (hm : m + 2 ≤ s) :
    Function.Injective (blockLeg j hm) := fun _ _ h =>
  Fin.castLE_injective hm (add_right_cancel h)

theorem blockLeg_sub (j : Fin s) (hm : m + 2 ≤ s) (i : Fin (m + 2)) :
    ((blockLeg j hm i - j : Fin s) : ℕ) = i := by
  have := NeZero.of_pos j.pos
  simp [blockLeg]

/-- The face where vertices and a block of legs run together, anchored at the first leg. -/
def blockFace (A : Finset (Fin t)) (j : Fin s) (hm : m + 2 ≤ s) : Face t s where
  A := blockSet A j (m + 2)
  a := Sum.inr j
  a_mem := by
    have := NeZero.of_pos j.pos
    simp [blockSet]
  two_le := by
    refine le_trans ?_ (Finset.card_le_card (s := ({Sum.inr (blockLeg j hm 0),
      Sum.inr (blockLeg j hm 1)} : Finset (Fin t ⊕ Fin s))) fun x hx => ?_)
    · rw [Finset.card_pair fun h => by
        simpa using blockLeg_injective j hm (Sum.inr_injective h)]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [blockSet, blockLeg_sub]
  anchor_leg _ _ := ⟨j, rfl⟩

variable (A : Finset (Fin t)) (j : Fin s) (hm : m + 2 ≤ s)

theorem moving_blockLeg (i : Fin (m + 2)) :
    Sum.inr (blockLeg j hm i) ∈ (blockFace A j hm).moving ↔ i ≠ 0 := by
  rw [Face.mem_moving]
  simp only [blockFace, blockSet, Finset.inr_mem_disjSum, Finset.mem_filter, Finset.mem_univ,
    true_and, blockLeg_sub, i.isLt, ne_eq, Sum.inr.injEq]
  exact not_congr ⟨fun h => blockLeg_injective j hm (h.trans (blockLeg_zero j hm).symm),
    fun h => by rw [h, blockLeg_zero]⟩

/-- The gauge of the block: the logarithm of the offset of its last leg. -/
def blockLogGauge (c : Config t s) : ℝ := Real.log (c.1 (blockLeg j hm (Fin.last (m + 1))))

theorem isGauge_blockLogGauge (γ : ℝ → Convergence.Space) :
    (blockFace A j hm).IsGauge γ (blockLogGauge j hm) := by
  have hmov := (moving_blockLeg A j hm (Fin.last (m + 1))).2 Fin.last_pos.ne'
  have hne : ∀ c ∈ (blockFace A j hm).domain γ, c.1 (blockLeg j hm (Fin.last (m + 1))) ≠ 0 := by
    intro c hc h0
    obtain ⟨hA, hne⟩ := (Face.mem_moving _).1 hmov
    refine hne (hc.1 hA (blockFace A j hm).a_mem ?_)
    simp [Face.screen, hmov, h0, Face.anchor_not_moving]
  refine ⟨fun c hc => ?_, fun c hc μ hμ => ?_⟩
  · exact (Real.contDiffAt_log.2 (hne c hc)).comp c
      ((contDiff_apply ℝ ℝ _).comp contDiff_fst).contDiffAt
  · simp only [blockLogGauge, Face.scale, if_pos hmov]
    rw [Real.log_mul hμ.ne' (hne c hc), add_comm]

/-- In a point of the face the entry of the last leg is its offset from the first. -/
theorem blockLogGauge_eq_log_legOffset (c : Config t s) :
    blockLogGauge j hm c =
      Real.log ((blockFace A j hm).legOffset c (blockLeg j hm (Fin.last (m + 1)))) := by
  rw [Face.legOffset, if_pos ((moving_blockLeg A j hm _).2 Fin.last_pos.ne'), blockLogGauge]

/-- At the scale `r` the difference of the parameters of the last and the first leg of the block has
the logarithm `log r` plus the gauge. -/
theorem log_config_sub_config {γ : ℝ → Convergence.Space} {c : Config t s}
    (hc : c ∈ (blockFace A j hm).domain γ) {r : ℝ} (hr : 0 < r) :
    Real.log (((blockFace A j hm).config γ r c).1 (blockLeg j hm (Fin.last (m + 1))) -
        ((blockFace A j hm).config γ r c).1 j) = Real.log r + blockLogGauge j hm c := by
  have hlast := (moving_blockLeg A j hm (Fin.last (m + 1))).2 Fin.last_pos.ne'
  have hj : Sum.inr j ∉ (blockFace A j hm).moving := (blockFace A j hm).anchor_not_moving
  have h0 : c.1 (blockLeg j hm (Fin.last (m + 1))) ≠ 0 := fun h0 => by
    obtain ⟨hA, hne⟩ := (Face.mem_moving _).1 hlast
    refine hne (hc.1 hA (blockFace A j hm).a_mem ?_)
    simp [Face.screen, hlast, h0, Face.anchor_not_moving]
  rw [Face.config_fst, Face.config_fst, Face.legParam, if_pos hlast, Face.legParam, if_neg hj,
    Face.legOffset, if_pos hlast, Face.legOffset, if_neg hj, blockLogGauge,
    ← Real.log_mul hr.ne' h0]
  congr 1
  simp [Face.baseParam, blockFace]

/-- The screens with the legs of the block in their order. -/
def blockOrder : Set (Config t s) :=
  {c | StrictMono fun i => (blockFace A j hm).legOffset c (blockLeg j hm i)}

/-- On these screens the offset in the gauge is positive. -/
theorem offset_pos_of_mem_blockOrder {c : Config t s} (hc : c ∈ blockOrder A j hm) :
    0 < c.1 (blockLeg j hm (Fin.last (m + 1))) := by
  simpa only [Face.legOffset, moving_blockLeg, ne_eq, not_true_eq_false, if_false,
    Fin.last_pos.ne', not_false_eq_true, if_true] using hc (Fin.last_pos (n := m))

theorem measurableSet_blockOrder : MeasurableSet (blockOrder A j hm) := by
  have h : ∀ l, Measurable fun c : Config t s => (blockFace A j hm).legOffset c l := fun l => by
    by_cases hl : Sum.inr l ∈ (blockFace A j hm).moving <;> simp only [Face.legOffset, hl, if_true,
      if_false] <;> fun_prop
  simp only [blockOrder, StrictMono, ofPred_forall]
  exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ =>
    measurableSet_lt (h _) (h _)

variable (V : Variation Γ u₀) (D : Diagram (Fin t) (Fin s))

/-- The weighted integral over the face at a block of `m + 2` legs from `j` on, with the screens
in the order of the block. -/
def blockTerm (A : Finset (Fin t)) (j : Fin s) (m : ℕ) : ℝ :=
  if hm : m + 2 ≤ s then
    ∫ c in (blockFace A j hm).window (Γ.curve u₀) (blockLogGauge j hm) ∩ blockOrder A j hm,
      (blockFace A j hm).cyclicFaceWeight c *
        (blockFace A j hm).density V D (isEdgeDirection_edgeTails D) (blockLogGauge j hm) c
  else 0

variable {D}

/-- The legs of a block are as in the definition. -/
theorem mem_blockFace_inr (l : Fin s) :
    Sum.inr l ∈ (blockFace A j hm).A ↔ ((l - j : Fin s) : ℕ) < m + 2 := by
  simp [blockFace, blockSet]

/-- The weight vanishes unless the screen is in the order of the block, which is not all legs. -/
theorem faceValue_blockSet (hD : D.IsLoopFree) (hs : m + 2 < s) :
    faceValue V D (cyclicWeight s) (blockSet A j (m + 2)) = blockTerm V D A j m := by
  have hmeas := Face.measurableSet_window ((blockFace A j hs.le).isOpen_domain Γ u₀)
    (isGauge_blockLogGauge A j hs.le (Γ.curve u₀))
  rw [blockTerm, dif_pos hs.le, show blockSet A j (m + 2) = (blockFace A j hs.le).A from rfl,
    faceValue_eq V hD (isSectorWeight_cyclicWeight Γ u₀ t s) _
      (isGauge_blockLogGauge A j hs.le (Γ.curve u₀))
      ((blockFace A j hs.le).hasWeight_cyclicFaceWeight _) (isEdgeDirection_edgeTails D)]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hmeas inter_subset_left
    fun c hc => mul_eq_zero_of_left ?_ _
  rw [Face.cyclicFaceWeight_block hc.1.1 (j := j) rfl (k := m + 2) (Nat.add_sub_of_le hs.le)
    (Nat.sub_pos_of_lt hs) (mem_blockFace_inr A j hs.le), if_neg, zero_mul]
  intro h
  exact hc.2 ⟨hc.1, by simpa only [blockOrder, mem_ofPred_eq, blockEquiv_inl] using h⟩

/-- **The block term at a component is the number on the line times the integral over the gap.** -/
theorem blockTerm_insertBlock (hs : m + 2 + s₂ = s) (e : Fin t₁ ⊕ Fin t₂ ≃ Fin t)
    {D₁ : Diagram (Fin t₁) (Fin (m + 2))} {D₂ : Diagram (Fin t₂) (Fin s₂)} (h₁ : D₁.IsLoopFree)
    (h₂ : D₂.IsLoopFree) :
    blockTerm V (insertBlock e (blockEquiv j hs) D₁ D₂)
        (Finset.univ.map (Function.Embedding.inl.trans e.toEmbedding)) j m =
      D₁.anomalyIntegral * gapIntegral (Γ.curve u₀) (tangentForm Γ u₀) D₂ := by
  have hm : m + 2 ≤ s := by omega
  set A := Finset.univ.map (Function.Embedding.inl.trans e.toEmbedding)
  set b := blockEquiv j hs
  set F := blockFace A j hm
  set D := insertBlock e b D₁ D₂
  have hD : D.IsLoopFree := (isLoopFree_insertBlock e b).2 ⟨h₁, h₂⟩
  have hb0 : b (Sum.inl 0) = j := by rw [blockEquiv_inl, blockLeg_zero]
  have hF : F.IsBlockFace e b (anomalousFace t₁ m) :=
    ⟨fun v => mem_blockSet_iff e j hs v, (congrArg Sum.inr hb0).symm, rfl, rfl⟩
  have hgauge : blockLogGauge (t := t) j hm = blockGauge e b := funext fun c => by
    simp [blockLogGauge, blockGauge, anomalousGauge, b, blockEquiv_inl]
  have horder : ∀ c, c ∈ blockOrder A j hm ↔ blockPart e b c ∈ increasingScreens t₁ m := by
    intro c
    refine iff_of_eq (congrArg StrictMono (funext fun i => ?_))
    by_cases hi : i = 0
    · subst hi
      rw [Face.legOffset, if_neg fun h => (moving_blockLeg A j hm 0).1 h rfl]
      simp [screenParameter]
    · rw [Face.legOffset, if_pos ((moving_blockLeg A j hm i).2 hi)]
      simp [screenParameter, hi, b, blockEquiv_inl]
  have hweight : ∀ c ∈ F.window (Γ.curve u₀) (blockLogGauge j hm) ∩ blockOrder A j hm,
      F.cyclicFaceWeight c =
        if InGap (c.1 (b (Sum.inl 0))) (restPart e b c).1 then 1 else 0 := by
    rintro c ⟨hw, ho⟩
    rcases Nat.eq_zero_or_pos s₂ with rfl | hs₂
    · obtain rfl : s = m + 2 := by omega
      have hmono : StrictMono fun i => F.legOffset c (i + j) := fun a a' h => by
        simpa [blockLeg, F] using ho h
      rw [Face.cyclicFaceWeight_univ hw.1 (j := j) rfl fun l => (mem_blockFace_inr A j hm l).2
        (l - j).isLt, if_pos ⟨j, hmono⟩, if_pos ⟨fun l => l.elim0, fun l => l.elim0⟩]
    · have hθ : c.1 j ∈ Ico 0 (2 * Real.pi) := hw.2.1 j fun h => ((F.mem_moving).1 h).2 rfl
      have hp : ∀ i, c.1 (b (Sum.inr i)) ∈ Ico 0 (2 * Real.pi) := fun i =>
        hw.2.1 _ fun h => hF.inr_notMem (Sum.inr i) ((F.mem_moving).1 h).1
      rw [Face.cyclicFaceWeight_block hw.1 (j := j) rfl hs hs₂ (mem_blockFace_inr A j hm),
        if_pos (by simpa only [blockOrder, mem_ofPred_eq, blockEquiv_inl] using ho), one_mul,
        cyclicWeight, hb0]
      refine if_congr ((isCyclicOrder_cons_iff hθ hp).trans ?_) rfl rfl
      rw [show (restPart e b c).1 = fun i => c.1 (b (Sum.inr i)) from funext (restPart_fst e b c)]
  have hW : MeasurableSet (F.window (Γ.curve u₀) (blockLogGauge j hm)) :=
    Face.measurableSet_window (F.isOpen_domain Γ u₀) (isGauge_blockLogGauge A j hm _)
  have hG : MeasurableSet {c : Config t s | InGap (c.1 (b (Sum.inl 0))) (restPart e b c).1} :=
    measurableSet_inGap.preimage
      (f := fun c : Config t s => ((restPart e b c).1, c.1 (b (Sum.inl 0)))) (by fun_prop)
  have hsector : F.window (Γ.curve u₀) (blockLogGauge j hm) ∩ blockOrder A j hm ∩
      {c | InGap (c.1 (b (Sum.inl 0))) (restPart e b c).1} =
        F.window (Γ.curve u₀) (blockLogGauge j hm) ∩ blockSector e b := by
    ext c
    simp only [blockSector, mem_inter_iff, mem_ofPred_eq, horder]
    tauto
  have hint : IntegrableOn (F.density V D (isEdgeDirection_edgeTails D) (blockLogGauge j hm))
      (F.window (Γ.curve u₀) (blockLogGauge j hm) ∩ blockSector e b) := by
    rw [← hsector]
    refine IntegrableOn.congr_fun ((F.integrableOn_window V hD (isEdgeDirection_edgeTails D)
      (isGauge_blockLogGauge A j hm _) (isSectorWeight_cyclicWeight Γ u₀ t s)
      (F.hasWeight_cyclicFaceWeight _)).mono_set (inter_subset_left.trans inter_subset_left))
      (fun c hc => ?_) ((hW.inter (measurableSet_blockOrder A j hm)).inter hG)
    rw [hweight c hc.1, if_pos (show InGap _ _ from hc.2), one_mul]
  have hint₁ : IntegrableOn ((anomalousFace t₁ m).density V D₁ (isEdgeDirection_edgeTails D₁)
        (anomalousGauge t₁ m))
      ((anomalousFace t₁ m).window (Γ.curve u₀) (anomalousGauge t₁ m) ∩
        increasingScreens t₁ m) :=
    integrableOn_increasingScreens ((anomalousFace t₁ m).integrableOn_window V h₁
      (isEdgeDirection_edgeTails D₁) (isGauge_anomalousGauge _)
      (isSectorWeight_cyclicWeight Γ u₀ t₁ (m + 2))
      ((anomalousFace t₁ m).hasWeight_cyclicFaceWeight _))
  rw [blockTerm, dif_pos hm, setIntegral_congr_fun (hW.inter (measurableSet_blockOrder A j hm))
    (fun c hc => by rw [hweight c hc]), ← setIntegral_blockFace V hF
      (isEdgeDirection_edgeTails D) (hgauge ▸ hint) hint₁, ← hgauge, ← hsector,
    ← setIntegral_indicator hG]
  refine setIntegral_congr_fun (hW.inter (measurableSet_blockOrder A j hm)) fun c _ => ?_
  by_cases h : InGap (c.1 (b (Sum.inl 0))) (restPart e b c).1 <;> simp [h, F, D]

variable {S : Finset (Fin t ⊕ Fin s)}

/-- **The value vanishes unless the colliding legs follow one another.** -/
theorem faceValue_eq_zero_of_not_block (hD : D.IsLoopFree) {l l' : Fin s} (hne : l ≠ l')
    (hl : Sum.inr l ∈ S) (hl' : Sum.inr l' ∈ S)
    (hblock : ∀ (j : Fin s) (m : ℕ), m + 2 ≤ s → S ≠ blockSet S.toLeft j (m + 2)) :
    faceValue V D (cyclicWeight s) S = 0 := by
  obtain ⟨F, rfl⟩ := exists_face (t := t) (s := s) (A := S)
    (Finset.one_lt_card.2 ⟨_, hl, _, hl', by simpa using hne⟩)
  obtain ⟨a, ha⟩ := F.anchor_leg l hl
  obtain ⟨w, hw⟩ : F.moving.Nonempty := by
    rw [← Finset.card_pos, Face.moving, Finset.card_erase_of_mem F.a_mem]
    have := F.two_le
    omega
  refine faceValue_eq_zero V hD (isSectorWeight_cyclicWeight Γ u₀ t s) F (Face.isGauge_screen hw)
    (F.hasWeight_cyclicFaceWeight _) fun c hc => Or.inl ?_
  by_contra h
  obtain ⟨j, k, hk, hA⟩ := Face.exists_block_of_cyclicFaceWeight_ne_zero hc ha h
  have : NeZero s := NeZero.of_pos j.pos
  have hk2 : 2 ≤ k := by
    by_contra hk2
    have h0 := (hA l).1 hl
    have h0' := (hA l').1 hl'
    exact hne (sub_left_injective (Fin.ext (by omega) : l - j = l' - j))
  refine hblock j (k - 2) (by omega) (Finset.ext fun x => ?_)
  rcases x with v | x
  · simp [blockSet]
  · simp [blockSet, hA, Nat.sub_add_cancel hk2]

end Jacobi.Invariance

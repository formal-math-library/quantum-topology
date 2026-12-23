/-
The corners in the region of the glued basepoint.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Glued.Pieces

/-!
# The marked corners of a glued code

A corner of one piece is in the region of the glued basepoint when it is marked there, or when
its face reaches the puncture at a corner whose mirror is marked in the other piece: then the
neck carries the region of the one corner into the region of the other.

## Main results

* `FloerTheory.BorderedUniqueness.left_mem_base_iff`: corners of the first piece.
* `FloerTheory.BorderedUniqueness.right_mem_base_iff`: corners of the second piece.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer Manifold3 FloerAnalysis BorderedFloer BorderedFloer.Gluing
  BorderedFloer.CodeGluing

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- A corner at the extra point and its mirror in the other piece are between mirror ends. -/
theorem cornerEnd_neg {j : ZMod 4} (hj : j ≠ 0) {q' : Fin (4 * 1)}
    (hq : q'.val = (cornerEnd j).val + 1) : cornerEnd (-j) = q'.rev ∧ -j ≠ 0 := by
  revert j q'
  decide

/-- Consecutive ends have a corner between them. -/
theorem exists_cornerEnd {q q' : Fin (4 * 1)} (hq : q'.val = q.val + 1) :
    ∃ j : ZMod 4, j ≠ 0 ∧ cornerEnd j = q := by
  revert q q'
  decide

theorem cornerEnd_injective {j j' : ZMod 4} (hj : j ≠ 0) (hj' : j' ≠ 0)
    (h : cornerEnd j = cornerEnd j') : j = j' := by
  revert j j'
  decide

section Neck

variable {k : ℕ} {W : PointedMatchedCircle k} (H₁ : AnalyticBorderedDiagram W.reverse)
  (H₂ : AnalyticBorderedDiagram W)

/-- The region of the glued basepoint. -/
def baseComponent : Set (GluedSurface H₁ H₂) :=
  connectedComponentIn (circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂))ᶜ
    (gluedBasepoint H₁ H₂)

/-- The neck joins the middles of the sectors between mirror ends. -/
theorem right_mem_component_of_left {q q' : Fin (4 * k)} (hq : q'.val = q.val + 1) :
    right H₁ H₂ (endPoint H₂ q'.rev q.rev (1 / 2) (1 / 2)) ∈ connectedComponentIn
      (circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂))ᶜ
      (left H₁ H₂ (endPoint H₁ q q' (1 / 2) (1 / 2))) := by
  have hh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hrev : q.rev.val = q'.rev.val + 1 := by simp [Fin.val_rev]; omega
  set y := endPoint H₂ q'.rev q.rev (1 / 2) (1 / 2) with hy
  have hyd : y ∉ H₂.endChart.symm '' ball 0 (1 / 2) := halfPoint_notMem H₂ _
  set f := stripAngle H₁ H₂ q q' (1 / 2)
  have hf : Continuous f := (continuous_const.mul (contDiff_neckAngle H₁ H₂ q).continuous).add
    (continuous_const.mul (contDiff_neckAngle H₁ H₂ q').continuous)
  have h8 : neckAt H₁ H₂ (1 / 8) (f (1 / 8)) = right H₁ H₂ y := by
    rw [neckAt_eq_right H₁ H₂ q q' (1 / 2) ⟨by norm_num, by norm_num⟩, hy]
    norm_num
  refine ((isPreconnected_Icc (a := (1 / 8 : ℝ)) (b := 1 / 2)).image _
    ((continuousOn_neckAt H₁ H₂ hf).mono fun r hr =>
      ⟨by linarith [hr.1], by linarith [hr.2]⟩)).subset_connectedComponentIn
    ⟨1 / 2, right_mem_Icc.2 (by norm_num), neckAt_eq_left H₁ H₂ q q' (1 / 2) (by norm_num)⟩ ?_
    ⟨1 / 8, left_mem_Icc.2 (by norm_num), h8⟩
  rintro _ ⟨r, hr, rfl⟩ hmem
  rcases hr.1.eq_or_lt with rfl | h
  · simp only [h8] at hmem
    exact endPoint_notMem H₂ hrev hh hh (hmem.imp (right_mem_lower_iff H₁ H₂ hyd).1
      (right_mem_upper_iff H₁ H₂ (mem_piece' H₁ H₂ hyd)).1)
  rcases hmem with hl | hu
  · exact neckAt_notMem_lower H₁ H₂ ⟨h, hr.2⟩
      (Ioo_subset_Ioc_self (stripAngle_mem H₁ H₂ q q' ⟨hh.1.le, hh.2.le⟩ r))
      (convex_comb_ne (neckAngle_strictAnti H₁ H₂ r) hq hh) hl
  · obtain ⟨i, hi⟩ := mem_iUnion.1 ((left_mem_upper_iff H₁ H₂
      (neckAt_mem H₁ H₂ ⟨by linarith, by linarith [hr.2]⟩)).1 hu)
    exact disjoint_left.1 (H₁.circle_spec.1 i).2 hi (H₁.endChart.map_target
      (mem_endChart_target H₁ ((norm_neckAt (by linarith [hr.1])).trans_lt (by linarith [hr.2]))))

/-- A point of the first piece reaches the glued basepoint from a point in its direction. -/
theorem left_mem_baseComponent {x : H₁.Surface} (hx : x ∉ H₁.endChart.symm '' ball 0 (1 / 2))
    (hoff : x ∉ H₁.alphaSet ∪ H₁.betaSet)
    (h : ¬ Disjoint (connectedComponentIn (H₁.alphaSet ∪ H₁.betaSet)ᶜ x) H₁.baseRay) :
    left H₁ H₂ x ∈ baseComponent H₁ H₂ := by
  obtain ⟨z, hz, r, hr, rfl⟩ := not_disjoint_iff.1 h
  have := push_mem_component H₁ (left H₁ H₂) (fun _ h => mem_piece H₁ H₂ h)
    (fun _ h => left_mem_lower_iff H₁ H₂ h)
    (fun _ h => left_mem_upper_iff H₁ H₂ (mem_piece H₁ H₂ h)) hoff hz
  rw [radialPush_of_notMem H₁ hx, radialPush_real H₁ hr,
    show H₁.endChart.symm ((max r (1 / 2) : ℝ) : ℂ) = H₁.endChart.symm
      (((max r (1 / 2) : ℝ) : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) by simp] at this
  have hbase := connectedComponentIn_eq (neckAt_zero_mem_component H₁ H₂
    (r := max r (1 / 2)) ⟨lt_max_of_lt_right (by norm_num), max_lt hr.2 (by norm_num)⟩)
  rw [baseComponent, hbase, ← show connectedComponentIn _ (left H₁ H₂ x) =
    connectedComponentIn _ (neckAt H₁ H₂ (max r (1 / 2)) 0) from connectedComponentIn_eq this]
  exact mem_connectedComponentIn fun ha => hoff (ha.imp (left_mem_lower_iff H₁ H₂ hx).1
    (left_mem_upper_iff H₁ H₂ (mem_piece H₁ H₂ hx)).1)

/-- A point of the second piece reaches the glued basepoint from a point in its direction. -/
theorem right_mem_baseComponent {x : H₂.Surface} (hx : x ∉ H₂.endChart.symm '' ball 0 (1 / 2))
    (hoff : x ∉ H₂.alphaSet ∪ H₂.betaSet)
    (h : ¬ Disjoint (connectedComponentIn (H₂.alphaSet ∪ H₂.betaSet)ᶜ x) H₂.baseRay) :
    right H₁ H₂ x ∈ baseComponent H₁ H₂ := by
  obtain ⟨z, hz, r, hr, rfl⟩ := not_disjoint_iff.1 h
  have := push_mem_component H₂ (right H₁ H₂) (fun _ h => mem_piece' H₁ H₂ h)
    (fun _ h => right_mem_lower_iff H₁ H₂ h)
    (fun _ h => right_mem_upper_iff H₁ H₂ (mem_piece' H₁ H₂ h)) hoff hz
  have hs : max r (1 / 2) ∈ Ico (1 / 2 : ℝ) 1 := ⟨le_max_right _ _, max_lt hr.2 (by norm_num)⟩
  rw [radialPush_of_notMem H₂ hx, radialPush_real H₂ hr,
    right_real_eq_neckAt H₁ H₂ ⟨by linarith [hs.1], hs.2⟩] at this
  have hbase := connectedComponentIn_eq (neckAt_zero_mem_component H₁ H₂
    (r := 1 / (16 * max r (1 / 2))) ⟨by
      rw [lt_div_iff₀ (by linarith [hs.1])]; linarith [hs.2], by
      rw [div_lt_one (by linarith [hs.1])]; linarith [hs.1]⟩)
  rw [baseComponent, hbase, ← show connectedComponentIn _ (right H₁ H₂ x) =
    connectedComponentIn _ (neckAt H₁ H₂ (1 / (16 * max r (1 / 2))) 0) from
      connectedComponentIn_eq this]
  exact mem_connectedComponentIn fun ha => hoff (ha.imp (right_mem_lower_iff H₁ H₂ hx).1
    (right_mem_upper_iff H₁ H₂ (mem_piece' H₁ H₂ hx)).1)

/-- The middle of the sector between consecutive ends is in the glued basepoint's region exactly
when one of the two regions at the neck meets the direction of the basepoint. -/
theorem left_endPoint_mem_iff (hn₁ : IsNiceBordered H₁) (hn₂ : IsNiceBordered H₂)
    {q q' : Fin (4 * k)} (hq : q'.val = q.val + 1) :
    left H₁ H₂ (endPoint H₁ q q' (1 / 2) (1 / 2)) ∈ baseComponent H₁ H₂ ↔
      ¬ Disjoint (connectedComponentIn (H₁.alphaSet ∪ H₁.betaSet)ᶜ
          (endPoint H₁ q q' (1 / 2) (1 / 2))) H₁.baseRay ∨
        ¬ Disjoint (connectedComponentIn (H₂.alphaSet ∪ H₂.betaSet)ᶜ
          (endPoint H₂ q'.rev q.rev (1 / 2) (1 / 2))) H₂.baseRay := by
  have hh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have ht : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) (3 / 4) := ⟨by norm_num, by norm_num⟩
  have hrev : q.rev.val = q'.rev.val + 1 := by simp [Fin.val_rev]; omega
  set x := endPoint H₁ q q' (1 / 2) (1 / 2)
  set y := endPoint H₂ q'.rev q.rev (1 / 2) (1 / 2)
  have hxoff := endPoint_notMem H₁ hq hh hh
  have hyoff := endPoint_notMem H₂ hrev hh hh
  have hxd : x ∉ H₁.endChart.symm '' ball 0 (1 / 2) := halfPoint_notMem H₁ _
  have hyd : y ∉ H₂.endChart.symm '' ball 0 (1 / 2) := halfPoint_notMem H₂ _
  have hxy := connectedComponentIn_eq (right_mem_component_of_left H₁ H₂ hq)
  constructor
  · intro hb
    by_contra hc
    push Not at hc
    obtain ⟨r₁, r₁', hr₁, hrect₁, -⟩ := (hn₁.2 x hxoff hc.1).resolve_left fun h =>
      disjoint_left.1 h.1 (mem_connectedComponentIn hxoff)
        (endPoint_spec H₁ q q' (1 / 2) ⟨by norm_num, by norm_num⟩).1
    obtain ⟨rfl, rfl⟩ :=
      eq_of_endPoint_mem H₁ hq hr₁ hrect₁ hh ht (mem_connectedComponentIn hxoff)
    obtain ⟨r₂, r₂', hr₂, hrect₂, -⟩ := (hn₂.2 y hyoff hc.2).resolve_left fun h =>
      disjoint_left.1 h.1 (mem_connectedComponentIn hyoff)
        (endPoint_spec H₂ r₁'.rev r₁.rev (1 / 2) ⟨by norm_num, by norm_num⟩).1
    obtain ⟨rfl, rfl⟩ :=
      eq_of_endPoint_mem H₂ hrev hr₂ hrect₂ hh ht (mem_connectedComponentIn hyoff)
    obtain ⟨G, hG, -, hG₁, -⟩ := exists_glued_rectangle hr₁ hrect₁ hrect₂ rfl rfl
    have hxG : left H₁ H₂ x ∈ G := (hG₁ x hxd).2 (mem_connectedComponentIn hxoff)
    have hB : baseComponent H₁ H₂ = G := (connectedComponentIn_eq hb).trans (hG _ hxG)
    have hz : left H₁ H₂ (H₁.endChart.symm ((1 / 2 : ℝ) : ℂ)) ∈ baseComponent H₁ H₂ := by
      have := neckAt_zero_mem_component H₁ H₂ (r := 1 / 2) ⟨by norm_num, by norm_num⟩
      simpa [neckAt, baseComponent] using this
    have hzd : H₁.endChart.symm ((1 / 2 : ℝ) : ℂ) ∉ H₁.endChart.symm '' ball 0 (1 / 2) := by
      simpa using halfPoint_notMem H₁ 0
    exact disjoint_left.1 hc.1 ((hG₁ _ hzd).1 (hB ▸ hz)) ⟨1 / 2, hh, rfl⟩
  · rintro (h | h)
    · exact left_mem_baseComponent H₁ H₂ hxd hxoff h
    · have hy := right_mem_baseComponent H₁ H₂ hyd hyoff h
      rw [baseComponent, connectedComponentIn_eq hy, ← hxy]
      exact mem_connectedComponentIn fun ha => hxoff (ha.imp (left_mem_lower_iff H₁ H₂ hxd).1
        (left_mem_upper_iff H₁ H₂ (mem_piece H₁ H₂ hxd)).1)

/-- A point of a region of the first piece off its chart, off the direction of the basepoint,
misses the region of the glued basepoint. -/
theorem left_notMem_baseComponent {x : H₁.Surface} (hoff : x ∉ H₁.alphaSet ∪ H₁.betaSet)
    (hd : Disjoint (connectedComponentIn (H₁.alphaSet ∪ H₁.betaSet)ᶜ x) H₁.endChart.source) :
    left H₁ H₂ x ∉ baseComponent H₁ H₂ := fun hb => by
  obtain ⟨heq, -⟩ := piece_region H₁ (left H₁ H₂) (fun _ h => mem_piece H₁ H₂ h)
    (fun _ h => left_mem_lower_iff H₁ H₂ h)
    (fun _ h => left_mem_upper_iff H₁ H₂ (mem_piece H₁ H₂ h)) hoff hd
  have hz := neckAt_zero_mem_component H₁ H₂ (r := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [connectedComponentIn_eq hb, heq] at hz
  obtain ⟨y, hy, he⟩ := hz
  have hys := disjoint_left.1 hd hy
  rw [neckAt] at he
  have := (left H₁ H₂).injOn (mem_piece H₁ H₂ (notMem_disc H₁ hys (ball_subset_ball (by norm_num))))
    (neckAt_mem H₁ H₂ ⟨by norm_num, by norm_num⟩) he
  exact hys (this ▸ H₁.endChart.map_target (mem_endChart_target H₁
    ((norm_neckAt (by norm_num)).trans_lt (by norm_num))))

/-- A point of a region of the second piece off its chart, off the direction of the basepoint,
misses the region of the glued basepoint. -/
theorem right_notMem_baseComponent {x : H₂.Surface} (hoff : x ∉ H₂.alphaSet ∪ H₂.betaSet)
    (hd : Disjoint (connectedComponentIn (H₂.alphaSet ∪ H₂.betaSet)ᶜ x) H₂.endChart.source) :
    right H₁ H₂ x ∉ baseComponent H₁ H₂ := fun hb => by
  obtain ⟨heq, -⟩ := piece_region H₂ (right H₁ H₂) (fun _ h => mem_piece' H₁ H₂ h)
    (fun _ h => right_mem_lower_iff H₁ H₂ h)
    (fun _ h => right_mem_upper_iff H₁ H₂ (mem_piece' H₁ H₂ h)) hoff hd
  have hz := neckAt_zero_mem_component H₁ H₂ (r := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [connectedComponentIn_eq hb, heq] at hz
  obtain ⟨y, hy, he⟩ := hz
  have hys := disjoint_left.1 hd hy
  exact right_ne_left H₁ H₂ hys (neckAt_mem H₁ H₂ ⟨by norm_num, by norm_num⟩) he.symm

end Neck

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}
  (hZ₁ : ∀ s, W.reverse.matching (frontEnd s) = W.reverse.matching (backEnd s))
  (hZ₂ : ∀ s, W.matching (frontEnd s) = W.matching (backEnd s))
  {γ₁ : Fin 2 → Circle → L.Surface} (hγ₁ : IsLoopPairAt L γ₁)
  {γ₂ : Fin 2 → Circle → H.Surface} (hγ₂ : IsLoopPairAt H γ₂)
  {m₁ : ℕ} {p₁ : Fin m₁} {edge₁ : Fin m₁ × ZMod 4 → Fin m₁ × ZMod 4}
  {low₁ : Fin m₁ → Fin L.alphaCount ⊕ Fin 2} {up₁ : Fin m₁ → Fin (L.alphaCount + 1)}
  {P₁ : Finset (Fin m₁ × ZMod 4)} {pt₁ : Fin m₁ → L.Surface}
  {c₁ : Fin m₁ → OpenPartialHomeomorph (univ : Set L.Surface) ℂ} {w₁ : L.Surface}
  (h₁ : IsBorderedCodeAt univ L.alpha (fun j => L.beta (j.cast (add_comm _ _))) γ₁ p₁ edge₁ low₁
    up₁ P₁ pt₁ c₁ w₁) (hc₁ : IsLoopCode p₁ edge₁ low₁ P₁) (hn₁ : IsNiceBordered L)
  {m₂ : ℕ} {p₂ : Fin m₂} {edge₂ : Fin m₂ × ZMod 4 → Fin m₂ × ZMod 4}
  {low₂ : Fin m₂ → Fin H.alphaCount ⊕ Fin 2} {up₂ : Fin m₂ → Fin (H.alphaCount + 1)}
  {P₂ : Finset (Fin m₂ × ZMod 4)} {pt₂ : Fin m₂ → H.Surface}
  {c₂ : Fin m₂ → OpenPartialHomeomorph (univ : Set H.Surface) ℂ} {w₂ : H.Surface}
  (h₂ : IsBorderedCodeAt univ H.alpha (fun j => H.beta (j.cast (add_comm _ _))) γ₂ p₂ edge₂ low₂
    up₂ P₂ pt₂ c₂ w₂) (hc₂ : IsLoopCode p₂ edge₂ low₂ P₂) (hn₂ : IsNiceBordered H)
include hZ₁ hZ₂ hγ₁ hγ₂ h₁ hc₁ hn₁ h₂ hc₂ hn₂

/-- **The marked corners of the first piece.** -/
theorem left_mem_base_iff {d : Fin m₁ × ZMod 4} (hdp : d.1 ≠ p₁) {x : L.Surface}
    (hx : x ∈ cornerComponent c₁ d) (hxd : x ∉ L.endChart.symm '' ball 0 (1 / 2)) :
    left L H x ∈ baseComponent L H ↔
      d ∈ P₁ ∨ ∃ j, (p₁, j) ∈ faceOf edge₁ d ∧ (p₂, -j) ∈ P₂ := by
  have hh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hoff : x ∉ L.alphaSet ∪ L.betaSet := connectedComponentIn_subset _ _ hx
  have hR := cornerComponent_eq hx
  have hP := mem_iff_not_disjoint_baseRay hγ₁ hZ₁ h₁ hc₁.base_mem d
  by_cases hray : Disjoint (cornerComponent c₁ d) L.baseRay
  swap
  · exact iff_of_true (left_mem_baseComponent L H hxd hoff (hR.symm ▸ hray)) (.inl (hP.2 hray))
  have hdP : d ∉ P₁ := fun h => hP.1 h hray
  rcases hn₁.2 x hoff (hR.symm ▸ hray) with ⟨hdis, -, -⟩ | ⟨q, q', hq, hrect, h2⟩
  · refine iff_of_false (left_notMem_baseComponent L H hoff hdis) ?_
    rintro (h | ⟨j, hj, -⟩)
    exacts [hdP h, notMem_faceOf_of_disjoint hγ₁ hZ₁ h₁ (hR ▸ hdis) j hj]
  rw [hR] at hrect h2
  have hface := mem_faceOf_iff_of_rectangle hγ₁ hZ₁ h₁ hc₁ hdp hq hrect hray h2
  obtain ⟨j₀, hj₀, hjq⟩ := exists_cornerEnd hq
  obtain ⟨hneg, hne⟩ := cornerEnd_neg hj₀ (hjq.symm ▸ hq)
  have hrev : q.rev.val = q'.rev.val + 1 := by simp [Fin.val_rev]; omega
  set e := endPoint L q q' (1 / 2) (1 / 2)
  have he : e ∈ cornerComponent c₁ d := endPoint_mem L hrect
  have hy := (sectors_subset_cornerComponent hγ₂ hZ₂ h₂).2 (-j₀) hne q.rev
    (hneg.symm ▸ hrev) _ hh _ hh
  rw [hneg] at hy
  have hpush := push_mem_component L (left L H) (fun _ h => mem_piece L H h)
    (fun _ h => left_mem_lower_iff L H h)
    (fun _ h => left_mem_upper_iff L H (mem_piece L H h)) hoff (hR.symm ▸ he)
  rw [radialPush_of_notMem L hxd, radialPush_of_notMem L (x := e) (halfPoint_notMem L _)] at hpush
  have hiff := left_endPoint_mem_iff L H hn₁ hn₂ hq
  rw [cornerComponent_eq he, cornerComponent_eq hy,
    ← mem_iff_not_disjoint_baseRay hγ₂ hZ₂ h₂ hc₂.base_mem] at hiff
  have hsame : left L H x ∈ baseComponent L H ↔ left L H e ∈ baseComponent L H := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [baseComponent, connectedComponentIn_eq h]
      exact hpush
    · rw [baseComponent, connectedComponentIn_eq h, ← connectedComponentIn_eq hpush]
      exact mem_connectedComponentIn fun ha => hoff (ha.imp (left_mem_lower_iff L H hxd).1
        (left_mem_upper_iff L H (mem_piece L H hxd)).1)
  rw [hsame, hiff]
  constructor
  · rintro (h | h)
    exacts [absurd hray h, .inr ⟨j₀, (hface j₀).2 ⟨hj₀, hjq⟩, h⟩]
  · rintro (h | ⟨j, hj, hjP⟩)
    · exact absurd h hdP
    · obtain ⟨hj', hjq'⟩ := (hface j).1 hj
      exact .inr (cornerEnd_injective hj' hj₀ (hjq'.trans hjq.symm) ▸ hjP)

/-- **The marked corners of the second piece.** -/
theorem right_mem_base_iff {d : Fin m₂ × ZMod 4} (hdp : d.1 ≠ p₂) {x : H.Surface}
    (hx : x ∈ cornerComponent c₂ d) (hxd : x ∉ H.endChart.symm '' ball 0 (1 / 2)) :
    right L H x ∈ baseComponent L H ↔
      d ∈ P₂ ∨ ∃ j, (p₂, j) ∈ faceOf edge₂ d ∧ (p₁, -j) ∈ P₁ := by
  have hh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hoff : x ∉ H.alphaSet ∪ H.betaSet := connectedComponentIn_subset _ _ hx
  have hR := cornerComponent_eq hx
  have hP := mem_iff_not_disjoint_baseRay hγ₂ hZ₂ h₂ hc₂.base_mem d
  by_cases hray : Disjoint (cornerComponent c₂ d) H.baseRay
  swap
  · exact iff_of_true (right_mem_baseComponent L H hxd hoff (hR.symm ▸ hray)) (.inl (hP.2 hray))
  have hdP : d ∉ P₂ := fun h => hP.1 h hray
  rcases hn₂.2 x hoff (hR.symm ▸ hray) with ⟨hdis, -, -⟩ | ⟨q, q', hq, hrect, h2⟩
  · refine iff_of_false (right_notMem_baseComponent L H hoff hdis) ?_
    rintro (h | ⟨j, hj, -⟩)
    exacts [hdP h, notMem_faceOf_of_disjoint hγ₂ hZ₂ h₂ (hR ▸ hdis) j hj]
  rw [hR] at hrect h2
  have hface := mem_faceOf_iff_of_rectangle hγ₂ hZ₂ h₂ hc₂ hdp hq hrect hray h2
  obtain ⟨j₀, hj₀, hjq⟩ := exists_cornerEnd hq
  obtain ⟨hneg, hne⟩ := cornerEnd_neg hj₀ (hjq.symm ▸ hq)
  have hrev : q.rev.val = q'.rev.val + 1 := by simp [Fin.val_rev]; omega
  set e := endPoint H q q' (1 / 2) (1 / 2)
  have he : e ∈ cornerComponent c₂ d := endPoint_mem H hrect
  have hy := (sectors_subset_cornerComponent hγ₁ hZ₁ h₁).2 (-j₀) hne q.rev
    (hneg.symm ▸ hrev) _ hh _ hh
  rw [hneg] at hy
  have hpush := push_mem_component H (right L H) (fun _ h => mem_piece' L H h)
    (fun _ h => right_mem_lower_iff L H h)
    (fun _ h => right_mem_upper_iff L H (mem_piece' L H h)) hoff (hR.symm ▸ he)
  rw [radialPush_of_notMem H hxd, radialPush_of_notMem H (x := e) (halfPoint_notMem H _)] at hpush
  have hneck := right_mem_component_of_left L H hrev
  have hiff := left_endPoint_mem_iff L H hn₁ hn₂ hrev
  simp only [Fin.rev_rev] at hneck hiff
  rw [cornerComponent_eq he, cornerComponent_eq hy,
    ← mem_iff_not_disjoint_baseRay hγ₁ hZ₁ h₁ hc₁.base_mem] at hiff
  have hsame : right L H x ∈ baseComponent L H ↔
      left L H (endPoint L q'.rev q.rev (1 / 2) (1 / 2)) ∈ baseComponent L H := by
    have hcomp := (connectedComponentIn_eq hpush).trans (connectedComponentIn_eq hneck).symm
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [baseComponent, connectedComponentIn_eq h, hcomp]
      exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, hneck⟩)
    · rw [baseComponent, connectedComponentIn_eq h, ← hcomp]
      exact mem_connectedComponentIn fun ha => hoff (ha.imp (right_mem_lower_iff L H hxd).1
        (right_mem_upper_iff L H (mem_piece' L H hxd)).1)
  rw [hsame, hiff]
  constructor
  · rintro (h | h)
    exacts [.inr ⟨j₀, (hface j₀).2 ⟨hj₀, hjq⟩, h⟩, absurd hray h]
  · rintro (h | ⟨j, hj, hjP⟩)
    · exact absurd h hdP
    · obtain ⟨hj', hjq'⟩ := (hface j).1 hj
      exact .inl (cornerEnd_injective hj' hj₀ (hjq'.trans hjq.symm) ▸ hjP)

end FloerTheory.BorderedUniqueness

end

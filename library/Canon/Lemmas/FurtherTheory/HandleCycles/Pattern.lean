import Canon.Lemmas.FurtherTheory.HandleCycles.Crossing
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.TorusType
import Canon.Surface.HandleCurves
import Canon.Surface.HandleCycles

/-!
# The cycles of the handles are handle curves

On the closed surface the cycles of the handles have the crossings and pieces that
`Surface.IsHandleCurves` asks for.  The pieces are the parts of the standard surface between the
planes through the centres of two neighbouring holes, on either side of the axis.

## Main results

* `FurtherTheory.HandleCycles.exists_piece`: the pieces.
* `FurtherTheory.IsHandleCycles.isHandleCurves`: the curves are handle curves.
-/

open Set Topology Surface Surface.StandardModel Surface.StandardCut

noncomputable section

namespace FurtherTheory

namespace HandleCycles

variable {g : ℕ}

/-- No point of the surface lies over the centre of a hole. -/
theorem coord_ne (k : Fin g) (q : standard g)
    (h : (q : EuclideanSpace ℝ (Fin 3)) 0 = holeCentre g k) :
    (q : EuclideanSpace ℝ (Fin 3)) 1 ≠ 0 := fun h1 => standard_ne_holeCentre k q.2 ⟨h, h1⟩

/-- A point over the middle of a gap, on either side. -/
theorem exists_middle {k l : Fin g} (hl : (l : ℕ) + 1 = k) {s : ℝ} (hs : s ^ 2 = 1) :
    ∃ q : standard g, (q : EuclideanSpace ℝ (Fin 3)) 0 = holeCentre g k - 3 * holeRadius g ∧
      0 < s * (q : EuclideanSpace ℝ (Fin 3)) 1 := by
  have hr := holeRadius_pos k
  have hlk := holeCentre_pred hl
  rw [two_div_eq k] at hlk
  have h1 := centre_add_two_radius_lt_one k
  have h2 := neg_one_lt_centre_sub_two_radius l
  have hw : 0 ≤ profile g (holeCentre g k - 3 * holeRadius g) (s * holeRadius g) := by
    refine profile_nonneg_iff.2 ⟨?_, fun i => ?_⟩
    · rw [mul_pow, hs]
      nlinarith
    · rw [hole_eq, mul_pow, hs]
      rcases lt_or_ge i k with hi | hi
      · have : holeCentre g i ≤ holeCentre g l := holeCentre_le_of_le (Fin.le_def.2 (by
          have := Fin.lt_def.1 hi; omega))
        nlinarith
      · have : holeCentre g k ≤ holeCentre g i := holeCentre_le_of_le hi
        nlinarith
  refine ⟨lift 1 (by norm_num) ⟨⟨holeCentre g k - 3 * holeRadius g, s * holeRadius g⟩, hw⟩,
    by simp [lift, sheet], ?_⟩
  have : s * (s * holeRadius g) = holeRadius g := by linear_combination holeRadius g * hs
  simpa [lift, sheet, this] using hr

/-- **The pieces.**  Between the planes through the centres of neighbouring holes, on either side of
the axis, there is a piece cut off by the curves across the holes and the curve over the gap between
them, which meets no curve across a hole and no curve over a gap. -/
theorem exists_piece {k l : Fin g} (hl : (l : ℕ) + 1 = k) {s : ℝ} (hs : s ^ 2 = 1) :
    ∃ q ∉ across g l s ∪ gap g k ∪ across g k s,
      Disjoint (connectedComponentIn (across g l s ∪ gap g k ∪ across g k s)ᶜ q)
        {q | (∃ i, (q : EuclideanSpace ℝ (Fin 3)) 0 = holeCentre g i) ∨
          (q : EuclideanSpace ℝ (Fin 3)) 1 = 0} := by
  obtain ⟨p, hp0, hp1⟩ := exists_middle hl hs
  have hr := holeRadius_pos k
  have hlk := holeCentre_pred hl
  rw [two_div_eq k] at hlk
  have hs0 : s ≠ 0 := fun h => by norm_num [h] at hs
  let W : Set (standard g) := {q | holeCentre g l < (q : EuclideanSpace ℝ (Fin 3)) 0 ∧
    (q : EuclideanSpace ℝ (Fin 3)) 0 < holeCentre g k ∧ 0 < s * (q : EuclideanSpace ℝ (Fin 3)) 1}
  have hc : Continuous fun q : standard g => s * (q : EuclideanSpace ℝ (Fin 3)) 1 :=
    continuous_const.mul (continuous_coord 1)
  have hW : IsOpen W := (isOpen_lt continuous_const (continuous_coord 0)).inter
    ((isOpen_lt (continuous_coord 0) continuous_const).inter (isOpen_lt continuous_const hc))
  have hcl : closure W ⊆ {q | holeCentre g l ≤ (q : EuclideanSpace ℝ (Fin 3)) 0 ∧
      (q : EuclideanSpace ℝ (Fin 3)) 0 ≤ holeCentre g k ∧
      0 ≤ s * (q : EuclideanSpace ℝ (Fin 3)) 1} :=
    closure_minimal (fun q h => ⟨h.1.le, h.2.1.le, h.2.2.le⟩)
      ((isClosed_le continuous_const (continuous_coord 0)).inter
        ((isClosed_le (continuous_coord 0) continuous_const).inter
          (isClosed_le continuous_const hc)))
  have hp : p ∈ W := ⟨by linarith, by linarith, hp1⟩
  have hpT : p ∉ across g l s ∪ gap g k ∪ across g k s := by
    rintro ((h | h) | h)
    · linarith [h.1]
    · exact hp1.ne' (by rw [h.1, mul_zero])
    · linarith [h.1]
  refine ⟨p, hpT, (disjoint_left.2 fun q hq hq' => ?_).mono_left
    (isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hW
      ⟨p, mem_connectedComponentIn hpT, hp⟩ ?_)⟩
  · rcases hq' with ⟨i, hi⟩ | h
    · have h1 := hi ▸ hq.1
      have h2 := hi ▸ hq.2.1
      rcases lt_or_ge i k with hik | hik
      · exact h1.not_ge (holeCentre_le_of_le (Fin.le_def.2 (by
          have := Fin.lt_def.1 hik; omega)))
      · exact h2.not_ge (holeCentre_le_of_le hik)
    · exact hq.2.2.ne' (by rw [h, mul_zero])
  · rintro q ⟨hq, hqC⟩
    have hqT := connectedComponentIn_subset _ _ hqC
    simp only [mem_compl_iff, mem_union, not_or] at hqT
    obtain ⟨h1, h2, h3⟩ := hcl hq
    rcases h3.lt_or_eq with h3 | h3
    · exact ⟨h1.lt_of_ne fun e => hqT.1.1 ⟨e.symm, h3⟩, h2.lt_of_ne fun e => hqT.2 ⟨e, h3⟩, h3⟩
    · have h0 : (q : EuclideanSpace ℝ (Fin 3)) 1 = 0 :=
        (mul_eq_zero.1 h3.symm).resolve_left hs0
      refine absurd ⟨h0, ?_, h2.lt_of_ne fun e => coord_ne k q e h0⟩ hqT.1.2
      rw [two_div_eq k, ← hlk]
      exact h1.lt_of_ne fun e => coord_ne l q e.symm h0

/-- The piece left of the first centre and below the second is cut off by the upper curve across
the first hole, the curve over the gap after it and the lower curve across the second hole. -/
theorem exists_piece_first {k l : Fin g} (hl : (l : ℕ) + 1 = k) (hl0 : (l : ℕ) = 0) :
    ∃ q ∉ across g l 1 ∪ gap g k ∪ across g k (-1),
      Disjoint (connectedComponentIn (across g l 1 ∪ gap g k ∪ across g k (-1))ᶜ q)
        {q | (∃ i : Fin g, (i : ℕ) ≠ 0 ∧ (q : EuclideanSpace ℝ (Fin 3)) 0 = holeCentre g i) ∨
          q ∈ across g l 1 ∨ ((q : EuclideanSpace ℝ (Fin 3)) 1 = 0 ∧
            holeCentre g l ≤ (q : EuclideanSpace ℝ (Fin 3)) 0)} := by
  obtain ⟨p, hp0, hp1⟩ := exists_middle hl (s := -1) (by norm_num)
  have hr := holeRadius_pos k
  have hlk := holeCentre_pred hl
  rw [two_div_eq k] at hlk
  let W : Set (standard g) := {q | (q : EuclideanSpace ℝ (Fin 3)) 0 < holeCentre g l ∨
    (q : EuclideanSpace ℝ (Fin 3)) 0 < holeCentre g k ∧ (q : EuclideanSpace ℝ (Fin 3)) 1 < 0}
  have c0 := continuous_coord (g := g) 0
  have c1 := continuous_coord (g := g) 1
  have hW : IsOpen W := (isOpen_lt c0 continuous_const).union
    ((isOpen_lt c0 continuous_const).inter (isOpen_lt c1 continuous_const))
  have hcl : closure W ⊆ {q | (q : EuclideanSpace ℝ (Fin 3)) 0 ≤ holeCentre g l ∨
      (q : EuclideanSpace ℝ (Fin 3)) 0 ≤ holeCentre g k ∧
        (q : EuclideanSpace ℝ (Fin 3)) 1 ≤ 0} :=
    closure_minimal (fun q h => h.imp le_of_lt fun h => ⟨h.1.le, h.2.le⟩)
      ((isClosed_le c0 continuous_const).union
        ((isClosed_le c0 continuous_const).inter (isClosed_le c1 continuous_const)))
  have hp : p ∈ W := .inr ⟨by linarith, by linarith⟩
  have hpT : p ∉ across g l 1 ∪ gap g k ∪ across g k (-1) := by
    rintro ((h | h) | h)
    · linarith [h.1]
    · linarith [h.1]
    · linarith [h.1]
  refine ⟨p, hpT, (disjoint_left.2 fun q hq hq' => ?_).mono_left
    (isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hW
      ⟨p, mem_connectedComponentIn hpT, hp⟩ ?_)⟩
  · rcases hq' with ⟨i, hi0, hi⟩ | h | ⟨h1, h0⟩
    · have : holeCentre g k ≤ holeCentre g i := holeCentre_le_of_le (Fin.le_def.2 (by omega))
      rcases hq with h | ⟨h, -⟩ <;> linarith
    · rcases hq with h' | ⟨-, h'⟩ <;> linarith [h.1, h.2]
    · rcases hq with h | ⟨-, h⟩ <;> linarith
  · rintro q ⟨hq, hqC⟩
    have hqT := connectedComponentIn_subset _ _ hqC
    simp only [mem_compl_iff, mem_union, not_or] at hqT
    by_contra hW'
    simp only [W, mem_ofPred_eq, not_or, not_and, not_lt] at hW'
    obtain ⟨h3, h6⟩ := hW'
    rcases lt_trichotomy ((q : EuclideanSpace ℝ (Fin 3)) 1) 0 with hy | hy | hy
    · have h : (q : EuclideanSpace ℝ (Fin 3)) 0 ≤ holeCentre g k := by
        rcases hcl hq with h | ⟨h, -⟩ <;> linarith
      exact hqT.2 ⟨h.antisymm (not_lt.1 fun h' => (h6 h').not_gt hy), by linarith⟩
    · have h : (q : EuclideanSpace ℝ (Fin 3)) 0 ≤ holeCentre g k := by
        rcases hcl hq with h | ⟨h, -⟩ <;> linarith
      refine hqT.1.2 ⟨hy, ?_, h.lt_of_ne fun e => coord_ne k q e hy⟩
      rw [two_div_eq k, ← hlk]
      exact h3.lt_of_ne fun e => coord_ne l q e.symm hy
    · refine hqT.1.1 ⟨?_, by linarith⟩
      rcases hcl hq with h | ⟨-, h⟩
      · exact h.antisymm h3
      · exact absurd h hy.not_ge

/-- Homeomorphisms carry handle curves to handle curves. -/
theorem isHandleCurves_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
    {a b : Fin (n + 1) → Set X} {c : Fin n → Set X} {e : Fin (n + 1) → Set X}
    (h : IsHandleCurves a b c e) (f : X ≃ₜ Y) :
    IsHandleCurves (fun j => f '' a j) (fun j => f '' b j) (fun j => f '' c j)
      (fun j => f '' e j) := by
  have hd : ∀ {P Q : Set X}, Disjoint P Q → Disjoint (f '' P) (f '' Q) :=
    fun h => (disjoint_image_iff f.injective).2 h
  have hs : ∀ {P : Set X}, IsSimpleClosedCurve P → IsSimpleClosedCurve (f '' P) :=
    fun h => (isSimpleClosedCurve_image_homeomorph f _).2 h
  have hx : ∀ {P Q : Set X}, CrossOnce P Q → CrossOnce (f '' P) (f '' Q) :=
    fun h => (crossOnce_image_homeomorph f).2 h
  have hp : ∀ {P Q R U : Set X}, (∃ x ∉ P ∪ Q ∪ R,
      Disjoint (connectedComponentIn (P ∪ Q ∪ R)ᶜ x) U) → ∃ y ∉ f '' P ∪ f '' Q ∪ f '' R,
      Disjoint (connectedComponentIn (f '' P ∪ f '' Q ∪ f '' R)ᶜ y) (f '' U) := by
    rintro P Q R U ⟨x, hx, hU⟩
    simp only [← image_union]
    refine ⟨f x, f.injective.mem_set_image.not.2 hx, ?_⟩
    rw [← image_compl_eq f.bijective, ← f.image_connectedComponentIn hx]
    exact hd hU
  exact {
    isOfType := h.isOfType.of_homeomorph f
    isSimpleClosedCurve_ab := fun j => (h.isSimpleClosedCurve_ab j).imp hs hs
    isSimpleClosedCurve_c := fun j => hs (h.isSimpleClosedCurve_c j)
    isSimpleClosedCurve_e := fun j => hs (h.isSimpleClosedCurve_e j)
    e_zero := congrArg _ h.e_zero
    crossOnce_ab := fun j => hx (h.crossOnce_ab j)
    crossOnce_eb := fun j => hx (h.crossOnce_eb j)
    crossOnce_cb := fun j => (h.crossOnce_cb j).imp hx hx
    disjoint_handles := fun j j' hj => by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.disjoint_handles j j' hj
      exact ⟨hd h1, hd h2, hd h3, hd h4, hd h5, hd h6⟩
    disjoint_ae := fun j hj => hd (h.disjoint_ae j hj)
    disjoint_c := fun j => (h.disjoint_c j).imp (fun h j' => (h j').imp hd hd)
      fun h j' h1 h2 => hd (h j' h1 h2)
    disjoint_cc := fun j j' hj => hd (h.disjoint_cc j j' hj)
    pants_a := fun j => by simpa only [image_union, image_iUnion] using hp (h.pants_a j)
    pants_e := fun j => by simpa only [image_union, image_iUnion] using hp (h.pants_e j) }

/-- **Handle curves of the standard surface.** -/
theorem isHandleCurves_standard (n : ℕ) :
    IsHandleCurves (fun k => across (n + 1) k 1) (rim (n + 1)) (fun k : Fin n => gap (n + 1) k.succ)
      (fun k => across (n + 1) k (if (k : ℕ) = 0 then 1 else -1)) where
  isOfType := isOfType_of_homeomorph_standard (Homeomorph.refl _)
  isSimpleClosedCurve_ab k :=
    ⟨isSimpleClosedCurve_across k (by norm_num), isSimpleClosedCurve_rim k⟩
  isSimpleClosedCurve_c k := isSimpleClosedCurve_gap (by simp)
  isSimpleClosedCurve_e k := isSimpleClosedCurve_across k (by split_ifs <;> norm_num)
  e_zero := by simp
  crossOnce_ab k := (crossOnce_rim_across k (by norm_num)).symm
  crossOnce_eb k := (crossOnce_rim_across k (by split_ifs <;> norm_num)).symm
  crossOnce_cb k := ⟨(crossOnce_rim_pred_gap (by simp)).symm, (crossOnce_rim_gap _).symm⟩
  disjoint_handles k l h := ⟨disjoint_across h _ _, disjoint_across_rim h _, disjoint_rim h,
    disjoint_across h _ _, disjoint_across_rim h _, disjoint_across h _ _⟩
  disjoint_ae k h := by
    have : (k : ℕ) ≠ 0 := fun h' => h (Fin.ext h')
    simpa [this] using disjoint_across_neg k 1
  disjoint_c k := ⟨fun l => ⟨(disjoint_across_gap _ _ _).symm, (disjoint_across_gap _ _ _).symm⟩,
    fun l h1 h2 => disjoint_gap_rim h2.symm fun h => h1 (Fin.ext (by simpa using h))⟩
  disjoint_cc k l h := disjoint_gap fun h' => h (Fin.succ_injective _ h')
  pants_a k := by
    obtain ⟨p, hp, h⟩ := exists_piece (k := k.succ) (l := k.castSucc) (by simp) (s := 1)
      (by norm_num)
    refine ⟨p, hp, h.mono_right
      (union_subset (iUnion_subset fun i => ?_) (iUnion_subset fun i => ?_))⟩
    · rintro q (hq | hq) <;> exact .inl ⟨i, hq.1⟩
    · exact fun q hq => .inr hq.1
  pants_e k := by
    rcases Nat.eq_zero_or_pos (k : ℕ) with hk | hk
    · obtain ⟨p, hp, h⟩ := exists_piece_first (k := k.succ) (l := k.castSucc) (by simp) (by simpa)
      have h0 : ∀ i : Fin (n + 1), (i : ℕ) = 0 → i = k.castSucc :=
        fun i hi => Fin.ext (by simp [hi, hk])
      simp only [Fin.val_castSucc, hk, if_true, Fin.val_succ, Nat.succ_ne_zero, if_false]
      refine ⟨p, hp, h.mono_right
        (union_subset (iUnion_subset fun i => ?_) (iUnion_subset fun i => ?_))⟩
      · by_cases hi : (i : ℕ) = 0
        · rw [if_pos hi, union_self, h0 i hi]
          exact fun q hq => .inr (.inl hq)
        · rintro q (hq | hq) <;> exact .inl ⟨i, hi, hq.1⟩
      · refine fun q hq => .inr (.inr ⟨hq.1, ?_⟩)
        have h1 := holeCentre_le_of_le
          (show k.castSucc ≤ i.castSucc from Fin.le_def.2 (by simp [hk]))
        have h2 := holeCentre_pred (k := i.succ) (l := i.castSucc) (by simp)
        linarith [hq.2.1]
    · obtain ⟨p, hp, h⟩ := exists_piece (k := k.succ) (l := k.castSucc) (by simp) (s := -1)
        (by norm_num)
      simp only [Fin.val_castSucc, hk.ne', Fin.val_succ, Nat.succ_ne_zero, if_false]
      refine ⟨p, hp, h.mono_right
        (union_subset (iUnion_subset fun i => ?_) (iUnion_subset fun i => ?_))⟩
      · rintro q (hq | hq) <;> exact .inl ⟨i, hq.1⟩
      · exact fun q hq => .inr hq.1

end HandleCycles

/-- The cycles of the handles are preimages of the curves of the standard surface. -/
theorem IsHandleCycles.exists_homeomorph {S : Type*} [TopologicalSpace S] {g : ℕ} {U : Set S}
    {a b d e : Fin g → Set S} (h : IsHandleCycles U a b d e) :
    ∃ F : S ≃ₜ standard g,
      (∀ p ∈ closure U, ∀ k, holeCentre g k + holeRadius g < (F p : EuclideanSpace ℝ (Fin 3)) 0) ∧
      ∀ k : Fin g, b k = F ⁻¹' HandleCycles.rim g k ∧ d k = F ⁻¹' HandleCycles.across g k 1 ∧
        e k = F ⁻¹' HandleCycles.across g k (if (k : ℕ) = 0 then 1 else -1) ∧
        a k = F ⁻¹' if (k : ℕ) = 0 then HandleCycles.across g k 1 else HandleCycles.gap g k := by
  obtain ⟨F, D, hD, rfl, hU, h⟩ := h
  have : T2Space S := F.symm.t2Space
  refine ⟨F, fun p hp => hU p ?_, fun k => ?_⟩
  · have hc : IsClosed (D '' Metric.closedBall 0 1) :=
      ((isCompact_closedBall _ _).image hD.continuous).isClosed
    exact closure_minimal (image_mono Metric.ball_subset_closedBall) hc hp
  · have hd : d k = F ⁻¹' HandleCycles.across g k 1 := by
      rw [(h k).2.1]
      ext p
      simp [HandleCycles.across, holeCentre]
    refine ⟨(h k).1, hd, ?_⟩
    by_cases hk : (k : ℕ) = 0
    · rw [if_pos hk, if_pos hk, ((h k).2.2.1 hk).1, ((h k).2.2.1 hk).2]
      exact ⟨hd, hd⟩
    · rw [if_neg hk, if_neg hk, ((h k).2.2.2 hk).1, ((h k).2.2.2 hk).2]
      refine ⟨?_, rfl⟩
      ext p
      simp [HandleCycles.across, holeCentre]

/-- **The cycles of the handles are handle curves** of the closed surface. -/
theorem IsHandleCycles.isHandleCurves {S : Type*} [TopologicalSpace S] {n : ℕ} {U : Set S}
    {a b d e : Fin (n + 1) → Set S} (h : IsHandleCycles U a b d e) :
    Surface.IsHandleCurves d b (fun j : Fin n => a j.succ) e := by
  obtain ⟨F, -, h⟩ := h.exists_homeomorph
  convert HandleCycles.isHandleCurves_image (HandleCycles.isHandleCurves_standard n) F.symm using 1
  · exact funext fun k => (h k).2.1.trans (F.symm.image_eq_preimage_symm _).symm
  · exact funext fun k => (h k).1.trans (F.symm.image_eq_preimage_symm _).symm
  · refine funext fun k => (h k.succ).2.2.2.trans ?_
    rw [if_neg (by simp), F.symm.image_eq_preimage_symm]
    rfl
  · exact funext fun k => (h k).2.2.1.trans (F.symm.image_eq_preimage_symm _).symm

end FurtherTheory

end

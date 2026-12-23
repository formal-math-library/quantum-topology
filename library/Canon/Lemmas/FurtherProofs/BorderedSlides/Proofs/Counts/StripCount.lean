/-
Domains in the strip between a circle and its parallel.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.OldCounts

/-!
# Domains in the strip between a circle and its parallel

From the first generator of a pair to a second one, a domain of index one that avoids the tip is a
row of squares in the strip, and the two generators belong to one pair.

## Main results

* `FurtherProofs.BorderedSlides.IsTipSite.exists_strip`: these domains.
* `FurtherProofs.BorderedSlides.IsTipSite.ncard_strip`: their number.
-/

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {M : SquareMap} {t e : M.Dart} {ι κ : Type} {C : Curves M ι κ} {i j i' j' n : ℕ}

/-- The points of two generators in opposite orders belong to one pair, if the strip has few faces
around them. -/
theorem eq_of_strip {c : ℕ → ℤ} (hc : ∀ w, 0 ≤ c w) (h1 : j < i) (h2 : i' < j')
    (hpos : ∀ w, (i' < w ∧ w ≤ i ∨ j < w ∧ w ≤ j') → 1 ≤ c w)
    (hsum : c i + c (i + 1) + (c j + c (j + 1)) + (c i' + c (i' + 1) + (c j' + c (j' + 1))) ≤ 4) :
    i' = j ∧ j' = i := by
  have a := fun w (_ : w ∈ [i, i + 1, j, j + 1, i', i' + 1, j', j' + 1]) =>
    And.intro (hpos w) (hc w)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at a
  omega

/-- The point of a generator on the circle. -/
theorem HasPoints.sum_circle (hs : IsTipSite C t e) {F : Set (slid hs.canSlide).Dart}
    (hF : IsTuple (slidCurves hs.canSlide C) F) (hp : HasPoints hs.canSlide F i j)
    (hn : n ≤ circleLength e) : (∑ l ∈ Finset.range n, F.indicator 1
      ((turn (slid hs.canSlide) ^ l) (oldDart hs.canSlide e)) : ℤ) = if j < n then 1 else 0 := by
  refine hF.sum_indicator (N := circleLength e) (fun i hi j hj hij => ?_) hp.lt₂ ?_ hn
  · rw [turn_pow_circle _ C hs.beta_ne rfl, turn_pow_circle _ C hs.beta_ne rfl] at hij
    exact eq_of_turn_pow_circle i hi j hj (oldDart_injective _ hij)
  · rw [turn_pow_circle _ C hs.beta_ne rfl]
    exact hp.mem₂

namespace IsTipSite

section

variable (hs : IsTipSite C t e)
include hs

/-- Some steps along the strip. -/
theorem turn_pow_parallel (hn : j + n < circleLength e) :
    (turn (slid hs.canSlide) ^ n) (newDart hs.canSlide (circleDart e j) true) =
      newDart hs.canSlide (circleDart e (j + n)) true := by
  rw [← turn_pow_strip _ hn, ← turn_pow_strip _ (by omega), ← Equiv.Perm.mul_apply, ← pow_add,
    add_comm]

/-- Some steps along the circle. -/
theorem turn_pow_circleDart (j n : ℕ) :
    (turn (slid hs.canSlide) ^ n) (oldDart hs.canSlide (circleDart e j)) =
      oldDart hs.canSlide (circleDart e (j + n)) := by
  rw [turn_pow_circle _ C hs.beta_ne (beta_of_mem_side C (circleDart e j).2)]
  refine congrArg _ ?_
  show (turn M ^ n) ((turn M ^ j) e) = (turn M ^ (j + n)) e
  rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm]

/-- **The squares of the strip** are unmarked. -/
theorem isBand_strip (hn : j + n < circleLength e) :
    IsBand (slidCurves hs.canSlide C) (newDart hs.canSlide (circleDart e j) true) n where
  marked := by
    refine ⟨circleLength e - j, ?_⟩
    rw [← turn_pow_strip _ (by omega), ← Equiv.Perm.mul_apply, ← pow_add,
      Nat.sub_add_cancel (by omega), turn_pow_circleLength]
    exact (marked_betaEnd hs.canSlide hs.marked_beyond true).2
  unmarked l h1 h2 := by
    rw [hs.turn_pow_parallel (by omega)]
    rintro ⟨h3 | h3, -⟩
    · have := eq_of_turn_pow_circle (e := e) (j + l) (by omega) 0 (by omega) h3
      omega
    · have h4 := congrArg dartSign h3
      have h5 := dartSign_eq e
      rw [dartSign_sB, show (circleDart e (j + l) : M.Dart) = (turn M ^ (j + l)) e from rfl,
        dartSign_turn_pow] at h4
      omega
  free l hl := by
    rw [hs.turn_pow_parallel (by omega)]
    exact hs.free _ (beta_of_mem_side C (circleDart e (j + l)).2)

/-- The squares of the strip, along the circle. -/
theorem isBand_strip_sA (hn : j + n < circleLength e) :
    IsBand (slidCurves hs.canSlide C)
      ((slid hs.canSlide).sA (newDart hs.canSlide (circleDart e j) true)) n := by
  refine (isNiceMap_slidCurves hs).isBand_sA (hs.isBand_strip hn) (fun l _ => ?_)
    ⟨circleLength e - j, ?_⟩ <;> rw [sA_newDart_true, hs.turn_pow_circleDart]
  · exact hs.free _ (beta_of_mem_side C (circleDart e (j + l)).2)
  · have h1 : (circleDart e (j + (circleLength e - j)) : M.Dart) = e := by
      rw [Nat.add_sub_cancel' (by omega)]
      show (turn M ^ circleLength e) e = e
      rw [← circleDart_mod, Nat.mod_self]
      rfl
    rw [h1]
    exact .inr ⟨.inl rfl, hs.marked_beyond⟩

end

variable (hs : IsTipSite C t e) (hsign : dartSign e = -1) {F G : Set (slid hs.canSlide).Dart}
  (hF : IsTuple (slidCurves hs.canSlide C) F) (hG : IsTuple (slidCurves hs.canSlide C) G)
  (hp : HasPoints hs.canSlide F i j) (hq : HasPoints hs.canSlide G i' j')
  {u : (slid hs.canSlide).Dart → ℤ}
include hsign hF hG hp hq

/-- **The values in the strip** between the points of two generators. -/
theorem one_le_strip (hu : IsDomain (slidCurves hs.canSlide C).free F G u)
    (h0 : u (oldDart hs.canSlide (M.sB t)) = 0) (h1 : u (oldDart hs.canSlide (M.fB e)) = 0) (w : ℕ)
    (hw : i' < w ∧ w ≤ i ∨ j < w ∧ w ≤ j') :
    1 ≤ u ((turn (slid hs.canSlide) ^ w) (oldDart hs.canSlide e)) := by
  obtain ⟨g1, -, g2⟩ := hs.gap_eq_zero hu
  have hi := hp.lt₁
  have hj' := hq.lt₂
  have hfree : ∀ i : ℕ, (circleDart e i : M.Dart) ∈ C.free := fun i =>
    hs.free _ (beta_of_mem_side C (circleDart e i).2)
  rcases hw with hw | hw
  · have h2 := hu.drop_turn_pow_sum (a := newDart hs.canSlide (slideEnd e false) true)
      (n := w) fun i hi => by
        rw [turn_pow_strip _ (by omega)]
        exact hfree i
    have h3 : u (newDart hs.canSlide (slideEnd e false) false) = 0 := by
      rw [← h0, ← hu.sB, sB_slideEnd]
      rfl
    have h4 : dartSign (slideEnd e false : M.Dart) = -1 := hsign
    rw [hp.sum_parallel _ hF (by omega), hq.sum_parallel _ hG (by omega), if_neg (by omega),
      if_pos hw.1, g1, fB_newDart, Bool.not_true, h3, dartSign_newDart_true, h4,
      turn_pow_strip _ (by omega)] at h2
    have h5 := hu.nonneg (newDart hs.canSlide (circleDart e w) false)
    have h6 := hu.sA (newDart hs.canSlide (circleDart e w) true)
    rw [turn_pow_circle _ C hs.beta_ne rfl]
    rw [fB_newDart, Bool.not_true] at h2
    rw [sA_newDart_true] at h6
    have h7 : u (oldDart hs.canSlide ((turn M ^ w) e)) = _ := h6
    omega
  · have h2 := hu.drop_turn_pow_sum (a := oldDart hs.canSlide e) (n := w) fun i hi => by
      rw [turn_pow_circle _ C hs.beta_ne rfl]
      exact hfree i
    rw [hp.sum_circle hs hF (by omega), hq.sum_circle hs hG (by omega), if_pos hw.1,
      if_neg (by omega), g2, fB_oldDart, h1, dartSign_oldDart, hsign] at h2
    have h5 := hu.nonneg ((slid hs.canSlide).fB
      ((turn (slid hs.canSlide) ^ w) (oldDart hs.canSlide e)))
    omega

omit hsign hF hG hp hq in
/-- The values on the two sides of the alpha edges in the strip. -/
theorem strip_eq (hu : IsDomain (slidCurves hs.canSlide C).free F G u) (hn : n ≤ circleLength e) :
    u ((turn (slid hs.canSlide) ^ n) (newDart hs.canSlide (slideEnd e false) true)) =
      u ((turn (slid hs.canSlide) ^ n) (oldDart hs.canSlide e)) := by
  rw [turn_pow_circle _ C hs.beta_ne rfl]
  rcases hn.lt_or_eq with hn | rfl
  · rw [turn_pow_strip _ hn, ← hu.sA, sA_newDart_true]
    rfl
  · have h1 : (turn M ^ circleLength e) e = e := by
      rw [← circleDart_mod, Nat.mod_self]
      rfl
    rw [turn_pow_circleLength, h1, (hs.gap_eq_zero hu).2.1, (hs.gap_eq_zero hu).2.2]

/-- The points of the two generators belong to one pair. -/
theorem eq_of_strip (hu : IsDomain (slidCurves hs.canSlide C).free F G u) (hw : weight F G u ≤ 4)
    (h0 : u (oldDart hs.canSlide (M.sB t)) = 0) (h1 : u (oldDart hs.canSlide (M.fB e)) = 0)
    (hij : j < i) (hij' : i' < j') : i' = j ∧ j' = i := by
  have key : ∀ {F : Set (slid hs.canSlide).Dart}, IsTuple (slidCurves hs.canSlide C) F → ∀ {i j},
      HasPoints hs.canSlide F i j →
        u ((turn (slid hs.canSlide) ^ i) (oldDart hs.canSlide e)) +
          u ((turn (slid hs.canSlide) ^ (i + 1)) (oldDart hs.canSlide e)) +
        (u ((turn (slid hs.canSlide) ^ j) (oldDart hs.canSlide e)) +
          u ((turn (slid hs.canSlide) ^ (j + 1)) (oldDart hs.canSlide e))) ≤ dartSum F u :=
    fun {F} hF {i j} hp => by
      have h2 := sum_around_le hu.nonneg [newDart hs.canSlide (circleDart e i) true,
        oldDart hs.canSlide (circleDart e j)] F (by
          simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
          exact ⟨hF.crossing_subset hp.mem₁, hF.crossing_subset hp.mem₂⟩) (by
          simpa using fun h => not_atCrossing_newDart hs.canSlide (mem_crossing_comm.1 h))
      have h3 := hs.strip_eq hu hp.lt₁.le
      have h4 : u (turn (slid hs.canSlide) (newDart hs.canSlide (circleDart e i) true)) =
          u ((turn (slid hs.canSlide) ^ (i + 1)) (oldDart hs.canSlide e)) := by
        rw [← hs.strip_eq hu (n := i + 1) hp.lt₁, pow_succ', Equiv.Perm.mul_apply,
          turn_pow_strip _ hp.lt₁]
      have h5 : (turn (slid hs.canSlide) ^ j) (oldDart hs.canSlide e) =
        oldDart hs.canSlide (circleDart e j) := turn_pow_circle _ C hs.beta_ne rfl j
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        hu.around_eq] at h2
      rw [turn_pow_strip _ hp.lt₁] at h3
      rw [pow_succ' _ j, Equiv.Perm.mul_apply, h5, ← h3, ← h4]
      have := hu.nonneg
      have n1 := this ((slid hs.canSlide).fB (newDart hs.canSlide (circleDart e i) true))
      have n2 := this ((slid hs.canSlide).fB
        (turn (slid hs.canSlide) (newDart hs.canSlide (circleDart e i) true)))
      have n3 := this ((slid hs.canSlide).fB (oldDart hs.canSlide (circleDart e j)))
      have n4 := this ((slid hs.canSlide).fB
        (turn (slid hs.canSlide) (oldDart hs.canSlide (circleDart e j))))
      linarith
  refine BorderedSlides.eq_of_strip (c := fun w => u ((turn (slid hs.canSlide) ^ w)
    (oldDart hs.canSlide e))) (fun _ => hu.nonneg _) hij hij'
    (hs.one_le_strip hsign hF hG hp hq hu h0 h1) ?_
  have := dartSum_nonneg hu.nonneg (bigonDarts (slid hs.canSlide))
  have h2 := key hF hp
  have h3 := key hG hq
  unfold weight at hw
  linarith

omit hsign hF hG hp hq in
/-- The two points of a generator are different. -/
theorem pairwise_points (i j : ℕ) : [newDart hs.canSlide (circleDart e i) true,
    oldDart hs.canSlide (circleDart e j)].Pairwise fun x y => y ∉ crossing x := by
  simpa using fun h => not_atCrossing_newDart hs.canSlide (mem_crossing_comm.1 h)

omit hsign hF hp hq in
/-- The two points of a generator, if another one has them in the opposite order. -/
theorem mem_sdiff_points (hp : HasPoints hs.canSlide F i j) (hq : HasPoints hs.canSlide G j i)
    (hij : j ≠ i) : ∀ x ∈ [newDart hs.canSlide (circleDart e i) true,
      oldDart hs.canSlide (circleDart e j)], x ∈ F \ G := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨⟨hp.mem₁, fun h => hij (hq.unique _ hG ⟨hp.lt₁, hq.lt₂, h, hq.mem₂⟩).1⟩,
    hp.mem₂, fun h => hij (hq.unique _ hG ⟨hq.lt₁, hp.lt₂, hq.mem₁, h⟩).2.symm⟩

omit hsign hF hG hp hq in
/-- The two generators of a pair. -/
theorem differ_swapDart (hF : IsTuple (slidCurves hs.canSlide C) F)
    (hp : HasPoints hs.canSlide F i j) (hij : j ≠ i) : Differ F (swapDart hs.canSlide '' F)
      [newDart hs.canSlide (circleDart e i) true, oldDart hs.canSlide (circleDart e j)]
      [newDart hs.canSlide (circleDart e j) true, oldDart hs.canSlide (circleDart e i)] := by
  obtain ⟨hG, hq⟩ := isTuple_swapDart hs.canSlide hs hF hp
  have key : ∀ {F : Set (slid hs.canSlide).Dart}, IsTuple (slidCurves hs.canSlide C) F → ∀ {i j},
      HasPoints hs.canSlide F i j → ∀ x ∈ F,
        (∀ z ∈ [newDart hs.canSlide (circleDart e i) true, oldDart hs.canSlide (circleDart e j)],
          x ∉ crossing z) → x ∈ swapDart hs.canSlide '' F := fun {F} hF {i j} hp => by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    have hb : ∀ x : M.side e, C.beta x = C.beta e := fun x => beta_of_mem_side C x.2
    refine dart_cases hs.canSlide (fun x => ⟨fun k hx h => ?_, fun hx h => ?_, fun hx h => ?_⟩)
      fun x h1 h2 hx _ => ⟨_, hx, swapDart_of_notMem hs.canSlide h1 h2⟩
    · exact absurd (hF.beta_unique _ hp.mem₁ _ hx rfl) h.1
    · exact absurd (hF.beta_unique _ hp.mem₂ _ hx ((hb _).trans (hb x).symm)) h.2
    · exact absurd (hF.beta_unique _ hp.mem₂ _ hx ((hb _).trans ((C.beta_fB x).trans (hb x)).symm))
        h.2
  refine hF.differ hG (hs.mem_sdiff_points hG hp hq hij) (hs.mem_sdiff_points hF hq hp hij.symm)
    (hs.pairwise_points i j) (hs.pairwise_points j i) (key hF hp) fun y hy h => ?_
  rw [← image_swapDart_swapDart hs.canSlide F]
  exact key hG hq y hy h

omit hsign hF hG hp hq in
/-- The corners of a row of the strip. -/
theorem differ_strip (hF : IsTuple (slidCurves hs.canSlide C) F)
    (hp : HasPoints hs.canSlide F i j) (hij : j < i) : Differ F (swapDart hs.canSlide '' F)
      [(turn (slid hs.canSlide) ^ (i - j)) (newDart hs.canSlide (circleDart e j) true),
        (slid hs.canSlide).sA (newDart hs.canSlide (circleDart e j) true)]
      [newDart hs.canSlide (circleDart e j) true, (turn (slid hs.canSlide) ^ (i - j))
        ((slid hs.canSlide).sA (newDart hs.canSlide (circleDart e j) true))] := by
  have h1 : j + (i - j) = i := by omega
  rw [sA_newDart_true, hs.turn_pow_parallel (h1.trans_lt hp.lt₁), hs.turn_pow_circleDart, h1]
  exact hs.differ_swapDart hF hp hij.ne

omit hsign hF hG hp hq in
/-- The strip lies between two different curves. -/
theorem beta_strip (j : ℕ) : (slidCurves hs.canSlide C).beta
    ((slid hs.canSlide).sA (newDart hs.canSlide (circleDart e j) true)) ≠
      (slidCurves hs.canSlide C).beta (newDart hs.canSlide (circleDart e j) true) := by
  rw [sA_newDart_true]
  exact fun h => hs.beta_ne (h.symm.trans (beta_of_mem_side C (circleDart e j).2))

omit hF hG hp hq in
/-- The sign in the strip. -/
theorem dartSign_strip (j : ℕ) : dartSign (newDart hs.canSlide (circleDart e j) true) = 1 := by
  have h1 : dartSign (circleDart e j : M.Dart) = -1 := (dartSign_turn_pow j e).trans hsign
  rw [dartSign_newDart_true, h1, neg_neg]

/-- **The domains in the strip.** -/
theorem exists_strip (hu : IsDomain (slidCurves hs.canSlide C).free F G u) (hw : weight F G u ≤ 4)
    (h1 : u (oldDart hs.canSlide (M.fB e)) = 0) (hij : j < i) (hij' : i' < j') :
    weight F G u = 4 ∧ G = swapDart hs.canSlide '' F ∧
      u = row (newDart hs.canSlide (circleDart e j) true) (i - j) := by
  have h0 : u (oldDart hs.canSlide (M.sB t)) = 0 := by
    by_contra h2
    obtain ⟨-, n, hn, hXY, -⟩ := (hs.isTip_left hsign).exists_band (isNiceMap_slidCurves hs)
      hF hG hu hw h2
    obtain ⟨k, -, -, -, h3, -⟩ := hs.exists_left hsign hG ⟨n, hn, hXY⟩
    refine not_atCrossing_newDart hs.canSlide (hF.beta_unique _ h3 _ hp.mem₁ ?_)
    exact (beta_turn_pow C k _).trans (C.beta_sB t)
  obtain ⟨rfl, rfl⟩ := hs.eq_of_strip hsign hF hG hp hq hu hw h0 h1 hij hij'
  have hi := hp.lt₁
  have h2 := hs.mem_sdiff_points hG hp hq hij.ne
  have h3 := hs.mem_sdiff_points hF hq hp hij.ne'
  have h4 : 4 ≤ dartSum (bigonDarts (slid hs.canSlide)) u +
      [newDart hs.canSlide (circleDart e j') true, oldDart hs.canSlide (circleDart e i')].length +
        [newDart hs.canSlide (circleDart e i') true,
          oldDart hs.canSlide (circleDart e j')].length := by
    have := dartSum_nonneg hu.nonneg (bigonDarts (slid hs.canSlide))
    simp only [List.length_cons, List.length_nil]
    omega
  have hFG := hu.differ hF hG hw h2 h3 (hs.pairwise_points _ _) (hs.pairwise_points _ _) h4
  obtain rfl := hFG.eq_right (hs.differ_swapDart hF hp hij.ne)
  refine ⟨(hu.points_of_weight hF hG hw h2 h3 (hs.pairwise_points _ _) (hs.pairwise_points _ _)
    h4).1, rfl, IsDomain.eq_row (isNiceMap_slidCurves hs) (hs.isBand_strip (by omega))
      (hs.isBand_strip_sA (by omega)) (hs.beta_strip _) (hs.dartSign_strip hsign _)
      (hs.differ_strip hF hp hij) hu fun l h6 h7 => ?_⟩
  have h8 := hs.one_le_strip hsign hF hG hp hq hu h0 h1 (i' + l) (.inl (by omega))
  rwa [← hs.strip_eq hu (by omega), turn_pow_strip _ (by omega),
    ← hs.turn_pow_parallel (by omega)] at h8

open Classical in
/-- **The number of domains in the strip.** -/
theorem ncard_strip {σ : Type} {z : σ → M.Dart} (hz : ∀ l, z l ∉ C.free) (f : σ → ℤ) {c : ℤ}
    (hc : c ≤ 4) (hij : j < i) (hij' : i' < j') :
    {u ∈ rigid (slidCurves hs.canSlide C).free (fun l => oldDart hs.canSlide (z l)) f c F G |
      u (oldDart hs.canSlide (M.fB e)) = 0}.ncard =
        if (f = 0 ∧ c = 4) ∧ G = swapDart hs.canSlide '' F then 1 else 0 := by
  have hn : j + (i - j) < circleLength e := by
    have := hp.lt₁
    omega
  refine ncard_eq_ite ?_ ⟨?_, ?_⟩
  · rintro u ⟨⟨hu, -, hw⟩, h1⟩ v ⟨⟨hv, -, hw'⟩, h1'⟩
    exact (hs.exists_strip hsign hF hG hp hq hu (hw.trans_le hc) h1 hij hij').2.2.trans
      (hs.exists_strip hsign hF hG hp hq hv (hw'.trans_le hc) h1' hij hij').2.2.symm
  · rintro ⟨u, ⟨hu, hf, hw⟩, h1⟩
    obtain ⟨h2, h3, rfl⟩ := hs.exists_strip hsign hF hG hp hq hu (hw.trans_le hc) h1 hij hij'
    refine ⟨⟨funext fun l => ?_, hw.symm.trans h2⟩, h3⟩
    rw [← hf, row, Pi.add_apply, (hs.isBand_strip hn).eq_zero (.inr (hz l)),
      (hs.isBand_strip_sA hn).eq_zero (.inr (hz l))]
    rfl
  · rintro ⟨⟨rfl, rfl⟩, rfl⟩
    refine ⟨_, row_mem_rigid (isNiceMap_slidCurves hs) (hs.isBand_strip hn) (hs.isBand_strip_sA hn)
      (hs.beta_strip _) (hs.dartSign_strip hsign _) (hs.differ_strip hF hp hij) hF hG hz
      (by omega), ?_⟩
    have h1 := fB_notMem_side (self_mem_side e)
    have h2 : ∀ x ∉ M.side e, ∀ l, oldDart hs.canSlide x ≠ oldDart hs.canSlide (circleDart e l) :=
      fun x hx l h => hx (oldDart_injective _ h ▸ (circleDart e l).2)
    rw [row, Pi.add_apply, band_eq_zero_of_beta (C := slidCurves hs.canSlide C), zero_add, band]
    · refine Finset.sum_eq_zero fun l _ => ?_
      rw [sA_newDart_true, hs.turn_pow_circleDart, hs.sB_tip, single_of_ne (h2 _ h1 _),
        single_of_ne (h2 _ (mt (sB_mem_side e).1 h1) _), add_zero]
    · exact fun h => hs.beta_ne (h.symm.trans (C.beta_fB e))

end IsTipSite

end FurtherProofs.BorderedSlides

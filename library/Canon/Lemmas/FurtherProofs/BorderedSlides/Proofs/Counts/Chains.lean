/-
Old generators joined through the pairs after a slide.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.Push
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.Replace
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.SiteCount
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.StripCount

/-!
# Old generators joined through the pairs

After a slide two old generators are joined by a domain into a pair and one out of it, or by such
domains and one with the tip between two pairs, exactly if before the slide a domain that contains
the square joins them.

## Main results

* `FurtherProofs.BorderedSlides.IsTipSite.rowJoins_iff`: chains through one pair.
* `FurtherProofs.BorderedSlides.IsTipSite.shellJoins_iff`: chains through two pairs.
-/

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {M : SquareMap} {t e : M.Dart} {ι κ : Type} {C : Curves M ι κ} {i j i' j' k l : ℕ}

/-- The other points are common. -/
theorem Differ.mem_iff {X Y : Set M.Dart} {p q : List M.Dart} (h : Differ X Y p q) {d : M.Dart}
    (hp : ∀ x ∈ p, d ∉ crossing x) (hq : ∀ x ∈ q, d ∉ crossing x) : d ∈ X ↔ d ∈ Y := by
  classical
  have h1 := h d
  rw [pts_eq_zero hp, pts_eq_zero hq, add_zero, add_zero] at h1
  by_cases h2 : d ∈ X <;> by_cases h3 : d ∈ Y <;> simp [h2, h3] at h1 ⊢

/-- Two generators with the same difference, written in another way. -/
theorem Differ.of_pts {X Y : Set M.Dart} {p q p' q' : List M.Dart} (h : Differ X Y p q)
    (hpq : ∀ d, pts p d + pts q' d = pts p' d + pts q d) : Differ X Y p' q' := fun d => by
  linear_combination h d + hpq d

namespace IsTipSite

variable (hs : IsTipSite C t e)

section

include hs

/-- The crossings on the circle are not on the curve that is slid. -/
theorem notMem_crossing_circle {x : (slid hs.canSlide).Dart}
    (hx : slidBeta hs.canSlide C x = C.beta t) (i : ℕ) :
    oldDart hs.canSlide (circleDart e i) ∉ crossing x :=
  notMem_crossing_of_beta (C := slidCurves hs.canSlide C) fun h =>
    hs.beta_ne (hx.symm.trans (h.symm.trans (beta_of_mem_side C (circleDart e i).2)))

/-- The labels along the row beyond the square. -/
theorem slidBeta_src (i : ℕ) : slidBeta hs.canSlide C
      (oldDart hs.canSlide ((turn M ^ i) (M.sB t))) = C.beta t ∧
    slidBeta hs.canSlide C (oldDart hs.canSlide ((turn M ^ i) t)) = C.beta t := by
  rw [slidBeta_oldDart, slidBeta_oldDart, beta_turn_pow, beta_turn_pow, C.beta_sB, and_self]

/-- The point of a generator on the circle. -/
theorem exists_circleDart_mem {X : Set M.Dart} (hX : IsTuple C X) :
    ∃ i < circleLength e, (circleDart e i : M.Dart) ∈ X := by
  obtain ⟨y, hy, hyb⟩ := hX.beta_exists _ hs.full
  have key : ∀ {y}, y ∈ X → y ∈ M.side e → ∃ i < circleLength e, (circleDart e i : M.Dart) ∈ X :=
    fun {y} hy h => by
      obtain ⟨i, hi, rfl | rfl⟩ := exists_circleDart h
      exacts [⟨i, hi, hy⟩, ⟨i, hi, by simpa using hX.fA_mem _ hy⟩]
  exact (hs.mem_side_of_beta hyb).elim (key hy) (key (hX.fB_mem _ hy))

/-- The alpha curves along the row through the square. -/
theorem alpha_row (hU : ∀ l ≤ k, ¬ M.marked ((turn M ^ l) (M.sB t))) :
    C.alpha (circleDart e k) = C.alpha ((turn M ^ k) (M.sB t)) := by
  rw [← C.alpha_sA ((turn M ^ k) (M.sB t)), hs.nice.sA_turn_pow (n := k) (fun j _ => hU j) le_rfl,
    ← hs.eq_sA]
  rfl

/-- The alpha curves along the row through the square, in the other direction. -/
theorem alpha_row_sB (hV : ∀ m ≤ l, ¬ M.marked ((turn M ^ m) t)) (hl : l + i + 1 = circleLength e) :
    C.alpha (circleDart e i) = C.alpha ((turn M ^ l) t) := by
  have h1 := fA_turn_pow_sB (e := e) (l := l) (by omega)
  rw [show circleLength e - 1 - l = i by omega] at h1
  rw [← h1, C.alpha_fA, ← C.alpha_sA ((turn M ^ l) t),
    hs.nice.sA_turn_pow (n := l) (fun j _ => hV j) le_rfl, hs.sA_eq]

/-- The alpha curves along the squares beyond the tip. -/
theorem alpha_tip (hW : ∀ m ≤ l, ¬ M.marked ((turn M ^ m) (M.fB e)))
    (hl : l + i + 1 = circleLength e) : C.alpha (circleDart e i) = C.alpha (circleDart e l) := by
  have h1 := fA_turn_pow_sB (e := e) (l := l) (by omega)
  rw [show circleLength e - 1 - l = i by omega] at h1
  have h2 := fB_turn_zpow l e
  have h3 := fB_turn_zpow l (M.sB e)
  rw [zpow_natCast] at h2 h3
  have h4 := hs.nice.sA_turn_pow (n := l) (fun j _ => hW j) le_rfl
  rw [hs.tip, M.sB_fB, ← h2, ← h3] at h4
  have h5 := congrArg C.alpha h4
  rw [C.alpha_sA, C.alpha_fB, C.alpha_fB, ← C.alpha_fA ((turn M ^ l) (M.sB e)), h1] at h5
  exact h5.symm

end

variable (hsign : dartSign e = -1) {X Y : Set M.Dart}
include hsign

section Pairs

variable {F G : Set (slid hs.canSlide).Dart} (hF : IsTuple (slidCurves hs.canSlide C) F)
  (hp : HasPoints hs.canSlide F i j)
include hF hp

/-- **Into a pair**: the difference on the old map. -/
theorem left_differ (hX : IsTuple C X) (h : Joins (oldDart hs.canSlide (M.sB t))
    (oldDart hs.canSlide '' X) (swapDart hs.canSlide '' F)) :
    (∀ l ≤ j, ¬ M.marked ((turn M ^ l) (M.sB t))) ∧ (circleDart e i : M.Dart) ∈ X ∧
      Differ X (crossDart hs.canSlide '' F) [(turn M ^ j) (M.sB t)]
        [(circleDart e j : M.Dart)] := by
  obtain ⟨hG, hq⟩ := isTuple_swapDart hs.canSlide hs hF hp
  obtain ⟨k, hk, hU, hXG, -, h1⟩ := hs.exists_left hsign hG h
  obtain ⟨rfl, -⟩ := hq.unique _ hG ⟨hk, hq.lt₂, h1, hq.mem₂⟩
  refine ⟨hU, ?_, ?_⟩
  · exact (oldDart_injective _).mem_set_image.1 ((hXG.mem_iff
      (List.forall_mem_singleton.2 (hs.notMem_crossing_circle (hs.slidBeta_src j).1 i))
      (List.forall_mem_singleton.2 (hs.notMem_crossing_circle rfl i))).2 hq.mem₂)
  · have h2 := hXG.image_crossDart hs.canSlide ((isTuple_oldDart_iff _).2 hX) hG
    rw [image_crossDart_oldDart, image_crossDart_swapDart] at h2
    exact h2.congr rfl (by simp)

/-- **Out of a pair**: the difference on the old map. -/
theorem right_differ (hY : IsTuple C Y) (h : Joins (newDart hs.canSlide (slideEnd e true) false)
    F (oldDart hs.canSlide '' Y)) : ∃ l, l + i + 1 = circleLength e ∧
    (∀ m ≤ l, ¬ M.marked ((turn M ^ m) t)) ∧
      Differ (crossDart hs.canSlide '' F) Y [(circleDart e i : M.Dart)] [(turn M ^ l) t] := by
  obtain ⟨l, hl, hV, hFY, h1, -⟩ := hs.exists_right hsign hF h
  obtain ⟨rfl, -⟩ := hp.unique _ hF ⟨by omega, hp.lt₂, h1, hp.mem₂⟩
  refine ⟨l, by omega, hV, ?_⟩
  have h2 := hFY.image_crossDart hs.canSlide hF ((isTuple_oldDart_iff _).2 hY)
  rw [image_crossDart_oldDart] at h2
  exact h2.congr (by simp) rfl

/-- **Between two pairs**: the difference on the old map. -/
theorem tip_differ (hG : IsTuple (slidCurves hs.canSlide C) G) (hq : HasPoints hs.canSlide G i' j')
    (h : Joins (oldDart hs.canSlide (M.fB e)) F (swapDart hs.canSlide '' G)) :
    j' = i ∧ j + i' + 1 = circleLength e ∧ (∀ l ≤ j, ¬ M.marked ((turn M ^ l) (M.fB e))) ∧
      Differ (crossDart hs.canSlide '' F) (crossDart hs.canSlide '' G) [(circleDart e j : M.Dart)]
        [(circleDart e i' : M.Dart)] := by
  obtain ⟨hG', hq'⟩ := isTuple_swapDart hs.canSlide hs hG hq
  obtain ⟨n, hn, hW, hFG, h1, h2⟩ := hs.exists_tip hsign hF hG' h
  obtain ⟨-, rfl⟩ := hp.unique _ hF ⟨hp.lt₁, hn, hp.mem₁, h1⟩
  obtain ⟨-, rfl⟩ := hq'.unique _ hG' ⟨hq'.lt₁, by omega, hq'.mem₁, h2⟩
  have h3 := (hFG.mem_iff ?_ ?_).1 hp.mem₁
  · refine ⟨(hq'.unique _ hG' ⟨hp.lt₁, hq'.lt₂, h3, hq'.mem₂⟩).1, by omega, hW, ?_⟩
    have h4 := hFG.image_crossDart hs.canSlide hF hG'
    rwa [image_crossDart_swapDart] at h4
  all_goals exact List.forall_mem_singleton.2 (not_atCrossing_newDart _)

/-! ### Construction of pairs -/

omit hsign hF hp in
/-- **A pair after an old generator.** -/
theorem exists_left_joins (hX : IsTuple C X) (hU : ∀ l ≤ k, ¬ M.marked ((turn M ^ l) (M.sB t)))
    (hk : (turn M ^ k) (M.sB t) ∈ X) (hi : (circleDart e i : M.Dart) ∈ X)
    (hi' : i < circleLength e) : ∃ F, IsTuple (slidCurves hs.canSlide C) F ∧
      HasPoints hs.canSlide F i k ∧ Joins (oldDart hs.canSlide (M.sB t)) (oldDart hs.canSlide '' X)
        (swapDart hs.canSlide '' F) := by
  have hne : newDart hs.canSlide (circleDart e k) true ∉
      crossing (oldDart hs.canSlide ((turn M ^ k) (M.sB t))) := not_atCrossing_newDart _
  obtain ⟨G, hG, hXG⟩ := ((isTuple_oldDart_iff hs.canSlide).2 hX).exists_replace
    (Set.mem_image_of_mem _ hk) (y := newDart hs.canSlide (circleDart e k) true)
    (hs.free _ (beta_of_mem_side C (circleDart e k).2)) hne (hs.alpha_row hU)
    (hs.slidBeta_src k).1.symm
  have hq : HasPoints hs.canSlide G k i :=
    ⟨lt_circleLength hs.marked_side (hs.not_marked_circle hU), hi',
      (hXG.symm.mem (List.mem_singleton_self _) (List.forall_mem_singleton.2 hne)).1,
      (hXG.mem_iff (List.forall_mem_singleton.2 (hs.notMem_crossing_circle (hs.slidBeta_src k).1 i))
        (List.forall_mem_singleton.2 (hs.notMem_crossing_circle rfl i))).1
          (Set.mem_image_of_mem _ hi)⟩
  obtain ⟨hF, hp⟩ := isTuple_swapDart hs.canSlide hs hG hq
  refine ⟨_, hF, hp, ?_⟩
  rw [image_swapDart_swapDart]
  exact hs.joins_left hU hXG

omit hsign in
/-- **An old generator after a pair.** -/
theorem exists_right_joins (hV : ∀ m ≤ l, ¬ M.marked ((turn M ^ m) t))
    (hl : l + i + 1 = circleLength e) : ∃ Y, IsTuple C Y ∧
      Joins (newDart hs.canSlide (slideEnd e true) false) F (oldDart hs.canSlide '' Y) := by
  have hne : oldDart hs.canSlide ((turn M ^ l) t) ∉
      crossing (newDart hs.canSlide (circleDart e i) true) := fun h =>
    not_atCrossing_newDart _ (mem_crossing_comm.1 h)
  have hfree : (turn M ^ l) t ∈ C.free := by
    simpa using hs.free_src _ (.inr rfl) l (by simpa using hV)
  obtain ⟨G, hG, hFG⟩ := hF.exists_replace hp.mem₁ (y := oldDart hs.canSlide ((turn M ^ l) t))
    hfree hne (hs.alpha_row_sB hV hl).symm (hs.slidBeta_src l).2
  have h1 := (hFG.symm.mem (List.mem_singleton_self _) (List.forall_mem_singleton.2 hne)).1
  obtain ⟨Y, hY, rfl⟩ := exists_eq_oldDart hs.canSlide hG fun x k hx =>
    not_atCrossing_newDart _ (hG.beta_unique _ h1 _ hx (hs.slidBeta_src l).2)
  refine ⟨Y, hY, hs.joins_right hV ?_⟩
  rwa [show circleLength e - 1 - l = i by omega]

omit hsign in
/-- **A pair after a pair.** -/
theorem exists_tip_joins (hW : ∀ m ≤ j, ¬ M.marked ((turn M ^ m) (M.fB e)))
    (hj : j + i' + 1 = circleLength e) (hne : i' ≠ j) : ∃ G, IsTuple (slidCurves hs.canSlide C) G ∧
      HasPoints hs.canSlide G i' i ∧
        Joins (oldDart hs.canSlide (M.fB e)) F (swapDart hs.canSlide '' G) := by
  have hne' : oldDart hs.canSlide (circleDart e i') ∉
      crossing (oldDart hs.canSlide (circleDart e j)) := fun h =>
    hne (eq_of_atCrossing hp.lt₂ (by omega) ((atCrossing_oldDart _).1 h)).symm
  have hb : ∀ x : M.side e, C.beta x = C.beta e := fun x => beta_of_mem_side C x.2
  obtain ⟨G, hG, hFG⟩ := hF.exists_replace hp.mem₂ (y := oldDart hs.canSlide (circleDart e i'))
    (hs.free _ (hb _)) hne' (hs.alpha_tip hW hj) ((hb _).trans (hb _).symm)
  have hq : HasPoints hs.canSlide G i i' := ⟨hp.lt₁, by omega,
    (hFG.mem_iff (List.forall_mem_singleton.2 (not_atCrossing_newDart _))
      (List.forall_mem_singleton.2 (not_atCrossing_newDart _))).1 hp.mem₁,
    (hFG.symm.mem (List.mem_singleton_self _) (List.forall_mem_singleton.2 hne')).1⟩
  obtain ⟨hG', hq'⟩ := isTuple_swapDart hs.canSlide hs hG hq
  refine ⟨_, hG', hq', ?_⟩
  rw [image_swapDart_swapDart]
  refine hs.joins_tip hp.lt₂ hW ?_
  rwa [show circleLength e - 1 - j = i' by omega]

end Pairs

/-! ### Chains -/

/-- **Chains through one pair.** -/
theorem rowJoins_iff (hX : IsTuple C X) (hY : IsTuple C Y) : RowJoins t e X Y ↔
    ∃ F, (IsTuple (slidCurves hs.canSlide C) F ∧ IsFirst hs.canSlide F) ∧
      Joins (oldDart hs.canSlide (M.sB t)) (oldDart hs.canSlide '' X) (swapDart hs.canSlide '' F) ∧
        Joins (newDart hs.canSlide (slideEnd e true) false) F (oldDart hs.canSlide '' Y) := by
  have key : ∀ {F}, IsTuple (slidCurves hs.canSlide C) F → ∀ {i j}, HasPoints hs.canSlide F i j →
      Joins (oldDart hs.canSlide (M.sB t)) (oldDart hs.canSlide '' X)
        (swapDart hs.canSlide '' F) → ∀ {Y}, IsTuple C Y →
      Joins (newDart hs.canSlide (slideEnd e true) false) F (oldDart hs.canSlide '' Y) →
        (∀ m ≤ j, ¬ M.marked ((turn M ^ m) (M.sB t))) ∧ ∃ l, l + i + 1 = circleLength e ∧
          (∀ m ≤ l, ¬ M.marked ((turn M ^ m) t)) ∧
            Differ X Y [(turn M ^ j) (M.sB t), (turn M ^ l) (M.sB e)]
              [(turn M ^ l) t, (turn M ^ j) e] := fun {F} hF {i j} hp h {Y} hY h' => by
    obtain ⟨hU, -, h1⟩ := hs.left_differ hsign hF hp hX h
    obtain ⟨l, hl, hV, h2⟩ := hs.right_differ hsign hF hp hY h'
    refine ⟨hU, l, hl, hV, (h1.trans h2).of_pts fun d => ?_⟩
    have h3 := fA_turn_pow_sB (e := e) (l := l) (by omega)
    rw [show circleLength e - 1 - l = i by omega] at h3
    simp only [List.cons_append, List.nil_append, pts_cons, pts_nil, add_zero, ← h3, crossing_fA]
    rw [show (circleDart e j : M.Dart) = (turn M ^ j) e from rfl]
    ring
  constructor
  · rintro ⟨k, l, hU, hV, hXY⟩
    obtain ⟨h1, -, h3⟩ := hs.mem_row hU hV hXY
    have hkl := hs.add_lt_circleLength hU hV
    have h4 := fA_turn_pow_sB (e := e) (l := l) (by omega)
    obtain ⟨F, hF, hp, h5⟩ := hs.exists_left_joins hX hU h1 (h4 ▸ hX.fA_mem _ h3) (by omega)
    obtain ⟨Y', hY', h6⟩ := hs.exists_right_joins hF hp hV (by omega)
    obtain ⟨-, l', hl', -, h7⟩ := key hF hp h5 hY' h6
    obtain rfl : l' = l := by omega
    obtain rfl := hXY.eq_right h7
    exact ⟨F, ⟨hF, _, _, by omega, hp⟩, h5, h6⟩
  · rintro ⟨F, ⟨hF, i, j, -, hp⟩, h, h'⟩
    obtain ⟨hU, l, -, hV, hXY⟩ := key hF hp h hY h'
    exact ⟨j, l, hU, hV, hXY⟩

/-- **Chains through two pairs.** -/
theorem shellJoins_iff (hX : IsTuple C X) (hY : IsTuple C Y) : ShellJoins t e X Y ↔
    ∃ F G, (IsTuple (slidCurves hs.canSlide C) F ∧ IsFirst hs.canSlide F) ∧
      (IsTuple (slidCurves hs.canSlide C) G ∧ IsFirst hs.canSlide G) ∧
      Joins (oldDart hs.canSlide (M.sB t)) (oldDart hs.canSlide '' X) (swapDart hs.canSlide '' F) ∧
      Joins (oldDart hs.canSlide (M.fB e)) F (swapDart hs.canSlide '' G) ∧
        Joins (newDart hs.canSlide (slideEnd e true) false) G (oldDart hs.canSlide '' Y) := by
  have key : ∀ {F G}, IsTuple (slidCurves hs.canSlide C) F → IsTuple (slidCurves hs.canSlide C) G →
      ∀ {i j i' j'}, HasPoints hs.canSlide F i j → HasPoints hs.canSlide G i' j' →
      Joins (oldDart hs.canSlide (M.sB t)) (oldDart hs.canSlide '' X)
        (swapDart hs.canSlide '' F) →
      Joins (oldDart hs.canSlide (M.fB e)) F (swapDart hs.canSlide '' G) → ∀ {Y}, IsTuple C Y →
      Joins (newDart hs.canSlide (slideEnd e true) false) G (oldDart hs.canSlide '' Y) →
        (∀ m ≤ j, ¬ M.marked ((turn M ^ m) (M.sB t))) ∧ (∀ m ≤ j, ¬ M.marked ((turn M ^ m) t)) ∧
          (∀ m ≤ j, ¬ M.marked ((turn M ^ m) (M.fB e))) ∧
            Differ X Y [(turn M ^ j) (M.sB t)] [(turn M ^ j) t] ∧ (circleDart e i : M.Dart) ∈ X ∧
              j' = i ∧ j + i' + 1 = circleLength e := by
    intro F G hF hG i j i' j' hp hq h h' Y hY h''
    obtain ⟨hU, hi, h1⟩ := hs.left_differ hsign hF hp hX h
    obtain ⟨hij, hj, hW, h2⟩ := hs.tip_differ hsign hF hp hG hq h'
    obtain ⟨l, hl, hV, h3⟩ := hs.right_differ hsign hG hq hY h''
    obtain rfl : l = j := by omega
    refine ⟨hU, hV, hW, ((h1.trans h2).trans h3).of_pts fun d => ?_, hi, hij, hj⟩
    simp only [List.cons_append, List.nil_append, pts_cons, pts_nil, add_zero]
    ring
  constructor
  · rintro ⟨k, hU, hV, hW, hXY, hq⟩
    obtain ⟨h1, -⟩ := hs.mem_shell hU hV hXY
    have hkk := hs.add_lt_circleLength hU hV
    obtain ⟨i, hi, hiX⟩ := hs.exists_circleDart_mem hX
    have hki : k < i ∧ i < circleLength e - 1 - k := by
      constructor <;> by_contra! h
      · exact (hq i h).1 hiX
      · have h2 := fA_turn_pow_sB (e := e) (l := circleLength e - 1 - i) (by omega)
        rw [show circleLength e - 1 - (circleLength e - 1 - i) = i by omega] at h2
        refine (hq (circleLength e - 1 - i) (by omega)).2 ?_
        rw [← M.fA_fA ((turn M ^ _) (M.sB e)), h2]
        exact hX.fA_mem _ hiX
    obtain ⟨F, hF, hp, h5⟩ := hs.exists_left_joins hX hU h1 hiX hi
    obtain ⟨G, hG, hq, h6⟩ := hs.exists_tip_joins hF hp hW (i' := circleLength e - 1 - k) (by omega)
      (by omega)
    obtain ⟨Y', hY', h7⟩ := hs.exists_right_joins hG hq hV (by omega)
    obtain rfl := hXY.eq_right (key hF hG hp hq h5 h6 hY' h7).2.2.2.1
    exact ⟨F, G, ⟨hF, _, _, hki.1, hp⟩, ⟨hG, _, _, hki.2, hq⟩, h5, h6, h7⟩
  · rintro ⟨F, G, ⟨hF, i, j, hij, hp⟩, ⟨hG, i', j', hij', hq⟩, h, h', h''⟩
    obtain ⟨hU, hV, hW, hXY, hi, rfl, hj⟩ := key hF hG hp hq h h' hY h''
    have hb : ∀ x : M.side e, C.beta x = C.beta e := fun x => beta_of_mem_side C x.2
    have hu : ∀ l < circleLength e, (circleDart e l : M.Dart) ∈ X → l = j' := fun l hl h =>
      eq_of_atCrossing hl hp.lt₁ (hX.beta_unique _ h _ hi ((hb _).trans (hb _).symm))
    refine ⟨j, hU, hV, hW, hXY, fun m hm => ⟨fun h => ?_, fun h => ?_⟩⟩
    · have := hu m (by omega) h
      omega
    · have := hu _ (by omega) (fA_turn_pow_sB (e := e) (l := m) (by omega) ▸ hX.fA_mem _ h)
      omega

end IsTipSite

end FurtherProofs.BorderedSlides

import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.ArcBraids

/-!
# A small arc passes a point

A small pair moves from one gap of a line to the next one and passes the point between them.

## Main results

* `SeidelSmith.passingPoints`: the points as seen from the pair.
* `SeidelSmith.exists_hasBraid_pass`: the braid of all points.
-/

open Set Function SymplecticKhovanov Braid UnorderedConfigurationSpace
open FurtherTheory.SymplecticKhovanov
open scoped ContDiff

namespace SeidelSmith

variable {n i : ℕ}

/-- The points of the line as seen from a pair that moves from the gap after the point of index `i`
to the gap before it.  This point passes above the pair if `b` is true. -/
noncomputable def passingPoints (n i : ℕ) (b : Bool) (s : ℝ) (k : Fin (2 * n)) : ℂ :=
  ⟨symmetricPoints n k - ((1 - s) * gap n (i + 1) + s * gap n i),
    (if b then 1 else -1) * (s * (1 - s))⟩

theorem contDiff_passingPoints (n i : ℕ) (b : Bool) : ContDiff ℝ ∞ (passingPoints n i b) := by
  refine contDiff_pi.2 fun k => ?_
  have h : (fun s => passingPoints n i b s k) = fun s : ℝ =>
      (symmetricPoints n k - ((1 - s) * gap n (i + 1) + s * gap n i)) • (1 : ℂ) +
        ((if b then 1 else -1) * (s * (1 - s))) • Complex.I := funext fun s => by
    apply Complex.ext <;> cases b <;> simp [passingPoints]
  rw [h]
  fun_prop

variable {b : Bool} {s : ℝ}

theorem passingPoints_zero : passingPoints n i b 0 =
    fun k => ((symmetricPoints n k - gap n (i + 1) : ℝ) : ℂ) :=
  funext fun k => Complex.ext (by simp [passingPoints]) (by simp [passingPoints])

theorem passingPoints_one : passingPoints n i b 1 =
    fun k => ((symmetricPoints n k - gap n i : ℝ) : ℂ) :=
  funext fun k => Complex.ext (by simp [passingPoints]) (by simp [passingPoints])

/-- The gaps on the two sides of a point. -/
theorem gap_add_one_le (hi : i < 2 * n) : gap n i + 1 ≤ gap n (i + 1) := by
  have h1 := symmetricPoints_sub_gap_le (n := n) (i := i + 1) ⟨i, hi⟩ (by simp)
  have h2 := le_symmetricPoints_sub_gap (n := n) (i := i) ⟨i, hi⟩ le_rfl
  linarith

theorem passingPoints_re_le (hi : i < 2 * n) (hs : s ∈ Icc (0 : ℝ) 1) {k : Fin (2 * n)}
    (hk : k.val < i) : (passingPoints n i b s k).re ≤ -1 / 2 := by
  have h1 := symmetricPoints_sub_gap_le k hk
  have h2 := gap_add_one_le hi
  simp only [passingPoints]
  nlinarith [hs.1, hs.2]

theorem le_passingPoints_re (hi : i < 2 * n) (hs : s ∈ Icc (0 : ℝ) 1) {k : Fin (2 * n)}
    (hk : i < k.val) : 1 / 2 ≤ (passingPoints n i b s k).re := by
  have h1 := le_symmetricPoints_sub_gap (i := i + 1) k hk
  have h2 := gap_add_one_le hi
  simp only [passingPoints]
  nlinarith [hs.1, hs.2]

/-- When the point meets the pair it is above or below it. -/
theorem mul_pos_of_passingPoints {k : Fin (2 * n)} (hk : k.val = i) (hs : s ∈ Icc (0 : ℝ) 1)
    (h : (passingPoints n i b s k).re ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) : 0 < s * (1 - s) := by
  have h1 := symmetricPoints_sub_gap_le (i := i + 1) k (by omega)
  have h2 := le_symmetricPoints_sub_gap (i := i) k hk.ge
  refine mul_pos (hs.1.lt_of_ne ?_) (sub_pos.2 (hs.2.lt_of_ne ?_))
  · rintro rfl
    rw [passingPoints_zero, Complex.ofReal_re] at h
    linarith [h.1]
  · rintro rfl
    rw [passingPoints_one, Complex.ofReal_re] at h
    linarith [h.2]

theorem injective_passingPoints : Injective (passingPoints n i b s) := fun k l h => by
  have h1 := congrArg Complex.re h
  simp only [passingPoints] at h1
  exact (strictMono_symmetricPoints n).injective (by linarith)

theorem passingPoints_ne_zero (hi : i < 2 * n) (hs : s ∈ Icc (0 : ℝ) 1) (k : Fin (2 * n)) :
    passingPoints n i b s k ≠ 0 := fun h => by
  have h1 : (passingPoints n i b s k).re = 0 := by rw [h, Complex.zero_re]
  rcases lt_trichotomy k.val i with hk | hk | hk
  · linarith [passingPoints_re_le (b := b) hi hs hk]
  · have h2 := mul_pos_of_passingPoints (b := b) hk hs (by rw [h1]; constructor <;> norm_num)
    have h3 : (passingPoints n i b s k).im = 0 := by rw [h, Complex.zero_im]
    cases b <;> simp [passingPoints] at h3 <;> exact h2.ne' (mul_eq_zero.2 h3)
  · linarith [le_passingPoints_re (b := b) hi hs hk]

/-- **The pass.** -/
theorem exists_perm_passTuples (hi : i < 2 * n) {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) (b : Bool) :
    ∃ e : Equiv.Perm (Fin (2 * (n + 1))),
      (∀ s ∈ Icc (0 : ℝ) 1, movingPair (passingPoints n i b) (fun _ => 1) (fun _ => 0) (s, η) ∘ e ∈
        passTuples ⟨i, by omega⟩ ⟨i + 2, by omega⟩ b) ∧
      movingPair (passingPoints n i b) (fun _ => 1) (fun _ => 0) (0, η) ∘ e =
        (fun k => (arcPoints n (i + 1) η k : ℂ)) ∧
      (movingPair (passingPoints n i b) (fun _ => 1) (fun _ => 0) (1, η) (e ⟨i + 2, by omega⟩)).re <
        (movingPair (passingPoints n i b) (fun _ => 1) (fun _ => 0) (1, η)
          (e ⟨i, by omega⟩)).re := by
  obtain ⟨e, he⟩ := exists_perm_insertPair (i := i + 1) (n := n) hi
  obtain ⟨h0, h1⟩ := hη
  have hv : ∀ s, pairVector (fun _ => 1) (fun _ => 0) s = 1 := fun s => by simp [pairVector]
  have e1 : ∀ (s : ℝ) (k : Fin (2 * (n + 1))) (h : k.val < i + 1),
      movingPair (passingPoints n i b) (fun _ => 1) (fun _ => 0) (s, η) (e k) =
        passingPoints n i b s ⟨k.val, by omega⟩ := fun s k h => (he _ _ _ k).1 h
  have e2 : ∀ (s : ℝ) (k : Fin (2 * (n + 1))) (h : k.val = i + 1),
      movingPair (passingPoints n i b) (fun _ => 1) (fun _ => 0) (s, η) (e k) = ((-η : ℝ) : ℂ) :=
    fun s k h => ((he _ _ _ k).2.1 h).trans (by simp [hv])
  have e3 : ∀ (s : ℝ) (k : Fin (2 * (n + 1))) (h : k.val = i + 2),
      movingPair (passingPoints n i b) (fun _ => 1) (fun _ => 0) (s, η) (e k) = η :=
    fun s k h => ((he _ _ _ k).2.2.1 h).trans (by simp [hv])
  have e4 : ∀ (s : ℝ) (k : Fin (2 * (n + 1))) (h : i + 2 < k.val),
      movingPair (passingPoints n i b) (fun _ => 1) (fun _ => 0) (s, η) (e k) =
        passingPoints n i b s ⟨k.val - 2, by omega⟩ := fun s k h => (he _ _ _ k).2.2.2 h
  have hs : ∀ s, StrictMono fun k => (passingPoints n i b s k).re := fun s k l hkl =>
    sub_lt_sub_right (strictMono_symmetricPoints n hkl) _
  have cases4 : ∀ k : Fin (2 * (n + 1)), k.val < i + 1 ∨ k.val = i + 1 ∨ k.val = i + 2 ∨
      i + 2 < k.val := fun k => by omega
  refine ⟨e, fun s hs' => ⟨fun p l hpl hn => ?_, fun l hl hln h => ?_⟩, funext fun k => ?_, ?_⟩
  · have hpl' : p.val < l.val := hpl
    simp only [Fin.ext_iff, Fin.le_def, not_and, not_le] at hn
    simp only [comp_apply]
    rcases cases4 p with hp | hp | hp | hp
    · rw [e1 s p hp]
      rcases cases4 l with hl | hl | hl | hl
      · rw [e1 s l hl]
        exact hs s hpl'
      · have h2 := passingPoints_re_le (b := b) (k := ⟨p.val, by omega⟩) hi hs' (by
          simp only
          omega)
        rw [e2 s l hl, Complex.ofReal_re]
        linarith
      · have h2 := passingPoints_re_le (b := b) (k := ⟨p.val, by omega⟩) hi hs' (by
          simp only
          omega)
        rw [e3 s l hl, Complex.ofReal_re]
        linarith
      · rw [e4 s l hl]
        exact hs s (by simp only [Fin.mk_lt_mk]; omega)
    · rw [e2 s p hp, Complex.ofReal_re]
      rcases (by omega : l.val = i + 2 ∨ i + 2 < l.val) with hl | hl
      · rw [e3 s l hl, Complex.ofReal_re]
        linarith
      · have h2 := le_passingPoints_re (b := b) (k := ⟨l.val - 2, by omega⟩) hi hs' (by
          simp only
          omega)
        rw [e4 s l hl]
        linarith
    · have h2 := le_passingPoints_re (b := b) (k := ⟨l.val - 2, by omega⟩) hi hs' (by
        simp only
        omega)
      rw [e3 s p hp, e4 s l (by omega), Complex.ofReal_re]
      linarith
    · rw [e4 s p hp, e4 s l (by omega)]
      exact hs s (by simp only [Fin.mk_lt_mk]; omega)
  · have hl' : i < l.val := hl
    have hln' : l.val ≤ i + 2 := hln
    obtain ⟨r, hr, hr'⟩ : ∃ r : ℝ, r ∈ Ioo (-1 / 2 : ℝ) (1 / 2) ∧
        movingPair (passingPoints n i b) (fun _ => 1) (fun _ => 0) (s, η) (e l) = r := by
      rcases (by omega : l.val = i + 1 ∨ l.val = i + 2) with hl | hl
      · exact ⟨-η, by constructor <;> linarith, e2 s l hl⟩
      · exact ⟨η, by constructor <;> linarith, e3 s l hl⟩
    simp only [comp_apply, hr', e1 s ⟨i, by omega⟩ (Nat.lt_succ_self i), Complex.ofReal_re,
      Complex.ofReal_im] at h ⊢
    have h2 := mul_pos_of_passingPoints (b := b) (k := ⟨i, hi⟩) rfl hs' (h ▸ hr)
    cases b <;> simp only [passingPoints] <;> simp <;> linarith
  · simp only [comp_apply]
    rcases cases4 k with hk | hk | hk | hk
    · rw [e1 0 k hk, passingPoints_zero, arcPoints_of_lt hi hk]
    · rw [e2 0 k hk]
      simp [arcPoints, hk]
    · rw [e3 0 k hk]
      simp [arcPoints, hk]
    · rw [e4 0 k hk, passingPoints_zero, arcPoints_of_gt hk]
  · have h2 := le_symmetricPoints_sub_gap (n := n) (i := i) ⟨i, hi⟩ le_rfl
    rw [e3 1 _ rfl, e1 1 _ (Nat.lt_succ_self i), passingPoints_one, Complex.ofReal_re,
      Complex.ofReal_re]
    linarith

/-- **The loop of a pass.** -/
theorem exists_hasBraid_pass (hi : i < 2 * n) {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) (b : Bool)
    {x y u : UnorderedConfigurationSpace (Fin (2 * (n + 1))) ℂ} {p : Path x u} {q : Path y u}
    (hp : HasTrace (slide (arcPoints n (i + 1) η) (symmetricPoints (n + 1))) p)
    (hq : HasTrace (slide (arcPoints n i η) (symmetricPoints (n + 1))) q) :
    ∃ w : Path x y,
      HasTrace (fun s => movingPair (passingPoints n i b) (fun _ => 1) (fun _ => 0) (s, η)) w ∧
        HasBraid (symmetricPoints (n + 1)) (BraidGroup.mk (2 * (n + 1))
          (FreeGroup.mk [(⟨i + 1, by omega⟩, b), (⟨i, by omega⟩, b)]))
          ((p.symm.trans w).trans q) := by
  have hT := strictMono_symmetricPoints (n + 1)
  obtain ⟨e, he, he0, he1⟩ := exists_perm_passTuples hi hη b
  have hc : Continuous fun s =>
      movingPair (passingPoints n i b) (fun _ => 1) (fun _ => 0) (s, η) ∘ e :=
    continuous_pi fun k => (continuous_apply (e k)).comp ((contDiff_movingPair contDiff_const
      contDiff_const (contDiff_passingPoints n i b)).continuous.comp
        (by fun_prop : Continuous fun s : ℝ => (s, η)))
  have hx := hp 0
  have hy := hq 0
  rw [Path.source, Icc.coe_zero, slide_zero] at hx hy
  obtain ⟨w, hw⟩ := exists_hasTrace (a := x) (b := y) hc
    (fun s hs => injective_of_mem_passTuples (he s hs)) (he0 ▸ hx) (by
      obtain ⟨e', he'⟩ := exists_perm_turn_pair hi.le η
      have h1 := congrFun he' 0
      rw [turn_zero (by simp)] at h1
      rw [← h1] at hy
      have h2 := hasTrace_of_comp_perm (p := .refl y) e' (γ := fun _ => _) (fun _ => hy)
      simpa [movingPair, pairVector, passingPoints_one] using hasTrace_comp_perm h2 e 0)
  refine ⟨w, hasTrace_of_comp_perm e hw, ?_⟩
  have hs : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hl := fun T : Fin (2 * (n + 1)) → ℝ => (continuous_slide T (symmetricPoints (n + 1))).comp
    (continuous_const.sub continuous_id : Continuous fun s : ℝ => 1 - s)
  have H := hasBraid_of_pass hT (sum_symmetricPoints (n + 1))
    (hasTrace_joinMotion (p := p.symm) (fun s => hp (unitInterval.symm s)) hw)
    (r := q.symm) (fun s => hq (unitInterval.symm s))
    (continuousOn_joinMotion (hl _).continuousOn hc.continuousOn ?_) (hl _).continuousOn ?_ ?_
    (i := ⟨i, by omega⟩) (j := ⟨i + 1, by omega⟩) (k := ⟨i + 2, by omega⟩) rfl rfl (b := b)
    (joinMotion_mem (fun s hs' => ?_) he) ?_ fun s hs' =>
      strictMono_slide (strictMono_arcPoints hi.le hη) hT (hs s hs')
  · rwa [Path.symm_symm] at H
  · simp [he0, slide_zero]
  · simp [joinMotion, slide_one]
  · simp [slide_one]
  · have h1 := strictMono_slide (strictMono_arcPoints hi hη) hT (hs s hs')
    exact ⟨fun k l hkl _ => h1 hkl, fun l hl _ h2 => ((h1 hl).ne h2).elim⟩
  · rw [joinMotion, if_neg (by norm_num), show (2 * 1 - 1 : ℝ) = 1 by norm_num]
    exact he1

end SeidelSmith

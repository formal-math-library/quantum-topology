/-
The step in which a strand passes from the front of a foot to its back.
-/
import Canon.Lemmas.FurtherNotions.KirbySteps.PassAssembly

/-!
# A strand beside the last 1-handle passes under a foot

A minimum stands on the left or on the right of the last 1-handle, and one of its ends passes the
legs on the next foot, in front of them or behind them.  The two framed tangles that arise in this
way from a framed tangle above them belong to isotopic relative 2-handlebodies.

## Main results

* `FurtherNotions.KirbySteps.exists_passLeft`: the minimum stands on the left of the last 1-handle.
* `FurtherNotions.KirbySteps.exists_passRight`: the minimum stands on its right.
-/

open Set Filter TangleB CategoryTheory MonoidalCategory Autonomous Autonomous.WordCat
open FurtherNotions.RelativeHandlebody
open TangleB.RibbonCat (ofWord strandPass isPath_strandPass blockPass isPath_blockPass)
open scoped Topology

noncomputable section

namespace FurtherNotions.KirbySteps

/-- The elements of a finite set in increasing order, with given signs. -/
theorem exists_list_signs (P : Finset ℝ) {v : List Bool} (h : P.card = v.length) :
    ∃ c : List (ℝ × Bool), (c.Pairwise fun a b => a.1 < b.1) ∧ c.map Prod.snd = v ∧
      ∀ x, (∃ a ∈ c, a.1 = x) ↔ x ∈ P := by
  have hl : (P.sort (· ≤ ·)).length = v.length := (Finset.length_sort _).trans h
  have h1 : ((P.sort (· ≤ ·)).zip v).map Prod.fst = P.sort (· ≤ ·) := List.map_fst_zip hl.le
  refine ⟨(P.sort (· ≤ ·)).zip v, List.pairwise_map.1 ?_, List.map_snd_zip hl.ge, fun x => ?_⟩
  · rw [h1]
    exact P.sortedLT_sort.pairwise
  · exact (List.mem_map (f := Prod.fst)).symm.trans (by rw [h1, Finset.mem_sort])

/-- The places of the legs on the foot with the number `N`, with given signs. -/
theorem exists_list_foot (N : ℕ) {n : ℕ} {v : List Bool} (h : v.length = n) :
    ∃ c : List (ℝ × Bool), (c.Pairwise fun a b => a.1 < b.1) ∧ c.map Prod.snd = v ∧
      (∀ a ∈ c, |a.1 - (N + 1 / 2)| < 3 / 16) ∧
      ∀ x, (∃ a ∈ c, a.1 = x) ↔ ∃ j < n, x = N + 1 / 2 + offset n j := by
  obtain ⟨c, h1, h2, h3⟩ := exists_list_signs
    (P := (Finset.range n).image fun j => (N : ℝ) + 1 / 2 + offset n j) (v := v) (by
      rw [Finset.card_image_of_injective _ fun i j h => offset_injective (add_left_cancel h),
        Finset.card_range, h])
  have h4 : ∀ x, (∃ a ∈ c, a.1 = x) ↔ ∃ j < n, x = N + 1 / 2 + offset n j := fun x => by
    rw [h3, Finset.mem_image]
    simp only [Finset.mem_range, eq_comm]
  refine ⟨c, h1, h2, fun a ha => ?_, h4⟩
  obtain ⟨j, hj, e⟩ := (h4 a.1).1 ⟨a, ha, rfl⟩
  rw [e, add_sub_cancel_left]
  exact abs_offset_lt hj

/-- The legs on the feet of one more standing handle. -/
theorem mem_lowerLegs_succ {s m : ℕ} {k : ℕ → ℕ} {x : ℝ} :
    !₂[x, 0, 1] ∈ lowerLegs s (m + 1) k 1 ↔ !₂[x, 0, 1] ∈ lowerLegs s m k 1 ∨
      (∃ j < k m, x = (2 * (s + m) : ℕ) + 1 / 2 + offset (k m) j) ∨
        ∃ j < k m, x = (2 * (s + m) + 1 : ℕ) + 1 / 2 + offset (k m) j := by
  have e : raise (-1 / 2) !₂[x, 0, 1] ∈ legs (s + m) (k m) 1 ↔
      (∃ j < k m, x = (2 * (s + m) : ℕ) + 1 / 2 + offset (k m) j) ∨
        ∃ j < k m, x = (2 * (s + m) + 1 : ℕ) + 1 / 2 + offset (k m) j := by
    have h1 : (raise (-1 / 2) !₂[x, 0, 1] : Space) 2 = 1 / 2 := by
      rw [raise_apply_two]
      change (1 : ℝ) + -1 / 2 = 1 / 2
      norm_num
    have h2 : (raise (-1 / 2) !₂[x, 0, 1] : Space) 0 = x := by simp [raise]
    have h3 : (raise (-1 / 2) !₂[x, 0, 1] : Space) 1 = 0 := by simp [raise]
    simp only [legs, mem_ofPred_eq, h1, h2, h3, spread_of_ge (show (3 : ℝ) / 8 ≤ 1 / 2 by norm_num),
      abs_zero, mul_one, ← exists_or, ← and_or_left]
    have h4 : ((2 * (s + m) : ℕ) : ℝ) = 2 * ((s + m : ℕ) : ℝ) := by push_cast; ring
    have h5 : ((2 * (s + m) + 1 : ℕ) : ℝ) + 1 / 2 = 2 * ((s + m : ℕ) : ℝ) + 3 / 2 := by
      push_cast
      ring
    rw [h4, h5]
    exact ⟨fun h => h.2.2, fun h => ⟨by norm_num, zero_le_one, h⟩⟩
  rw [← e]
  simp only [lowerLegs, mem_ofPred_eq, Nat.exists_lt_succ_right]
  simpa using or_assoc.symm

/-- The class of a minimum between vertical strands. -/
theorem isMember_cup {L L' R R' u v : List Bool} {d : Bool} {a c : ℕ} {S : FramedTangleB a c}
    (h : FT.IsMember (𝟙 (FT.of L') ⊗ₘ (FramedHom.cup d : FT.of [] ⟶ FT.of [d, !d]) ⊗ₘ
      𝟙 (FT.of R')) S) (hL : L' = L) (hR : R' = R)
    (hc : IsPath (S := RibbonCat.sig) u [⟨L, Gen.cup d, R⟩] v) :
    FT.IsMember (v := FT.of u) (w := FT.of v) (FT.classFunctor.map (ofWord _ hc)) S := by
  subst hL hR
  obtain ⟨rfl, rfl⟩ := hc
  have e := FT.classFunctor_map_whiskerLeft (RibbonCat.ofList L')
    (RibbonCat.cup d ▷ RibbonCat.ofList R')
  rw [FT.classFunctor_map_whiskerRight, FT.classFunctor_map_cup] at e
  have e' : (𝟙 (FT.of L') ⊗ₘ (FramedHom.cup d : FT.of [] ⟶ FT.of [d, !d]) ⊗ₘ 𝟙 (FT.of R')) =
      FT.of L' ◁ ((FramedHom.cup d : FT.of [] ⟶ FT.of [d, !d]) ▷ FT.of R') :=
    (id_tensorHom _ _).trans (congrArg (FT.of L' ◁ ·) (tensorHom_id _ _))
  have e'' := congrArg FT.classFunctor.map (RibbonCat.ofWord_singleton L' (Gen.cup d) R' ⟨rfl, rfl⟩)
  exact ((e''.trans e).trans e'.symm) ▸ h

/-- One more place among those of some lines. -/
theorem exists_append_iff (A B B' : List (ℝ × Bool)) (q : ℝ × Bool) {x : ℝ} (p : Prop) :
    (∃ a ∈ A ++ [q] ++ B ++ B', a.1 = x) ∨ p ↔ (∃ a ∈ A ++ (B ++ B'), a.1 = x) ∨ x = q.1 ∨ p := by
  simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left,
    eq_comm (a := x)]
  have key : ∀ a b c d e : Prop, (((a ∨ b) ∨ c) ∨ d) ∨ e ↔ (a ∨ c ∨ d) ∨ b ∨ e := by tauto
  exact key _ _ _ _ _

/-- One more place on the right of those of some lines. -/
theorem exists_append_iff' (A B B' : List (ℝ × Bool)) (q : ℝ × Bool) {x : ℝ} (p : Prop) :
    (∃ a ∈ A ++ B ++ B' ++ [q], a.1 = x) ∨ p ↔
      (∃ a ∈ A ++ (B ++ B') ++ [], a.1 = x) ∨ p ∨ x = q.1 := by
  simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left,
    eq_comm (a := x), List.not_mem_nil, or_false, or_assoc, or_comm (a := p)]

variable {s t m N : ℕ} {k : ℕ → ℕ} {L b b' w : List Bool} {d : Bool}

/-- The places of the legs up to the last standing handle and of those on its two feet, with given
signs. -/
theorem exists_places (hL : L.length = 2 * (s + ∑ i : Fin m, k i)) (hb : b.length = k m)
    (hb' : b'.length = k m) (hN : N = 2 * (s + m)) :
    ∃ A B B' : List (ℝ × Bool), L = A.map Prod.snd ∧ b = B.map Prod.snd ∧ b' = B'.map Prod.snd ∧
      (A ++ (B ++ B')).Pairwise (fun a b => a.1 < b.1) ∧ (∀ a ∈ A, 0 < a.1 ∧ a.1 < N) ∧
      (∀ a ∈ B, N + 5 / 16 < a.1 ∧ a.1 < N + 11 / 16) ∧
      (∀ a ∈ B', N + 21 / 16 < a.1 ∧ a.1 < N + 27 / 16) ∧
      ∀ x, (∃ a ∈ A ++ (B ++ B'), a.1 = x) ↔ !₂[x, 0, 1] ∈ lowerLegs s (m + 1) k 1 := by
  obtain ⟨P, hPc, hPw, hP⟩ := exists_finset_lowerLegs s m k
  obtain ⟨A, hA, rfl, hAP⟩ := exists_list_signs P (hPc.trans hL.symm)
  obtain ⟨B, hB, rfl, hBN, hBP⟩ := exists_list_foot (2 * (s + m)) hb
  obtain ⟨B', hB', rfl, hBN', hBP'⟩ := exists_list_foot (2 * (s + m) + 1) hb'
  have hA' : ∀ a ∈ A, 0 < a.1 ∧ a.1 < N := fun a ha => by
    have := hPw a.1 ((hAP a.1).1 ⟨a, ha, rfl⟩)
    rw [hN]
    push_cast
    exact this
  have hB1 : ∀ a ∈ B, N + 5 / 16 < a.1 ∧ a.1 < N + 11 / 16 := fun a ha => by
    have := abs_lt.1 (hN ▸ hBN a ha)
    constructor <;> linarith
  have hB1' : ∀ a ∈ B', N + 21 / 16 < a.1 ∧ a.1 < N + 27 / 16 := fun a ha => by
    have := abs_lt.1 (hBN' a ha)
    rw [← hN] at this
    push_cast at this
    constructor <;> linarith
  refine ⟨A, B, B', rfl, rfl, rfl, List.pairwise_append.2 ⟨hA, List.pairwise_append.2 ⟨hB, hB',
    fun a ha b hb => by linarith [hB1 a ha, hB1' b hb]⟩, fun a ha b hb =>
      (List.mem_append.1 hb).elim (fun hb => by linarith [hA' a ha, hB1 b hb])
        fun hb => by linarith [hA' a ha, hB1' b hb]⟩, hA', hB1, hB1', fun x => ?_⟩
  rw [mem_lowerLegs_succ, ← hP, ← hAP, ← hBP, ← hBP']
  simp only [List.mem_append, or_and_right, exists_or]

/-- **A strand passes under the left foot of the last 1-handle**: a minimum stands on the left of
the foot, and its right end passes the legs on the foot in front of them or behind them. -/
theorem exists_passLeft (g : FT.of ((L ++ [d]) ++ (b ++ (!d) :: b')) ⟶ FT.of w)
    (hc : IsPath (S := RibbonCat.sig) (L ++ (b ++ b')) [⟨L, Gen.cup d, b ++ b'⟩]
      ((L ++ [d]) ++ (!d) :: (b ++ b')))
    (hL : L.length = 2 * (s + ∑ i : Fin m, k i)) (hb : b.length = k m) (hb' : b'.length = k m)
    (hw : w.length = 2 * t) :
    ∃ (a c a' c' : ℕ) (S : FramedTangleB a c) (S' : FramedTangleB a' c') (W W' : Handlebody s t),
      FT.IsMember (v := FT.of _) (w := FT.of _) (FT.classFunctor.map (ofWord _ hc) ≫
        FT.classFunctor.map (ofWord (strandPass true (!d) (L ++ [d]) b b')
          (isPath_strandPass _ _ _ _ _)) ≫ g) S ∧
      FT.IsMember (v := FT.of _) (w := FT.of _) (FT.classFunctor.map (ofWord _ hc) ≫
        FT.classFunctor.map (ofWord (strandPass false (!d) (L ++ [d]) b b')
          (isPath_strandPass _ _ _ _ _)) ≫ g) S' ∧
      W.IsBuiltFrom (m + 1) k S ∧ W'.IsBuiltFrom (m + 1) k S' ∧ W.IsIsotopic W' := by
  obtain ⟨N, hN⟩ : ∃ N, N = 2 * (s + m) := ⟨_, rfl⟩
  obtain ⟨A, B, B', rfl, rfl, rfl, hAB, hA', hB1, hB1', hP⟩ := exists_places hL hb hb' hN
  obtain ⟨hA, hBB, -⟩ := List.pairwise_append.1 hAB
  obtain ⟨hB, hB', -⟩ := List.pairwise_append.1 hBB
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = N + 2 * t + 2 := ⟨_, rfl⟩
  have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have ht0 : (0 : ℝ) ≤ t := t.cast_nonneg
  obtain ⟨_, _, S₀, G, hw₀, hh₀, hv₀, hb₀, hf₀, h₀0, h₀1, hfr₀, hG⟩ := exists_cupSlab (W := W) d
    (u := N + 1 / 64) (δ := 3 / 64) (L := A) (R := B ++ B') (by positivity) (by positivity)
    (by rw [hW]; linarith) one_pos hA (fun a ha => ⟨(hA' a ha).1, by linarith [(hA' a ha).2]⟩)
    hBB fun a ha => (List.mem_append.1 ha).elim (fun ha => by
        rw [hW]
        constructor <;> linarith [hB1 a ha]) fun ha => by
        rw [hW]
        constructor <;> linarith [hB1' a ha]
  have hA1 : ∀ a ∈ A ++ [((N : ℝ) + 1 / 64 + 3 / 64 / 3, d)], 0 < a.1 ∧ a.1 ≤ N + 1 / 32 := by
    intro a ha
    obtain ha | ha := List.mem_append.1 ha
    · exact ⟨(hA' a ha).1, by linarith [(hA' a ha).2]⟩
    · obtain rfl := List.mem_singleton.1 ha
      constructor <;> linarith
  have hfar : ∀ a ∈ A ++ [((N : ℝ) + 1 / 64 + 3 / 64 / 3, d)] ++ B ++ B',
      7 / 16 ≤ |a.1 - (N + 1 / 2)| ∨ |a.1 - (N + 1 / 2)| ≤ 3 / 16 := by
    intro a ha
    obtain ha | ha := List.mem_append.1 ha
    · obtain ha | ha := List.mem_append.1 ha
      · left
        rw [le_abs]
        right
        linarith [hA1 a ha]
      · right
        have := hB1 a ha
        rw [abs_le]
        constructor <;> linarith
    · left
      rw [le_abs]
      left
      linarith [hB1' a ha]
  have hX := fun front => exists_strandSlab (W := W) (H := 1 / 8) (x₀ := N + 1 / 2)
    (p := N + 1 / 64 + 2 * (3 / 64) / 3) (e := N + 1)
    (L := A ++ [((N : ℝ) + 1 / 64 + 3 / 64 / 3, d)]) (B := B) (R := B') (by linarith)
    (by norm_num) (List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨hA,
      List.pairwise_singleton _ _, fun a ha b hb => by
        rw [List.mem_singleton.1 hb]
        linarith [hA' a ha]⟩, hB, fun a ha b hb => by linarith [hA1 a ha, hB1 b hb]⟩, hB',
      fun a ha b hb => (List.mem_append.1 ha).elim (fun ha => by linarith [hA1 a ha, hB1' b hb])
        fun ha => by linarith [hB1 a ha, hB1' b hb]⟩) (fun a ha => by
          obtain ha | ha := List.mem_append.1 ha
          · obtain ha | ha := List.mem_append.1 ha
            · have := hA1 a ha
              constructor <;> linarith
            · have := hB1 a ha
              constructor <;> linarith
          · have := hB1' a ha
            constructor <;> linarith) (by positivity) (by linarith) (by linarith) (by
      rw [le_abs]
      right
      linarith) (by
      rw [le_abs]
      left
      linarith) (fun a ha => by linarith [hA1 a ha]) (fun a ha => by
      have := hB1 a ha
      rw [abs_le]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith) (fun a ha => by linarith [hB1' a ha]) front (!d)
    (by rw [List.map_append]) rfl rfl
  obtain ⟨X, hXw, hXh, hXv, hXb, hXc, hX0, hX1, hXf⟩ := hX true
  obtain ⟨X', hXw', hXh', hXv', hXb', hXc', hX0', hX1', hXf'⟩ := hX false
  refine exists_isIsotopic_of_slabs (N := N)
    (C := lineFrames (1 / 8) (A ++ [((N : ℝ) + 1 / 64 + 3 / 64 / 3, d)] ++ B ++ B'))
    (x := passPlace (N + 1 / 64 + 2 * (3 / 64) / 3) (N + 1) (1 / 8)) g hw
    (isMember_cup hf₀ rfl List.map_append hc) hXc hXc' hv₀ hb₀ hXv hXb hXv' hXb'
    (hXw.trans hw₀.symm) (hXw'.trans hw₀.symm) (by rw [hw₀]; linarith) hXh.le
    (hXh'.trans hXh.symm) (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun x hx => ?_)
    (by omega) ?_ ?_ ?_
  · rw [h₀0, hP]
  · rw [hh₀, hX0, h₀1]
    exact exists_append_iff _ _ _ _ _
  · rw [hh₀, hX0', h₀1]
    exact exists_append_iff _ _ _ _ _
  · rw [hXh, hXh', hX1, hX1']
  · rw [hXh, hX1] at hx
    obtain ⟨a, ha, rfl⟩ | rfl := hx
    · exact hfar a ha
    · left
      rw [le_abs]
      left
      linarith
  · rw [hXf, hXh]
    rfl
  · rw [hXf', hXh]
    rfl
  · filter_upwards [eventually_isClear_line (N := N), hG] with r hr hG q hq
    rw [hfr₀] at hq
    obtain (⟨a, ha, z, -, rfl⟩ | hq) | ⟨a, ha, z, -, rfl⟩ := hq
    · exact hr a.1 z (hfar a (by
        simp only [List.mem_append] at ha ⊢
        tauto))
    · left
      have := hG q hq
      rw [le_abs]
      right
      linarith
    · exact hr a.1 z (hfar a ha)

/-- **A strand passes under the right foot of the last 1-handle**: a minimum stands on the right of
the foot, and its left end passes the legs on the foot in front of them or behind them. -/
theorem exists_passRight (g : FT.of ((L ++ b) ++ d :: (b' ++ [!d])) ⟶ FT.of w)
    (hc : IsPath (S := RibbonCat.sig) (L ++ (b ++ b')) [⟨L ++ (b ++ b'), Gen.cup d, []⟩]
      ((L ++ b) ++ (b' ++ d :: [!d])))
    (hL : L.length = 2 * (s + ∑ i : Fin m, k i)) (hb : b.length = k m) (hb' : b'.length = k m)
    (hw : w.length = 2 * t) :
    ∃ (a c a' c' : ℕ) (S : FramedTangleB a c) (S' : FramedTangleB a' c') (W W' : Handlebody s t),
      FT.IsMember (v := FT.of _) (w := FT.of _) (FT.classFunctor.map (ofWord _ hc) ≫
        FT.classFunctor.map (ofWord (blockPass false d (L ++ b) b' [!d])
          (isPath_blockPass _ _ _ _ _)) ≫ g) S ∧
      FT.IsMember (v := FT.of _) (w := FT.of _) (FT.classFunctor.map (ofWord _ hc) ≫
        FT.classFunctor.map (ofWord (blockPass true d (L ++ b) b' [!d])
          (isPath_blockPass _ _ _ _ _)) ≫ g) S' ∧
      W.IsBuiltFrom (m + 1) k S ∧ W'.IsBuiltFrom (m + 1) k S' ∧ W.IsIsotopic W' := by
  obtain ⟨N, hN⟩ : ∃ N, N = 2 * (s + m) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = N + 1 := ⟨_, rfl⟩
  obtain ⟨A, B, B', rfl, rfl, rfl, hAB, hA', hB1, hB1', hP⟩ := exists_places hL hb hb' hN
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = N + 2 * t + 2 := ⟨_, rfl⟩
  have hM' : (M : ℝ) = N + 1 := by rw [hM, Nat.cast_add, Nat.cast_one]
  have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have ht0 : (0 : ℝ) ≤ t := t.cast_nonneg
  have hbox : ∀ a ∈ A ++ (B ++ B'), 0 < a.1 ∧ a.1 < M + 11 / 16 := by
    intro a ha
    obtain ha | ha := List.mem_append.1 ha
    · have := hA' a ha
      constructor <;> linarith
    obtain ha | ha := List.mem_append.1 ha
    · have := hB1 a ha
      constructor <;> linarith
    · have := hB1' a ha
      constructor <;> linarith
  obtain ⟨_, _, S₀, G, hw₀, hh₀, hv₀, hb₀, hf₀, h₀0, h₀1, hfr₀, hG⟩ := exists_cupSlab (W := W) d
    (u := M + 15 / 16) (δ := 3 / 64) (L := A ++ (B ++ B')) (R := []) (by positivity) (by positivity)
    (by linarith) one_pos hAB (fun a ha => ⟨(hbox a ha).1, by linarith [(hbox a ha).2]⟩)
    List.Pairwise.nil fun a ha => absurd ha List.not_mem_nil
  have hlines : ∀ a ∈ A ++ B ++ B' ++ [((M : ℝ) + 15 / 16 + 2 * (3 / 64) / 3, !d)],
      (0 < a.1 ∧ a.1 < W) ∧
        (7 / 16 ≤ |a.1 - (M + 1 / 2)| ∨ |a.1 - (M + 1 / 2)| ≤ 3 / 16) := by
    intro a ha
    obtain ha | ha := List.mem_append.1 ha
    · have h := hbox a (List.append_assoc A B B' ▸ ha)
      refine ⟨⟨h.1, by linarith [h.2]⟩, ?_⟩
      obtain ha | ha := List.mem_append.1 ha
      · left
        rw [le_abs]
        right
        obtain ha | ha := List.mem_append.1 ha
        · linarith [hA' a ha]
        · linarith [hB1 a ha]
      · right
        have := hB1' a ha
        rw [abs_le]
        constructor <;> linarith
    · obtain rfl := List.mem_singleton.1 ha
      refine ⟨⟨by positivity, by simp only; linarith⟩, Or.inl ?_⟩
      rw [le_abs]
      left
      simp only
      linarith
  have hX := fun front => exists_blockSlab (W := W) (H := 1 / 8) (x₀ := M + 1 / 2)
    (p := M + 15 / 16 + 3 / 64 / 3) (e := M) (L := A ++ B) (B := B')
    (R := [((M : ℝ) + 15 / 16 + 2 * (3 / 64) / 3, !d)]) (by linarith) (by norm_num)
    (List.pairwise_append.2 ⟨List.append_assoc A B B' ▸ hAB, List.pairwise_singleton _ _,
      fun a ha b hb => by
        rw [List.mem_singleton.1 hb]
        linarith [hbox a (List.append_assoc A B B' ▸ ha)]⟩) (fun a ha => (hlines a ha).1)
    (by linarith) (by linarith) (by linarith) (by
      rw [le_abs]
      left
      linarith) (by
      rw [le_abs]
      right
      linarith) (fun a ha => (List.mem_append.1 ha).elim (fun ha => by linarith [hA' a ha])
        fun ha => by linarith [hB1 a ha]) (fun a ha => by
      have := hB1' a ha
      rw [abs_le]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith) (fun a ha => by
        rw [List.mem_singleton.1 ha]
        linarith) front d List.map_append rfl rfl
  obtain ⟨X, hXw, hXh, hXv, hXb, hXc, hX0, hX1, hXf⟩ := hX true
  obtain ⟨X', hXw', hXh', hXv', hXb', hXc', hX0', hX1', hXf'⟩ := hX false
  refine exists_isIsotopic_of_slabs (N := M)
    (C := lineFrames (1 / 8) (A ++ B ++ B' ++ [((M : ℝ) + 15 / 16 + 2 * (3 / 64) / 3, !d)]))
    (x := passPlace (M + 15 / 16 + 3 / 64 / 3) M (1 / 8)) g hw
    (isMember_cup hf₀ (by rw [List.map_append, List.map_append]) rfl hc) hXc hXc' hv₀ hb₀ hXv hXb
    hXv' hXb' (hXw.trans hw₀.symm) (hXw'.trans hw₀.symm) (by rw [hw₀]; linarith) hXh.le
    (hXh'.trans hXh.symm) (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun x hx => ?_)
    (by omega) ?_ ?_ ?_
  · rw [h₀0, List.append_nil, hP]
  · rw [hh₀, hX0, h₀1]
    exact exists_append_iff' _ _ _ _ _
  · rw [hh₀, hX0', h₀1]
    exact exists_append_iff' _ _ _ _ _
  · rw [hXh, hXh', hX1, hX1']
  · rw [hXh, hX1] at hx
    obtain ⟨a, ha, rfl⟩ | rfl := hx
    · exact (hlines a ha).2
    · left
      rw [le_abs]
      right
      linarith
  · rw [hXf, hXh]
    rfl
  · rw [hXf', hXh]
    rfl
  · filter_upwards [eventually_isClear_line (N := M), hG] with r hr hG q hq
    rw [hfr₀] at hq
    obtain (⟨a, ha, z, -, rfl⟩ | hq) | ⟨a, ha, z, -, rfl⟩ := hq
    · exact hr a.1 z (hlines a (by
        simp only [List.mem_append] at ha ⊢
        tauto)).2
    · left
      have := hG q hq
      rw [le_abs]
      left
      linarith
    · exact hr a.1 z (hlines a ha).2

end FurtherNotions.KirbySteps

end

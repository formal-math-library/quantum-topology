/-
The other split of a domain at a reflex corner.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.CodeSquare.Winding

/-!
# The other split

Two developments that meet along a side can be cut along the continuation of the other side at
their common origin.  The cases differ by which of them come from bigons and by where the second
one ends.

## Main statements

* `FloerTheory.BorderedUniqueness.CodeSquare.IsTilePair.exists_part`: the other part, in all cases.
* `FloerTheory.BorderedUniqueness.CodeSquare.IsReflex.exists_partner`: the other split.
-/

namespace FloerTheory.BorderedUniqueness.CodeSquare

open Finset Function HeegaardFloer FloerAnalysis FloerAnalysis.CodeDarts

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {x y z : Finset (Fin m)}
  {A B D : Fin m × ZMod 4 → ℤ} {h : Fin m × ZMod 4} {L n μ L' n' μ' : ℕ}

/-- Boxes beside one another add up. -/
theorem box_add_left {H : Type*} [DecidableEq H] (M : DartMap H) (a : H) {s₀ s₁ i j k : ℕ}
    (hij : i ≤ j) (hjk : j ≤ k) (d : H) :
    box M a i j s₀ s₁ d + box M a j k s₀ s₁ d = box M a i k s₀ s₁ d :=
  sum_Ico_consecutive _ hij hjk

namespace IsTilePair

variable {hc : IsDartCode edge circ}

/-- A box of the second development across the level of the first origin holds the opposite
quadrant there. -/
theorem one_le_box (S : IsTilePair hc x y A B h L n μ L' n' μ') {a b : ℕ} (ha : a ≤ n) (hb : n < b) :
    1 ≤ box (codeMap hc) ((codeMap hc).rot ((codeMap hc).rot ((codeMap hc).pos h 0 n))) 0 L' a b
      ((codeMap hc).rot ((codeMap hc).rot h)) := by
  refine le_trans ?_ (square_le_box (i := 0) (mem_Ico.2 ⟨le_rfl, S.snd_tile.width_pos⟩)
    (mem_Ico.2 ⟨ha, hb⟩) _)
  have e := pos_seam (codeMap hc) h n n le_rfl
  rw [Nat.sub_self, DartMap.pos_zero] at e
  simp only [square, e, if_true]
  split_ifs <;> omega

/-- A box of the second development misses the first quadrant. -/
theorem box_apply_self (S : IsTilePair hc x y A B h L n μ L' n' μ') {i j a b : ℕ} (hj : j ≤ L')
    (hb : b ≤ n') :
    box (codeMap hc) ((codeMap hc).rot ((codeMap hc).rot ((codeMap hc).pos h 0 n))) i j a b h = 0 := by
  refine le_antisymm ?_ (box_nonneg ..)
  have := S.snd_tile.box_le (i₀ := i) (s₀ := a) hj hb h
  rwa [S.snd_apply, mul_zero] at this

/-- The first value at its origin. -/
theorem apply_self (S : IsTilePair hc x y A B h L n μ L' n' μ') : A h = 1 := by
  simpa [S.fst_tile.width_pos, S.fst_tile.height_pos] using
    (S.fst_tile.values 0 0 (Nat.zero_le L) (Nat.zero_le n)).1

/-- The first part is not negative. -/
theorem fst_nonneg (S : IsTilePair hc x y A B h L n μ L' n' μ') (d : Fin m × ZMod 4) : 0 ≤ A d := by
  rw [S.fst_tile.apply_eq]
  split_ifs <;> norm_num

/-- The other part when the second end is a point of the first generator. -/
theorem exists_part_of_mem (S : IsTilePair hc x y A B h L n μ L' n' 1)
    (hA : HeegaardFloer.IsDomain edge P A x y)
    (hmem : vert hc ((codeMap hc).rot ((codeMap hc).rot ((codeMap hc).pos h 0 n))) L' n' ∈ x)
    (hy : vert hc ((codeMap hc).rot ((codeMap hc).rot ((codeMap hc).pos h 0 n))) L' n' ∈ y) :
    ∃ y' A', IsPart (circ := circ) hc x (A + B) h y' A' := by
  have hlt := S.lt
  set g₀ := (codeMap hc).rot ((codeMap hc).rot ((codeMap hc).pos h 0 n)) with hg₀
  have er : vert hc g₀ 0 n = vert hc h 0 0 := by rw [S.vert_left le_rfl, Nat.sub_self]
  obtain ⟨hr, hry⟩ := (S.fst_tile.corners S.colour_eq hA _).1.2 (Or.inl rfl)
  have hrow : ∀ s ≤ n', circ (vert hc g₀ L' s, false) = circ (vert hc g₀ 0 s, false) :=
    fun s hs => circ_row hc S.colour_snd S.snd_tile.commutes le_rfl hs
  obtain ⟨y', hy', key⟩ := exists_exchange_two (f₁ := vert hc g₀ 0 n') (f₂ := vert hc g₀ L' n)
    S.fst_generator hr hmem (fun e => hry (e ▸ hy))
    (by rw [← er, circ_column hc S.colour_snd 0 n', circ_column hc S.colour_snd 0 n])
    (by rw [circ_column hc S.colour_snd L' n, circ_column hc S.colour_snd L' n'])
    (hrow n' le_rfl).symm (by rw [hrow n hlt.le, er])
  refine ⟨y', box (codeMap hc) g₀ 0 L' n n', hy', fun d => ?_, box_nonneg _ _ _ _, fun d => ?_,
    fun p => ?_, S.box_apply_self le_rfl le_rfl, by linarith [S.one_le_box le_rfl hlt]⟩
  · rw [← codeMap_next hc]
    exact box_next S.snd_tile.commutes le_rfl le_rfl d
  · have := S.snd_tile.box_le (i₀ := 0) (s₀ := n) le_rfl le_rfl d
    have := S.fst_nonneg d
    simp only [← hg₀, Pi.add_apply, Nat.cast_one, one_mul] at *
    omega
  · rw [key, alternation_box hc S.colour_snd (Nat.zero_le L') hlt.le, er]
    ring

/-- The other part when the second end is the first development's lower right corner, reached in
the same direction. -/
theorem exists_part_of_pos_eq (S : IsTilePair hc x y A B h L n 1 L' n' 1)
    (hA : HeegaardFloer.IsDomain edge P A x y)
    (hu : (codeMap hc).pos ((codeMap hc).rot ((codeMap hc).rot ((codeMap hc).pos h 0 n))) L' n' =
      (codeMap hc).pos h L 0) :
    ∃ y' A', IsPart (circ := circ) hc x (A + B) h y' A' := by
  have hlt := S.lt
  have hn := S.fst_tile.height_pos
  set g₀ := (codeMap hc).rot ((codeMap hc).rot ((codeMap hc).pos h 0 n)) with hg₀
  have er : vert hc g₀ 0 n = vert hc h 0 0 := by rw [S.vert_left le_rfl, Nat.sub_self]
  have top : ∀ i, i ≤ L → i ≤ L' →
      (codeMap hc).pos g₀ (L' - i) n' = (codeMap hc).pos h (L - i) 0 := by
    intro i hi hi'
    induction i with
    | zero => simpa using hu
    | succ i ih =>
      apply (codeMap hc).east.injective
      rw [S.snd_tile.commutes _ (by omega) n' le_rfl,
        S.fst_tile.commutes _ (by omega) 0 (Nat.zero_le n),
        show L' - (i + 1) + 1 = L' - i by omega, show L - (i + 1) + 1 = L - i by omega,
        ih (by omega) (by omega)]
  have hL : L' < L := by
    by_contra! hge
    have e := congrArg Prod.fst (top L le_rfl hge)
    rw [Nat.sub_self, DartMap.pos_zero] at e
    rcases S.snd_tile.vert_eq (L' - L) 0 n' n (Nat.sub_le _ _) (Nat.zero_le _) le_rfl hlt.le
      (e.trans er.symm) with w | w <;> omega
  have e₁ : vert hc g₀ 0 n' = vert hc h (L - L') 0 := by
    have := congrArg Prod.fst (top L' hL.le le_rfl)
    rwa [Nat.sub_self] at this
  have e₂ : vert hc g₀ L' n' = vert hc h L 0 := congrArg Prod.fst hu
  obtain ⟨hr, -⟩ := (S.fst_tile.corners S.colour_eq hA _).1.2 (Or.inl rfl)
  obtain ⟨hx2, -⟩ := (S.fst_tile.corners S.colour_eq hA _).1.2 (Or.inr rfl)
  have hne : vert hc h 0 0 ≠ vert hc h L n := fun e => by
    rcases S.fst_tile.vert_eq _ _ _ _ (Nat.zero_le L) le_rfl (Nat.zero_le n) le_rfl e with
      w | w <;> omega
  obtain ⟨y', hy', key⟩ := exists_exchange_two (f₁ := vert hc h (L - L') n)
    (f₂ := vert hc g₀ L' n) S.fst_generator hr hx2 hne
    (by rw [← er, circ_column hc S.colour_eq (L - L') n, ← e₁, circ_column hc S.colour_snd 0 n',
      circ_column hc S.colour_snd 0 n])
    (by rw [circ_column hc S.colour_eq L n, ← e₂, circ_column hc S.colour_snd L' n',
      circ_column hc S.colour_snd L' n])
    (by rw [circ_row hc S.colour_eq S.fst_tile.commutes (Nat.sub_le L L') le_rfl,
      circ_row hc S.colour_eq S.fst_tile.commutes (i := L) le_rfl le_rfl])
    (by rw [circ_row hc S.colour_snd S.snd_tile.commutes le_rfl hlt.le, er])
  refine ⟨y', fun d => box (codeMap hc) h (L - L') L 0 n d + box (codeMap hc) g₀ 0 L' n n' d, hy',
    fun d => ?_, fun d => add_nonneg (box_nonneg ..) (box_nonneg ..), fun d => ?_, fun p => ?_,
    ?_, ?_⟩
  · rw [← codeMap_next hc]
    exact congr_arg₂ (· + ·) (box_next S.fst_tile.commutes le_rfl le_rfl d)
      (box_next S.snd_tile.commutes le_rfl le_rfl d)
  · have := S.fst_tile.box_le (i₀ := L - L') (s₀ := 0) le_rfl le_rfl d
    have := S.snd_tile.box_le (i₀ := 0) (s₀ := n) le_rfl le_rfl d
    simp only [← hg₀, Pi.add_apply, Nat.cast_one, one_mul] at *
    omega
  · have e := alternation_box hc S.colour_eq (Nat.sub_le L L') (Nat.zero_le n) p
    have f := alternation_box hc S.colour_snd (Nat.zero_le L') hlt.le p
    rw [e₁, e₂, er] at f
    have k := key p
    simp only [alternation] at e f ⊢
    linarith
  · have q0 : 1 ≤ box (codeMap hc) h 0 (L - L') 0 n h := by
      refine le_trans ?_ (square_le_box (i := 0) (s := 0) (mem_Ico.2 ⟨le_rfl, by omega⟩)
        (mem_Ico.2 ⟨le_rfl, hn⟩) h)
      simp only [square, DartMap.pos_zero, if_true]
      split_ifs <;> omega
    have tot := S.fst_tile.box_eq h
    rw [← box_add_left _ _ (j := L - L') (Nat.zero_le _) (Nat.sub_le L L'), S.apply_self] at tot
    have := box_nonneg (M := codeMap hc) (h := h) (L - L') L 0 n h
    have := S.box_apply_self (i := 0) (a := n) le_rfl le_rfl
    simp only [Nat.cast_one] at tot
    simp only [← hg₀] at *
    omega
  · have := S.one_le_box (a := n) le_rfl hlt
    have := box_nonneg (M := codeMap hc) (h := h) (L - L') L 0 n
      ((codeMap hc).rot ((codeMap hc).rot h))
    simp only [← hg₀] at *
    omega

/-- The other part when only the second domain is a bigon and reaches beyond twice the height. -/
theorem exists_part_of_two_mul_lt (S : IsTilePair hc x y A B h L n 1 L' n' 2)
    (hA : HeegaardFloer.IsDomain edge P A x y) (h2 : 2 * n < n') :
    ∃ y' A', IsPart (circ := circ) hc x (A + B) h y' A' := by
  have hlt := S.lt
  set g₀ := (codeMap hc).rot ((codeMap hc).rot ((codeMap hc).pos h 0 n)) with hg₀
  have er : vert hc g₀ 0 n = vert hc h 0 0 := by rw [S.vert_left le_rfl, Nat.sub_self]
  obtain ⟨hr, -⟩ := (S.fst_tile.corners S.colour_eq hA _).1.2 (Or.inl rfl)
  have hsym : ∀ s ≤ n', vert hc g₀ L' (n' - s) = vert hc g₀ 0 s := fun s hs => by
    have e := S.snd_tile.half rfl 0 s (Nat.zero_le L') hs
    rw [Nat.sub_zero] at e
    simp only [vert, hg₀, e]
    rfl
  obtain ⟨y', hy', key⟩ := exists_exchange_one (f := vert hc g₀ 0 (n' - n)) S.fst_generator hr
    (by rw [← er, circ_column hc S.colour_snd 0 (n' - n), circ_column hc S.colour_snd 0 n])
    (by rw [← hsym _ (Nat.sub_le n' n), show n' - (n' - n) = n by omega,
      circ_row hc S.colour_snd S.snd_tile.commutes le_rfl hlt.le, er])
  have heven : ∀ d, 2 ∣ box (codeMap hc) g₀ 0 L' n (n' - n) d := fun d =>
    S.snd_tile.two_dvd_box (by omega) d
  refine ⟨y', fun d => box (codeMap hc) g₀ 0 L' n (n' - n) d / 2, hy', fun d => ?_,
    fun d => Int.ediv_nonneg (box_nonneg ..) (by norm_num), fun d => ?_, fun p => ?_, ?_, ?_⟩
  · rw [← codeMap_next hc]
    exact congrArg (· / 2) (box_next S.snd_tile.commutes le_rfl (Nat.sub_le n' n) d)
  · obtain ⟨w, hw⟩ := heven d
    have := S.snd_tile.box_le (i₀ := 0) (s₀ := n) le_rfl (Nat.sub_le n' n) d
    have := S.fst_nonneg d
    simp only [← hg₀, Pi.add_apply, Nat.cast_ofNat] at *
    omega
  · obtain ⟨c₁, e₁⟩ := heven (p, 1)
    obtain ⟨c₃, e₃⟩ := heven (p, 3)
    obtain ⟨c₀, e₀⟩ := heven (p, 0)
    obtain ⟨c₂, e₂⟩ := heven (p, 2)
    have e := alternation_box hc S.colour_snd (Nat.zero_le L') (show n ≤ n' - n by omega) p
    have f : vert hc g₀ L' n = vert hc g₀ 0 (n' - n) := by
      rw [← hsym _ (Nat.sub_le n' n), show n' - (n' - n) = n by omega]
    rw [f, hsym n hlt.le, er] at e
    have k := key p
    simp only [alternation] at e ⊢
    rw [← hg₀] at e
    omega
  · simp [hg₀, S.box_apply_self (i := 0) (a := n) le_rfl (Nat.sub_le n' n)]
  · have := S.one_le_box (a := n) (b := n' - n) le_rfl (by omega)
    obtain ⟨w, hw⟩ := heven ((codeMap hc).rot ((codeMap hc).rot h))
    simp only [← hg₀] at *
    omega

/-- The other part when only the second domain is a bigon and ends before twice the height. -/
theorem exists_part_of_lt_two_mul (S : IsTilePair hc x y A B h L n 1 L' n' 2)
    (hA : HeegaardFloer.IsDomain edge P A x y) (h2 : n' < 2 * n) :
    ∃ y' A', IsPart (circ := circ) hc x (A + B) h y' A' := by
  have hlt := S.lt
  have hL := S.fst_tile.width_pos
  set g₀ := (codeMap hc).rot ((codeMap hc).rot ((codeMap hc).pos h 0 n)) with hg₀
  obtain ⟨k, rfl⟩ : ∃ k, n' = n + k := ⟨n' - n, by omega⟩
  have hk : k < n := by omega
  have er : vert hc g₀ 0 n = vert hc h 0 0 := by rw [S.vert_left le_rfl, Nat.sub_self]
  have hsym : ∀ s ≤ n + k, vert hc g₀ L' (n + k - s) = vert hc g₀ 0 s := fun s hs => by
    have e := S.snd_tile.half rfl 0 s (Nat.zero_le L') hs
    rw [Nat.sub_zero] at e
    simp only [vert, hg₀, e]
    rfl
  have hmid : vert hc g₀ 0 k = vert hc h 0 (n - k) := S.vert_left hk.le
  have hc0 : vert hc g₀ 0 0 = vert hc h 0 n := by rw [S.vert_left (Nat.zero_le n), Nat.sub_zero]
  have hz : vert hc g₀ L' 0 = vert hc g₀ 0 (n + k) := by
    rw [← hsym (n + k) le_rfl, Nat.sub_self]
  have hrk : vert hc g₀ L' k = vert hc g₀ 0 n := by
    rw [← hsym n (Nat.le_add_right n k), Nat.add_sub_cancel_left]
  obtain ⟨hr, -⟩ := (S.fst_tile.corners S.colour_eq hA _).1.2 (Or.inl rfl)
  obtain ⟨hx2, -⟩ := (S.fst_tile.corners S.colour_eq hA _).1.2 (Or.inr rfl)
  have hne : vert hc h 0 0 ≠ vert hc h L n := fun e => by
    rcases S.fst_tile.vert_eq _ _ _ _ (Nat.zero_le L) le_rfl (Nat.zero_le n) le_rfl e with
      w | w <;> omega
  have rowA : ∀ s ≤ n, circ (vert hc h L s, false) = circ (vert hc h 0 s, false) :=
    fun s hs => circ_row hc S.colour_eq S.fst_tile.commutes le_rfl hs
  have rowB : ∀ s ≤ n + k, circ (vert hc g₀ L' s, false) = circ (vert hc g₀ 0 s, false) :=
    fun s hs => circ_row hc S.colour_snd S.snd_tile.commutes le_rfl hs
  obtain ⟨y', hy', key⟩ := exists_exchange_two (f₁ := vert hc g₀ 0 (n + k))
    (f₂ := vert hc h L (n - k)) S.fst_generator hr hx2 hne
    (by rw [← er, circ_column hc S.colour_snd 0 (n + k), circ_column hc S.colour_snd 0 n])
    (by rw [circ_column hc S.colour_eq L (n - k), circ_column hc S.colour_eq L n])
    (by rw [← hz, rowB 0 (Nat.zero_le _), hc0, rowA n le_rfl])
    (by rw [rowA _ (Nat.sub_le n k), ← hmid, ← rowB k (Nat.le_add_left k n), hrk, er])
  refine ⟨y', fun d => box (codeMap hc) h 0 L (n - k) n d + box (codeMap hc) g₀ 0 L' 0 k d, hy',
    fun d => ?_, fun d => add_nonneg (box_nonneg ..) (box_nonneg ..), fun d => ?_, fun p => ?_,
    ?_, ?_⟩
  · rw [← codeMap_next hc]
    exact congr_arg₂ (· + ·) (box_next S.fst_tile.commutes le_rfl le_rfl d)
      (box_next S.snd_tile.commutes le_rfl (Nat.le_add_left k n) d)
  · have := S.fst_tile.box_le (i₀ := 0) (s₀ := n - k) le_rfl le_rfl d
    have e := S.snd_tile.box_add_box_le (Nat.zero_le k) hk.le (Nat.le_add_right n k) le_rfl d
    have f := S.snd_tile.box_mirror (a := 0) (b := k) (Nat.le_add_left k n) d
    rw [Nat.add_sub_cancel, Nat.sub_zero] at f
    simp only [← hg₀, Pi.add_apply, Nat.cast_one, one_mul, Nat.cast_ofNat] at *
    omega
  · have e := alternation_box hc S.colour_eq (Nat.zero_le L) (Nat.sub_le n k) p
    have f := alternation_box hc S.colour_snd (Nat.zero_le L') (Nat.zero_le k) p
    rw [hmid, hc0, hz, hrk, er] at f
    have k := key p
    simp only [alternation] at e f ⊢
    linarith
  · have q0 : 1 ≤ box (codeMap hc) h 0 L 0 1 h := by
      refine le_trans ?_ (square_le_box (i := 0) (s := 0) (mem_Ico.2 ⟨le_rfl, hL⟩) (by simp) h)
      simp only [square, DartMap.pos_zero, if_true]
      split_ifs <;> omega
    have := S.fst_tile.box_add_box_le (Nat.zero_le 1) (show 1 ≤ n - k by omega) (Nat.sub_le n k)
      le_rfl h
    rw [S.apply_self] at this
    have := box_nonneg (M := codeMap hc) (h := h) 0 L (n - k) n h
    have := S.box_apply_self (i := 0) (a := 0) le_rfl (Nat.le_add_left k n)
    simp only [Nat.cast_one] at *
    simp only [← hg₀] at *
    omega
  · have e := S.one_le_box (a := n) (b := n + k) le_rfl hlt
    have f := S.snd_tile.box_mirror (a := 0) (b := k) (Nat.le_add_left k n)
      ((codeMap hc).rot ((codeMap hc).rot h))
    rw [Nat.add_sub_cancel, Nat.sub_zero] at f
    have := box_nonneg (M := codeMap hc) (h := h) 0 L (n - k) n
      ((codeMap hc).rot ((codeMap hc).rot h))
    simp only [← hg₀] at *
    omega

/-- **The other part.** -/
theorem exists_part (S : IsTilePair hc x y A B h L n μ L' n' μ')
    (hA : HeegaardFloer.IsDomain edge P A x y) (hB : HeegaardFloer.IsDomain edge P B y z) :
    ∃ y' A', IsPart (circ := circ) hc x (A + B) h y' A' := by
  set g₀ := (codeMap hc).rot ((codeMap hc).rot ((codeMap hc).pos h 0 n)) with hg₀
  have hL' := S.snd_tile.width_pos
  have hn := S.fst_tile.height_pos
  have hlt := S.lt
  rcases S.snd_tile.times with hμ' | hμ'
  · subst hμ'
    obtain ⟨hgy, -⟩ := (S.snd_tile.corners S.colour_snd hB _).1.2 (Or.inr rfl)
    by_cases hgx : vert hc g₀ L' n' ∈ x
    · exact S.exists_part_of_mem hA hgx hgy
    rcases (S.fst_tile.corners S.colour_eq hA _).2.1 ⟨hgy, hgx⟩ with e | e
    swap
    · rw [show vert hc h 0 n = vert hc g₀ 0 0 by
        rw [S.vert_left (Nat.zero_le n), Nat.sub_zero]] at e
      rcases S.snd_tile.vert_eq _ _ _ _ le_rfl (Nat.zero_le L') le_rfl (Nat.zero_le n') e with
        w | w <;> omega
    rcases S.fst_tile.times with hμ | hμ
    swap
    · subst hμ
      have q := S.fst_tile.half rfl 0 n (Nat.zero_le L) le_rfl
      rw [Nat.sub_zero, Nat.sub_self] at q
      have : vert hc g₀ L' n' = vert hc g₀ 0 0 := by
        rw [e, vert, q]
        rfl
      rcases S.snd_tile.vert_eq _ _ _ _ le_rfl (Nat.zero_le L') le_rfl (Nat.zero_le n') this with
        w | w <;> omega
    subst hμ
    have hcol : (codeMap hc).colour ((codeMap hc).pos g₀ L' n') =
        (codeMap hc).colour ((codeMap hc).pos h L 0) := by
      simp only [DartMap.colour_pos, hg₀, DartMap.colour_rot, Bool.not_not]
    rcases (atVertex_iff hc _ _).2 e with q | q | q | q
    · exact S.exists_part_of_pos_eq hA q
    · rw [q] at hcol
      simp [DartMap.colour_rot] at hcol
    · exact S.exists_part_of_winding hA q
    · rw [q] at hcol
      simp [DartMap.colour_rot] at hcol
  · subst hμ'
    have hend : (codeMap hc).pos g₀ L' n' = (codeMap hc).pos h 0 n := by
      have q := S.snd_tile.half rfl 0 0 (Nat.zero_le L') (Nat.zero_le n')
      rw [Nat.sub_zero, Nat.sub_zero, DartMap.pos_zero] at q
      rw [hg₀, q, (codeMap hc).rot_four]
    rcases S.fst_tile.times with hμ | hμ
    · subst hμ
      rcases lt_trichotomy (2 * n) n' with h2 | h2 | h2
      · exact S.exists_part_of_two_mul_lt hA h2
      · exfalso
        have q := S.snd_tile.half rfl 0 n (Nat.zero_le L') hlt.le
        rw [Nat.sub_zero, show n' - n = n by omega] at q
        exact DartMap.east_iterate_ne_rot_rot L' ((codeMap hc).pos g₀ 0 n)
          ((S.snd_tile.commutes.iterate_east hlt.le le_rfl).trans q)
      · exact S.exists_part_of_lt_two_mul hA h2
    · subst hμ
      have q := S.fst_tile.half rfl 0 n (Nat.zero_le L) le_rfl
      rw [Nat.sub_zero, Nat.sub_self] at q
      exact S.exists_part_of_winding hA (by rw [← hg₀, hend, q, (codeMap hc).rot_four])

end IsTilePair

/-- **A split that holds one outer quadrant in its first part has a partner that holds the
other.** -/
theorem IsReflex.exists_partner (hN : IsNiceClosedCode edge circ P) (hx : IsGenerator circ x)
    (hz : IsGenerator circ z) (hR : IsReflex hN.dart D h)
    (hS : IsSplit hN.dart P x z D y A B) (hA : A h = 1) :
    ∃ y' A' B', IsSplit hN.dart P x z D y' A' B' ∧
      A' ((codeMap hN.dart).rot ((codeMap hN.dart).rot h)) = 1 := by
  obtain ⟨L, n, μ, L', n', μ', T, T', hlt, -, -⟩ := hR.exists_tiles hN hx hz hS hA
  have hB : B h = 0 := by
    have := congrFun hS.add_eq h
    simp only [Pi.add_apply, hA, hR.apply_self] at this
    omega
  have S : IsTilePair hN.dart x y A B h L n μ L' n' μ' :=
    ⟨hR.colour_eq, hx, hS.generator, hS.first.domain.2.2, hS.second.nonneg, hB, T, T', hlt⟩
  obtain ⟨y', A', hp⟩ := S.exists_part hS.first.domain hS.second.domain
  rw [hS.add_eq] at hp
  refine ⟨y', A', D - A', exists_split_of_part hN hx hz hS hp.generator hp.face hp.nonneg hp.le
    hp.alt hp.apply_rot_rot (k' := h) (by rw [hp.apply_self, hR.apply_self]; norm_num), ?_⟩
  have := hp.le ((codeMap hN.dart).rot ((codeMap hN.dart).rot h))
  have := hp.nonneg ((codeMap hN.dart).rot ((codeMap hN.dart).rot h))
  have := hp.apply_rot_rot
  rw [hR.apply_rot_rot] at *
  omega

end FloerTheory.BorderedUniqueness.CodeSquare

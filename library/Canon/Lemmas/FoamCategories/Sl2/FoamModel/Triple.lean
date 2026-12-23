/-
The passing of three rungs in the model of foams.
-/
import Canon.Lemmas.FoamCategories.Sl2.FoamModel.Rungs
import Canon.Lemmas.FoamCategories.Sl2.LocalTerms

/-!
# Three rungs passing each other

The two ways of passing three rungs past each other act alike on paths, up to the correction at
two equal rungs with a neighbour of the same direction between them.

* `FoamCat.Sl2.Colouring.pathOp_triple`: the model kills this relation.
-/

noncomputable section

namespace FoamCat.Sl2.Colouring

open PresentedBicategory

variable {m : ℕ} {K : Type*} [Field K] {x : Bool → K} {a b c : Step m} {p q r : Bool}
  {R : Colouring m} {B : Option (Labels m)} {s : List (Colouring m)}

/-- The colourings between three rungs, listed from the top. -/
def path₃ (a : Step m) (p : Bool) (b : Step m) (q : Bool) (c : Step m) (r : Bool)
    (R : Colouring m) : List (Colouring m) :=
  [move a p (move b q (move c r R)), move b q (move c r R), move c r R, R]

/-- Three moves can be made one after another. -/
def CanMove₃ (a : Step m) (p : Bool) (b : Step m) (q : Bool) (c : Step m) (r : Bool)
    (R : Colouring m) : Prop :=
  CanMove c r R ∧ CanMove b q (move c r R) ∧ CanMove a p (move b q (move c r R))

/-- Independent moves at the top can change places. -/
theorem CanMove₃.swap_top (h : CanMove₃ a p b q c r R) (hab : a.2 ≠ b.2)
    (hi : IndepMove a p b q) : CanMove₃ b q a p c r R :=
  ⟨h.1, (canMove_move_iff hab hi).1 h.2.2, (canMove_move_iff hab.symm hi.symm).2 h.2.1⟩

/-- Independent moves at the bottom can change places. -/
theorem CanMove₃.swap_bottom (h : CanMove₃ a p b q c r R) (hbc : b.2 ≠ c.2)
    (hi : IndepMove b q c r) : CanMove₃ a p c r b q R :=
  ⟨(canMove_move_iff hbc hi).1 h.2.1, (canMove_move_iff hbc.symm hi.symm).2 h.1,
    move_comm hbc hi ▸ h.2.2⟩

/-- The two pigments along equal steps at the top can change places. -/
theorem CanMove₃.swap_equal_top (h : CanMove₃ a (!q) a q c r R) :
    CanMove₃ a q a (!q) c r R :=
  ⟨h.1, (canMove_move_of_ne (Bool.not_ne_self q)).1 h.2.2,
    (canMove_move_of_ne (Bool.not_ne_self q).symm).2 h.2.1⟩

/-- The two pigments along equal steps at the bottom can change places. -/
theorem CanMove₃.swap_equal_bottom (h : CanMove₃ a p b (!r) b r R) :
    CanMove₃ a p b r b (!r) R :=
  ⟨(canMove_move_of_ne (Bool.not_ne_self r)).1 h.2.1,
    (canMove_move_of_ne (Bool.not_ne_self r).symm).2 h.1,
    move_comm_of_ne (Bool.not_ne_self r) ▸ h.2.2⟩

/-- An exchange of the two upper rungs. -/
theorem exchange_top (h : CanMove₃ a p b q c r R) (hab : a.2 ≠ b.2) :
    labelOp (pieceOp x) 0 1 (.exchange a b) (Finsupp.single (path₃ a p b q c r R) 1) =
      (if IndepMove a p b q then exchangeCoeff x a b p q else 0) •
        Finsupp.single (path₃ b q a p c r R) 1 := by
  rw [show labelOp (pieceOp x) 0 1 (.exchange a b)
      (Finsupp.single (path₃ a p b q c r R) 1) = _ from
    labelOp_exchange (pre := []) (post := [R]) hab h.2.1 rfl h.2.2 rfl rfl rfl]
  by_cases hi : IndepMove a p b q
  · rw [if_pos hi, if_pos hi, move_comm hab hi]
    rfl
  · rw [if_neg hi, if_neg hi, zero_smul]

/-- An exchange of the two lower rungs. -/
theorem exchange_bottom (h : CanMove₃ a p b q c r R) (hbc : b.2 ≠ c.2) :
    labelOp (pieceOp x) 1 0 (.exchange b c) (Finsupp.single (path₃ a p b q c r R) 1) =
      (if IndepMove b q c r then exchangeCoeff x b c q r else 0) •
        Finsupp.single (path₃ a p c r b q R) 1 := by
  rw [show labelOp (pieceOp x) 1 0 (.exchange b c)
      (Finsupp.single (path₃ a p b q c r R) 1) = _ from
    labelOp_exchange (pre := [move a p (move b q (move c r R))]) (post := []) hbc h.1 rfl h.2.1
      rfl rfl rfl]
  by_cases hi : IndepMove b q c r
  · rw [if_pos hi, if_pos hi]
    simp only [path₃, List.cons_append, List.nil_append]
    rw [move_comm hbc hi]
  · rw [if_neg hi, if_neg hi, zero_smul]

/-- Closing and opening the two equal upper rungs. -/
theorem mergeSplit_top (h : CanMove₃ a (!q) a q c r R) :
    mergeSplitOp x 0 1 a (Finsupp.single (path₃ a (!q) a q c r R) 1) =
      (((a.1 : ℤ) : K) * (diff x q)⁻¹) • Finsupp.single (path₃ a (!q) a q c r R) 1 +
        (diff x q)⁻¹ • Finsupp.single (path₃ a q a (!q) c r R) 1 := by
  rw [show mergeSplitOp x 0 1 a (Finsupp.single (path₃ a (!q) a q c r R) 1) = _ from
    mergeSplitOp_apply (pre := []) (post := [R]) h.2.1 rfl h.2.2 rfl rfl rfl]
  simp only [path₃, List.cons_append, List.nil_append]
  rw [move_comm_of_ne (Bool.not_ne_self q).symm]

/-- Closing and opening the two equal lower rungs. -/
theorem mergeSplit_bottom (h : CanMove₃ a p b (!r) b r R) :
    mergeSplitOp x 1 0 b (Finsupp.single (path₃ a p b (!r) b r R) 1) =
      (((b.1 : ℤ) : K) * (diff x r)⁻¹) • Finsupp.single (path₃ a p b (!r) b r R) 1 +
        (diff x r)⁻¹ • Finsupp.single (path₃ a p b r b (!r) R) 1 := by
  rw [show mergeSplitOp x 1 0 b (Finsupp.single (path₃ a p b (!r) b r R) 1) = _ from
    mergeSplitOp_apply (pre := [move a p (move b (!r) (move b r R))]) (post := []) h.1 rfl h.2.1
      rfl rfl rfl]
  simp only [path₃, List.cons_append, List.nil_append]
  rw [move_comm_of_ne (Bool.not_ne_self r).symm]

/-- Moving the lowest rung above the other two. -/
theorem exchange_up (h : CanMove₃ a p b q c r R) (hac : a.2 ≠ c.2) (hbc : b.2 ≠ c.2) :
    labelOp (pieceOp x) 0 1 (.exchange a c)
        (labelOp (pieceOp x) 1 0 (.exchange b c) (Finsupp.single (path₃ a p b q c r R) 1)) =
      ((if IndepMove b q c r then exchangeCoeff x b c q r else 0) *
          if IndepMove a p c r then exchangeCoeff x a c p r else 0) •
        Finsupp.single (path₃ c r a p b q R) 1 := by
  rw [exchange_bottom h hbc, map_smul]
  by_cases hi : IndepMove b q c r
  · rw [exchange_top (h.swap_bottom hbc hi) hac, smul_smul]
  · simp [hi]

/-- Moving the highest rung below the other two. -/
theorem exchange_down (h : CanMove₃ a p b q c r R) (hab : a.2 ≠ b.2) (hac : a.2 ≠ c.2) :
    labelOp (pieceOp x) 1 0 (.exchange a c)
        (labelOp (pieceOp x) 0 1 (.exchange a b) (Finsupp.single (path₃ a p b q c r R) 1)) =
      ((if IndepMove a p b q then exchangeCoeff x a b p q else 0) *
          if IndepMove a p c r then exchangeCoeff x a c p r else 0) •
        Finsupp.single (path₃ b q c r a p R) 1 := by
  rw [exchange_top h hab, map_smul]
  by_cases hi : IndepMove a p b q
  · rw [exchange_bottom (h.swap_top hab hi) hac, smul_smul]
  · simp [hi]

variable (x) in
/-- The operator of passing two rungs past each other. -/
def passOp (u v : ℕ) (a b : Step m) : Module.End K (List (Colouring m) →₀ K) :=
  if a = b then mergeSplitOp x u v a else labelOp (pieceOp x) u v (.exchange a b)

/-- Passing two rungs past each other acts as its operator. -/
theorem ActsAs.pass (u : List (Rung m)) (a b : Step m) (v : List (Rung m))
    {w₁ w₂ : List (Rung m)} (h₁ : u ++ [Rung.single a, .single b] ++ v = w₁)
    (h₂ : u ++ [Rung.single b, .single a] ++ v = w₂) :
    ActsAs x B w₁ w₂ (Sl2.pass B u a b v) (passOp x u.length v.length a b) := by
  unfold Sl2.pass passOp
  split_ifs with h
  · subst h
    exact ActsAs.mergeSplit u a v h₁ h₂
  · exact ActsAs.foamCell' u (Piece.exchange a b) v h₁ h₂

/-- The other pigment goes along a step that is met again after one at another node. -/
theorem ne_of_canMove_move_move (hab : a.2 ≠ b.2)
    (h : CanMove a p (move b q (move a r R))) : p ≠ r := by
  rintro rfl
  obtain ⟨h₁, h₂⟩ := h
  have hs : a.source = b.target := by
    by_contra hne
    simp [move, hne, a.source_ne_target] at h₁
  have ht : a.target = b.source := by
    by_contra hne
    simp [move, hne, a.source_ne_target.symm, ← hs] at h₂
  obtain ⟨e, i⟩ := a
  obtain ⟨e', j⟩ := b
  rcases Int.units_eq_one_or e with rfl | rfl <;> rcases Int.units_eq_one_or e' with rfl | rfl <;>
    simp [Step.source_pos, Step.target_pos, Step.source_neg, Step.target_neg, lo, hi,
      Fin.ext_iff] at hs ht hab <;> omega

/-- The difference at the middle rung of the two ways of passing equal rungs past it. -/
theorem passingCorrection_eq (hx : x false ≠ x true) (hab : a.2 ≠ b.2)
    (h : CanMove₃ a (!r) b q a r R) :
    ((a.1 : ℤ) : K) * (diff x r)⁻¹ *
        ((if IndepMove a (!r) b q then
            exchangeCoeff x a b (!r) q * exchangeCoeff x b a q (!r) else 0) -
          if IndepMove b q a r then exchangeCoeff x b a q r * exchangeCoeff x a b r q else 0) =
      ((passingCorrection a b a : ℤ) : K) := by
  by_cases hnear : a.Near b
  · by_cases hdir : a.1 = b.1
    · have hd : x r - x (!r) ≠ 0 := diff_ne_zero hx r
      have hpc : passingCorrection a b a =
          if (b.2 : ℕ) = a.2 + 1 then (a.1 : ℤ) else -(a.1 : ℤ) := by
        rcases hnear with hb | hb
        · simp [passingCorrection, hdir, hb, show ¬ (b.2 : ℕ) = b.2 + 1 + 1 by omega]
        · simp [passingCorrection, hdir, hb]
      rw [hpc]
      rcases eq_or_ne q r with rfl | hq
      · have hi : IndepMove a (!q) b q := Or.inl (Bool.not_ne_self q)
        have hi' : ¬ IndepMove b q a q := by simp [IndepMove, hnear.symm]
        rw [if_pos hi, if_neg hi', sub_zero]
        rcases hnear with hb | hb
        · rw [(exchangeCoeff_saddle hdir.symm hb).2, if_neg (by omega), diff]
          field_simp
          push_cast
          ring
        · rw [(exchangeCoeff_saddle hdir hb).1, if_pos hb, diff]
          field_simp
      · obtain rfl : q = !r := Bool.eq_not_of_ne hq
        have hi : IndepMove b (!r) a r := Or.inl (Bool.not_ne_self r)
        have hi' : ¬ IndepMove a (!r) b (!r) := by simp [IndepMove, hnear]
        rw [if_neg hi', if_pos hi, zero_sub]
        rcases hnear with hb | hb
        · rw [(exchangeCoeff_saddle hdir.symm hb).1, if_neg (by omega), diff]
          field_simp
          push_cast
          ring
        · rw [mul_comm (exchangeCoeff x b a (!r) r), (exchangeCoeff_saddle hdir hb).1,
            if_pos hb, diff]
          field_simp
          ring
    · have h₁ := indep_of_not_adjacent hab (fun e => hdir e.1) h.2.1 h.2.2
      have h₂ := indep_of_not_adjacent hab.symm (fun e => hdir e.1.symm) h.1 h.2.1
      have e₁ : (!r) ≠ q := h₁.resolve_right fun e => e hnear
      have e₂ : q ≠ r := h₂.resolve_right fun e => e hnear.symm
      cases q <;> cases r <;> simp at e₁ e₂
  · have hnear' : ¬ b.Near a := fun e => hnear e.symm
    have hn := hnear
    simp only [Step.Near, not_or] at hn
    simp [IndepMove, hnear, hnear', passingCorrection, exchangeCoeff, hn.1, hn.2]

/-- Passing equal rungs past a third one between them, in the two ways. -/
theorem triple_middle (hx : x false ≠ x true) (hab : a.2 ≠ b.2) (h : CanMove₃ a p b q a r R) :
    labelOp (pieceOp x) 0 1 (.exchange b a) (mergeSplitOp x 1 0 a
        (labelOp (pieceOp x) 0 1 (.exchange a b) (Finsupp.single (path₃ a p b q a r R) 1))) -
      labelOp (pieceOp x) 1 0 (.exchange a b) (mergeSplitOp x 0 1 a
        (labelOp (pieceOp x) 1 0 (.exchange b a) (Finsupp.single (path₃ a p b q a r R) 1))) =
      ((passingCorrection a b a : ℤ) : K) • Finsupp.single (path₃ a p b q a r R) 1 := by
  obtain rfl : p = !r := Bool.eq_not_of_ne (ne_of_canMove_move_move hab h.2.2)
  rw [exchange_top h hab, exchange_bottom h hab.symm, ← passingCorrection_eq hx hab h]
  simp only [map_smul]
  by_cases h₁ : IndepMove a (!r) b q <;> by_cases h₂ : IndepMove b q a r
  · rw [mergeSplit_bottom (h.swap_top hab h₁), mergeSplit_top (h.swap_bottom hab.symm h₂)]
    simp only [map_add, map_smul, exchange_top (h.swap_top hab h₁) hab.symm,
      exchange_top (h.swap_top hab h₁).swap_equal_bottom hab.symm,
      exchange_bottom (h.swap_bottom hab.symm h₂) hab,
      exchange_bottom (h.swap_bottom hab.symm h₂).swap_equal_top hab, if_pos h₁, if_pos h₂,
      if_pos h₁.symm, if_pos h₂.symm]
    match_scalars <;> ring
  · rw [mergeSplit_bottom (h.swap_top hab h₁)]
    simp only [map_add, map_smul, exchange_top (h.swap_top hab h₁) hab.symm,
      exchange_top (h.swap_top hab h₁).swap_equal_bottom hab.symm, if_pos h₁,
      if_pos h₁.symm, if_neg h₂]
    match_scalars <;> ring
  · rw [mergeSplit_top (h.swap_bottom hab.symm h₂)]
    simp only [map_add, map_smul, exchange_bottom (h.swap_bottom hab.symm h₂) hab,
      exchange_bottom (h.swap_bottom hab.symm h₂).swap_equal_top hab, if_neg h₁, if_pos h₂,
      if_pos h₂.symm]
    match_scalars <;> ring
  · simp [if_neg h₁, if_neg h₂]

/-- The two ways of passing three rungs past each other differ by the correction on paths. -/
theorem triple_apply (hx : x false ≠ x true) (hab : CanPass a b) (hbc : CanPass b c)
    (hac : CanPass a c) (h : CanMove₃ a p b q c r R) :
    passOp x 0 1 b c (passOp x 1 0 a c
        (passOp x 0 1 a b (Finsupp.single (path₃ a p b q c r R) 1))) -
      passOp x 1 0 a b (passOp x 0 1 a c
        (passOp x 1 0 b c (Finsupp.single (path₃ a p b q c r R) 1))) =
      ((passingCorrection a b c : ℤ) : K) • Finsupp.single (path₃ a p b q c r R) 1 := by
  by_cases eab : a = b
  · subst eab
    obtain rfl : p = !q := Bool.eq_not_of_ne (ne_of_canMove_move h.2.2)
    by_cases eac : a = c
    · subst eac
      obtain rfl : q = !r := Bool.eq_not_of_ne (ne_of_canMove_move h.2.1)
      exact absurd ((canMove_move_of_ne (by simp)).1 h.2.2) (by simp [not_canMove_move_self])
    · have hne : a.2 ≠ c.2 := hac.resolve_left eac
      simp only [passOp, ↓reduceIte, if_neg eac, passingCorrection,
        if_neg (fun e : a = c ∧ _ => eac e.1), Int.cast_zero, zero_smul]
      rw [sub_eq_zero, mergeSplit_top h, exchange_up h hne hne]
      simp only [map_add, map_smul, exchange_up h hne hne,
        exchange_up h.swap_equal_top hne hne]
      by_cases hi : IndepMove a q c r ∧ IndepMove a (!q) c r
      · rw [mergeSplit_bottom ((h.swap_bottom hne hi.1).swap_top hne hi.2)]
        match_scalars <;> ring
      · rcases not_and_or.1 hi with hi | hi <;> simp [hi]
  · have nab : a.2 ≠ b.2 := hab.resolve_left eab
    by_cases ebc : b = c
    · subst ebc
      obtain rfl : q = !r := Bool.eq_not_of_ne (ne_of_canMove_move h.2.1)
      simp only [passOp, ↓reduceIte, if_neg eab, passingCorrection,
        if_neg (fun e : a = b ∧ _ => eab e.1), Int.cast_zero, zero_smul]
      rw [sub_eq_zero, mergeSplit_bottom h, exchange_down h nab nab]
      simp only [map_add, map_smul, exchange_down h nab nab,
        exchange_down h.swap_equal_bottom nab nab]
      by_cases hi : IndepMove a p b (!r) ∧ IndepMove a p b r
      · rw [mergeSplit_top ((h.swap_top nab hi.1).swap_bottom nab hi.2)]
        match_scalars <;> ring
      · rcases not_and_or.1 hi with hi | hi <;> simp [hi]
    · have nbc : b.2 ≠ c.2 := hbc.resolve_left ebc
      by_cases eac : a = c
      · subst eac
        simp only [passOp, ↓reduceIte, if_neg eab, if_neg ebc]
        exact triple_middle hx nab h
      · have nac : a.2 ≠ c.2 := hac.resolve_left eac
        simp only [passOp, if_neg eab, if_neg ebc, if_neg eac, passingCorrection,
          if_neg (fun e : a = c ∧ _ => eac e.1), Int.cast_zero, zero_smul]
        rw [sub_eq_zero, exchange_top h nab, map_smul, map_smul, exchange_up h nac nbc, map_smul]
        by_cases hi : IndepMove a p b q
        · rw [exchange_up (h.swap_top nab hi) nbc nac, if_pos hi]
          by_cases hj : IndepMove b q c r ∧ IndepMove a p c r
          · rw [exchange_bottom ((h.swap_bottom nbc hj.1).swap_top nac hj.2) nab, if_pos hi,
              if_pos hj.1, if_pos hj.2]
            match_scalars
            ring
          · rcases not_and_or.1 hj with hj | hj <;> simp [hj]
        · by_cases hj : IndepMove b q c r ∧ IndepMove a p c r
          · rw [exchange_bottom ((h.swap_bottom nbc hj.1).swap_top nac hj.2) nab]
            simp [hi]
          · rcases not_and_or.1 hj with hj | hj <;> simp [hi, hj]

/-- The relation of passing three rungs past each other. -/
theorem pathOp_triple (hx : x false ≠ x true) (hab : CanPass a b) (hbc : CanPass b c)
    (hac : CanPass a c) (hs : IsPath fits rungMove B [.single a, .single b, .single c] s) :
    pathOp ℤ (genOp x)
      (Sl2.pass B [] a b [.single c] * Sl2.pass B [.single b] a c [] *
          Sl2.pass B [] b c [.single a] -
        Sl2.pass B [.single a] b c [] * Sl2.pass B [] a c [.single b] *
          Sl2.pass B [.single c] a b [] - passingCorrection a b c • 1)
      (Finsupp.single s 1) = 0 := by
  have hA := (((ActsAs.pass (x := x) (B := B) [] a b [Rung.single c]
      (w₁ := [.single a, .single b, .single c]) (w₂ := [.single b, .single a, .single c])
      rfl rfl).mul
    (ActsAs.pass [Rung.single b] a c [] (w₂ := [.single b, .single c, .single a]) rfl rfl)).mul
    (ActsAs.pass [] b c [Rung.single a] (w₂ := [.single c, .single b, .single a]) rfl rfl)).sub
    (((ActsAs.pass [Rung.single a] b c [] (w₁ := [.single a, .single b, .single c])
      (w₂ := [.single a, .single c, .single b]) rfl rfl).mul
      (ActsAs.pass [] a c [Rung.single b] (w₂ := [.single c, .single a, .single b]) rfl rfl)).mul
      (ActsAs.pass [Rung.single c] a b [] (w₂ := [.single c, .single b, .single a]) rfl rfl))
  obtain ⟨p, R₁, s', hp, hs', rfl⟩ := isChain_cons_single_iff.1 hs.1
  obtain ⟨q, r, R, hr, hq, e⟩ := isChain_pair_iff.1 hs'
  obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 e
  have key := triple_apply hx hab hbc hac ⟨hr, hq, hp⟩
  rcases eq_or_ne (passingCorrection a b c) 0 with h₀ | h₀
  · rw [h₀, zero_smul, sub_zero]
    rw [h₀, Int.cast_zero, zero_smul] at key
    exact hA.eq_zero hs key
  · obtain rfl : a = c := by
      by_contra hne
      exact h₀ (if_neg fun e => hne e.1)
    exact (hA.sub (ActsAs.smul_one _)).eq_zero hs (sub_eq_zero.2 key)

end FoamCat.Sl2.Colouring

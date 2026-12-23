/-
Configurations of excess minus two.
-/
import Canon.Lemmas.Knot.SliceRibbon.Lisca.GrowBack
import Mathlib.Algebra.Ring.Parity

/-!
# Excess minus two

An irreducible configuration without bridges and of excess `-2` is either two grown paths or one
path of one of three shapes.  The last one, in which some columns meet every row evenly, forces
an even numerator of the continued fraction.

## Main results

* `Knot.SliceRibbon.Lisca.levelTwo`: the classification.
-/

open Finset

namespace Knot.SliceRibbon.Lisca

variable {v : ℕ → ℕ → ℤ} {R C : Finset ℕ} {L M : List ℕ} {A B Cc D ca cb cm i s t j u : ℕ}

/-- Some nonempty set of columns meets every row evenly. -/
def IsEvenSet (v : ℕ → ℕ → ℤ) (R C Y : Finset ℕ) : Prop :=
  Y ⊆ C ∧ Y.Nonempty ∧ ∀ r ∈ R, Even (∑ k ∈ Y, v r k)

/-- A path with a set of columns meeting every row evenly, none of which has just two entries,
one of them at an end. -/
def HasEvenShape (v : ℕ → ℕ → ℤ) (R C : Finset ℕ) : Prop :=
  ∃ Z, IsStd v R C Z ∧ ∃ Y, IsEvenSet v R C Y ∧
    ∀ k ∈ Y, ∀ a b, IsPairCol v R C k a b → ¬ IsEnd v R C a

/-- The first shape: `(2ᵗ, 3, s + 2, t + 2, 3, 2ˢ)` with `t, s ≥ 1`. -/
structure IsShapeOne (v : ℕ → ℕ → ℤ) (R C : Finset ℕ) (L M : List ℕ)
    (A B Cc D ca cb cm : ℕ) : Prop where
  /-- The rows along the path. -/
  isStd : IsStd v R C (L ++ A :: B :: Cc :: D :: M)
  /-- The outer rows have square two. -/
  twos : ∀ x ∈ L ++ M, ip v C x x = 2
  /-- The first middle row. -/
  wtA : ip v C A A = 3
  /-- The second middle row. -/
  wtB : ip v C B B = M.length + 2
  /-- The third middle row. -/
  wtC : ip v C Cc Cc = L.length + 2
  /-- The fourth middle row. -/
  wtD : ip v C D D = 3
  /-- There are rows before. -/
  left_ne : L ≠ []
  /-- There are rows after. -/
  right_ne : M ≠ []
  /-- The column of the first row. -/
  pairA : ∀ x ∈ (L ++ [A]).head?, IsPairCol v R C ca x Cc
  /-- The column of the last row. -/
  pairB : ∀ x ∈ (D :: M).getLast?, IsPairCol v R C cb B x
  /-- The middle column. -/
  pairM : IsPairCol v R C cm A D
  /-- There are no further columns with two entries. -/
  only : ∀ k a b, IsPairCol v R C k a b → k = ca ∨ k = cb ∨ k = cm

/-- The second shape: `(2ᵗ, 3 + s, 2, t + 2, 3, 2ˢ)`. -/
structure IsShapeTwo (v : ℕ → ℕ → ℤ) (R C : Finset ℕ) (L M : List ℕ)
    (A B Cc D ca cb cm : ℕ) : Prop where
  /-- The rows along the path. -/
  isStd : IsStd v R C (L ++ A :: B :: Cc :: D :: M)
  /-- The outer rows have square two. -/
  twos : ∀ x ∈ L ++ M, ip v C x x = 2
  /-- The first middle row. -/
  wtA : ip v C A A = M.length + 3
  /-- The second middle row. -/
  wtB : ip v C B B = 2
  /-- The third middle row. -/
  wtC : ip v C Cc Cc = L.length + 2
  /-- The fourth middle row. -/
  wtD : ip v C D D = 3
  /-- The column of the first row. -/
  pairA : ∀ x ∈ (L ++ [A]).head?, IsPairCol v R C ca x Cc
  /-- The column of the last row. -/
  pairB : ∀ x ∈ (D :: M).getLast?, IsPairCol v R C cb A x
  /-- The middle column. -/
  pairM : IsPairCol v R C cm B D
  /-- There are no further columns with two entries. -/
  only : ∀ k a b, IsPairCol v R C k a b → k = ca ∨ k = cb ∨ k = cm
  /-- Without rows before, some columns other than `cb` meet every row evenly. -/
  even : L = [] → ∃ Y, IsEvenSet v R C Y ∧ cb ∉ Y

/-- One of the three shapes. -/
def IsShape (v : ℕ → ℕ → ℤ) (R C : Finset ℕ) : Prop :=
  HasEvenShape v R C ∨ (∃ L M A B Cc D ca cb cm, IsShapeOne v R C L M A B Cc D ca cb cm) ∨
    ∃ L M A B Cc D ca cb cm, IsShapeTwo v R C L M A B Cc D ca cb cm

/-- A shape is one path. -/
theorem IsShape.exists_isStd (hS : IsShape v R C) : ∃ Z, IsStd v R C Z := by
  rcases hS with ⟨Z, hZ, -⟩ | ⟨L, M, A, B, Cc, D, ca, cb, cm, h⟩ |
    ⟨L, M, A, B, Cc, D, ca, cb, cm, h⟩
  exacts [⟨Z, hZ⟩, ⟨_, h.isStd⟩, ⟨_, h.isStd⟩]

/-- The head of a list does not see what follows its first part. -/
theorem head?_append_cons (L : List ℕ) (A : ℕ) (M : List ℕ) :
    (L ++ A :: M).head? = (L ++ [A]).head? := by
  cases L <;> rfl

/-- The last entry of a list does not see what precedes its last part. -/
theorem getLast?_append_cons (L : List ℕ) (A : ℕ) (M : List ℕ) :
    (L ++ A :: M).getLast? = (A :: M).getLast? := by
  rw [List.getLast?_append, List.getLast?_cons]
  rfl

/-- The four middle rows of a shape, its first and its last row are where they should be. -/
private theorem shape_ne (hZ : IsStd v R C (L ++ A :: B :: Cc :: D :: M)) {x y : ℕ}
    (hx : x ∈ (L ++ [A]).head?) (hy : y ∈ (D :: M).getLast?) :
    x ≠ B ∧ x ≠ Cc ∧ x ≠ D ∧ x ≠ y ∧ y ≠ A ∧ y ≠ B ∧ y ≠ Cc ∧ A ≠ B ∧ A ≠ Cc ∧ A ≠ D ∧
      B ≠ Cc ∧ B ≠ D ∧ Cc ≠ D := by
  have hnd := hZ.nodup
  rw [List.nodup_append] at hnd
  obtain ⟨-, h2, h3⟩ := hnd
  simp only [List.nodup_cons, List.mem_cons, not_or] at h2
  obtain ⟨⟨hAB, hAC, hAD, hAM⟩, ⟨hBC, hBD, hBM⟩, ⟨hCD, hCM⟩, hDM, -⟩ := h2
  have hy' : y = D ∨ y ∈ M := List.mem_cons.1 (List.mem_of_getLast? hy)
  have hx' : x = A ∨ x ∈ L := by
    have := List.mem_of_head? hx
    rw [List.mem_append, List.mem_singleton] at this
    exact this.symm
  have notA : x ∈ L → ∀ z ∈ A :: B :: Cc :: D :: M, x ≠ z := fun hxL z hz => h3 x hxL z hz
  have hxyne : x ≠ y := by
    rcases hx' with rfl | hxL
    · rintro rfl
      exact hy'.elim hAD hAM
    · exact notA hxL y (by rcases hy' with rfl | h <;> simp [*])
  have hout : ∀ z, z = B ∨ z = Cc ∨ z = D → x ≠ z := fun z hz => by
    rcases hx' with rfl | hxL
    · rcases hz with rfl | rfl | rfl
      exacts [hAB, hAC, hAD]
    · exact notA hxL z (by rcases hz with rfl | rfl | rfl <;> simp)
  have hin : ∀ z, z ∉ M → z ≠ D → y ≠ z := fun z h1 h2 e =>
    hy'.elim (fun e' => h2 (e.symm.trans e')) fun hm => h1 (e ▸ hm)
  exact ⟨hout B (.inl rfl), hout Cc (.inr (.inl rfl)), hout D (.inr (.inr rfl)), hxyne,
    hin A hAM hAD, hin B hBM hBD, hin Cc hCM hCD, hAB, hAC, hAD, hBC, hBD, hCD⟩

/-- Growth of the first shape gives the first shape. -/
theorem IsShapeOne.growBack (hb : GrowBack v R C i s t j u)
    (hS : IsShapeOne v (R.erase s) (C.erase i) L M A B Cc D ca cb cm) : IsShape v R C := by
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1
    (mt List.head?_eq_none_iff.1 (show L ++ [A] ≠ [] by simp))
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1
    (mt List.getLast?_eq_none_iff.1 (show D :: M ≠ [] by simp))
  obtain ⟨hxB, hxC, hxD, hxy, hyA, hyB, hyC, hAB, hAC, hAD, hBC, hBD, hCD⟩ :=
    shape_ne hS.isStd hx hy
  have hnd := List.nodup_append.1 hS.isStd.nodup
  have hmem : ∀ z ∈ L ++ A :: B :: Cc :: D :: M, z ∈ R.erase s := fun z hz =>
    hS.isStd.rows ▸ List.mem_toFinset.2 hz
  have hwA := hb.weight (hmem A (by simp))
  have hwB := hb.weight (hmem B (by simp))
  have hwC := hb.weight (hmem Cc (by simp))
  have hwD := hb.weight (hmem D (by simp))
  have hiA : ¬ IsEnd v (R.erase s) (C.erase i) A := hS.isStd.not_isEnd hS.left_ne (by simp)
  have hiD : ¬ IsEnd v (R.erase s) (C.erase i) D :=
    (show IsStd v (R.erase s) (C.erase i) ((L ++ [A, B, Cc]) ++ D :: M) by
      simpa using hS.isStd).not_isEnd (by simp) hS.right_ne
  have hiB : ¬ IsEnd v (R.erase s) (C.erase i) B :=
    (show IsStd v (R.erase s) (C.erase i) ((L ++ [A]) ++ B :: (Cc :: D :: M)) by
      simpa using hS.isStd).not_isEnd (by simp) (by simp)
  have hiC : ¬ IsEnd v (R.erase s) (C.erase i) Cc :=
    (show IsStd v (R.erase s) (C.erase i) ((L ++ [A, B]) ++ Cc :: D :: M) by
      simpa using hS.isStd).not_isEnd (by simp) (by simp)
  have hAx := hS.pairA x hx
  have hBy := hS.pairB y hy
  have hneab : ca ≠ cb := fun e => by
    rcases (e ▸ hAx).unique hBy with ⟨a, -⟩ | ⟨a, -⟩
    exacts [hxB a.symm, hBC a]
  have hneam : ca ≠ cm := fun e => by
    rcases (e ▸ hAx).unique hS.pairM with ⟨-, a⟩ | ⟨-, a⟩
    exacts [hCD a.symm, hxD a.symm]
  have hnebm : cb ≠ cm := fun e => by
    rcases (e ▸ hBy).unique hS.pairM with ⟨a, -⟩ | ⟨-, a⟩
    exacts [hAB a, hBD a.symm]
  rcases hS.only j u t hb.pair with rfl | rfl | rfl
  · -- a row before
    obtain ⟨rfl, rfl⟩ : u = x ∧ t = Cc := (hAx.unique hb.pair).resolve_right fun e =>
      hiC (e.1 ▸ hb.isEnd_new)
    have htL : ∀ z ∈ L ++ M, z ≠ t := fun z hz e => by
      subst e
      rcases List.mem_append.1 hz with h1 | h1
      · exact hnd.2.2 z h1 z (by simp) rfl
      · have h4 := hnd.2.1
        simp only [List.nodup_cons, List.mem_cons, not_or] at h4
        exact h4.2.2.1.2 h1
    refine .inr (.inl ⟨s :: L, M, A, B, t, D, i, cb, cm,
      { isStd := hb.isStd_cons hS.isStd ((head?_append_cons L A _).trans hx), twos := ?_
        wtA := by rw [hwA, hS.wtA, if_neg hAC, add_zero]
        wtB := by rw [hwB, hS.wtB, if_neg hBC, add_zero]
        wtC := by rw [hwC, hS.wtC, if_pos rfl, List.length_cons]; push_cast; ring
        wtD := by rw [hwD, hS.wtD, if_neg hCD.symm, add_zero]
        left_ne := List.cons_ne_nil _ _, right_ne := hS.right_ne
        pairA := by rintro _ ⟨⟩; exact hb.toIsPairCol
        pairB := fun z hz => hb.lift (hS.pairB z hz) hneab.symm
        pairM := hb.lift hS.pairM hneam.symm
        only := fun k a b hp => (hb.pair_cases hp).imp_right fun hk =>
          (hS.only k a b hk.2.2.2).resolve_left hk.1 }⟩)
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hb.left_two
    · rw [hb.weight (hmem z (by simp at hz ⊢; tauto)), hS.twos z hz, if_neg (htL z hz), add_zero]
  · -- a row after
    obtain ⟨rfl, rfl⟩ : u = y ∧ t = B := (hBy.symm.unique hb.pair).resolve_right fun e =>
      hiB (e.1 ▸ hb.isEnd_new)
    have htL : ∀ z ∈ L ++ M, z ≠ t := fun z hz e => by
      subst e
      rcases List.mem_append.1 hz with h1 | h1
      · exact hnd.2.2 z h1 z (by simp) rfl
      · have h4 := hnd.2.1
        simp only [List.nodup_cons, List.mem_cons, not_or] at h4
        exact h4.2.1.2.2 h1
    refine .inr (.inl ⟨L, M ++ [s], A, t, Cc, D, ca, i, cm,
      { isStd := by simpa using hb.isStd_concat hS.isStd (by
          rw [show L ++ A :: t :: Cc :: D :: M = (L ++ [A, t, Cc]) ++ D :: M by simp,
            getLast?_append_cons]; exact hy)
        twos := ?_
        wtA := by rw [hwA, hS.wtA, if_neg hAB, add_zero]
        wtB := by rw [hwB, hS.wtB, if_pos rfl, List.length_append, List.length_singleton]
                  push_cast; ring
        wtC := by rw [hwC, hS.wtC, if_neg hBC.symm, add_zero]
        wtD := by rw [hwD, hS.wtD, if_neg hBD.symm, add_zero]
        left_ne := hS.left_ne, right_ne := by simp
        pairA := fun z hz => hb.lift (hS.pairA z hz) hneab
        pairB := fun z hz => by
          rw [← List.cons_append, List.getLast?_concat, Option.mem_some_iff] at hz
          exact hz ▸ hb.toIsPairCol.symm
        pairM := hb.lift hS.pairM hnebm.symm
        only := fun k a b hp => by
          rcases hb.pair_cases hp with hk | hk
          · exact .inr (.inl hk)
          · rcases hS.only k a b hk.2.2.2 with e | e | e
            exacts [.inl e, absurd e hk.1, .inr (.inr e)] }⟩)
    intro z hz
    simp only [List.mem_append, List.mem_singleton] at hz
    rcases hz with hz | hz | rfl
    · rw [hb.weight (hmem z (by simp [hz])), hS.twos z (by simp [hz]),
        if_neg (htL z (by simp [hz])), add_zero]
    · rw [hb.weight (hmem z (by simp [hz])), hS.twos z (by simp [hz]),
        if_neg (htL z (by simp [hz])), add_zero]
    · exact hb.left_two
  · rcases hS.pairM.unique hb.pair with ⟨e, -⟩ | ⟨e, -⟩
    exacts [absurd (e ▸ hb.isEnd_new) hiA, absurd (e ▸ hb.isEnd_new) hiD]

/-- Growth keeps a set of columns meeting every row evenly if it avoids the second column. -/
theorem GrowBack.isEvenSet (hb : GrowBack v R C i s t j u) {Y : Finset ℕ}
    (hY : IsEvenSet v (R.erase s) (C.erase i) Y) (hjY : j ∉ Y) : IsEvenSet v R C Y := by
  refine ⟨hY.1.trans (erase_subset _ _), hY.2.1, fun r hr => ?_⟩
  by_cases hrs : r = s
  · subst hrs
    rw [sum_eq_zero fun k hk => hb.eq_zero_left k (mem_of_mem_erase (hY.1 hk))
      (mem_erase.1 (hY.1 hk)).1 fun e => hjY (e ▸ hk)]
    exact Even.zero
  · exact hY.2.2 r (mem_erase.2 ⟨hrs, hr⟩)

/-- Growth of the second shape gives one of the shapes. -/
theorem IsShapeTwo.growBack (hb : GrowBack v R C i s t j u)
    (hS : IsShapeTwo v (R.erase s) (C.erase i) L M A B Cc D ca cb cm) : IsShape v R C := by
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1
    (mt List.head?_eq_none_iff.1 (show L ++ [A] ≠ [] by simp))
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1
    (mt List.getLast?_eq_none_iff.1 (show D :: M ≠ [] by simp))
  obtain ⟨hxB, hxC, hxD, hxy, hyA, hyB, hyC, hAB, hAC, hAD, hBC, hBD, hCD⟩ :=
    shape_ne hS.isStd hx hy
  have hnd := List.nodup_append.1 hS.isStd.nodup
  have h4 := hnd.2.1
  simp only [List.nodup_cons, List.mem_cons, not_or] at h4
  have hmem : ∀ z ∈ L ++ A :: B :: Cc :: D :: M, z ∈ R.erase s := fun z hz =>
    hS.isStd.rows ▸ List.mem_toFinset.2 hz
  have hwA := hb.weight (hmem A (by simp))
  have hwB := hb.weight (hmem B (by simp))
  have hwC := hb.weight (hmem Cc (by simp))
  have hwD := hb.weight (hmem D (by simp))
  have hiB : ¬ IsEnd v (R.erase s) (C.erase i) B :=
    (show IsStd v (R.erase s) (C.erase i) ((L ++ [A]) ++ B :: (Cc :: D :: M)) by
      simpa using hS.isStd).not_isEnd (by simp) (by simp)
  have hiC : ¬ IsEnd v (R.erase s) (C.erase i) Cc :=
    (show IsStd v (R.erase s) (C.erase i) ((L ++ [A, B]) ++ Cc :: D :: M) by
      simpa using hS.isStd).not_isEnd (by simp) (by simp)
  have hAx := hS.pairA x hx
  have hBy := hS.pairB y hy
  have hneab : ca ≠ cb := fun e => by
    rcases (e ▸ hAx).unique hBy with ⟨-, a⟩ | ⟨a, -⟩
    exacts [hyC a, hAC a]
  have hneam : ca ≠ cm := fun e => by
    rcases (e ▸ hAx).unique hS.pairM with ⟨-, a⟩ | ⟨-, a⟩
    exacts [hCD a.symm, hxD a.symm]
  have hnebm : cb ≠ cm := fun e => by
    rcases (e ▸ hBy).unique hS.pairM with ⟨a, -⟩ | ⟨-, a⟩
    exacts [hAB a.symm, hAD a.symm]
  have hLt : ∀ z ∈ L, ∀ w ∈ A :: B :: Cc :: D :: M, z ≠ w := hnd.2.2
  rcases hS.only j u t hb.pair with rfl | rfl | rfl
  · -- a row before
    obtain ⟨rfl, rfl⟩ : u = x ∧ t = Cc := (hAx.unique hb.pair).resolve_right fun e =>
      hiC (e.1 ▸ hb.isEnd_new)
    refine .inr (.inr ⟨s :: L, M, A, B, t, D, i, cb, cm,
      { isStd := hb.isStd_cons hS.isStd ((head?_append_cons L A _).trans hx), twos := ?_
        wtA := by rw [hwA, hS.wtA, if_neg hAC, add_zero]
        wtB := by rw [hwB, hS.wtB, if_neg hBC, add_zero]
        wtC := by rw [hwC, hS.wtC, if_pos rfl, List.length_cons]; push_cast; ring
        wtD := by rw [hwD, hS.wtD, if_neg hCD.symm, add_zero]
        pairA := by rintro _ ⟨⟩; exact hb.toIsPairCol
        pairB := fun z hz => hb.lift (hS.pairB z hz) hneab.symm
        pairM := hb.lift hS.pairM hneam.symm
        only := fun k a b hp => (hb.pair_cases hp).imp_right fun hk =>
          (hS.only k a b hk.2.2.2).resolve_left hk.1
        even := fun e => absurd e (List.cons_ne_nil _ _) }⟩)
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hb.left_two
    · have htz : z ≠ t := fun e => by
        subst e
        rcases List.mem_append.1 hz with h1 | h1
        · exact hLt z h1 z (by simp) rfl
        · exact h4.2.2.1.2 h1
      rw [hb.weight (hmem z (by simp at hz ⊢; tauto)), hS.twos z hz, if_neg htz, add_zero]
  · rcases hBy.unique hb.pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- a row before, over the column of the last row
      have hL : L = [] := by
        by_contra hne
        exact hS.isStd.not_isEnd hne (by simp) hb.isEnd_new
      subst hL
      obtain ⟨Y, hY, hjY⟩ := hS.even rfl
      have hstd := hb.isStd_cons hS.isStd rfl
      rcases eq_or_ne M [] with rfl | hM
      · -- read from the other end
        obtain rfl : D = t := Option.some.inj (by simpa using hy)
        refine .inr (.inr ⟨[], [s], D, Cc, B, u, cm, i, ca,
          { isStd := by simpa using hstd.reverse
            twos := by simpa using hb.left_two
            wtA := by rw [hwD, hS.wtD, if_pos rfl]; norm_num
            wtB := by rw [hwC, hS.wtC, if_neg hCD]; norm_num
            wtC := by rw [hwB, hS.wtB, if_neg hBD]; norm_num
            wtD := by rw [hwA, hS.wtA, if_neg hAD]; norm_num
            pairA := by rintro _ ⟨⟩; exact (hb.lift hS.pairM hnebm.symm).symm
            pairB := by rintro _ ⟨⟩; exact hb.toIsPairCol.symm
            pairM := (hb.lift (hS.pairA u rfl) hneab).symm
            only := fun k a b hp => by
              rcases hb.pair_cases hp with hk | hk
              · exact .inr (.inl hk)
              · rcases hS.only k a b hk.2.2.2 with e | e | e
                exacts [.inr (.inr e), absurd e hk.1, .inl e]
            even := fun _ => ⟨Y, hb.isEvenSet hY hjY,
              fun hiY => (mem_erase.1 (hY.1 hiY)).1 rfl⟩ }⟩)
      · refine .inl ⟨_, hstd, Y, hb.isEvenSet hY hjY, fun k hk a b hp ha => ?_⟩
        rcases hb.pair_cases hp with hk' | ⟨hkj, has, -, hp'⟩
        · exact (mem_erase.1 (hY.1 hk)).1 hk'
        · have hiD : ¬ IsEnd v (R.erase s) (C.erase i) D :=
            (show IsStd v (R.erase s) (C.erase i) ([u, B, Cc] ++ D :: M) by
              simpa using hS.isStd).not_isEnd (by simp) hM
          have hiu : ¬ IsEnd v R C u :=
            (show IsStd v R C ([s] ++ u :: (B :: Cc :: D :: M)) from hstd).not_isEnd
              (by simp) (by simp)
          have ha' := ha.restrict (erase_subset _ _) hb.toIsPairCol.prod_drop
            (mem_erase.2 ⟨has, ha.1⟩)
          rcases hS.only k a b hp' with e | e | e
          · subst e
            rcases (hS.pairA u rfl).unique hp' with ⟨e, -⟩ | ⟨e, -⟩
            exacts [hiu (e ▸ ha), hiC (e ▸ ha')]
          · exact hkj e
          · subst e
            rcases hS.pairM.unique hp' with ⟨e, -⟩ | ⟨e, -⟩
            exacts [hiB (e ▸ ha'), hiD (e ▸ ha')]
    · -- a row after
      refine .inr (.inr ⟨L, M ++ [s], t, B, Cc, D, ca, i, cm,
        { isStd := by simpa using hb.isStd_concat hS.isStd (by
            rw [show L ++ t :: B :: Cc :: D :: M = (L ++ [t, B, Cc]) ++ D :: M by simp,
              getLast?_append_cons]; exact hy)
          twos := ?_
          wtA := by rw [hwA, hS.wtA, if_pos rfl, List.length_append, List.length_singleton]
                    push_cast; ring
          wtB := by rw [hwB, hS.wtB, if_neg hAB.symm, add_zero]
          wtC := by rw [hwC, hS.wtC, if_neg hAC.symm, add_zero]
          wtD := by rw [hwD, hS.wtD, if_neg hAD.symm, add_zero]
          pairA := fun z hz => hb.lift (hS.pairA z hz) hneab
          pairB := fun z hz => by
            rw [← List.cons_append, List.getLast?_concat, Option.mem_some_iff] at hz
            exact hz ▸ hb.toIsPairCol.symm
          pairM := hb.lift hS.pairM hnebm.symm
          only := fun k a b hp => by
            rcases hb.pair_cases hp with hk | hk
            · exact .inr (.inl hk)
            · rcases hS.only k a b hk.2.2.2 with e | e | e
              exacts [.inl e, absurd e hk.1, .inr (.inr e)]
          even := fun e => by
            obtain ⟨Y, hY, hjY⟩ := hS.even e
            exact ⟨Y, hb.isEvenSet hY hjY, fun hiY => (mem_erase.1 (hY.1 hiY)).1 rfl⟩ }⟩)
      intro z hz
      simp only [List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | hz | rfl
      · rw [hb.weight (hmem z (by simp [hz])), hS.twos z (by simp [hz]),
          if_neg (hLt z hz t (by simp)), add_zero]
      · rw [hb.weight (hmem z (by simp [hz])), hS.twos z (by simp [hz]),
          if_neg (fun e : z = t => h4.1.2.2.2 (e ▸ hz)), add_zero]
      · exact hb.left_two
  · -- the middle column: only at the last row
    obtain ⟨rfl, rfl⟩ : u = D ∧ t = B := (hS.pairM.symm.unique hb.pair).resolve_right fun e =>
      hiB (e.1 ▸ hb.isEnd_new)
    have hM : M = [] := by
      by_contra hne
      exact (show IsStd v (R.erase s) (C.erase i) ((L ++ [A, t, Cc]) ++ u :: M) by
        simpa using hS.isStd).not_isEnd (by simp) hne hb.isEnd_new
    subst hM
    obtain rfl : y = u := Option.some.inj (by simpa using hy.symm)
    have hstd : IsStd v R C (L ++ A :: t :: Cc :: y :: [s]) := by
      simpa using hb.isStd_concat hS.isStd (by
        rw [show L ++ [A, t, Cc, y] = (L ++ [A, t, Cc]) ++ y :: [] by simp, getLast?_append_cons]
        rfl)
    rcases eq_or_ne L [] with rfl | hL
    · obtain rfl : x = A := Option.some.inj (by simpa using hx.symm)
      refine .inr (.inr ⟨[s], [], y, Cc, t, x, i, cb, ca,
        { isStd := by simpa using hstd.reverse
          twos := by simpa using hb.left_two
          wtA := by rw [hwD, hS.wtD, if_neg hBD.symm]; norm_num
          wtB := by rw [hwC, hS.wtC, if_neg hBC.symm]; norm_num
          wtC := by rw [hwB, hS.wtB, if_pos rfl]; norm_num
          wtD := by rw [hwA, hS.wtA, if_neg hAB]; norm_num
          pairA := by rintro _ ⟨⟩; exact hb.toIsPairCol
          pairB := by rintro _ ⟨⟩; exact (hb.lift hBy hnebm).symm
          pairM := (hb.lift hAx hneam).symm
          only := fun k a b hp => by
            rcases hb.pair_cases hp with hk | hk
            · exact .inl hk
            · rcases hS.only k a b hk.2.2.2 with e | e | e
              exacts [.inr (.inr e), .inr (.inl e), absurd e hk.1]
          even := fun e => absurd e (List.cons_ne_nil _ _) }⟩)
    · refine .inr (.inl ⟨L, [s], A, t, Cc, y, ca, i, cb,
        { isStd := hstd
          twos := ?_
          wtA := by rw [hwA, hS.wtA, if_neg hAB]; norm_num
          wtB := by rw [hwB, hS.wtB, if_pos rfl]; norm_num
          wtC := by rw [hwC, hS.wtC, if_neg hBC.symm]; norm_num
          wtD := by rw [hwD, hS.wtD, if_neg hBD.symm]; norm_num
          left_ne := hL, right_ne := List.cons_ne_nil _ _
          pairA := fun z hz => hb.lift (hS.pairA z hz) hneam
          pairB := by rintro _ ⟨⟩; exact hb.toIsPairCol.symm
          pairM := hb.lift hBy hnebm
          only := fun k a b hp => by
            rcases hb.pair_cases hp with hk | hk
            · exact .inr (.inl hk)
            · rcases hS.only k a b hk.2.2.2 with e | e | e
              exacts [.inl e, .inr (.inr e), absurd e hk.1] }⟩)
      intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · rw [hb.weight (hmem z (by simp [hz])), hS.twos z (by simp [hz]),
          if_neg (hLt z hz t (by simp)), add_zero]
      · rw [List.mem_singleton] at hz
        exact hz ▸ hb.left_two

/-- Growth of a shape gives a shape. -/
theorem IsShape.growBack (hb : GrowBack v R C i s t j u)
    (hS : IsShape v (R.erase s) (C.erase i)) : IsShape v R C := by
  rcases hS with ⟨Z, hZ, Y, hY, hav⟩ | ⟨L, M, A, B, Cc, D, ca, cb, cm, h⟩ |
    ⟨L, M, A, B, Cc, D, ca, cb, cm, h⟩
  · have hjY : j ∉ Y := fun hjY => hav j hjY u t hb.pair hb.isEnd_new
    obtain ⟨Z', hZ'⟩ : ∃ Z', IsStd v R C Z' :=
      (hZ.eq_head_or_last hb.isEnd_new).elim (fun e => ⟨_, hb.isStd_cons hZ e⟩)
        fun e => ⟨_, hb.isStd_concat hZ e⟩
    refine .inl ⟨Z', hZ', Y, hb.isEvenSet hY hjY, fun k hk a b hp ha => ?_⟩
    rcases hb.pair_cases hp with hk' | ⟨-, has, -, hp'⟩
    · exact (mem_erase.1 (hY.1 hk)).1 hk'
    · exact hav k hk a b hp' (ha.restrict (erase_subset _ _) hb.toIsPairCol.prod_drop
        (mem_erase.2 ⟨has, ha.1⟩))
  · exact h.growBack hb
  · exact h.growBack hb

/-- No two columns with two entries join both ends to one row. -/
def NoFork (v : ℕ → ℕ → ℤ) (R C : Finset ℕ) : Prop :=
  ∀ h d x T y, IsPairCol v R C h x T → IsPairCol v R C d T y → IsEnd v R C x → IsEnd v R C y →
    x = y

/-- Growth of a path keeps that no two such columns join both ends to one row. -/
theorem NoFork.growBack {Z : List ℕ} (hb : GrowBack v R C i s t j u)
    (hZ : IsStd v (R.erase s) (C.erase i) Z) (hF : NoFork v (R.erase s) (C.erase i)) :
    NoFork v R C := by
  obtain ⟨Z', hZ', hends⟩ : ∃ Z', IsStd v R C Z' ∧
      (Z'.head? = some s ∨ Z'.getLast? = some s) :=
    (hZ.eq_head_or_last hb.isEnd_new).elim (fun e => ⟨_, hb.isStd_cons hZ e, .inl rfl⟩)
      fun e => ⟨_, hb.isStd_concat hZ e, .inr (by simp)⟩
  have main : ∀ {h d T y}, IsPairCol v R C h s T → IsPairCol v R C d T y → IsEnd v R C y →
      s = y := fun {h d T y} hh hd hy => by
    by_contra hne
    obtain rfl : h = i := (hb.pair_cases hh).resolve_right fun hk => hk.2.1 rfl
    obtain rfl : T = t := (hb.toIsPairCol.unique hh).elim (fun e => e.2)
      fun e => absurd e.1 hb.toIsPairCol.ne
    rcases hb.pair_cases hd with rfl | ⟨hdj, -, hys, hd'⟩
    · rcases hh.unique hd with ⟨e, -⟩ | ⟨-, e⟩
      exacts [hh.ne e.symm, hne e.symm]
    have huy := hF j d u T y hb.pair hd' hb.isEnd_new
      (hy.restrict (erase_subset _ _) hb.toIsPairCol.prod_drop (mem_erase.2 ⟨hys, hy.1⟩))
    subst huy
    have h2 : 2 ≤ Z.length := by
      rw [← List.toFinset_card_of_nodup hZ.nodup, hZ.rows]
      exact (card_pair hb.pair.ne).symm.le.trans (card_le_card
        (by simp [insert_subset_iff, hb.pair.left_mem, hb.pair.right_mem]))
    obtain ⟨w, -, hw⟩ := exists_adj_of_isChain hZ.chain h2
      (List.mem_toFinset.1 (hZ.rows.symm ▸ hb.pair.left_mem))
    have := hb.toIsPairCol.adj_drop_iff.1 hw
    exact this.2.2 (hy.adj_unique this.1 hb.adj.symm)
  intro h d x T y hh hd hx hy
  rcases hends with hs | hs
  · rcases hZ'.eq_head_or_last hx with ex | ex
    · obtain rfl : x = s := Option.some.inj (ex.symm.trans hs)
      exact main hh hd hy
    · rcases hZ'.eq_head_or_last hy with ey | ey
      · obtain rfl : y = s := Option.some.inj (ey.symm.trans hs)
        exact (main hd.symm hh.symm hx).symm
      · exact Option.some.inj (ex.symm.trans ey)
  · rcases hZ'.eq_head_or_last hx with ex | ex
    · rcases hZ'.eq_head_or_last hy with ey | ey
      · exact Option.some.inj (ex.symm.trans ey)
      · obtain rfl : y = s := Option.some.inj (ey.symm.trans hs)
        exact (main hd.symm hh.symm hx).symm
    · obtain rfl : x = s := Option.some.inj (ex.symm.trans hs)
      exact main hh hd hy

/-- A row undoing a growth, or only ends of square at least three. -/
def GrowOrHeavyEnds (v : ℕ → ℕ → ℤ) (R C : Finset ℕ) : Prop :=
  (∃ i s t, IsGrow v R C i s t) ∨ ∀ x, IsEnd v R C x → 3 ≤ ip v C x x

/-- Growth of two grown paths gives two grown paths. -/
theorem IsTwoPaths.growBack (h : IsConfig v R C) (hb : GrowBack v R C i s t j u)
    (h' : IsConfig v (R.erase s) (C.erase i)) (hirr' : Irreducible v (R.erase s) (C.erase i))
    (hP : IsTwoPaths v (R.erase s) (C.erase i)) : IsTwoPaths v R C := by
  obtain ⟨g, f, X, Y, P, hG⟩ := hP
  obtain ⟨-, htend, hside⟩ := hG.isPairCol_ends h' hirr' hb.pair
  have hrow : ∀ {X Y : List ℕ}, IsGrown v (R.erase s) (C.erase i) g f X Y P → u ∈ X → t ∈ Y →
      IsTwoPaths v R C := fun {X Y} hG hu ht => by
    have hclosed : Closed v R C Y := fun z hz y hzy => by
      have hzs := (mem_erase.1 (hG.mem_rows z (List.mem_append_right _ hz))).1
      have hys : y ≠ s := fun e => by
        have := hb.isEnd.adj_unique (e ▸ hzy).symm hb.adj
        exact List.disjoint_of_nodup_append hG.nodup hu (this ▸ hz)
      exact hG.closed_right z hz y (hb.toIsPairCol.adj_drop_iff.2 ⟨hzy, hzs, hys⟩)
    obtain ⟨X', Y', f', P', hG'⟩ := h.exists_isGrown hb.toIsPairCol hb.isEnd
      (hb.isEnd_of_drop htend hb.pair.ne.symm) fun hsp =>
        (mem_erase.1 (hG.mem_rows s (List.mem_append_right _
          (hclosed.mem_of_samePath hsp.symm ht)))).1 rfl
    exact ⟨i, f', _, _, P', hG'⟩
  rcases hside with ⟨hu, ht⟩ | ⟨hu, ht⟩
  exacts [hrow hG hu ht, hrow hG.symm hu ht]

/-- Without a row undoing a growth, a single path of excess `-2` is `(3, 2, 2, 3)`. -/
private theorem levelTwo_base (h : IsConfig v R C) (hirr : Irreducible v R C)
    (hnb : bridges v R C = ∅) (hI : configExcess v R C = -2)
    (hG : ¬ ∃ i s t, IsGrow v R C i s t) :
    IsTwoPaths v R C ∨ (IsShape v R C ∧ NoFork v R C ∧ GrowOrHeavyEnds v R C) := by
  rcases exists_move h hirr hnb (by omega) with hA | hP | hg | ⟨i, s, t, hp⟩
  · rw [hA.configExcess_eq] at hI; omega
  · exact .inl hP
  · exact absurd hg hG
  right
  obtain ⟨hp, hs3, ht3⟩ := hp
  have h' := hp.isConfig_drop h ht3
  have hirr' := IsHeavyPair.irreducible h hirr hnb ⟨hp, hs3, ht3⟩
  have hle := level_drop_le h hnb ⟨hp, hs3, ht3⟩
  have hlb := neg_three_le_level h' hirr'
  have hsv : ip v C s s = 3 := by
    by_contra hne
    obtain ⟨-, hA⟩ := isTypeA_of_level_le h' hirr' (by omega)
    have := hA.configExcess_eq
    rw [hp.configExcess_drop] at this
    omega
  have hb0 : bridges v (R.erase s) (C.erase i) = ∅ := by
    refine eq_empty_of_forall_notMem fun b hb => hG ?_
    exact exists_isGrow_of_bridge_three h hp ht3 hsv hnb (mem_bridges.1 hb)
  obtain ⟨-, m, c, f, z, X, Y, hA⟩ := isTypeA_of_level_le h' hirr' (by
    rw [level, hb0, card_empty, hp.configExcess_drop, hI, hsv]; norm_num)
  obtain ⟨hmi, hmC⟩ := mem_erase.1 hA.single_mem
  obtain ⟨hci, hcC⟩ := mem_erase.1 hA.col_mem
  have hzR' : z ∈ R.erase s := by rw [← hA.isStd.rows]; simp
  obtain ⟨hzs, hzR⟩ := mem_erase.1 hzR'
  have hvzc : v z c ≠ 0 := fun e => by
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1
      (mt List.head?_eq_none_iff.1 fun e : X = [] => hA.grow.ne_nil.1 (by simp [e]))
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1
      (mt List.head?_eq_none_iff.1 fun e : Y = [] => hA.grow.ne_nil.2 (by simp [e]))
    simpa [e] using (hA.near a ha b hb).1
  have hsm : v s m ≠ 0 := fun hsm => by
    have := (hirr.isTypeA h hmC hzR hA.single_sq fun r hr hrz => by
      by_cases hrs : r = s
      · exact hrs ▸ hsm
      · exact hA.single_zero r (mem_erase.2 ⟨hrs, hr⟩) hrz).configExcess_eq
    omega
  have e1 := ip_erase (v := v) hp.mem s s
  rw [hsv, hp.left_sq] at e1
  obtain ⟨hsm1, d, hd, hdm, hsd, h0⟩ :=
    exists_other_of_ip_two hA.single_mem (by rw [e1]; norm_num) hsm
  have hip : ∀ r ∈ R, r ≠ s → r ≠ t → ip v C s r = v s m * v r m + v s d * v r d :=
    fun r hr hrs hrt => by
      have e2 : ip v (C.erase i) s r = ip v C s r := by
        rw [ip_erase hp.mem, hp.eq_zero r hr hrs hrt, mul_zero, sub_zero]
      rw [← e2, ip, sum_eq_add m d hdm.symm (fun l hl hne => by rw [h0 l hl hne.1 hne.2, zero_mul])
        (fun hh => absurd hA.single_mem hh) (fun hh => absurd hd hh)]
  obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1
    (mt List.head?_eq_none_iff.1 fun e : X = [] => hA.grow.ne_nil.1 (by simp [e]))
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1
    (mt List.head?_eq_none_iff.1 fun e : Y = [] => hA.grow.ne_nil.2 (by simp [e]))
  obtain ⟨hn1, hn2, hn0⟩ := hA.near l hl q hq
  have hch := List.isChain_append.1 hA.isStd.chain
  have hzl := (hch.2.2 l (by rwa [List.getLast?_reverse]) z rfl).symm
  have hzq := (List.isChain_cons.1 hch.2.1).1 q hq
  have hndA := List.nodup_append.1 hA.isStd.nodup
  have hlq : l ≠ q := hndA.2.2 l (List.mem_reverse.2 (List.mem_of_head? hl)) q
    (List.mem_cons_of_mem _ (List.mem_of_head? hq))
  have hzl0 := (hp.adj_drop_iff.1 hzl).1
  have hzq0 := (hp.adj_drop_iff.1 hzq).1
  have hnzs : ¬ Adj v R C z s := fun ha =>
    (hzl0.eq_or_eq hzq0 ha hlq).elim (fun e => (mem_erase.1 hzl.spec.2.1).1 e.symm)
      fun e => (mem_erase.1 hzq.spec.2.1).1 e.symm
  have hzt : z ≠ t := fun hzt => by
    subst hzt
    by_cases hdc : d = c
    · have hip' : ip v C s z = v s i * v z i + (v s m * v z m + v s d * v z d) := by
        rw [ip, ← add_sum_erase C (fun k => v s k * v z k) hp.mem, sum_eq_add m d hdm.symm
          (fun l hl hne => by rw [h0 l hl hne.1 hne.2, zero_mul])
          (fun hh => absurd hA.single_mem hh) (fun hh => absurd hd hh)]
      rw [h.ip_eq_zero_of_not_adj hp.left_mem hzR hzs.symm fun x => hnzs x.symm] at hip'
      have hzc : v z d * v z d = 1 := by
        rw [hdc]
        exact (exists_other_of_ip_two hA.col_mem hA.two hvzc).1
      rcases mul_self_eq_one_iff.1 hp.left_sq with a1 | a1 <;>
        rcases mul_self_eq_one_iff.1 hp.right_sq with a2 | a2 <;>
        rcases mul_self_eq_one_iff.1 hsm1 with a3 | a3 <;>
        rcases mul_self_eq_one_iff.1 hA.single_sq with a4 | a4 <;>
        rcases mul_self_eq_one_iff.1 hsd with a5 | a5 <;>
        rcases mul_self_eq_one_iff.1 hzc with a6 | a6 <;>
        rw [a1, a2, a3, a4, a5, a6] at hip' <;> norm_num at hip'
    · have hsc : v s c = 0 := h0 c hA.col_mem hA.col_ne fun e => hdc e.symm
      have hbr : IsBridge v R C z := ⟨c, hcC, l, q, hlq, hzl0, hzq0, fun x hx a b c' => by
        by_cases hxs : x = s
        · exact hxs ▸ hsc
        · exact hn0 x (mem_erase.2 ⟨hxs, hx⟩) a b c', hn1, hn2, ht3⟩
      have := mem_bridges.2 hbr
      simp [hnb] at this
  obtain rfl : d = c := by
    have e := hip z hzR hzs hzt
    rw [h.ip_eq_zero_of_not_adj hp.left_mem hzR hzs.symm fun x => hnzs x.symm] at e
    by_contra hdc
    rw [hA.centre_zero d hd hdm hdc, mul_zero, add_zero] at e
    exact mul_ne_zero hsm (fun e' => by simpa [e'] using hA.single_sq) e.symm
  have hside : ∀ {a b}, Adj v R C s a → Adj v R C s b → a ∈ X.reverse ++ z :: Y →
      b ∈ X.reverse ++ z :: Y → a = b := fun {a b} ha hb' hma hmb => by
    have := lt_iff_lt_of_isChain hA.isStd.chain (s := s) (fun hm =>
      (mem_erase.1 (hA.isStd.rows ▸ List.mem_toFinset.2 hm)).1 rfl) a hma b hmb
    rcases ha with ⟨e, -⟩ | ⟨e, -⟩ <;> rcases hb' with ⟨e', -⟩ | ⟨e', -⟩ <;> omega
  have hlmem : l ∈ X.reverse ++ z :: Y := by simp [List.mem_of_head? hl]
  have hqmem : q ∈ X.reverse ++ z :: Y := by simp [List.mem_of_head? hq]
  have htouch : ∀ r, Adj v (R.erase s) (C.erase i) z r → v r d ≠ 0 → r = t ∨ Adj v R C s r :=
    fun r hr hrd => by
      obtain ⟨hrs, hrR⟩ := mem_erase.1 hr.spec.2.1
      refine or_iff_not_imp_left.2 fun hrt => h.adj_of_ip_ne hp.left_mem hrR hrs.symm ?_
      rw [hip r hrR hrs hrt, hA.single_zero r hr.spec.2.1 hr.spec.2.2.1.symm, mul_zero, zero_add]
      exact mul_ne_zero (fun e => by simp [e] at hsd) hrd
  -- name the neighbour `l` that is `t`
  suffices main : ∀ {X Y : List ℕ} {l q : ℕ}, IsTypeAData v (R.erase s) (C.erase i) m d f z X Y →
      X.head? = some l → Y.head? = some q → l = t → Adj v R C s q →
      IsShape v R C ∧ NoFork v R C ∧ GrowOrHeavyEnds v R C by
    have hl' := htouch l hzl fun e => by simp [e] at hn1
    have hq' := htouch q hzq fun e => by simp [e] at hn2
    rcases hl' with hl' | hl'
    · rcases hq' with hq' | hq'
      · exact absurd (hl'.trans hq'.symm) hlq
      · exact main hA hl hq hl' hq'
    · rcases hq' with hq' | hq'
      · refine main (X := Y) (Y := X) ?_ hq hl hq' hl'
        exact { isStd := by simpa using hA.isStd.reverse
                single_mem := hA.single_mem, single_sq := hA.single_sq
                single_zero := hA.single_zero, two := hA.two, grow := hA.grow.symm
                col_mem := hA.col_mem, col_ne := hA.col_ne, centre_zero := hA.centre_zero
                near := fun a ha b hb => by
                  obtain ⟨e1, e2, e3⟩ := hA.near b hb a ha
                  exact ⟨by rw [mul_comm]; exact e2, by rw [mul_comm]; exact e1,
                    fun x hx a b c => e3 x hx c b a⟩
                far := fun a ha b hb => (hA.far b hb a ha).symm
                other := hA.other }
      · exact absurd (hside hl' hq' hlmem hqmem) hlq
  clear! l q X Y
  intro X Y l q hA hl hq hlt hsq
  subst hlt
  have hside : ∀ {a b}, Adj v R C s a → Adj v R C s b → a ∈ X.reverse ++ z :: Y →
      b ∈ X.reverse ++ z :: Y → a = b := fun {a b} ha hb' hma hmb => by
    have := lt_iff_lt_of_isChain hA.isStd.chain (s := s) (fun hm =>
      (mem_erase.1 (hA.isStd.rows ▸ List.mem_toFinset.2 hm)).1 rfl) a hma b hmb
    rcases ha with ⟨e, -⟩ | ⟨e, -⟩ <;> rcases hb' with ⟨e', -⟩ | ⟨e', -⟩ <;> omega
  obtain ⟨hn1, hn2, hn0⟩ := hA.near l hl q hq
  have hch := List.isChain_append.1 hA.isStd.chain
  have hzq := (List.isChain_cons.1 hch.2.1).1 q hq
  have hzl := (hch.2.2 l (by rwa [List.getLast?_reverse]) z rfl).symm
  obtain ⟨Yt, rfl⟩ := List.head?_eq_some_iff.1 hq
  obtain ⟨X2, rfl⟩ := List.head?_eq_some_iff.1 hl
  have hndA := List.nodup_append.1 hA.isStd.nodup
  have hYt : Yt = [] := by
    by_contra hne
    obtain ⟨y, Yt', rfl⟩ := List.exists_cons_of_ne_nil hne
    have hqy := (List.isChain_cons.1 (List.isChain_cons.1 hch.2.1).2).1 y rfl
    have hq0 := (hp.adj_drop_iff.1 hqy).1
    have h2 := List.nodup_cons.1 hndA.2.1
    rcases (hp.adj_drop_iff.1 hzq).1.symm.eq_or_eq hsq.symm hq0 hzs with e | e
    · exact h2.1 (by simp [e])
    · exact (mem_erase.1 hqy.spec.2.1).1 e
  subst hYt
  have hlq : l ≠ q := hndA.2.2 l (by simp) q (by simp)
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1
    (mt List.getLast?_eq_none_iff.1 (List.cons_ne_nil l X2))
  have hfar := hA.far x hx q rfl
  obtain ⟨hfi, hfC⟩ := mem_erase.1 hfar.mem
  have hfm : f ≠ m := fun e => by
    have h1 := hfar.ne_zero.1
    rw [e, hA.single_zero x hfar.left_mem fun e' => ?_] at h1
    · exact h1 rfl
    · exact hndA.2.2 x (List.mem_reverse.2 (List.mem_of_getLast? hx)) z List.mem_cons_self e'
  have hfd : f ≠ d := fun e => by
    rcases hfar.eq_or_eq hzR' (by rw [e]; exact hvzc) with e' | e'
    · exact hndA.2.2 x (List.mem_reverse.2 (List.mem_of_getLast? hx)) z List.mem_cons_self e'.symm
    · exact hzq.spec.2.2.1 e'
  have hsf : v s f = 0 := h0 f hfar.mem hfm hfd
  have hpf : IsPairCol v R C f x q :=
    ⟨hfC, mem_of_mem_erase hfar.left_mem, mem_of_mem_erase hfar.right_mem, hfar.ne,
      hfar.left_sq, hfar.right_sq, fun r hr a b => by
        by_cases hrs : r = s
        · exact hrs ▸ hsf
        · exact hfar.eq_zero r (mem_erase.2 ⟨hrs, hr⟩) a b⟩
  have hrows : ∀ w ∈ (l :: X2).reverse ++ z :: [q], w ∈ R.erase s := fun w hw =>
    hA.isStd.rows ▸ List.mem_toFinset.2 hw
  have hlR' := hrows l (by simp)
  have hqR' := hrows q (by simp)
  obtain ⟨hls, hlR⟩ := mem_erase.1 hlR'
  obtain ⟨hqs, hqR⟩ := mem_erase.1 hqR'
  have hwq : ip v (C.erase i) q q = ip v C q q := by
    rw [hp.ip_self_drop hqR', if_neg hlq.symm, sub_zero]
  have hX2 : X2 = [] := by
    by_contra hne
    refine hG ⟨f, x, q, hpf, ?_, ?_, ?_, ?_⟩
    · have hgr := hA.grow.symm.eq_replicate
      have hmem : ip v (C.erase i) x x ∈ wts v (C.erase i) (l :: X2) :=
        List.mem_map_of_mem (List.mem_of_getLast? hx)
      rw [hgr] at hmem
      have := List.eq_of_mem_replicate hmem
      have hxl : x ≠ l := fun e => by
        obtain ⟨a, m', rfl⟩ := List.exists_cons_of_ne_nil hne
        rw [List.getLast?_cons_cons] at hx
        exact (List.nodup_cons.1 (List.nodup_reverse.1 hndA.1)).1
          (e ▸ List.mem_of_getLast? hx)
      rwa [hp.ip_self_drop hfar.left_mem, if_neg hxl, sub_zero] at this
    · have hlen := congrArg List.length hA.grow.symm.eq_replicate
      simp only [wts, List.length_map, List.length_cons, List.length_replicate] at hlen
      have := List.length_pos_of_ne_nil hne
      rw [← hwq]
      omega
    · have hend : IsEnd v (R.erase s) (C.erase i) x := by
        obtain ⟨w, hw⟩ : ∃ w, (l :: X2).reverse = x :: w :=
          List.head?_eq_some_iff.1 (by rwa [List.head?_reverse])
        exact IsStd.isEnd_head (l := w ++ z :: [q]) (by simpa [hw] using hA.isStd)
      obtain ⟨hxs, hxR⟩ := mem_erase.1 hfar.left_mem
      refine isEnd_of_adj_unique hxR fun a b ha hb => hend.adj_unique
        (hp.adj_drop_iff.2 ⟨ha, hxs, ?_⟩) (hp.adj_drop_iff.2 ⟨hb, hxs, ?_⟩)
      · rintro rfl
        exact hfar.ne (hside ha.symm hsq (List.mem_append_left _
          (List.mem_reverse.2 (List.mem_of_getLast? hx))) (by simp))
      · rintro rfl
        exact hfar.ne (hside hb.symm hsq (List.mem_append_left _
          (List.mem_reverse.2 (List.mem_of_getLast? hx))) (by simp))
    · intro ha
      rcases hzq.symm.spec, hsq.symm.eq_or_eq (hp.adj_drop_iff.1 hzq).1.symm ha.symm hzs.symm with
        ⟨-, e | e⟩
      · exact (mem_erase.1 hfar.left_mem).1 e
      · exact hndA.2.2 x (List.mem_reverse.2 (List.mem_of_getLast? hx)) z List.mem_cons_self e
  subst hX2
  obtain rfl : x = l := Option.some.inj (by simpa using hx.symm)
  have hwt : ip v (C.erase i) x x = 2 ∧ ip v (C.erase i) q q = 2 := by
    have hl2 := congrArg List.length hA.grow.eq_replicate
    have hq2 := congrArg List.length hA.grow.symm.eq_replicate
    simp only [wts, List.map_cons, List.map_nil, List.length_cons, List.length_nil,
      List.length_replicate] at hl2 hq2
    have := h'.two_le x hlR'
    have := h'.two_le q hqR'
    omega
  have hzd1 := (exists_other_of_ip_two hA.col_mem hA.two hvzc).1
  have hxd1 : v x d * v x d = 1 := by
    calc v x d * v x d = (v x d * v x d) * (v z d * v z d) := by rw [hzd1, mul_one]
      _ = (v x d * v z d) * (v x d * v z d) := by ring
      _ = 1 := by rw [hn1]; ring
  have hqd1 : v q d * v q d = 1 := by
    calc v q d * v q d = (v z d * v z d) * (v q d * v q d) := by rw [hzd1, one_mul]
      _ = (v z d * v q d) * (v z d * v q d) := by ring
      _ = 1 := by rw [hn2]; ring
  have hstd' : IsStd v (R.erase s) (C.erase i) [x, z, q] := by simpa using hA.isStd
  have hstd : IsStd v R C ([] ++ x :: z :: q :: s :: []) := by
    refine ⟨?_, ?_, ?_⟩
    · have := hstd'.chain
      simp only [List.isChain_cons_cons] at this
      simp only [List.nil_append, List.isChain_cons_cons]
      exact ⟨(hp.adj_drop_iff.1 this.1).1, (hp.adj_drop_iff.1 this.2.1).1, hsq.symm,
        List.isChain_singleton _⟩
    · have := hstd'.nodup
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
        not_or] at this
      simp [this, hls, hzs, hqs]
    · rw [← insert_erase hp.left_mem, ← hstd'.rows]
      ext w
      simp
      tauto
  have hxC0 := hA.single_zero x hlR' hzt.symm
  have hqC0 := hA.single_zero q hqR' hzq.spec.2.2.1.symm
  have hpm : IsPairCol v R C m z s := ⟨hmC, hzR, hp.left_mem, hzs, hA.single_sq, hsm1,
    fun r hr a b => hA.single_zero r (mem_erase.2 ⟨b, hr⟩) a⟩
  have hcols : ∀ k ∈ C, k = i ∨ k = m ∨ k = d ∨ k = f := fun k hk => by
    refine or_iff_not_imp_left.2 fun hki => ?_
    have hsub : ({m, d, f} : Finset ℕ) ⊆ C.erase i := by
      simp [insert_subset_iff, hA.single_mem, hA.col_mem, hfar.mem]
    have h3 : ({m, d, f} : Finset ℕ).card = 3 := by
      rw [card_insert_of_notMem (by simp [hdm.symm, hfm.symm]), card_pair hfd.symm]
    have hcR : (C.erase i).card = 3 := by
      rw [← h'.card_eq, ← hstd'.rows, List.toFinset_card_of_nodup hstd'.nodup]
      rfl
    have := eq_of_subset_of_card_le hsub (by omega)
    have hk' : k ∈ ({m, d, f} : Finset ℕ) := this ▸ mem_erase.2 ⟨hki, hk⟩
    simpa using hk'
  have honly : ∀ k a b, IsPairCol v R C k a b → k = f ∨ k = i ∨ k = m := fun k a b hk => by
    rcases hcols k hk.mem with e | e | e | e
    · exact .inr (.inl e)
    · exact .inr (.inr e)
    · subst e
      have h1 := hk.eq_or_eq hlR fun e => by simp [e] at hxd1
      have h2 := hk.eq_or_eq hzR hvzc
      have h3 := hk.eq_or_eq hqR fun e => by simp [e] at hqd1
      have := hzq.spec.2.2.1
      omega
    · exact .inl e
  have hweights : ip v C x x = 3 ∧ ip v C q q = 2 ∧ ip v C z z = 2 := by
    refine ⟨?_, hwq ▸ hwt.2, ?_⟩
    · have := hp.ip_self_drop hlR'
      rw [if_pos rfl, hwt.1] at this
      omega
    · have := hp.ip_self_drop hzR'
      rw [if_neg hzt, hA.two] at this
      omega
  have even2 : ∀ {a b : ℤ}, a * a = 1 → b * b = 1 → Even (a + b) := fun {a b} ha hb => by
    rcases mul_self_eq_one_iff.1 ha with rfl | rfl <;>
      rcases mul_self_eq_one_iff.1 hb with rfl | rfl <;> decide
  refine ⟨.inr (.inr ⟨[], [], x, z, q, s, f, i, m,
    { isStd := hstd, twos := by simp
      wtA := by rw [hweights.1]; rfl
      wtB := hweights.2.2
      wtC := by rw [hweights.2.1]; rfl
      wtD := hsv
      pairA := by rintro _ ⟨⟩; exact hpf
      pairB := by rintro _ ⟨⟩; exact hp.symm
      pairM := hpm
      only := honly
      even := fun _ => ⟨{f, m, d}, ⟨by simp [insert_subset_iff, hfC, hmC, hcC], by simp,
        fun r hr => ?_⟩, by simp [hfi.symm, hmi.symm, hci.symm]⟩ }⟩), ?_, .inr ?_⟩
  · rw [sum_insert (by simp [hfm, hfd]), sum_pair hdm.symm]
    rw [← hstd.rows] at hr
    simp only [List.nil_append, List.toFinset_cons, List.toFinset_nil, mem_insert,
      Finset.notMem_empty, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · rw [hxC0, zero_add]; exact even2 hpf.left_sq hxd1
    · rw [hpf.eq_zero r hzR (Ne.symm hzl.spec.2.2.1.symm) (Ne.symm hzq.spec.2.2.1.symm), zero_add]
      exact even2 hA.single_sq hzd1
    · rw [hqC0, zero_add]; exact even2 hpf.right_sq hqd1
    · rw [hsf, zero_add]; exact even2 hsm1 hsd
  · intro k k' a T b hk hk' ha hb
    have hends : ∀ {e}, IsEnd v R C e → e = x ∨ e = s := fun {e} he => by
      rcases hstd.eq_head_or_last he with e' | e' <;> simp at e' <;> simp [e']
    by_contra hab
    have := hzl.spec.2.2.1
    have := hzq.spec.2.2.1
    have key : ∀ {k k' T}, IsPairCol v R C k x T → IsPairCol v R C k' T s → False :=
      fun {k k' T} hk hk' => by
        have hTx := hk.ne
        have hTs := hk'.ne
        rcases honly k _ _ hk with rfl | rfl | rfl
        · rcases honly k' _ _ hk' with rfl | rfl | rfl <;>
            first
              | (have := hpf.unique hk; have := hpf.unique hk'; omega)
              | (have := hpf.unique hk; have := hp.unique hk'; omega)
              | (have := hpf.unique hk; have := hpm.unique hk'; omega)
        · have := hp.unique hk; omega
        · have := hpm.unique hk; omega
    rcases hends ha with rfl | rfl <;> rcases hends hb with rfl | rfl
    exacts [hab rfl, key hk hk', key hk'.symm hk.symm, hab rfl]
  · intro e he
    rcases hstd.eq_head_or_last he with e' | e' <;> simp at e' <;> subst e'
    exacts [hweights.1.ge, hsv.ge]

/-- **Excess minus two.**  An irreducible configuration without bridges and of excess `-2` is two
grown paths or one of the shapes. -/
theorem levelTwo (h : IsConfig v R C) (hirr : Irreducible v R C)
    (hnb : bridges v R C = ∅) (hI : configExcess v R C = -2) :
    IsTwoPaths v R C ∨ (IsShape v R C ∧ NoFork v R C ∧ GrowOrHeavyEnds v R C) := by
  induction hn : R.card using Nat.strong_induction_on generalizing R C with
  | _ n ih =>
    by_cases hG : ∃ i s t, IsGrow v R C i s t
    · obtain ⟨i, s, t, hg⟩ := hG
      have h' := hg.isConfig h
      have hirr' := hg.irreducible h hirr
      have hI' := hg.configExcess.trans hI
      obtain ⟨j, u, hb⟩ := hg.exists_growBack h hirr fun hA => by
        rw [hA.configExcess_eq] at hI'; omega
      rcases ih _ (hn ▸ card_erase_lt_of_mem hg.left_mem) h' hirr'
        (hg.bridges_eq_empty h hnb) hI' rfl with hP | ⟨hS, hF, -⟩
      · exact .inl (hP.growBack h hb h' hirr')
      · obtain ⟨Z, hZ⟩ := hS.exists_isStd
        exact .inr ⟨hS.growBack hb, hF.growBack hb hZ, .inl ⟨i, s, t, hg⟩⟩
    · exact levelTwo_base h hirr hnb hI hG

end Knot.SliceRibbon.Lisca

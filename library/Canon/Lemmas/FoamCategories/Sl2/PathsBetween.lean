/-
Paths with given ends in a path model, and their change under a change of a part of the word.
-/
import Canon.Lemmas.Bicategory.PresentedPathModel
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.Basic

/-!
# Paths with given ends

The colourings of a ladder with given colourings of its two ends are the paths with given first
and last label.  A path of a concatenation is a label in the middle and a path of each part, so
a bijection between the paths of two words with the same ends, one for each pair of ends, gives
one between the paths of all words that differ by them.  This is how the colourings of a closed
web are followed along its reduction.

## Main results

* `FoamCat.Sl2.Between`: paths with given ends.
* `FoamCat.Sl2.Between.appendEquiv`: paths of a concatenation.
* `FoamCat.Sl2.Between.replaceEquiv`: change of a part of the word.
-/

open PresentedBicategory

namespace FoamCat.Sl2

variable {Let Col : Type*} {step : Let → Col → Col → Prop}

/-- The paths of the word `w` from the label `R` on its right to `L` on its left. -/
def Between (step : Let → Col → Col → Prop) (w : List Let) (L R : Col) : Type _ :=
  {s : List Col // IsChain step w s ∧ s.head? = some L ∧ s.getLast? = some R}

namespace Between

variable {u v : List Let} {L M R : Col}

/-- A path without its last label, followed by that label. -/
theorem dropLast_append (s : Between step u L R) : s.1.dropLast ++ [R] = s.1 :=
  List.dropLast_append_getLast? R s.2.2.2

/-- A path is its first label and the rest. -/
theorem cons_tail (s : Between step u L R) : L :: s.1.tail = s.1 := by
  obtain ⟨c, t, e⟩ := s.2.1.exists_cons
  have h := s.2.2.1
  simp only [e, List.head?_cons, Option.some.injEq] at h ⊢
  simp [h]

/-- Two paths that meet form a path of the concatenation. -/
def append (s : Between step u L M) (t : Between step v M R) : Between step (u ++ v) L R :=
  ⟨s.1.dropLast ++ t.1,
    isChain_append_iff.2 ⟨s.1.dropLast, M, t.1.tail, by rw [t.cons_tail],
      by rw [s.dropLast_append]; exact s.2.1, by rw [t.cons_tail]; exact t.2.1⟩,
    by
      have h := s.2.2.1
      rw [← s.dropLast_append] at h
      cases hA : s.1.dropLast with
      | nil => simpa [hA] using t.2.2.1.trans (by simpa [hA] using h)
      | cons c A => simpa [hA] using h,
    by
      obtain ⟨c, r, e⟩ := t.2.1.exists_cons
      rw [List.getLast?_append_of_ne_nil _ (by simp [e])]
      exact t.2.2.2⟩

/-- The labels of two paths that meet. -/
theorem append_val (s : Between step u L M) (t : Between step v M R) :
    (s.append t).1 = s.1.dropLast ++ t.1 :=
  rfl

/-- Putting paths together loses nothing. -/
theorem append_injective :
    Function.Injective fun x : Σ M, Between step u L M × Between step v M R =>
      x.2.1.append x.2.2 := by
  rintro ⟨M, s, t⟩ ⟨M', s', t'⟩ h
  have hl : s.1.dropLast.length = s'.1.dropLast.length := by
    simp [List.length_dropLast, s.2.1.length_eq, s'.2.1.length_eq]
  obtain ⟨h1, h2⟩ := List.append_inj (Subtype.ext_iff.1 h) hl
  obtain rfl : M = M' := by
    have := congrArg List.head? h2
    rwa [t.2.2.1, t'.2.2.1, Option.some.injEq] at this
  obtain rfl : t = t' := Subtype.ext h2
  obtain rfl : s = s' := Subtype.ext (by rw [← s.dropLast_append, h1, s'.dropLast_append])
  rfl

/-- Every path of a concatenation is put together from two. -/
theorem append_surjective :
    Function.Surjective fun x : Σ M, Between step u L M × Between step v M R =>
      x.2.1.append x.2.2 := by
  rintro ⟨s, hs, hL, hR⟩
  obtain ⟨A, M, B, rfl, hA, hB⟩ := isChain_append_iff.1 hs
  have hhead : (A ++ [M]).head? = some L := by
    cases A <;> simpa using hL
  have hlast : (M :: B).getLast? = some R := by
    rwa [List.getLast?_append_of_ne_nil _ (by simp)] at hR
  exact ⟨⟨M, ⟨A ++ [M], hA, hhead, by simp⟩, ⟨M :: B, hB, by simp, hlast⟩⟩,
    Subtype.ext (show (A ++ [M]).dropLast ++ M :: B = _ by rw [List.dropLast_concat])⟩

variable (step u v L R) in
/-- The paths of a concatenation: a label in the middle and a path of each part. -/
noncomputable def appendEquiv :
    Between step (u ++ v) L R ≃ Σ M, Between step u L M × Between step v M R :=
  (Equiv.ofBijective _ ⟨append_injective, append_surjective⟩).symm

/-- A bijection between the paths of `x` and `T` copies of those of `y`, for all ends, gives one
for `u ++ x` and `u ++ y`. -/
noncomputable def replaceRight {T : Type*} {x y : List Let} (u : List Let)
    (e : ∀ M, Between step x M R ≃ T × Between step y M R) (L : Col) :
    Between step (u ++ x) L R ≃ T × Between step (u ++ y) L R :=
  (appendEquiv step u x L R).trans <|
    ({ toFun := fun z => ((e _ z.2.2).1, ⟨z.1, z.2.1, (e _ z.2.2).2⟩)
       invFun := fun z => ⟨z.2.1, z.2.2.1, (e _).symm (z.1, z.2.2.2)⟩
       left_inv := fun z => by simp
       right_inv := fun z => by simp } :
      (Σ M, Between step u L M × Between step x M R) ≃
        T × Σ M, Between step u L M × Between step y M R).trans <|
    Equiv.prodCongr (Equiv.refl T) (appendEquiv step u y L R).symm

/-- A bijection between the paths of `x` and `T` copies of those of `y`, for all ends from which
`v` can be coloured, gives one for `x ++ v` and `y ++ v`. -/
noncomputable def replaceLeft {T : Type*} {x y : List Let} (v : List Let)
    (e : ∀ L M, Nonempty (Between step v M R) → Between step x L M ≃ T × Between step y L M)
    (L : Col) : Between step (x ++ v) L R ≃ T × Between step (y ++ v) L R :=
  (appendEquiv step x v L R).trans <|
    ({ toFun := fun z => ((e _ _ ⟨z.2.2⟩ z.2.1).1, ⟨z.1, (e _ _ ⟨z.2.2⟩ z.2.1).2, z.2.2⟩)
       invFun := fun z => ⟨z.2.1, (e _ _ ⟨z.2.2.2⟩).symm (z.1, z.2.2.1), z.2.2.2⟩
       left_inv := fun z => by simp
       right_inv := fun z => by simp } :
      (Σ M, Between step x L M × Between step v M R) ≃
        T × Σ M, Between step y L M × Between step v M R).trans <|
    Equiv.prodCongr (Equiv.refl T) (appendEquiv step y v L R).symm

/-- A bijection between the paths of `x` and `T` copies of those of `y`, for all ends from which
`v` can be coloured, gives one for `u ++ x ++ v` and `u ++ y ++ v`. -/
noncomputable def replaceEquiv {T : Type*} {x y : List Let} (u v : List Let)
    (e : ∀ L M, Nonempty (Between step v M R) → Between step x L M ≃ T × Between step y L M)
    (L : Col) : Between step (u ++ x ++ v) L R ≃ T × Between step (u ++ y ++ v) L R :=
  replaceLeft v (fun L M h => replaceRight u (fun N => e N M h) L) L

/-- The split of two paths put together. -/
theorem appendEquiv_append (s : Between step u L M) (t : Between step v M R) :
    appendEquiv step u v L R (s.append t) = ⟨M, s, t⟩ := by
  rw [appendEquiv, Equiv.symm_apply_eq]
  rfl

/-- A change on the right keeps the path on the left. -/
theorem replaceRight_append {T : Type*} {x y : List Let}
    (e : ∀ M, Between step x M R ≃ T × Between step y M R) (s : Between step u L M)
    (t : Between step x M R) :
    replaceRight u e L (s.append t) = ((e M t).1, s.append (e M t).2) := by
  rw [replaceRight, Equiv.trans_apply, appendEquiv_append]
  rfl

/-- A change on the left keeps the path on the right. -/
theorem replaceLeft_append {T : Type*} {x y : List Let}
    (e : ∀ L M, Nonempty (Between step v M R) → Between step x L M ≃ T × Between step y L M)
    (s : Between step x L M) (t : Between step v M R) :
    replaceLeft v e L (s.append t) = ((e L M ⟨t⟩ s).1, (e L M ⟨t⟩ s).2.append t) := by
  rw [replaceLeft, Equiv.trans_apply, appendEquiv_append]
  rfl

/-- A change in the middle keeps the paths on both sides. -/
theorem replaceEquiv_append {T : Type*} {x y : List Let} {N : Col}
    (e : ∀ L M, Nonempty (Between step v M R) → Between step x L M ≃ T × Between step y L M)
    (a : Between step u L M) (b : Between step x M N) (c : Between step v N R) :
    replaceEquiv u v e L ((a.append b).append c) =
      ((e M N ⟨c⟩ b).1, (a.append (e M N ⟨c⟩ b).2).append c) := by
  rw [replaceEquiv, replaceLeft_append, replaceRight_append]

/-- The `k`-th region of a path of a concatenation, on the left. -/
theorem getD_append_left (s : Between step u L M) (t : Between step v M R) {k : ℕ}
    (hk : k ≤ u.length) (d : Col) : (s.append t).1.getD k d = s.1.getD k d := by
  rw [append_val]
  have hs := s.2.1.length_eq
  rcases Nat.lt_or_eq_of_le hk with hk | rfl
  · rw [List.getD_append _ _ _ _ (by simp [hs]; omega)]
    conv_rhs => rw [← s.dropLast_append, List.getD_append _ _ _ _ (by simp [hs]; omega)]
  · rw [List.getD_append_right _ _ _ _ (by simp [hs])]
    conv_rhs => rw [← s.dropLast_append, List.getD_append_right _ _ _ _ (by simp [hs])]
    rw [← t.cons_tail]
    simp [hs]

/-- The regions of a path of a concatenation, on the right. -/
theorem getD_append_right (s : Between step u L M) (t : Between step v M R) (k : ℕ) (d : Col) :
    (s.append t).1.getD (u.length + k) d = t.1.getD k d := by
  rw [append_val, List.getD_append_right _ _ _ _ (by simp [s.2.1.length_eq])]
  simp [s.2.1.length_eq]

/-- The first region of a path. -/
theorem getD_zero (s : Between step u L M) (d : Col) : s.1.getD 0 d = L := by
  rw [← s.cons_tail, List.getD_cons_zero]

/-- The last region of a path. -/
theorem getD_length (s : Between step u L M) (d : Col) : s.1.getD u.length d = M := by
  have hs := s.2.1.length_eq
  rw [← s.dropLast_append, List.getD_append_right _ _ _ _ (by simp [hs])]
  simp [hs]

/-- The paths of the empty word. -/
def nilEquiv : Between step ([] : List Let) L R ≃ PLift (L = R) where
  toFun s := ⟨by
    obtain ⟨⟨c, hc⟩, h1, h2⟩ := s.2
    simp only [hc, List.head?_cons, List.getLast?_singleton, Option.some.injEq] at h1 h2
    rw [← h1, h2]⟩
  invFun h := ⟨[L], ⟨L, rfl⟩, rfl, by simp [h.down]⟩
  left_inv s := by
    obtain ⟨⟨c, hc⟩, h1, -⟩ := s.2
    simp only [hc, List.head?_cons, Option.some.injEq] at h1
    exact Subtype.ext (by simp [hc, h1])
  right_inv _ := rfl

/-- The paths of a letter. -/
def oneEquiv {x : Let} : Between step [x] L R ≃ PLift (step x L R) where
  toFun s := ⟨by
    obtain ⟨⟨c, d, t, e, hst, d', e'⟩, h1, h2⟩ := s.2
    simp only [List.cons.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    simp only [e, List.head?_cons, Option.some.injEq, List.getLast?_cons_cons,
      List.getLast?_singleton] at h1 h2
    rw [← h1, ← h2]
    exact hst⟩
  invFun h := ⟨[L, R], ⟨L, R, [], rfl, h.down, R, rfl⟩, rfl, rfl⟩
  left_inv s := by
    obtain ⟨⟨c, d, t, e, -, d', e'⟩, h1, h2⟩ := s.2
    simp only [List.cons.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    simp only [e, List.head?_cons, Option.some.injEq, List.getLast?_cons_cons,
      List.getLast?_singleton] at h1 h2
    exact Subtype.ext (by simp [e, h1, h2])
  right_inv _ := rfl

/-- The paths of two letters: the label between them. -/
noncomputable def twoEquiv {x y : Let} :
    Between step [x, y] L R ≃ {M : Col // step x L M ∧ step y M R} :=
  (appendEquiv step [x] [y] L R).trans
    { toFun := fun z => ⟨z.1, (oneEquiv z.2.1).down, (oneEquiv z.2.2).down⟩
      invFun := fun M => ⟨M.1, oneEquiv.symm ⟨M.2.1⟩, oneEquiv.symm ⟨M.2.2⟩⟩
      left_inv := fun ⟨M, a, b⟩ => by
        show (⟨M, oneEquiv.symm (oneEquiv a), oneEquiv.symm (oneEquiv b)⟩ :
          Σ M, Between step [x] L M × Between step [y] M R) = _
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      right_inv := fun _ => rfl }

/-- The labels of a path of two letters. -/
theorem val_eq_of_twoEquiv {x y : Let} (s : Between step [x, y] L R) :
    s.1 = [L, (twoEquiv s).1, R] := by
  obtain ⟨⟨M, a, b⟩, rfl⟩ := append_surjective (u := [x]) (v := [y]) s
  show (a.append b).1 = _
  rw [show twoEquiv (a.append b) = ⟨M, (oneEquiv a).down, (oneEquiv b).down⟩ from by
    rw [twoEquiv, Equiv.trans_apply, appendEquiv_append]; rfl, append_val]
  conv_lhs => rw [← oneEquiv.symm_apply_apply a, ← oneEquiv.symm_apply_apply b]
  rfl

end Between

end FoamCat.Sl2

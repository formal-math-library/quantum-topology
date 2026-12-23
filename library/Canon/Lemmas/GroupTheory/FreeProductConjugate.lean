/-
Lengths of conjugates in a free product of groups.
-/
import Canon.Lemmas.GroupTheory.FreeProductSyllables
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Lengths of conjugates in a free product

The reduced length is subadditive and a cyclically reduced word has the powers of multiple
length, so it is shortest among its conjugates. Hence an element of finite order is conjugate
into a factor, the centre is trivial, and a product of two letters conjugated apart is conjugate
to a product of two letters only when the conjugating element is a product of two letters.

## Main results

* `Monoid.CoprodI.NeWord.length_le_of_conj`
* `Monoid.CoprodI.exists_conj_of_isOfFinOrder`
* `Monoid.CoprodI.eq_one_of_mem_center`
* `Monoid.CoprodI.exists_eq_of_mul_conj_of_le_two`
-/

namespace Monoid.CoprodI

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] [DecidableEq ι]
  [∀ i, DecidableEq (G i)]

/-- The number of letters of the reduced word of an element. -/
def syllableLength (g : CoprodI G) : ℕ := (g • (Word.empty : Word G)).toList.length

/-- A letter lengthens a reduced word by at most one. -/
theorem Word.length_of_smul_le {i : ι} (m : G i) (w : Word G) :
    (of m • w).toList.length ≤ w.toList.length + 1 := by
  have h₁ : (equivPair i w).tail.toList.length ≤ w.toList.length := by
    conv_rhs => rw [← (equivPair i).symm_apply_apply w, equivPair_symm, rcons]
    split_ifs <;> simp [cons]
  rw [of_smul_def, rcons]
  split_ifs <;> simp [cons] <;> omega

/-- A letter of the first factor of a reduced word does not lengthen it. -/
theorem Word.length_of_smul_le_of_fstIdx {i : ι} (m : G i) {w : Word G}
    (hw : w.fstIdx = some i) : (of m • w).toList.length ≤ w.toList.length := by
  have h₁ : (equivPair i w).tail.toList.length + 1 ≤ w.toList.length := by
    have e : rcons (equivPair i w) = w := (equivPair i).symm_apply_apply w
    rw [rcons] at e
    split_ifs at e with h
    · exact absurd hw (e ▸ (equivPair i w).fstIdx_ne)
    · exact (congrArg (fun v : Word G => v.toList.length) e).le
  rw [of_smul_def, rcons]
  split_ifs <;> simp [cons] <;> omega

/-- Multiplying by an element lengthens a reduced word by at most the length of the element. -/
theorem length_smul_le (g : CoprodI G) (w : Word G) :
    (g • w).toList.length ≤ syllableLength g + w.toList.length := by
  obtain ⟨v, rfl⟩ : ∃ v : Word G, v.prod = g := ⟨_, Word.equiv.symm_apply_apply g⟩
  rw [syllableLength, Word.prod_smul_empty]
  induction v using Word.consRecOn with
  | empty => simp
  | cons i m v h1 h2 ih =>
    rw [Word.prod_cons, mul_smul]
    refine (Word.length_of_smul_le m _).trans ?_
    simp only [Word.cons, List.length_cons]
    omega

theorem syllableLength_mul_le (g h : CoprodI G) :
    syllableLength (g * h) ≤ syllableLength g + syllableLength h := by
  rw [syllableLength, mul_smul]
  exact length_smul_le g _

theorem syllableLength_one : syllableLength (1 : CoprodI G) = 0 := by simp [syllableLength]

theorem syllableLength_inv (g : CoprodI G) : syllableLength g⁻¹ = syllableLength g := by
  simp [syllableLength, Word.toList_inv_smul_empty]

theorem syllableLength_pow_le (g : CoprodI G) (n : ℕ) :
    syllableLength (g ^ n) ≤ n * syllableLength g := by
  induction n with
  | zero => simp [syllableLength_one]
  | succ n ih =>
    rw [pow_succ]
    exact (syllableLength_mul_le _ _).trans (by rw [Nat.succ_mul]; omega)

theorem syllableLength_of_le {i : ι} (m : G i) : syllableLength (of m) ≤ 1 := by
  simpa [syllableLength] using Word.length_of_smul_le m Word.empty

/-- The reduced word of the product of a non-empty word is that word. -/
theorem NeWord.syllableLength_prod {i j : ι} (w : NeWord G i j) :
    syllableLength w.prod = w.toList.length := by
  rw [syllableLength, NeWord.prod, Word.prod_smul_empty]
  rfl

omit [DecidableEq ι] [∀ i, DecidableEq (G i)] in
theorem NeWord.length_pos {i j : ι} (w : NeWord G i j) : 0 < w.toList.length :=
  List.length_pos_iff.2 w.toList_ne_nil

theorem NeWord.prod_ne_one {i j : ι} (w : NeWord G i j) : w.prod ≠ 1 := fun h => by
  have := w.syllableLength_prod
  rw [h, syllableLength_one] at this
  exact absurd this.symm w.length_pos.ne'

omit [DecidableEq ι] [∀ i, DecidableEq (G i)] in
/-- The powers of a cyclically reduced word are reduced of multiple length. -/
theorem NeWord.exists_pow {i j : ι} (w : NeWord G i j) (hij : i ≠ j) (n : ℕ) :
    ∃ v : NeWord G i j, v.prod = w.prod ^ (n + 1) ∧
      v.toList.length = (n + 1) * w.toList.length := by
  induction n with
  | zero => exact ⟨w, (pow_one _).symm, (one_mul _).symm⟩
  | succ n ih =>
    obtain ⟨v, hv, hl⟩ := ih
    exact ⟨v.append hij.symm w, by rw [NeWord.append_prod, hv, ← pow_succ],
      by simp only [NeWord.toList, List.length_append, hl]; ring⟩

/-- A cyclically reduced word is shortest among its conjugates. -/
theorem NeWord.length_le_of_conj {i j : ι} (w : NeWord G i j) (hij : i ≠ j) {u g : CoprodI G}
    (h : u * g * u⁻¹ = w.prod) : w.toList.length ≤ syllableLength g := by
  by_contra! hlt
  set N := 2 * syllableLength u
  obtain ⟨v, hv, hl⟩ := w.exists_pow hij N
  have h1 : syllableLength (w.prod ^ (N + 1)) ≤ N + (N + 1) * syllableLength g := by
    rw [← h, conj_pow]
    refine (syllableLength_mul_le _ _).trans (le_trans (Nat.add_le_add_right
      (syllableLength_mul_le _ _) _) ?_)
    have := syllableLength_pow_le g (N + 1)
    rw [syllableLength_inv]
    omega
  rw [← hv, v.syllableLength_prod, hl] at h1
  have h2 : (N + 1) * (syllableLength g + 1) ≤ (N + 1) * w.toList.length :=
    Nat.mul_le_mul_left _ hlt
  rw [Nat.mul_add, mul_one] at h2
  omega

omit [DecidableEq ι] [∀ i, DecidableEq (G i)] in
/-- The first letter of a non-empty word splits off. -/
theorem NeWord.exists_eq_head_cons {i j : ι} (w : NeWord G i j) :
    ∃ y : Word G, w.toList = ⟨i, w.head⟩ :: y.toList ∧ w.prod = of w.head * y.prod := by
  obtain ⟨a, m, t, h⟩ : ∃ a m t, w.toList = (⟨a, m⟩ : Σ i, G i) :: t := by
    rcases h : w.toList with _ | ⟨⟨a, m⟩, t⟩
    · exact absurd h w.toList_ne_nil
    · exact ⟨a, m, t, rfl⟩
  have hh := w.toList_head?
  rw [h, List.head?_cons, Option.some_inj] at hh
  rw [hh] at h
  have hc := w.toWord.chain_ne
  rw [show w.toWord.toList = w.toList from rfl, h] at hc
  refine ⟨⟨t, fun x hx => w.toWord.ne_one x ?_, hc.tail⟩, h, ?_⟩
  · show x ∈ w.toList
    rw [h]
    exact List.mem_cons_of_mem _ hx
  · exact (congrArg (fun L => (List.map (fun l : Σ i, G i => of l.2) L).prod) h).trans
      List.prod_cons

/-- An element is conjugate into a factor or to a cyclically reduced word. -/
theorem exists_conj_of_or_neWord (g : CoprodI G) :
    g = 1 ∨ (∃ (i : ι) (a : G i) (u : CoprodI G), g = u * of a * u⁻¹) ∨
      ∃ (i j : ι) (w : NeWord G i j) (u : CoprodI G), i ≠ j ∧ g = u * w.prod * u⁻¹ := by
  induction hn : syllableLength g using Nat.strong_induction_on generalizing g with
  | _ n ih =>
    subst hn
    obtain ⟨v, rfl⟩ : ∃ v : Word G, v.prod = g := ⟨_, Word.equiv.symm_apply_apply g⟩
    by_cases hv : v = Word.empty
    · exact Or.inl (by rw [hv, Word.prod_empty])
    obtain ⟨i, j, w, rfl⟩ := NeWord.of_word v hv
    simp only [show w.toWord.prod = w.prod from rfl] at ih ⊢
    by_cases hij : i = j
    · subst hij
      cases w with
      | singleton x hx => exact Or.inr (Or.inl ⟨i, x, 1, by simp⟩)
      | @append _ k l _ w₁ hne w₂ =>
        -- move the first letter to the end
        obtain ⟨v', hv', hp⟩ := (w₁.append hne w₂).exists_eq_head_cons
        rw [NeWord.append_head] at hv' hp
        have hlast : v'.toList.getLast? = some ⟨i, w₂.last⟩ := by
          have h := NeWord.toList_getLast? (w₁.append hne w₂)
          rw [hv'] at h
          rcases hv'' : v'.toList with _ | ⟨a, t⟩
          · have h2 : 2 ≤ (w₁.append hne w₂).toList.length := by
              simp only [NeWord.toList, List.length_append]
              have := w₁.length_pos
              have := w₂.length_pos
              omega
            rw [hv', hv''] at h2
            simp at h2
          · rw [hv'', List.getLast?_cons_cons] at h
            exact h
        have hlt : syllableLength (v'.prod * of w₁.head) <
            syllableLength (w₁.append hne w₂).prod := by
          rw [NeWord.syllableLength_prod, hv', List.length_cons, ← syllableLength_inv, mul_inv_rev,
            ← map_inv, syllableLength, mul_smul, Nat.lt_succ_iff]
          have hl : (v'.prod⁻¹ • (Word.empty : Word G)).toList.length = v'.toList.length := by
            simp [Word.toList_inv_smul_empty, Word.prod_smul_empty]
          refine hl ▸ Word.length_of_smul_le_of_fstIdx _ ?_
          rw [Word.fstIdx, Word.toList_inv_smul_empty, Word.prod_smul_empty, List.head?_reverse,
            List.getLast?_map, hlast]
          rfl
        have key : (w₁.append hne w₂).prod =
            of w₁.head * (v'.prod * of w₁.head) * (of w₁.head)⁻¹ := by
          rw [hp]; group
        rcases ih _ hlt _ rfl with h | ⟨a, b, u, h⟩ | ⟨a, b, w', u, hab, h⟩
        · exact Or.inl (by rw [key, h, mul_one, mul_inv_cancel])
        · exact Or.inr (Or.inl ⟨a, b, of w₁.head * u, by rw [key, h]; group⟩)
        · exact Or.inr (Or.inr ⟨a, b, w', of w₁.head * u, hab, by rw [key, h]; group⟩)
    · exact Or.inr (Or.inr ⟨i, j, w, 1, hij, by simp⟩)

/-- An element of finite order is conjugate into a factor. -/
theorem exists_conj_of_isOfFinOrder [Nonempty ι] {g : CoprodI G} (hg : IsOfFinOrder g) :
    ∃ (i : ι) (a : G i) (u : CoprodI G), g = u * of a * u⁻¹ := by
  rcases exists_conj_of_or_neWord g with rfl | h | ⟨i, j, w, u, hij, rfl⟩
  · exact ⟨Classical.arbitrary ι, 1, 1, by simp⟩
  · exact h
  · obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 hg
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    obtain ⟨v, hv, -⟩ := w.exists_pow hij m
    rw [conj_pow, conj_eq_one_iff, ← hv] at h1
    exact absurd h1 v.prod_ne_one

/-- A free product with two factors that are not trivial has trivial centre. -/
theorem eq_one_of_mem_center [Nontrivial ι] [∀ i, Nontrivial (G i)] {g : CoprodI G}
    (hg : g ∈ Subgroup.center (CoprodI G)) : g = 1 := by
  have hc := Subgroup.mem_center_iff.1 hg
  have key : ∀ {u a : CoprodI G}, g = u * a * u⁻¹ → g = a := fun {u a} h => by
    have h1 := hc u
    rw [h] at h1 ⊢
    have : u * (u * a * u⁻¹) = u * a := by rw [h1, inv_mul_cancel_right]
    exact mul_left_cancel this
  rcases exists_conj_of_or_neWord g with h | ⟨i, a, u, h⟩ | ⟨i, j, w, u, hij, h⟩
  · exact h
  · rw [key h]
    by_contra hne
    have ha : a ≠ 1 := fun e => hne (by rw [e, map_one])
    obtain ⟨j, hj⟩ := exists_ne i
    obtain ⟨b, hb⟩ := exists_ne (1 : G j)
    let v := (NeWord.singleton a ha).append hj.symm (NeWord.singleton b hb)
    let v' := (NeWord.singleton b hb).append hj (NeWord.singleton a ha)
    have he : v.prod = v'.prod := by
      simp only [v, v', NeWord.append_prod, NeWord.prod_singleton]
      rw [← key h]
      exact (hc _).symm
    have h2 : v.toWord = v'.toWord := by
      rw [← Word.prod_smul_empty v.toWord, ← Word.prod_smul_empty v'.toWord]
      exact congrArg (· • Word.empty) he
    have h3 := congrArg (fun x : Word G => x.toList) h2
    simp [v, v', NeWord.toWord] at h3
    exact hj h3.1.1.symm
  · exfalso
    obtain ⟨c, hc'⟩ : ∃ c : G i, c ≠ 1 := exists_ne 1
    let v := w.append hij.symm (NeWord.singleton c hc')
    have h1 : v.prod = of c * w.prod := by
      simp only [v, NeWord.append_prod, NeWord.prod_singleton]
      rw [← key h]
      exact (hc _).symm
    have h2 : syllableLength (of c * w.prod) ≤ w.toList.length := by
      rw [syllableLength, mul_smul, NeWord.prod, Word.prod_smul_empty]
      exact Word.length_of_smul_le_of_fstIdx c (by simp [Word.fstIdx, NeWord.toWord])
    rw [← h1, v.syllableLength_prod] at h2
    simp [v] at h2

/-- Two letters of different factors, the second conjugated by `v`, have a product conjugate to
one of length at most two only when `v` is a product of a letter of each factor. -/
theorem exists_eq_of_mul_conj_of_le_two {i j : ι} (hij : i ≠ j) {a : G i} {c : G j} (ha : a ≠ 1)
    (hc : c ≠ 1) {v u g : CoprodI G} (h : u * g * u⁻¹ = of a * (v * of c * v⁻¹))
    (hg : syllableLength g ≤ 2) : ∃ (s : G i) (t : G j), v = of s * of t := by
  induction hn : syllableLength v using Nat.strong_induction_on generalizing v a c u with
  | _ n ih =>
    subst hn
    obtain ⟨x, rfl⟩ : ∃ x : Word G, x.prod = v := ⟨_, Word.equiv.symm_apply_apply v⟩
    by_cases hx : x = Word.empty
    · exact ⟨1, 1, by simp [hx]⟩
    obtain ⟨k, l, w, rfl⟩ := NeWord.of_word x hx
    simp only [show w.toWord.prod = w.prod from rfl] at ih h ⊢
    by_cases hk : k = i
    · subst hk
      -- strip the first letter
      set r := (of w.head)⁻¹ * w.prod with hr
      have hlt : syllableLength r < syllableLength w.prod := by
        obtain ⟨y, hy, hwp⟩ := w.exists_eq_head_cons
        rw [hr, w.syllableLength_prod, hwp, inv_mul_cancel_left, syllableLength,
          Word.prod_smul_empty, hy]
        simp
      have hr' : w.prod = of w.head * r := by rw [hr, mul_inv_cancel_left]
      have ha' : w.head⁻¹ * a * w.head ≠ 1 := by simpa [mul_eq_one_iff_eq_inv] using ha
      obtain ⟨s, t, hst⟩ := ih _ hlt ha' hc (v := r) (u := (of w.head)⁻¹ * u)
        (by rw [map_mul, map_mul, map_inv]; calc
          _ = (of w.head)⁻¹ * (u * g * u⁻¹) * of w.head := by group
          _ = _ := by rw [h, hr']; group) rfl
      exact ⟨w.head * s, t, by rw [hr', hst, map_mul, mul_assoc]⟩
    by_cases hl : l = j
    · subst hl
      -- strip the last letter
      set r := w.prod * (of w.last)⁻¹ with hr
      have hlt : syllableLength r < syllableLength w.prod := by
        have hh := NeWord.toList_getLast? w
        obtain ⟨y, hy⟩ : ∃ y : List (Σ i, G i), w.toList = y ++ [⟨l, w.last⟩] :=
          ⟨w.toList.dropLast, (List.dropLast_append_getLast? _ hh).symm⟩
        let Y : Word G := ⟨y, fun m hm => w.toWord.ne_one m (by simp [NeWord.toWord, hy, hm]),
          (List.isChain_append.1 (show List.IsChain _ (y ++ _) by
            rw [← hy]; exact w.toWord.chain_ne)).1⟩
        have hwp : w.prod = Y.prod * of w.last := by
          simp [NeWord.prod, Word.prod, NeWord.toWord, hy, Y]
        rw [hr, hwp, mul_inv_cancel_right, syllableLength, Word.prod_smul_empty, ← hwp,
          w.syllableLength_prod, hy]
        simp [Y]
      have hr' : w.prod = r * of w.last := by rw [hr, inv_mul_cancel_right]
      have hc' : w.last * c * w.last⁻¹ ≠ 1 := by simpa using hc
      obtain ⟨s, t, hst⟩ := ih _ hlt ha hc' (v := r) (u := u)
        (by rw [h, hr', map_mul, map_mul, map_inv]; group) rfl
      exact ⟨s, t * w.last, by rw [hr', hst, map_mul, mul_assoc]⟩
    · -- the product is cyclically reduced of length more than two
      exfalso
      let y := (NeWord.singleton a ha).append (Ne.symm hk)
        ((w.append hl (NeWord.singleton c hc)).append (Ne.symm hl) w.inv)
      have hy : y.prod = of a * (w.prod * of c * w.prod⁻¹) := by simp [y]
      have h2 := y.length_le_of_conj (Ne.symm hk) (h.trans hy.symm)
      have := w.length_pos
      simp [y] at h2
      omega

end Monoid.CoprodI

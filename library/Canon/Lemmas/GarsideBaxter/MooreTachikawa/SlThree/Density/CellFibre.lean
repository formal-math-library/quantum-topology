/-
The fibres of a moment on a cell of the trinion of SL₃.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.AlgebraicRank
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.CellGenerators

/-!
# Fibres of a moment on a cell of the trinion of `SL₃`

At a point of the trinion over a field, with the entry `(0, 0, 0)` of the tensor not zero, the
coordinates of the cell are algebraic over the entries of the third moment and fifteen further
elements, whatever the value of that moment.  Seven of them are the entry and its six neighbours.
The eight entries `z` of the cotensor are left five freedoms by the determinant and its polar
form, and the first rows of the other two moments three by a bilinear form.

## Main results

* `GarsideBaxter.MooreTachikawa.SlThree.Triple.exists_fifteen_params`: the bound.
-/

open AlgebraicIndependent Matrix

namespace GarsideBaxter.MooreTachikawa.SlThree

variable {k L : Type*} [Field k] [Field L] [Algebra k L] {D : Set L}

/-- A union with more elements spans more. -/
theorem mem_span_union_of_mem {a : L} (s : Set L) (h : a ∈ algebraicSpan k D) :
    a ∈ algebraicSpan k (D ∪ s) :=
  algebraicSpan_mono Set.subset_union_left h

section Pairs

variable [DecidableEq L] {a b c d a' b' c' d' : L}

/-- A `2 × 2` matrix with given determinant has three freedoms, one entry not being zero. -/
theorem exists_three_params_of_ne (ha : a ≠ 0) (hm : a * d - b * c ∈ algebraicSpan k D) :
    ∃ s : Finset L, s.card ≤ 3 ∧
      ({a, b, c, d} : Set L) ⊆ algebraicSpan k (D ∪ s) := by
  refine ⟨{a, b, c}, Finset.card_le_three, ?_⟩
  set K := algebraicSpan k (D ∪ ↑({a, b, c} : Finset L))
  have hs : ∀ x ∈ ({a, b, c} : Finset L), x ∈ K := fun x hx ↦ subset_algebraicSpan _ (Or.inr hx)
  have hd : d ∈ K := by
    refine mem_algebraicSpan_of_mul_eq (b := a) (c := (a * d - b * c) + b * c) (hs a (by simp)) ha
      (add_mem (mem_span_union_of_mem _ hm) (mul_mem (hs b (by simp)) (hs c (by simp)))) (by ring)
  simp [Set.insert_subset_iff, hs, hd]

/-- Two `2 × 2` matrices with given determinants and polar form have five freedoms, a chosen
entry of the first not being zero. -/
theorem exists_five_params_of_ne (ha : a ≠ 0) (hm : a * d - b * c ∈ algebraicSpan k D)
    (hn : a' * d' - b' * c' ∈ algebraicSpan k D)
    (hp : a * d' + d * a' - b * c' - c * b' ∈ algebraicSpan k D) :
    ∃ s : Finset L, s.card ≤ 5 ∧
      ({a, b, c, d, a', b', c', d'} : Set L) ⊆ algebraicSpan k (D ∪ s) := by
  obtain ⟨s, hs, habcd⟩ := exists_three_params_of_ne ha hm
  simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe] at habcd
  by_cases h : a' * b - a * b' = 0
  · refine ⟨s ∪ {a', c'}, (Finset.card_union_le _ _).trans
      (add_le_add hs Finset.card_le_two), ?_⟩
    set K := algebraicSpan k (D ∪ ↑(s ∪ {a', c'}))
    have hK : algebraicSpan k (D ∪ s) ≤ K :=
      algebraicSpan_mono
        (Set.union_subset_union_right _ (Finset.coe_subset.2 Finset.subset_union_left))
    obtain ⟨ha₁, hb₁, hc₁, hd₁⟩ := And.imp (@hK _) (And.imp (@hK _) (And.imp (@hK _) (@hK _))) habcd
    have hx : a' ∈ K := subset_algebraicSpan _ (by simp)
    have hy : c' ∈ K := subset_algebraicSpan _ (by simp)
    have hb' : b' ∈ K := mem_algebraicSpan_of_mul_eq ha₁ ha (mul_mem hx hb₁)
      (by linear_combination -h)
    have hd' : d' ∈ K := mem_algebraicSpan_of_mul_eq ha₁ ha
      (sub_mem (add_mem (add_mem (mem_span_union_of_mem _ hp) (mul_mem hb₁ hy)) (mul_mem hc₁ hb'))
        (mul_mem hd₁ hx)) (by ring)
    simp [Set.insert_subset_iff, ha₁, hb₁, hc₁, hd₁, hx, hy, hb', hd']
  · refine ⟨s ∪ {a', b'}, (Finset.card_union_le _ _).trans
      (add_le_add hs Finset.card_le_two), ?_⟩
    set K := algebraicSpan k (D ∪ ↑(s ∪ {a', b'}))
    have hK : algebraicSpan k (D ∪ s) ≤ K :=
      algebraicSpan_mono
        (Set.union_subset_union_right _ (Finset.coe_subset.2 Finset.subset_union_left))
    obtain ⟨ha₁, hb₁, hc₁, hd₁⟩ := And.imp (@hK _) (And.imp (@hK _) (And.imp (@hK _) (@hK _))) habcd
    have hx : a' ∈ K := subset_algebraicSpan _ (by simp)
    have hy : b' ∈ K := subset_algebraicSpan _ (by simp)
    have hp' := mem_span_union_of_mem (↑(s ∪ {a', b'}) : Set L) hp
    have hc' : c' ∈ K := mem_algebraicSpan_of_mul_eq (sub_mem (mul_mem hx hb₁) (mul_mem ha₁ hy)) h
      (sub_mem (mul_mem ha₁ (mem_span_union_of_mem _ hn))
        (mul_mem hx (add_mem (sub_mem hp' (mul_mem hd₁ hx)) (mul_mem hc₁ hy)))) (by ring)
    have hd' : d' ∈ K := mem_algebraicSpan_of_mul_eq ha₁ ha
      (sub_mem (add_mem (add_mem hp' (mul_mem hb₁ hc')) (mul_mem hc₁ hy)) (mul_mem hd₁ hx))
      (by ring)
    simp [Set.insert_subset_iff, ha₁, hb₁, hc₁, hd₁, hx, hy, hc', hd']

/-- A permutation of the entries moves the freedoms along. -/
theorem exists_five_params (hm : a * d - b * c ∈ algebraicSpan k D)
    (hn : a' * d' - b' * c' ∈ algebraicSpan k D)
    (hp : a * d' + d * a' - b * c' - c * b' ∈ algebraicSpan k D) :
    ∃ s : Finset L, s.card ≤ 5 ∧
      ({a, b, c, d, a', b', c', d'} : Set L) ⊆ algebraicSpan k (D ∪ s) := by
  have hzero : (0 : L) ∈ algebraicSpan k D := zero_mem _
  by_cases ha : a = 0
  swap; · exact exists_five_params_of_ne ha hm hn hp
  by_cases hb : b = 0
  swap
  · obtain ⟨s, hs, h⟩ := exists_five_params_of_ne (a' := b') (b' := a') (c' := d') (d' := c') hb
      (b := a) (c := d) (d := c) (k := k) (D := D) (by simpa using neg_mem hm)
      (by simpa using neg_mem hn) (by convert! neg_mem hp using 1; ring)
    exact ⟨s, hs, by simpa [Set.insert_subset_iff, and_comm, and_left_comm, and_assoc] using h⟩
  by_cases hc : c = 0
  swap
  · obtain ⟨s, hs, h⟩ := exists_five_params_of_ne (a' := c') (b' := d') (c' := a') (d' := b') hc
      (b := d) (c := a) (d := b) (k := k) (D := D) (by convert! neg_mem hm using 1; ring)
      (by convert! neg_mem hn using 1; ring) (by convert! neg_mem hp using 1; ring)
    exact ⟨s, hs, by simpa [Set.insert_subset_iff, and_comm, and_left_comm, and_assoc] using h⟩
  by_cases hd : d = 0
  swap
  · obtain ⟨s, hs, h⟩ := exists_five_params_of_ne (a' := d') (b' := c') (c' := b') (d' := a') hd
      (b := c) (c := b) (d := a) (k := k) (D := D) (by convert! hm using 1; ring)
      (by convert! hn using 1; ring) (by convert! hp using 1; ring)
    exact ⟨s, hs, by simpa [Set.insert_subset_iff, and_comm, and_left_comm, and_assoc] using h⟩
  subst ha hb hc hd
  by_cases h : a' = 0 ∧ b' = 0 ∧ c' = 0
  · refine ⟨{d'}, by simp, ?_⟩
    simp [Set.insert_subset_iff, h.1, h.2.1, h.2.2]
    exact subset_algebraicSpan _ (by simp)
  · by_cases ha' : a' = 0
    swap
    · obtain ⟨s, hs, hsub⟩ := exists_three_params_of_ne ha' hn
      exact ⟨s, hs.trans (by norm_num), by simpa [Set.insert_subset_iff] using hsub⟩
    by_cases hb' : b' = 0
    swap
    · obtain ⟨s, hs, hsub⟩ := exists_three_params_of_ne (a := b') (b := a') (c := d') (d := c')
        (k := k) (D := D) hb' (by convert! neg_mem hn using 1; ring)
      exact ⟨s, hs.trans (by norm_num),
        by simpa [Set.insert_subset_iff, and_comm, and_left_comm, and_assoc] using hsub⟩
    obtain ⟨s, hs, hsub⟩ := exists_three_params_of_ne (a := c') (b := d') (c := a') (d := b')
      (k := k) (D := D) (fun hc' ↦ h ⟨ha', hb', hc'⟩) (by convert! neg_mem hn using 1; ring)
    exact ⟨s, hs.trans (by norm_num),
      by simpa [Set.insert_subset_iff, and_comm, and_left_comm, and_assoc] using hsub⟩

/-- Two pairs with a given value of a non-zero bilinear form have three freedoms. -/
theorem exists_three_params_of_form {u : Fin 2 → L} {w : Fin 2 → L} {M : Matrix (Fin 2) (Fin 2) L}
    (hM : ∀ i j, M i j ∈ algebraicSpan k D) (h0 : M ≠ 0)
    (h : u ⬝ᵥ M *ᵥ w ∈ algebraicSpan k D) :
    ∃ s : Finset L, s.card ≤ 3 ∧
      ∀ i, u i ∈ algebraicSpan k (D ∪ s) ∧ w i ∈ algebraicSpan k (D ∪ s) := by
  by_cases hz : M *ᵥ w = 0
  · obtain ⟨i, j, hij⟩ : ∃ i j, M i j ≠ 0 := by
      by_contra! hc
      exact h0 (Matrix.ext hc)
    refine ⟨{u 0, u 1, w (j + 1)}, Finset.card_le_three, fun m ↦ ?_⟩
    set K := algebraicSpan k (D ∪ ↑({u 0, u 1, w (j + 1)} : Finset L))
    have hw' : w (j + 1) ∈ K := subset_algebraicSpan _ (by simp)
    have hw : w j ∈ K := mem_algebraicSpan_of_mul_eq (mem_span_union_of_mem _ (hM i j)) hij
      (neg_mem (mul_mem (mem_span_union_of_mem _ (hM i (j + 1))) hw')) (by
        have e := congrFun hz i
        fin_cases j <;> simp [mulVec, dotProduct, Fin.sum_univ_two] at e ⊢ <;> linear_combination e)
    refine ⟨?_, ?_⟩
    · fin_cases m <;> exact subset_algebraicSpan _ (by simp)
    · rcases eq_or_ne m j with rfl | hm
      · exact hw
      · obtain rfl : m = j + 1 := by fin_cases m <;> fin_cases j <;> simp_all
        exact hw'
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hz
    refine ⟨{w 0, w 1, u (i + 1)}, Finset.card_le_three, fun m ↦ ?_⟩
    set K := algebraicSpan k (D ∪ ↑({w 0, w 1, u (i + 1)} : Finset L))
    have hw : ∀ l, w l ∈ K := fun l ↦ subset_algebraicSpan _ (by fin_cases l <;> simp)
    have hMw : ∀ l, (M *ᵥ w) l ∈ K := fun l ↦ by
      rw [mulVec, dotProduct]
      exact sum_mem fun j _ ↦ mul_mem (mem_span_union_of_mem _ (hM l j)) (hw j)
    have hu' : u (i + 1) ∈ K := subset_algebraicSpan _ (by simp)
    have hu : u i ∈ K := mem_algebraicSpan_of_mul_eq (hMw i) hi
      (sub_mem (mem_span_union_of_mem _ h) (mul_mem hu' (hMw (i + 1)))) (by
        fin_cases i <;> simp [dotProduct, Fin.sum_univ_two] <;> ring)
    refine ⟨?_, hw m⟩
    rcases eq_or_ne m i with rfl | hm
    · exact hu
    · obtain rfl : m = i + 1 := by fin_cases m <;> fin_cases i <;> simp_all
      exact hu'

end Pairs

namespace Triple

variable {x : Triple L}

/-- The determinant of a block of a slice of the cotensor lies in the span of the third moment and
the three entries of the tensor next to `(0, 0, 0)` on the third leg. -/
theorem det_block_coslice_mem (hx : x.Relations) {v : Fin 3 → L}
    (hD : ∀ i j, x.moment 2 i j ∈ algebraicSpan k D)
    (hQ : ∀ i, x.tensor 0 0 i ∈ algebraicSpan k D) (hv : ∀ i, v i ∈ algebraicSpan k D) :
    slice x.cotensor v 1 1 * slice x.cotensor v 2 2 -
      slice x.cotensor v 1 2 * slice x.cotensor v 2 1 ∈ algebraicSpan k D := by
  rw [hx.coslice_cofactor, dotProduct]
  have hμ : ∀ i, (x.moment 2 *ᵥ v) i ∈ algebraicSpan k D := fun i ↦ by
    rw [mulVec, dotProduct]
    exact sum_mem fun j _ ↦ mul_mem (hD i j) (hv j)
  refine sum_mem fun i _ ↦ mul_mem (hQ i) ?_
  fin_cases i <;> simp [cross_apply] <;>
    exact sub_mem (mul_mem (hv _) (hμ _)) (mul_mem (hv _) (hμ _))

/-- **Fibres on a cell**: where the entry `(0, 0, 0)` of the tensor is not zero, the coordinates
of the cell are algebraic over the third moment and fifteen further elements. -/
theorem exists_fifteen_params (hx : x.Relations) (ht : x.tensor 0 0 0 ≠ 0)
    (hc : ∀ i j, i ≠ 0 → j ≠ 0 →
      ∑ l, x.tensor 0 0 l * x.cotensor i j l = -(x.moment 0 0 i * x.moment 1 0 j)) :
    ∃ s : Set L, s.encard ≤ 15 ∧
      let K := algebraicSpan k (Set.range (fun p : Fin 3 × Fin 3 ↦ x.moment 2 p.1 p.2) ∪ s)
      (∀ i, x.tensor i 0 0 ∈ K ∧ x.tensor 0 i 0 ∈ K ∧ x.tensor 0 0 i ∈ K) ∧
        (∀ l i, x.moment l 0 i ∈ K) ∧
        ∀ i j l, i ≠ 0 → j ≠ 0 → l ≠ 0 → x.cotensor i j l ∈ K := by
  classical
  let Q := x.tensor
  let P := x.cotensor
  let c := Set.range fun p : Fin 3 × Fin 3 ↦ x.moment 2 p.1 p.2
  let s₁ : Finset L := {Q 0 0 0, Q 0 0 1, Q 0 0 2}
  let E := c ∪ (s₁ : Set L)
  let K₁ := algebraicSpan k E
  have hD : ∀ i j, x.moment 2 i j ∈ K₁ := fun i j ↦ subset_algebraicSpan _ (Or.inl ⟨(i, j), rfl⟩)
  have hQ : ∀ i, Q 0 0 i ∈ K₁ := fun i ↦
    subset_algebraicSpan _ (Or.inr (by fin_cases i <;> simp [s₁, Q]))
  have hdet := fun v : Fin 3 → L ↦ det_block_coslice_mem (v := v) hx hD hQ
  have h1 := hdet ![0, 1, 0] fun i ↦ by fin_cases i <;> simp [zero_mem, one_mem]
  have h2 := hdet ![0, 0, 1] fun i ↦ by fin_cases i <;> simp [zero_mem, one_mem]
  have h12 := hdet ![0, 1, 1] fun i ↦ by fin_cases i <;> simp [zero_mem, one_mem]
  have h0 := hdet ![1, 0, 0] fun i ↦ by fin_cases i <;> simp [zero_mem, one_mem]
  have h01 := hdet ![1, 1, 0] fun i ↦ by fin_cases i <;> simp [zero_mem, one_mem]
  have h02 := hdet ![1, 0, 1] fun i ↦ by fin_cases i <;> simp [zero_mem, one_mem]
  simp only [slice, Matrix.of_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val, mul_one,
    mul_zero, add_zero, zero_add] at h1 h2 h12 h0 h01 h02
  let M : Fin 3 → Matrix (Fin 2) (Fin 2) L := fun l ↦
    !![P 2 2 l, -P 2 1 l; -P 1 2 l, P 1 1 l]
  let u : Fin 2 → L := ![x.moment 0 0 1, x.moment 0 0 2]
  let w : Fin 2 → L := ![x.moment 1 0 1, x.moment 1 0 2]
  obtain ⟨s₂, hs₂, hz, hu⟩ : ∃ s₂ : Finset L, s₂.card ≤ 8 ∧
      (∀ l, l ≠ 0 → ∀ i j, i ≠ 0 → j ≠ 0 → P i j l ∈ algebraicSpan k (E ∪ s₂)) ∧
      ∀ i, u i ∈ algebraicSpan k (E ∪ s₂) ∧ w i ∈ algebraicSpan k (E ∪ s₂) := by
    by_cases hM : M 1 = 0 ∧ M 2 = 0
    · refine ⟨{u 0, u 1, w 0, w 1}, Finset.card_le_four.trans (by norm_num), ?_, fun i ↦ ?_⟩
      · intro l hl i j hi hj
        have hMl : M l = 0 := by
          rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl
          exacts [absurd rfl hl, hM.1, hM.2]
        have hij : ∀ a b, M l a b = 0 := fun a b ↦ congrFun (congrFun hMl a) b
        have e : P i j l = 0 := by
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
            rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
          all_goals first | exact absurd rfl hi | exact absurd rfl hj | skip
          exacts [hij 1 1, neg_eq_zero.1 (hij 1 0), neg_eq_zero.1 (hij 0 1), hij 0 0]
        exact e ▸ zero_mem _
      · exact ⟨subset_algebraicSpan _ (by fin_cases i <;> simp),
          subset_algebraicSpan _ (by fin_cases i <;> simp)⟩
    · obtain ⟨s, hs, hsub⟩ := exists_five_params (a := P 1 1 1) (b := P 1 2 1) (c := P 2 1 1)
        (d := P 2 2 1) (a' := P 1 1 2) (b' := P 1 2 2) (c' := P 2 1 2) (d' := P 2 2 2) h1 h2
        (by convert! sub_mem (sub_mem h12 h1) h2 using 1; ring)
      simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe] at hsub
      set K₂ := algebraicSpan k (E ∪ s)
      have hP : ∀ l, l ≠ 0 → ∀ i j, i ≠ 0 → j ≠ 0 → P i j l ∈ K₂ := by
        obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈⟩ := hsub
        intro l hl i j hi hj
        rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl <;>
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
            rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
              first | exact absurd rfl hl | exact absurd rfl hi | exact absurd rfl hj | assumption
      have hQ' : ∀ i, Q 0 0 i ∈ K₂ := fun i ↦ mem_span_union_of_mem _ (hQ i)
      have hMK : ∀ l, l ≠ 0 → ∀ i j, M l i j ∈ K₂ := fun l hl i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [M] <;> exact hP l hl _ _ (by decide) (by decide)
      let f : Fin 3 → L := fun l ↦
        P 1 1 0 * P 2 2 l + P 1 1 l * P 2 2 0 - P 1 2 0 * P 2 1 l - P 1 2 l * P 2 1 0
      have hf1 : f 1 ∈ K₂ := mem_span_union_of_mem _
        (by convert! sub_mem (sub_mem h01 h0) h1 using 1; simp [f, P]; ring)
      have hf2 : f 2 ∈ K₂ := mem_span_union_of_mem _
        (by convert! sub_mem (sub_mem h02 h0) h2 using 1; simp [f, P]; ring)
      let r : Fin 3 → Fin 3 → L := fun i j ↦ Q 0 0 1 * P i j 1 + Q 0 0 2 * P i j 2
      have hr : ∀ i j, i ≠ 0 → j ≠ 0 → r i j ∈ K₂ := fun i j hi hj ↦
        add_mem (mul_mem (hQ' 1) (hP 1 (by decide) i j hi hj))
          (mul_mem (hQ' 2) (hP 2 (by decide) i j hi hj))
      have hB : ∀ i j, i ≠ 0 → j ≠ 0 →
          x.moment 0 0 i * x.moment 1 0 j = -(Q 0 0 0 * P i j 0) - r i j := fun i j hi hj ↦ by
        have e := hc i j hi hj
        rw [Fin.sum_univ_three] at e
        simp only [r, Q, P]
        linear_combination e
      have hform : ∀ l, l ≠ 0 → f l ∈ K₂ → u ⬝ᵥ M l *ᵥ w ∈ K₂ := fun l hl hfl ↦ by
        have e : u ⬝ᵥ M l *ᵥ w = -(Q 0 0 0 * f l) -
            (r 1 1 * P 2 2 l + P 1 1 l * r 2 2 - r 1 2 * P 2 1 l - P 1 2 l * r 2 1) := by
          simp [M, u, w, mulVec, dotProduct, Fin.sum_univ_two, f]
          linear_combination P 2 2 l * hB 1 1 (by decide) (by decide) +
            P 1 1 l * hB 2 2 (by decide) (by decide) - P 2 1 l * hB 1 2 (by decide) (by decide) -
            P 1 2 l * hB 2 1 (by decide) (by decide)
        rw [e]
        exact sub_mem (neg_mem (mul_mem (hQ' 0) hfl)) (sub_mem (sub_mem (add_mem
          (mul_mem (hr 1 1 (by decide) (by decide)) (hP l hl 2 2 (by decide) (by decide)))
          (mul_mem (hP l hl 1 1 (by decide) (by decide)) (hr 2 2 (by decide) (by decide))))
          (mul_mem (hr 1 2 (by decide) (by decide)) (hP l hl 2 1 (by decide) (by decide))))
          (mul_mem (hP l hl 1 2 (by decide) (by decide)) (hr 2 1 (by decide) (by decide))))
      obtain ⟨l, hl, hl0, hfl⟩ : ∃ l, l ≠ 0 ∧ M l ≠ 0 ∧ f l ∈ K₂ := by
        rcases not_and_or.1 hM with h | h
        exacts [⟨1, by decide, h, hf1⟩, ⟨2, by decide, h, hf2⟩]
      obtain ⟨s', hs', hu⟩ := exists_three_params_of_form (hMK l hl) hl0 (hform l hl hfl)
      have hsup : K₂ ≤ algebraicSpan k (E ∪ ↑(s ∪ s')) :=
        algebraicSpan_mono (Set.union_subset_union_right _
          (Finset.coe_subset.2 Finset.subset_union_left))
      refine ⟨s ∪ s', (Finset.card_union_le _ _).trans (add_le_add hs hs'),
        fun l hl i j hi hj ↦ hsup (hP l hl i j hi hj), fun i ↦ ?_⟩
      rw [Finset.coe_union, ← Set.union_assoc]
      exact hu i
  let s₃ : Finset L := {Q 1 0 0, Q 2 0 0, Q 0 1 0, Q 0 2 0}
  refine ⟨↑(s₁ ∪ s₂ ∪ s₃), ?_, ?_⟩
  · rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast (Finset.card_union_le _ _).trans (add_le_add
      ((Finset.card_union_le _ _).trans (add_le_add Finset.card_le_three hs₂)) Finset.card_le_four)
  intro K
  have hE : algebraicSpan k (E ∪ s₂) ≤ K := algebraicSpan_mono (by
    simp only [E, c, Finset.coe_union, Set.union_assoc]
    exact Set.union_subset_union_right _ (Set.union_subset_union_right _ Set.subset_union_left))
  have hE₁ : K₁ ≤ K := (algebraicSpan_mono Set.subset_union_left).trans hE
  have hq : ∀ i, i ≠ 0 → Q i 0 0 ∈ K ∧ Q 0 i 0 ∈ K := fun i hi ↦
    ⟨subset_algebraicSpan _ (Or.inr (by fin_cases i <;> simp_all [s₃, Q])),
      subset_algebraicSpan _ (Or.inr (by fin_cases i <;> simp_all [s₃, Q]))⟩
  have hu' : ∀ i, i ≠ 0 → x.moment 0 0 i ∈ K ∧ x.moment 1 0 i ∈ K := fun i hi ↦ by
    have a := hu 0
    have b := hu 1
    fin_cases i <;> simp [u, w] at a b hi ⊢
    exacts [⟨hE a.1, hE a.2⟩, ⟨hE b.1, hE b.2⟩]
  have hQ0 := fun i ↦ hE₁ (hQ i)
  have hrow : ∑ i, x.tensor 0 0 i * x.moment 2 0 i ∈ K :=
    sum_mem fun i _ ↦ mul_mem (hQ0 i) (hE₁ (hD _ _))
  refine ⟨fun i ↦ ⟨?_, ?_, hQ0 i⟩, fun l i ↦ ?_, fun i j l hi hj hl ↦ hE (hz l hl i j hi hj)⟩
  · rcases eq_or_ne i 0 with rfl | hi
    exacts [hQ0 0, (hq i hi).1]
  · rcases eq_or_ne i 0 with rfl | hi
    exacts [hQ0 0, (hq i hi).2]
  rcases eq_or_ne i 0 with rfl | hi
  swap
  · fin_cases l
    exacts [(hu' i hi).1, (hu' i hi).2, hE₁ (hD _ _)]
  fin_cases l
  · refine mem_algebraicSpan_of_mul_eq (hQ0 0) ht (sub_mem (sub_mem hrow
      (mul_mem (hu' 1 (by decide)).1 (hq 1 (by decide)).1))
      (mul_mem (hu' 2 (by decide)).1 (hq 2 (by decide)).1)) ?_
    have h := congrFun (congrFun (hx.moment_mul_slice ![1, 0, 0]) 0) 0
    simp [slice, mul_apply, mulVec, dotProduct, Fin.sum_univ_three, Q] at h ⊢
    linear_combination h
  · refine mem_algebraicSpan_of_mul_eq (hQ0 0) ht (sub_mem (sub_mem hrow
      (mul_mem (hu' 1 (by decide)).2 (hq 1 (by decide)).2))
      (mul_mem (hu' 2 (by decide)).2 (hq 2 (by decide)).2)) ?_
    have h := congrFun (congrFun (hx.slice_mul_moment ![1, 0, 0]) 0) 0
    simp [slice, mul_apply, mulVec, dotProduct, Fin.sum_univ_three, Q] at h ⊢
    linear_combination h
  · exact hE₁ (hD _ _)

end Triple

end GarsideBaxter.MooreTachikawa.SlThree

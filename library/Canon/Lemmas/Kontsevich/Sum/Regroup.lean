/-
The sum over the words of chords on a sum of two closed curves, regrouped as a Cauchy product.
-/
import Canon.Lemmas.Kontsevich.Invariance.WordSum
import Canon.Lemmas.Kontsevich.Sum.Words

/-!
# Regrouping the words on a sum

On the sum of an upper curve and a lower curve, the words of chords that consist of chords
between edges that carry the upper curve followed by chords between edges that carry the lower
curve correspond to the pairs of a word on the upper curve and a word on the lower curve.  By
`Kontsevich.Invariance.wordClass_sum` the signed class of such a word is the product of the
signed classes of the two words, so a sum over the words on the sum of the curves, cut into two
parts, is a Cauchy product.

* `Kontsevich.Invariance.IsUpperEdge`, `Kontsevich.Invariance.IsLowerEdge`,
  `Kontsevich.Invariance.upperOf`, `Kontsevich.Invariance.lowerOf`: the edges of the sum that
  carry an edge of one of the two curves, and that edge.
* `Kontsevich.Invariance.sum_isUpperEdge`, `Kontsevich.Invariance.sum_isLowerEdge`: the
  correspondences of the single chords.
* `Kontsevich.Invariance.sum_words_regroup`: the sum as a Cauchy product.
-/

open Finset ChordDiagram

namespace Kontsevich

namespace Invariance

variable {p q : ℕ}

/-- The edge `e` of the sum carries an edge of the upper curve. -/
def IsUpperEdge (p q : ℕ) (e : Fin (p + q + 2)) : Prop := (e : ℕ) ≤ p ∨ (e : ℕ) = p + q + 1

/-- The edge `e` of the sum carries an edge of the lower curve. -/
def IsLowerEdge (p q : ℕ) (e : Fin (p + q + 2)) : Prop := p ≤ (e : ℕ)

/-- Whether an edge of the sum carries an edge of the upper curve is decidable. -/
instance (p q : ℕ) : DecidablePred (IsUpperEdge p q) := fun e => by
  unfold IsUpperEdge
  infer_instance

/-- Whether an edge of the sum carries an edge of the lower curve is decidable. -/
instance (p q : ℕ) : DecidablePred (IsLowerEdge p q) := fun e => by
  unfold IsLowerEdge
  infer_instance

/-- The edge of the upper curve on an edge of the sum: the edge with the same number up to the
edge `p`, and the edge `p + 1` on all the later edges. -/
def upperOf (p q : ℕ) (e : Fin (p + q + 2)) : Fin (p + 2) :=
  ⟨if (e : ℕ) ≤ p then (e : ℕ) else p + 1, by split_ifs <;> omega⟩

/-- The edge of the lower curve on an edge of the sum: the edge `e - p` on the edge `e`. -/
def lowerOf (p q : ℕ) (e : Fin (p + q + 2)) : Fin (q + 2) :=
  ⟨(e : ℕ) - p, by omega⟩

/-- The number of the edge of the upper curve on an edge of the sum. -/
theorem val_upperOf (e : Fin (p + q + 2)) :
    (upperOf p q e : ℕ) = if (e : ℕ) ≤ p then (e : ℕ) else p + 1 :=
  rfl

/-- The number of the edge of the lower curve on an edge of the sum. -/
theorem val_lowerOf (e : Fin (p + q + 2)) : (lowerOf p q e : ℕ) = (e : ℕ) - p :=
  rfl

/-- An edge of the sum that carries an edge of the upper curve carries the edge on it. -/
theorem sumUpper_upperOf {e : Fin (p + q + 2)} (he : IsUpperEdge p q e) :
    sumUpper p q (upperOf p q e) = e := by
  unfold IsUpperEdge at he
  apply Fin.ext
  rw [val_sumUpper, val_upperOf]
  split_ifs <;> omega

/-- An edge of the sum that carries an edge of the lower curve carries the edge on it. -/
theorem sumLower_lowerOf {e : Fin (p + q + 2)} (he : IsLowerEdge p q e) :
    sumLower p q (lowerOf p q e) = e := by
  unfold IsLowerEdge at he
  apply Fin.ext
  rw [val_sumLower, val_lowerOf]
  omega

/-- The edge of the upper curve on the edge of the sum that carries the edge `i` is `i`. -/
theorem upperOf_sumUpper (i : Fin (p + 2)) : upperOf p q (sumUpper p q i) = i := by
  apply Fin.ext
  have hi := i.2
  rw [val_upperOf, val_sumUpper]
  split_ifs <;> omega

/-- The edge of the lower curve on the edge of the sum that carries the edge `j` is `j`. -/
theorem lowerOf_sumLower (j : Fin (q + 2)) : lowerOf p q (sumLower p q j) = j := by
  apply Fin.ext
  rw [val_lowerOf, val_sumLower]
  omega

/-- The edge of the sum that carries an edge of the upper curve. -/
theorem isUpperEdge_sumUpper (i : Fin (p + 2)) : IsUpperEdge p q (sumUpper p q i) := by
  unfold IsUpperEdge
  have hi := i.2
  rw [val_sumUpper]
  split_ifs <;> omega

/-- The edge of the sum that carries an edge of the lower curve. -/
theorem isLowerEdge_sumLower (j : Fin (q + 2)) : IsLowerEdge p q (sumLower p q j) := by
  unfold IsLowerEdge
  rw [val_sumLower]
  omega

/-- The increasing chords between edges of the sum that carry the upper curve correspond to the
increasing chords of the upper curve. -/
theorem sum_isUpperEdge {M : Type*} [AddCommMonoid M] (G : Fin (p + 2) × Fin (p + 2) → M) :
    (∑ x : Fin (p + q + 2) × Fin (p + q + 2),
        if x.1 < x.2 ∧ IsUpperEdge p q x.1 ∧ IsUpperEdge p q x.2 then
          G (Prod.map (upperOf p q) (upperOf p q) x) else 0) =
      ∑ y : Fin (p + 2) × Fin (p + 2), if y.1 < y.2 then G y else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (Prod.map (upperOf p q) (upperOf p q))
    (Prod.map (sumUpper p q) (sumUpper p q)) ?_ ?_ ?_ ?_ fun _ _ => rfl
  · rintro ⟨x1, x2⟩ hx
    rw [Finset.mem_filter] at hx ⊢
    obtain ⟨-, h1, h2, h3⟩ := hx
    refine ⟨Finset.mem_univ _, ?_⟩
    have h1' : sumUpper p q (upperOf p q x1) < sumUpper p q (upperOf p q x2) := by
      rw [sumUpper_upperOf h2, sumUpper_upperOf h3]
      exact h1
    exact sumUpper_strictMono.lt_iff_lt.1 h1'
  · rintro ⟨y1, y2⟩ hy
    rw [Finset.mem_filter] at hy ⊢
    exact ⟨Finset.mem_univ _, sumUpper_strictMono hy.2, isUpperEdge_sumUpper y1,
      isUpperEdge_sumUpper y2⟩
  · rintro ⟨x1, x2⟩ hx
    rw [Finset.mem_filter] at hx
    exact Prod.ext (sumUpper_upperOf hx.2.2.1) (sumUpper_upperOf hx.2.2.2)
  · rintro ⟨y1, y2⟩ -
    exact Prod.ext (upperOf_sumUpper y1) (upperOf_sumUpper y2)

/-- The increasing chords between edges of the sum that carry the lower curve correspond to the
increasing chords of the lower curve. -/
theorem sum_isLowerEdge {M : Type*} [AddCommMonoid M] (G : Fin (q + 2) × Fin (q + 2) → M) :
    (∑ x : Fin (p + q + 2) × Fin (p + q + 2),
        if x.1 < x.2 ∧ IsLowerEdge p q x.1 ∧ IsLowerEdge p q x.2 then
          G (Prod.map (lowerOf p q) (lowerOf p q) x) else 0) =
      ∑ y : Fin (q + 2) × Fin (q + 2), if y.1 < y.2 then G y else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (Prod.map (lowerOf p q) (lowerOf p q))
    (Prod.map (sumLower p q) (sumLower p q)) ?_ ?_ ?_ ?_ fun _ _ => rfl
  · rintro ⟨x1, x2⟩ hx
    rw [Finset.mem_filter] at hx ⊢
    obtain ⟨-, h1, h2, h3⟩ := hx
    refine ⟨Finset.mem_univ _, ?_⟩
    have h1' : sumLower p q (lowerOf p q x1) < sumLower p q (lowerOf p q x2) := by
      rw [sumLower_lowerOf h2, sumLower_lowerOf h3]
      exact h1
    exact sumLower_strictMono.lt_iff_lt.1 h1'
  · rintro ⟨y1, y2⟩ hy
    rw [Finset.mem_filter] at hy ⊢
    exact ⟨Finset.mem_univ _, sumLower_strictMono hy.2, isLowerEdge_sumLower y1,
      isLowerEdge_sumLower y2⟩
  · rintro ⟨x1, x2⟩ hx
    rw [Finset.mem_filter] at hx
    exact Prod.ext (sumLower_lowerOf hx.2.2.1) (sumLower_lowerOf hx.2.2.2)
  · rintro ⟨y1, y2⟩ -
    exact Prod.ext (lowerOf_sumLower y1) (lowerOf_sumLower y2)

/-- A word of chords between edges of the sum that carry the upper curve. -/
def IsUpperWord (p q : ℕ) (l : List (Fin (p + q + 2) × Fin (p + q + 2))) : Prop :=
  ∀ x ∈ l, IsUpperEdge p q x.1 ∧ IsUpperEdge p q x.2

/-- A word of chords between edges of the sum that carry the lower curve. -/
def IsLowerWord (p q : ℕ) (l : List (Fin (p + q + 2) × Fin (p + q + 2))) : Prop :=
  ∀ x ∈ l, IsLowerEdge p q x.1 ∧ IsLowerEdge p q x.2

/-- A word of chords between edges that carry the upper curve is the image of the word of the
chords of the upper curve on it. -/
theorem IsUpperWord.map_map {l : List (Fin (p + q + 2) × Fin (p + q + 2))}
    (h : IsUpperWord p q l) :
    (l.map (Prod.map (upperOf p q) (upperOf p q))).map
      (Prod.map (sumUpper p q) (sumUpper p q)) = l := by
  rw [List.map_map]
  refine (List.map_congr_left fun x hx => ?_).trans (List.map_id l)
  exact Prod.ext (sumUpper_upperOf (h x hx).1) (sumUpper_upperOf (h x hx).2)

/-- A word of chords between edges that carry the lower curve is the image of the word of the
chords of the lower curve on it. -/
theorem IsLowerWord.map_map {l : List (Fin (p + q + 2) × Fin (p + q + 2))}
    (h : IsLowerWord p q l) :
    (l.map (Prod.map (lowerOf p q) (lowerOf p q))).map
      (Prod.map (sumLower p q) (sumLower p q)) = l := by
  rw [List.map_map]
  refine (List.map_congr_left fun x hx => ?_).trans (List.map_id l)
  exact Prod.ext (sumLower_lowerOf (h x hx).1) (sumLower_lowerOf (h x hx).2)

variable {R : Type*} [CommRing R]

open Classical in
/-- **Regrouping the words on a sum.**  The sum over the words of increasing chords on the sum
of two curves and over the ways to cut a word into a part of chords of the upper curve and a
part of chords of the lower curve, of the signed class of the word with coefficients that depend
on the two parts, is the Cauchy product of the sum over the words on the upper curve and of the
sum over the words on the lower curve. -/
theorem sum_words_regroup (up : Fin (p + q + 2) → Bool) (upU : Fin (p + 2) → Bool)
    (upL : Fin (q + 2) → Bool) (hU : ∀ i, up (sumUpper p q i) = upU i)
    (hL : ∀ j, up (sumLower p q j) = upL j) (hd : upU ⟨p, by omega⟩ = false)
    (ha : upU ⟨p + 1, by omega⟩ = true) (m : ℕ)
    (α : List (Fin (p + 2) × Fin (p + 2)) → R) (β : List (Fin (q + 2) × Fin (q + 2)) → R) :
    (∑ W : Fin m → Fin (p + q + 2) × Fin (p + q + 2),
      if ∀ j, (W j).1 < (W j).2 then
        (∑ k ∈ range (m + 1),
          if IsUpperWord p q ((List.ofFn W).take k) ∧ IsLowerWord p q ((List.ofFn W).drop k) then
            α (((List.ofFn W).take k).map (Prod.map (upperOf p q) (upperOf p q))) *
              β (((List.ofFn W).drop k).map (Prod.map (lowerOf p q) (lowerOf p q)))
          else 0) •
          (((wordSign up W : ℤ) : R) • ReducedSpace.of R (wordDiagram up W))
      else 0) =
    ∑ x ∈ antidiagonal m,
      (∑ u : Fin x.1 → Fin (p + 2) × Fin (p + 2),
        if ∀ j, (u j).1 < (u j).2 then
          (((wordSign upU u : ℤ) : R) * α (List.ofFn u)) • ReducedSpace.of R (wordDiagram upU u)
        else 0) *
      (∑ v : Fin x.2 → Fin (q + 2) × Fin (q + 2),
        if ∀ j, (v j).1 < (v j).2 then
          (((wordSign upL v : ℤ) : R) * β (List.ofFn v)) • ReducedSpace.of R (wordDiagram upL v)
        else 0) := by
  -- the term of a pair of words on the two curves
  obtain ⟨T', hT'⟩ : ∃ T' : List (Fin (p + 2) × Fin (p + 2)) →
      List (Fin (q + 2) × Fin (q + 2)) → ReducedSpace R 1, ∀ u v, T' u v =
        (α u * β v) • (wordClass R upU u * wordClass R upL v) :=
    ⟨_, fun _ _ => rfl⟩
  -- the term of a pair of words on the sum
  obtain ⟨T, hT⟩ : ∃ T : List (Fin (p + q + 2) × Fin (p + q + 2)) →
      List (Fin (p + q + 2) × Fin (p + q + 2)) → ReducedSpace R 1, ∀ u v, T u v =
        if (∀ x ∈ u, x.1 < x.2 ∧ IsUpperEdge p q x.1 ∧ IsUpperEdge p q x.2) ∧
            (∀ x ∈ v, x.1 < x.2 ∧ IsLowerEdge p q x.1 ∧ IsLowerEdge p q x.2) then
          T' (u.map (Prod.map (upperOf p q) (upperOf p q)))
            (v.map (Prod.map (lowerOf p q) (lowerOf p q)))
        else 0 :=
    ⟨_, fun _ _ => rfl⟩
  -- a word on the sum, cut into two parts
  have hpt : ∀ u v : List (Fin (p + q + 2) × Fin (p + q + 2)), (∀ x ∈ u ++ v, x.1 < x.2) →
      (if IsUpperWord p q u ∧ IsLowerWord p q v then
          α (u.map (Prod.map (upperOf p q) (upperOf p q))) *
            β (v.map (Prod.map (lowerOf p q) (lowerOf p q)))
        else 0) • wordClass R up (u ++ v) = T u v := by
    intro u v hl
    have hlu : ∀ x ∈ u, x.1 < x.2 := fun x hx => hl x (List.mem_append_left _ hx)
    have hlv : ∀ x ∈ v, x.1 < x.2 := fun x hx => hl x (List.mem_append_right _ hx)
    by_cases hC : IsUpperWord p q u ∧ IsLowerWord p q v
    · have hu : ∀ x ∈ u, x.1 < x.2 ∧ IsUpperEdge p q x.1 ∧ IsUpperEdge p q x.2 := fun x hx =>
        ⟨hlu x hx, hC.1 x hx⟩
      have hv : ∀ x ∈ v, x.1 < x.2 ∧ IsLowerEdge p q x.1 ∧ IsLowerEdge p q x.2 := fun x hx =>
        ⟨hlv x hx, hC.2 x hx⟩
      have hne1 : ∀ y ∈ u.map (Prod.map (upperOf p q) (upperOf p q)), y.1 ≠ y.2 := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        intro h
        have h' := congrArg (sumUpper p q) h
        simp only [Prod.map_fst, Prod.map_snd] at h'
        rw [sumUpper_upperOf (hC.1 x hx).1, sumUpper_upperOf (hC.1 x hx).2] at h'
        exact (hlu x hx).ne h'
      have hne2 : ∀ y ∈ v.map (Prod.map (lowerOf p q) (lowerOf p q)), y.1 ≠ y.2 := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        intro h
        have h' := congrArg (sumLower p q) h
        simp only [Prod.map_fst, Prod.map_snd] at h'
        rw [sumLower_lowerOf (hC.2 x hx).1, sumLower_lowerOf (hC.2 x hx).2] at h'
        exact (hlv x hx).ne h'
      have hcl := wordClass_sum (R := R) up upU upL hU hL hd ha _ _ hne1 hne2
      rw [hC.1.map_map, hC.2.map_map] at hcl
      rw [if_pos hC, hT, if_pos ⟨hu, hv⟩, hT', hcl]
    · rw [if_neg hC, zero_smul, hT, if_neg]
      rintro ⟨hu, hv⟩
      exact hC ⟨fun x hx => (hu x hx).2, fun x hx => (hv x hx).2⟩
  have hzero : ∀ u v : List (Fin (p + q + 2) × Fin (p + q + 2)), ¬ (∀ x ∈ u ++ v, x.1 < x.2) →
      T u v = 0 := by
    intro u v hl
    rw [hT, if_neg]
    rintro ⟨hu, hv⟩
    refine hl fun x hx => ?_
    rcases List.mem_append.1 hx with hx | hx
    · exact (hu x hx).1
    · exact (hv x hx).1
  -- the left side, word by word
  have hLw : ∀ W : Fin m → Fin (p + q + 2) × Fin (p + q + 2),
      (if ∀ j, (W j).1 < (W j).2 then
        (∑ k ∈ range (m + 1),
          if IsUpperWord p q ((List.ofFn W).take k) ∧ IsLowerWord p q ((List.ofFn W).drop k) then
            α (((List.ofFn W).take k).map (Prod.map (upperOf p q) (upperOf p q))) *
              β (((List.ofFn W).drop k).map (Prod.map (lowerOf p q) (lowerOf p q)))
          else 0) •
          (((wordSign up W : ℤ) : R) • ReducedSpace.of R (wordDiagram up W))
      else 0) =
      ∑ k ∈ range (m + 1), T ((List.ofFn W).take k) ((List.ofFn W).drop k) := by
    intro W
    by_cases hW : ∀ j, (W j).1 < (W j).2
    · have hW' : ∀ x ∈ List.ofFn W, x.1 < x.2 := List.forall_mem_ofFn_iff.2 hW
      rw [if_pos hW, Finset.sum_smul]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h3 := hpt ((List.ofFn W).take k) ((List.ofFn W).drop k)
        (by rw [List.take_append_drop]; exact hW')
      rw [List.take_append_drop, wordClass_ofFn] at h3
      exact h3
    · rw [if_neg hW]
      refine (Finset.sum_eq_zero fun k _ => ?_).symm
      refine hzero _ _ ?_
      rw [List.take_append_drop]
      exact fun h => hW (List.forall_mem_ofFn_iff.1 h)
  rw [Finset.sum_congr rfl fun W _ => hLw W, sum_ofFn_sum_take_drop m T]
  refine Finset.sum_congr rfl fun x _ => ?_
  -- the pairs of words on the two curves
  have hV := fun G : List (Fin (q + 2) × Fin (q + 2)) → ReducedSpace R 1 =>
    sum_ofFn_map (Prod.map (lowerOf p q) (lowerOf p q))
      (fun x : Fin (p + q + 2) × Fin (p + q + 2) =>
        x.1 < x.2 ∧ IsLowerEdge p q x.1 ∧ IsLowerEdge p q x.2)
      (fun y : Fin (q + 2) × Fin (q + 2) => y.1 < y.2) sum_isLowerEdge x.2 G
  have hUU := fun G : List (Fin (p + 2) × Fin (p + 2)) → ReducedSpace R 1 =>
    sum_ofFn_map (Prod.map (upperOf p q) (upperOf p q))
      (fun x : Fin (p + q + 2) × Fin (p + q + 2) =>
        x.1 < x.2 ∧ IsUpperEdge p q x.1 ∧ IsUpperEdge p q x.2)
      (fun y : Fin (p + 2) × Fin (p + 2) => y.1 < y.2) sum_isUpperEdge x.1 G
  have hB : (∑ U : Fin x.1 → Fin (p + q + 2) × Fin (p + q + 2),
      ∑ V : Fin x.2 → Fin (p + q + 2) × Fin (p + q + 2), T (List.ofFn U) (List.ofFn V)) =
      ∑ u : Fin x.1 → Fin (p + 2) × Fin (p + 2),
        if ∀ y ∈ List.ofFn u, y.1 < y.2 then
          ∑ v : Fin x.2 → Fin (q + 2) × Fin (q + 2),
            if ∀ y ∈ List.ofFn v, y.1 < y.2 then T' (List.ofFn u) (List.ofFn v) else 0
        else 0 := by
    refine Eq.trans ?_ ((hUU fun u => ∑ v : Fin x.2 → Fin (q + 2) × Fin (q + 2),
      if ∀ y ∈ List.ofFn v, y.1 < y.2 then T' u (List.ofFn v) else 0).trans
        (Finset.sum_congr rfl fun u _ => by split_ifs <;> rfl))
    refine Finset.sum_congr rfl fun U _ => ?_
    by_cases h1 : ∀ x ∈ List.ofFn U, x.1 < x.2 ∧ IsUpperEdge p q x.1 ∧ IsUpperEdge p q x.2
    · rw [if_pos h1]
      refine Eq.trans ?_ ((hV fun v =>
        T' ((List.ofFn U).map (Prod.map (upperOf p q) (upperOf p q))) v).trans
          (Finset.sum_congr rfl fun v _ => by split_ifs <;> rfl))
      refine Finset.sum_congr rfl fun V _ => ?_
      rw [hT]
      by_cases h2 : ∀ x ∈ List.ofFn V, x.1 < x.2 ∧ IsLowerEdge p q x.1 ∧ IsLowerEdge p q x.2
      · rw [if_pos ⟨h1, h2⟩, if_pos h2]
      · rw [if_neg fun h => h2 h.2, if_neg h2]
    · rw [if_neg h1]
      refine Finset.sum_eq_zero fun V _ => ?_
      rw [hT, if_neg fun h => h1 h.1]
  rw [hB, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : ∀ j, (u j).1 < (u j).2
  · have hu' : ∀ y ∈ List.ofFn u, y.1 < y.2 := List.forall_mem_ofFn_iff.2 hu
    rw [if_pos hu']
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : ∀ j, (v j).1 < (v j).2
    · have hv' : ∀ y ∈ List.ofFn v, y.1 < y.2 := List.forall_mem_ofFn_iff.2 hv
      rw [if_pos hv', if_pos hu, if_pos hv, hT', wordClass_ofFn, wordClass_ofFn,
        smul_mul_smul_comm, smul_mul_smul_comm, smul_smul]
      congr 1
      ring
    · rw [if_neg fun h => hv (List.forall_mem_ofFn_iff.1 h), if_neg hv, mul_zero]
  · rw [if_neg fun h => hu (List.forall_mem_ofFn_iff.1 h)]
    refine (Finset.sum_eq_zero fun v _ => ?_).symm
    rw [if_neg hu, zero_mul]

end Invariance

end Kontsevich

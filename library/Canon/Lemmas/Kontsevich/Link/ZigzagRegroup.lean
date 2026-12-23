/-
The sum over the words of chords on a link picture with a zigzag, regrouped as a Cauchy product.
-/
import Canon.Lemmas.Kontsevich.Link.ZigzagKappa

/-!
# Regrouping the words with a zigzag on a link

When an edge `e₀` of a link picture is replaced by a zigzag of three edges, the words of chords
that consist of a part above the zigzag, a part of chords among the three edges of the zigzag
and a part below it correspond to the triples of a word on the closed zigzag and two words on
the link picture without the zigzag.  By
`Kontsevich.LinkInvariance.wordSign_smul_of_wordDiagram_zigzag` the signed class of such a word
is the connected sum, along the circle of the component of `e₀`, of the signed classes of the
word on the closed zigzag and of the outer word, so a sum over the words with a zigzag, cut into
three parts, is a Cauchy product for the connected sum.

* `Kontsevich.LinkInvariance.wordClass`: the signed class of a word given as a list.
* `Kontsevich.LinkInvariance.wordClass_zigzag`: the signed class of a word with a zigzag.
* `Kontsevich.LinkInvariance.sum_zigzag_regroup`: the sum as a Cauchy product.
-/

open Finset ChordDiagram

namespace Kontsevich

namespace LinkInvariance

open Invariance

variable {c k : ℕ}

variable (R : Type*) [CommRing R]

/-- The signed class of the chord diagram, on the circles of a link, of a word of chords given
as a list. -/
noncomputable def wordClass (up : Fin c → Bool) (comp : Fin c → Fin k) (rank : Fin c → ℕ)
    (l : List (Fin c × Fin c)) : ReducedSpace R k :=
  (wordSign up l.get : R) • ReducedSpace.of R (wordDiagram up comp rank l.get)

variable {R}

/-- The signed class of the word of a function. -/
theorem wordClass_ofFn (up : Fin c → Bool) (comp : Fin c → Fin k) (rank : Fin c → ℕ) {m : ℕ}
    (W : Fin m → Fin c × Fin c) :
    wordClass R up comp rank (List.ofFn W) =
      (wordSign up W : R) • ReducedSpace.of R (wordDiagram up comp rank W) := by
  have key : ∀ (l : List (Fin c × Fin c)) (h : l.length = m),
      (∀ i : Fin l.length, l.get i = W (Fin.cast h i)) →
      wordClass R up comp rank l =
        (wordSign up W : R) • ReducedSpace.of R (wordDiagram up comp rank W) := by
    intro l h hl
    subst h
    have : l.get = W := funext fun i => hl i
    rw [← this]
    rfl
  exact key _ (List.length_ofFn) fun i => by
    rw [List.get_eq_getElem, List.getElem_ofFn]
    rfl

/-- The signed class of a word with a zigzag on a link picture is the connected sum, along the
circle of the component of the zigzag, of the signed classes of the word of the chords of the
zigzag and of the word of the outer chords. -/
theorem wordClass_zigzag {M : LinkPicture k} (hmem : ∀ e i, e ∈ M.order i ↔ M.comp e = i)
    (hnd : ∀ i, (M.order i).Nodup) (e₀ : Fin M.c)
    (u z v : List (Fin (M.c + 2) × Fin (M.c + 2)))
    (hu : ∀ q ∈ u, q.1 < q.2 ∧ IsEndChord e₀ (M.up e₀) q)
    (hz : ∀ q ∈ z, q.1 < q.2 ∧ InZig e₀ q.1 ∧ InZig e₀ q.2)
    (hv : ∀ q ∈ v, q.1 < q.2 ∧ IsEndChord e₀ (!M.up e₀) q) :
    wordClass R (zigUp M.up e₀) (M.zigComp e₀) (M.zigRank e₀) (u ++ z ++ v) =
      ReducedSpace.connectedSum (M.comp e₀)
        (Invariance.wordClass R ![M.up e₀, !M.up e₀, M.up e₀]
          (z.map (Prod.map (zigPlace e₀) (zigPlace e₀))))
        (wordClass R M.up M.comp M.rank
          ((u ++ v).map (Prod.map (zigCollapse e₀) (zigCollapse e₀)))) := by
  unfold wordClass Invariance.wordClass
  rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
  refine wordSign_smul_of_wordDiagram_zigzag hmem hnd e₀ u z v
    (fun q hq => ⟨(hu q hq).1.ne, ?_⟩) (fun q hq => ⟨(hz q hq).1.ne, (hz q hq).2⟩)
    (fun q hq => ⟨(hv q hq).1.ne, ?_⟩)
  · exact (hu q hq).2
  · intro x hx hin
    have := (hv q hq).2 x hx hin
    rw [this]
    cases M.up e₀ <;> rfl

open Classical in
/-- **Regrouping the words with a zigzag on a link.**  The sum over the words of increasing
chords on the link picture with a zigzag and over the ways to cut a word into a part above the
zigzag, a part of chords of the zigzag and a part below it, of the signed class of the word with
coefficients that depend on the three parts, is the sum of the connected sums, along the circle
of the component of the zigzag, of the sum over the words on the closed zigzag and of the sum
over the words on the link picture without the zigzag, cut into two parts. -/
theorem sum_zigzag_regroup {M : LinkPicture k} (hmem : ∀ e i, e ∈ M.order i ↔ M.comp e = i)
    (hnd : ∀ i, (M.order i).Nodup) (e₀ : Fin M.c) (m : ℕ)
    (α β : List (Fin M.c × Fin M.c) → R) (γ : List (Fin 3 × Fin 3) → R) :
    (∑ W : Fin m → Fin (M.c + 2) × Fin (M.c + 2),
      if ∀ j, (W j).1 < (W j).2 then
        (∑ ik ∈ slabIndex m,
          if IsAboveWord M.up e₀ ((List.ofFn W).take ik.1) ∧
              IsZigWord e₀ (((List.ofFn W).drop ik.1).take (ik.2 - ik.1)) ∧
              IsBelowWord M.up e₀ ((List.ofFn W).drop ik.2) then
            α (((List.ofFn W).take ik.1).map (Prod.map (zigCollapse e₀) (zigCollapse e₀))) *
              γ ((((List.ofFn W).drop ik.1).take (ik.2 - ik.1)).map
                (Prod.map (zigPlace e₀) (zigPlace e₀))) *
              β (((List.ofFn W).drop ik.2).map (Prod.map (zigCollapse e₀) (zigCollapse e₀)))
          else 0) •
          (((wordSign (zigUp M.up e₀) W : ℤ) : R) •
            ReducedSpace.of R (wordDiagram (zigUp M.up e₀) (M.zigComp e₀) (M.zigRank e₀) W))
      else 0) =
    ∑ x ∈ antidiagonal m,
      ReducedSpace.connectedSum (M.comp e₀)
        (∑ z : Fin x.1 → Fin 3 × Fin 3,
          if ∀ j, (z j).1 < (z j).2 then
            (((wordSign ![M.up e₀, !M.up e₀, M.up e₀] z : ℤ) : R) * γ (List.ofFn z)) •
              ReducedSpace.of R (Invariance.wordDiagram ![M.up e₀, !M.up e₀, M.up e₀] z)
          else 0)
        (∑ w : Fin x.2 → Fin M.c × Fin M.c,
          if ∀ j, (w j).1 < (w j).2 then
            (((wordSign M.up w : ℤ) : R) *
              ∑ k ∈ range (x.2 + 1), α ((List.ofFn w).take k) * β ((List.ofFn w).drop k)) •
              ReducedSpace.of R (wordDiagram M.up M.comp M.rank w)
          else 0) := by
  -- the connected sum is bilinear
  have hbil : ∀ (a b : R) (x : ReducedSpace R 1) (y : ReducedSpace R k),
      ReducedSpace.connectedSum (M.comp e₀) (a • x) (b • y) =
        (a * b) • ReducedSpace.connectedSum (M.comp e₀) x y := by
    intro a b x y
    rw [map_smul (ReducedSpace.connectedSum (M.comp e₀)) a x, LinearMap.smul_apply, map_smul,
      smul_smul]
  -- the term of a triple of words on the link picture without the zigzag and on the closed
  -- zigzag
  obtain ⟨T', hT'⟩ : ∃ T' : List (Fin M.c × Fin M.c) → List (Fin 3 × Fin 3) →
      List (Fin M.c × Fin M.c) → ReducedSpace R k, ∀ u z v, T' u z v =
        (α u * γ z * β v) •
          ReducedSpace.connectedSum (M.comp e₀)
            (Invariance.wordClass R ![M.up e₀, !M.up e₀, M.up e₀] z)
            (wordClass R M.up M.comp M.rank (u ++ v)) :=
    ⟨_, fun _ _ _ => rfl⟩
  -- the term of a triple of words on the link picture with the zigzag
  obtain ⟨T, hT⟩ : ∃ T : List (Fin (M.c + 2) × Fin (M.c + 2)) →
      List (Fin (M.c + 2) × Fin (M.c + 2)) → List (Fin (M.c + 2) × Fin (M.c + 2)) →
      ReducedSpace R k, ∀ u z v, T u z v =
        if (∀ q ∈ u, q.1 < q.2 ∧ IsEndChord e₀ (M.up e₀) q) ∧
            (∀ q ∈ z, q.1 < q.2 ∧ InZig e₀ q.1 ∧ InZig e₀ q.2) ∧
            (∀ q ∈ v, q.1 < q.2 ∧ IsEndChord e₀ (!M.up e₀) q) then
          T' (u.map (Prod.map (zigCollapse e₀) (zigCollapse e₀)))
            (z.map (Prod.map (zigPlace e₀) (zigPlace e₀)))
            (v.map (Prod.map (zigCollapse e₀) (zigCollapse e₀)))
        else 0 :=
    ⟨_, fun _ _ _ => rfl⟩
  have hbelow : ∀ q : Fin (M.c + 2) × Fin (M.c + 2),
      (∀ x, (x = q.1 ∨ x = q.2) → InZig e₀ x →
        (x : ℕ) = if M.up e₀ then (e₀ : ℕ) else e₀ + 2) ↔ IsEndChord e₀ (!M.up e₀) q := by
    intro q
    unfold IsEndChord
    cases M.up e₀ <;> exact Iff.rfl
  -- a word with the zigzag, cut into three parts
  have hpt : ∀ u z v : List (Fin (M.c + 2) × Fin (M.c + 2)),
      (∀ q ∈ u ++ z ++ v, q.1 < q.2) →
      (if IsAboveWord M.up e₀ u ∧ IsZigWord e₀ z ∧ IsBelowWord M.up e₀ v then
          α (u.map (Prod.map (zigCollapse e₀) (zigCollapse e₀))) *
            γ (z.map (Prod.map (zigPlace e₀) (zigPlace e₀))) *
            β (v.map (Prod.map (zigCollapse e₀) (zigCollapse e₀)))
        else 0) • wordClass R (zigUp M.up e₀) (M.zigComp e₀) (M.zigRank e₀) (u ++ z ++ v) =
        T u z v := by
    intro u z v hl
    have hlu : ∀ q ∈ u, q.1 < q.2 := fun q hq =>
      hl q (List.mem_append_left _ (List.mem_append_left _ hq))
    have hlz : ∀ q ∈ z, q.1 < q.2 := fun q hq =>
      hl q (List.mem_append_left _ (List.mem_append_right _ hq))
    have hlv : ∀ q ∈ v, q.1 < q.2 := fun q hq => hl q (List.mem_append_right _ hq)
    by_cases hC : IsAboveWord M.up e₀ u ∧ IsZigWord e₀ z ∧ IsBelowWord M.up e₀ v
    · have hu : ∀ q ∈ u, q.1 < q.2 ∧ IsEndChord e₀ (M.up e₀) q := fun q hq =>
        ⟨hlu q hq, hC.1 q hq⟩
      have hz : ∀ q ∈ z, q.1 < q.2 ∧ InZig e₀ q.1 ∧ InZig e₀ q.2 := fun q hq =>
        ⟨hlz q hq, hC.2.1 q hq⟩
      have hv : ∀ q ∈ v, q.1 < q.2 ∧ IsEndChord e₀ (!M.up e₀) q := fun q hq =>
        ⟨hlv q hq, (hbelow q).1 (hC.2.2 q hq)⟩
      rw [if_pos hC, hT, if_pos ⟨hu, hz, hv⟩, hT', wordClass_zigzag hmem hnd e₀ u z v hu hz hv,
        List.map_append]
    · rw [if_neg hC, zero_smul, hT, if_neg]
      rintro ⟨hu, hz, hv⟩
      exact hC ⟨fun q hq => (hu q hq).2, fun q hq => (hz q hq).2,
        fun q hq => (hbelow q).2 (hv q hq).2⟩
  have hzero : ∀ u z v : List (Fin (M.c + 2) × Fin (M.c + 2)),
      ¬ (∀ q ∈ u ++ z ++ v, q.1 < q.2) → T u z v = 0 := by
    intro u z v hl
    rw [hT, if_neg]
    rintro ⟨hu, hz, hv⟩
    refine hl fun q hq => ?_
    rw [List.mem_append, List.mem_append] at hq
    rcases hq with (hq | hq) | hq
    · exact (hu q hq).1
    · exact (hz q hq).1
    · exact (hv q hq).1
  have hsplit : ∀ (L : List (Fin (M.c + 2) × Fin (M.c + 2))) (k k' : ℕ),
      L.take k ++ (L.drop k).take k' ++ (L.drop k).drop k' = L := by
    intro L k k'
    rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  -- the left side, word by word
  have hL : ∀ W : Fin m → Fin (M.c + 2) × Fin (M.c + 2),
      (if ∀ j, (W j).1 < (W j).2 then
        (∑ ik ∈ slabIndex m,
          if IsAboveWord M.up e₀ ((List.ofFn W).take ik.1) ∧
              IsZigWord e₀ (((List.ofFn W).drop ik.1).take (ik.2 - ik.1)) ∧
              IsBelowWord M.up e₀ ((List.ofFn W).drop ik.2) then
            α (((List.ofFn W).take ik.1).map (Prod.map (zigCollapse e₀) (zigCollapse e₀))) *
              γ ((((List.ofFn W).drop ik.1).take (ik.2 - ik.1)).map
                (Prod.map (zigPlace e₀) (zigPlace e₀))) *
              β (((List.ofFn W).drop ik.2).map (Prod.map (zigCollapse e₀) (zigCollapse e₀)))
          else 0) •
          (((wordSign (zigUp M.up e₀) W : ℤ) : R) •
            ReducedSpace.of R (wordDiagram (zigUp M.up e₀) (M.zigComp e₀) (M.zigRank e₀) W))
      else 0) =
      ∑ k ∈ range (m + 1), ∑ k' ∈ range (m - k + 1),
        T ((List.ofFn W).take k) (((List.ofFn W).drop k).take k')
          (((List.ofFn W).drop k).drop k') := by
    intro W
    by_cases hW : ∀ j, (W j).1 < (W j).2
    · have hW' : ∀ q ∈ List.ofFn W, q.1 < q.2 := List.forall_mem_ofFn_iff.2 hW
      rw [if_pos hW, sum_slabIndex m (List.ofFn W) (fun u z v =>
        if IsAboveWord M.up e₀ u ∧ IsZigWord e₀ z ∧ IsBelowWord M.up e₀ v then
          α (u.map (Prod.map (zigCollapse e₀) (zigCollapse e₀))) *
            γ (z.map (Prod.map (zigPlace e₀) (zigPlace e₀))) *
            β (v.map (Prod.map (zigCollapse e₀) (zigCollapse e₀)))
        else 0), Finset.sum_smul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun k' _ => ?_
      have h3 := hpt ((List.ofFn W).take k) (((List.ofFn W).drop k).take k')
        (((List.ofFn W).drop k).drop k') (by rw [hsplit]; exact hW')
      rw [hsplit, wordClass_ofFn] at h3
      exact h3
    · rw [if_neg hW]
      refine (Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun k' _ => ?_).symm
      refine hzero _ _ _ ?_
      rw [hsplit]
      exact fun h => hW (List.forall_mem_ofFn_iff.1 h)
  rw [Finset.sum_congr rfl fun W _ => hL W, sum_ofFn_sum_take_take_drop m T]
  -- the triples of words on the link picture without the zigzag and on the closed zigzag
  have hB : ∀ i j l : ℕ,
      (∑ U : Fin i → Fin (M.c + 2) × Fin (M.c + 2), ∑ Z : Fin j → Fin (M.c + 2) × Fin (M.c + 2),
        ∑ V : Fin l → Fin (M.c + 2) × Fin (M.c + 2),
          T (List.ofFn U) (List.ofFn Z) (List.ofFn V)) =
      ∑ U : Fin i → Fin M.c × Fin M.c, ∑ Z : Fin j → Fin 3 × Fin 3,
        ∑ V : Fin l → Fin M.c × Fin M.c,
        if (∀ q ∈ List.ofFn U, q.1 < q.2) ∧ (∀ q ∈ List.ofFn Z, q.1 < q.2) ∧
            (∀ q ∈ List.ofFn V, q.1 < q.2) then
          T' (List.ofFn U) (List.ofFn Z) (List.ofFn V)
        else 0 := by
    intro i j l
    refine Eq.trans (Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun Z _ =>
      Finset.sum_congr rfl fun V _ => ?_) ((sum_zigzag_triples M.up e₀ i j l T').trans
        (Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun Z _ =>
          Finset.sum_congr rfl fun V _ => by split_ifs <;> rfl))
    rw [hT]
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hB x.1 y.1 y.2,
    sum_antidiagonal_antidiagonal_comm m (fun i j l => ∑ U : Fin i → Fin M.c × Fin M.c,
      ∑ Z : Fin j → Fin 3 × Fin 3, ∑ V : Fin l → Fin M.c × Fin M.c,
        if (∀ q ∈ List.ofFn U, q.1 < q.2) ∧ (∀ q ∈ List.ofFn Z, q.1 < q.2) ∧
            (∀ q ∈ List.ofFn V, q.1 < q.2) then
          T' (List.ofFn U) (List.ofFn Z) (List.ofFn V)
        else 0)]
  refine Finset.sum_congr rfl fun x _ => ?_
  -- the right side: the words of the link picture without the zigzag, cut into two parts
  obtain ⟨g, hg⟩ : ∃ g : (Fin x.1 → Fin 3 × Fin 3) → List (Fin M.c × Fin M.c) →
      List (Fin M.c × Fin M.c) → ReducedSpace R k, ∀ z u v, g z u v =
        if (∀ q ∈ u, q.1 < q.2) ∧ (∀ q ∈ List.ofFn z, q.1 < q.2) ∧ (∀ q ∈ v, q.1 < q.2) then
          T' u (List.ofFn z) v
        else 0 :=
    ⟨_, fun _ _ _ => rfl⟩
  have hC : ∀ (z : Fin x.1 → Fin 3 × Fin 3) (w : Fin x.2 → Fin M.c × Fin M.c),
      ReducedSpace.connectedSum (M.comp e₀)
        (if ∀ j, (z j).1 < (z j).2 then
          (((wordSign ![M.up e₀, !M.up e₀, M.up e₀] z : ℤ) : R) * γ (List.ofFn z)) •
            ReducedSpace.of R (Invariance.wordDiagram ![M.up e₀, !M.up e₀, M.up e₀] z)
        else 0)
        (if ∀ j, (w j).1 < (w j).2 then
          (((wordSign M.up w : ℤ) : R) *
            ∑ k ∈ range (x.2 + 1), α ((List.ofFn w).take k) * β ((List.ofFn w).drop k)) •
            ReducedSpace.of R (wordDiagram M.up M.comp M.rank w)
        else 0) =
      ∑ k ∈ range (x.2 + 1), g z ((List.ofFn w).take k) ((List.ofFn w).drop k) := by
    intro z w
    by_cases hz : ∀ j, (z j).1 < (z j).2
    · have hz' : ∀ q ∈ List.ofFn z, q.1 < q.2 := List.forall_mem_ofFn_iff.2 hz
      by_cases hw : ∀ j, (w j).1 < (w j).2
      · have hw' : ∀ q ∈ List.ofFn w, q.1 < q.2 := List.forall_mem_ofFn_iff.2 hw
        have h1 : ∀ k ∈ range (x.2 + 1), g z ((List.ofFn w).take k) ((List.ofFn w).drop k) =
            (α ((List.ofFn w).take k) * γ (List.ofFn z) * β ((List.ofFn w).drop k)) •
              ReducedSpace.connectedSum (M.comp e₀)
                (((wordSign ![M.up e₀, !M.up e₀, M.up e₀] z : ℤ) : R) •
                  ReducedSpace.of R (Invariance.wordDiagram ![M.up e₀, !M.up e₀, M.up e₀] z))
                (((wordSign M.up w : ℤ) : R) •
                  ReducedSpace.of R (wordDiagram M.up M.comp M.rank w)) := by
          intro k _
          rw [hg, if_pos ⟨fun q hq => hw' q (List.mem_of_mem_take hq), hz',
            fun q hq => hw' q (List.mem_of_mem_drop hq)⟩, hT', List.take_append_drop,
            wordClass_ofFn, Invariance.wordClass_ofFn]
        rw [if_pos hz, if_pos hw, Finset.sum_congr rfl h1, ← Finset.sum_smul, hbil, hbil,
          smul_smul]
        congr 1
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring
      · rw [if_neg hw, map_zero]
        refine (Finset.sum_eq_zero fun k _ => ?_).symm
        rw [hg, if_neg]
        rintro ⟨h1, -, h2⟩
        have hw' : ∀ q ∈ List.ofFn w, q.1 < q.2 := by
          intro q hq
          rw [← List.take_append_drop k (List.ofFn w), List.mem_append] at hq
          exact hq.elim (h1 q) (h2 q)
        exact hw (List.forall_mem_ofFn_iff.1 hw')
    · rw [if_neg hz, map_zero, LinearMap.zero_apply]
      refine (Finset.sum_eq_zero fun k _ => ?_).symm
      rw [hg, if_neg]
      rintro ⟨-, h1, -⟩
      exact hz (List.forall_mem_ofFn_iff.1 h1)
  have hsum : ∀ (a : (Fin x.1 → Fin 3 × Fin 3) → ReducedSpace R 1)
      (b : (Fin x.2 → Fin M.c × Fin M.c) → ReducedSpace R k),
      ReducedSpace.connectedSum (M.comp e₀) (∑ z, a z) (∑ w, b w) =
        ∑ z, ∑ w, ReducedSpace.connectedSum (M.comp e₀) (a z) (b w) := by
    intro a b
    rw [map_sum (ReducedSpace.connectedSum (M.comp e₀)) a Finset.univ, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun z _ => map_sum _ _ _
  rw [hsum, Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => hC z w,
    Finset.sum_congr rfl fun z _ => sum_ofFn_sum_take_drop x.2 (g z), Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun Z _ =>
    Finset.sum_congr rfl fun V _ => ?_
  rw [hg]

end LinkInvariance

end Kontsevich

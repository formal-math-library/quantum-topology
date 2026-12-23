/-
Domains of a nice code and their corners.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.CodeSquare.Tile

/-!
# The least index and the corners of a tile

A non-zero non-negative domain between generators of a nice code has index at least one, so a
domain of index two splits only into two of index one.  The corners of a development are the
crossings in one generator only.

## Main statements

* `FloerTheory.BorderedUniqueness.CodeSquare.four_le_index`: the least index.
* `FloerTheory.BorderedUniqueness.CodeSquare.isSmallDomain_of_add`: a split into two parts.
* `FloerTheory.BorderedUniqueness.CodeSquare.Tile.corners`: the corners of a tile.
-/

namespace FloerTheory.BorderedUniqueness.CodeSquare

open Finset Function HeegaardFloer FloerAnalysis FloerAnalysis.CodeDarts

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} (hN : IsNiceClosedCode edge circ P) {x y z : Finset (Fin m)}

include hN in
/-- **A non-zero non-negative domain between generators has index at least one.** -/
theorem four_le_index (hx : IsGenerator circ x) (hy : IsGenerator circ y)
    {D : Fin m × ZMod 4 → ℤ} (hdom : HeegaardFloer.IsDomain edge P D x y)
    (hnn : ∀ d, 0 ≤ D d) (hne : D ≠ 0) : 4 ≤ index hN.dart x y D := by
  classical
  have hD := isNiceDomain hN.dart hN.nice hx hy hN.jump hdom hnn
  set M := codeMap hN.dart
  let C : Fin m × ZMod 4 → Prop := fun d => ¬ (d.1 ∈ x ↔ d.1 ∈ y)
  by_contra! hlt
  have hle : ∑ d with C d, D d ≤
      (∑ d : Fin m × ZMod 4 with d.1 ∈ x, D d) + ∑ d : Fin m × ZMod 4 with d.1 ∈ y, D d := by
    simp only [sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun d _ => ?_
    have := hnn d
    by_cases p : d.1 ∈ x <;> by_cases q : d.1 ∈ y <;> simp [C, p, q] <;> linarith
  obtain ⟨v, hv⟩ : ∃ v, C v := by
    by_contra hno
    refine hne (funext fun d => hN.admissible D (isDomain_empty_of_balanced hN.dart hdom.1 hdom.2.1
      fun k => ?_) hnn d)
    exact hD.balanced k (not_not.1 fun e => hno ⟨k, e⟩)
  have partner : ∀ w, C w → ∃ u, C u ∧ ¬ M.AtVertex w u := by
    intro w hw
    by_cases hwx : w.1 ∈ x
    · obtain ⟨k, hk⟩ := hD.snd_line w
      have hat := fun e => (atVertex_iff hN.dart w _).1 (hD.fst_unique w k hwx e)
      refine ⟨M.east^[k] w, fun e => ?_, fun e => ?_⟩
      · exact hw (iff_of_true hwx (hat (e.2 hk) ▸ hk))
      · exact hw (iff_of_true hwx ((atVertex_iff hN.dart w _).1 e ▸ hk))
    · have hwy : w.1 ∈ y := by simp only [C] at hw; tauto
      obtain ⟨k, hk⟩ := hD.fst_line w
      have hat := fun e => (atVertex_iff hN.dart w _).1 (hD.snd_unique w k hwy e)
      refine ⟨M.east^[k] w, fun e => ?_, fun e => hwx ?_⟩
      · exact hwx (hat (e.1 hk) ▸ hk)
      · exact (atVertex_iff hN.dart w _).1 e ▸ hk
  have two : ∀ w u, C w → C u → ¬ M.AtVertex w u →
      DartMap.vertexSum M D w + DartMap.vertexSum M D u ≤ ∑ d with C d, D d := by
    intro w u hw hu hwu
    have h := DartMap.vertexSum_add_le (M := M) (Q := C) hnn hD.corner_rot hw hu hwu
    have := le_trans (le_add_of_nonneg_right (sum_nonneg fun i _ => hnn i)) h
    convert this
    rfl
  have hidx : (∑ d with M.next (M.next d) = d, D d) +
      (∑ d : Fin m × ZMod 4 with d.1 ∈ x, D d) + (∑ d : Fin m × ZMod 4 with d.1 ∈ y, D d) < 4 := by
    simp only [index, DartMap.indexSum] at hlt
    convert hlt
    rfl
  have hbig : ∀ b, M.next (M.next b) = b → D b = 0 := by
    intro b hb
    by_contra hb0
    have hb1 : 0 < D b := lt_of_le_of_ne (hnn b) (Ne.symm hb0)
    have hbn : b ≠ M.next b := fun e => by
      have := congrArg M.colour e
      simp [DartMap.colour_next] at this
    have hsum : ∑ d ∈ ({b, M.next b} : Finset _), D d ≤ ∑ d with M.next (M.next d) = d, D d :=
      sum_le_sum_of_subset_of_nonneg (by simp [insert_subset_iff, hb])
        fun i _ _ => hnn i
    rw [sum_pair hbn, hD.faceConstant] at hsum
    obtain ⟨u, hu, hvu⟩ := partner v hv
    have := two v u hv hu hvu
    have := hD.one_le_vertexSum hv
    have := hD.one_le_vertexSum hu
    omega
  have hbig0 : 0 ≤ ∑ d with M.next (M.next d) = d, D d := sum_nonneg fun i _ => hnn i
  have htip : ∀ w, C w → M.IsTip D w ∨ M.IsTip D (M.rot w) ∨ M.IsTip D (M.rot (M.rot w)) ∨
      M.IsTip D (M.rot (M.rot (M.rot w))) := by
    intro w hw
    obtain ⟨u, hu, hwu⟩ := partner w hw
    have := two w u hw hu hwu
    have := hD.one_le_vertexSum hu
    have := hD.defect w hw
    have := hnn w
    have := hnn (M.rot w)
    have := hnn (M.rot (M.rot w))
    have := hnn (M.rot (M.rot (M.rot w)))
    simp only [DartMap.vertexSum] at *
    simp only [DartMap.IsTip, M.rot_four]
    omega
  have hS : DartMap.IsSquareDomain M C D :=
    ⟨hD.faceConstant, hnn, fun d hd => (hD.nice d fun hP => by
        rw [hD.zero_of_marked d hP] at hd; omega).resolve_right fun e => by
        rw [hbig d e] at hd; omega,
      hD.corner_rot, fun d hd => hD.balanced d (not_not.1 hd), htip⟩
  obtain ⟨k, hk, hkt⟩ : ∃ k, C k ∧ M.IsTip D k := by
    rcases htip v hv with e | e | e | e
    exacts [⟨_, hv, e⟩, ⟨_, (hS.mark_rot v).2 hv, e⟩, ⟨_, (hS.mark_rot_rot v).2 hv, e⟩,
      ⟨_, (hS.mark_rot_rot_rot v).2 hv, e⟩]
  obtain ⟨L, n, hR, -, ⟨cL, tL⟩, ⟨cT, tT⟩, ⟨cN, tN⟩⟩ := DartMap.exists_rectangle hS hk hkt
  have dcol : ∀ a b c e, M.pos k a b ≠ M.rot (M.pos k c e) ∧
      M.pos k a b ≠ M.rot (M.rot (M.rot (M.pos k c e))) := fun a b c e => by
    constructor <;> intro q <;> (have := congrArg M.colour q) <;>
      simp [DartMap.colour_rot, DartMap.colour_pos] at this
  have d13 : k ≠ M.rot (M.rot (M.pos k L n)) :=
    hR.pos_ne_rot_rot 0 L 0 n (Nat.zero_le _) le_rfl (Nat.zero_le _) le_rfl
  have d24 : M.rot (M.pos k L 0) ≠ M.rot (M.rot (M.rot (M.pos k 0 n))) := fun e =>
    hR.pos_ne_rot_rot L 0 0 n le_rfl (Nat.zero_le _) (Nat.zero_le _) le_rfl (M.rot.injective e)
  have d12 : k ≠ M.rot (M.pos k L 0) := (dcol 0 0 L 0).1
  have d14 : k ≠ M.rot (M.rot (M.rot (M.pos k 0 n))) := (dcol 0 0 0 n).2
  have d23 : M.rot (M.pos k L 0) ≠ M.rot (M.rot (M.pos k L n)) := fun e =>
    (dcol L 0 L n).1 (M.rot.injective e)
  have d34 : M.rot (M.rot (M.pos k L n)) ≠ M.rot (M.rot (M.rot (M.pos k 0 n))) := fun e =>
    (dcol L n 0 n).1 (M.rot.injective (M.rot.injective e))
  have hsub : ∑ d ∈ ({k, M.rot (M.pos k L 0), M.rot (M.rot (M.pos k L n)),
      M.rot (M.rot (M.rot (M.pos k 0 n)))} : Finset _), D d ≤ ∑ d with C d, D d :=
    sum_le_sum_of_subset_of_nonneg (fun d hd => by
      simp only [mem_insert, mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl
      exacts [mem_filter.2 ⟨mem_univ _, hk⟩, mem_filter.2 ⟨mem_univ _, (hS.mark_rot _).2 cL⟩,
        mem_filter.2 ⟨mem_univ _, (hS.mark_rot_rot _).2 cT⟩,
        mem_filter.2 ⟨mem_univ _, (hS.mark_rot_rot_rot _).2 cN⟩]) fun i _ _ => hnn i
  rw [sum_insert (by simp [d12, d13, d14]), sum_insert (by simp [d23, d24]), sum_pair d34,
    hkt.1, tL.1, tT.1, tN.1] at hsub
  omega

include hN in
/-- A split of a domain of index two into non-negative parts, none of them zero, is one into
domains of index one. -/
theorem isSmallDomain_of_add (hx : IsGenerator circ x) (hy : IsGenerator circ y)
    (hz : IsGenerator circ z) {A B : Fin m × ZMod 4 → ℤ}
    (hA : HeegaardFloer.IsDomain edge P A x y) (hB : HeegaardFloer.IsDomain edge P B y z)
    (hA0 : ∀ d, 0 ≤ A d) (hB0 : ∀ d, 0 ≤ B d) (hAne : A ≠ 0) (hBne : B ≠ 0)
    (h8 : index hN.dart x z (A + B) = 8) :
    IsSmallDomain hN.dart P x y A ∧ IsSmallDomain hN.dart P y z B := by
  have h := indexSum_add hN.dart hA hB
  have hA4 := four_le_index hN hx hy hA hA0 hAne
  have hB4 := four_le_index hN hy hz hB hB0 hBne
  simp only [index] at *
  exact ⟨⟨hA, hA0, by rw [index]; omega⟩, ⟨hB, hB0, by rw [index]; omega⟩⟩

/-- **The corners of a tile.**  From an end on a lower circle the origin and the opposite corner
are in the first generator only, the other two in the second only. -/
theorem Tile.corners {hc : IsDartCode edge circ} {A : Fin m × ZMod 4 → ℤ} {h : Fin m × ZMod 4}
    {L n μ : ℕ} (T : Tile hc A h L n μ) (hh : endColour h = false)
    (hA : HeegaardFloer.IsDomain edge P A x y) (p : Fin m) :
    (p ∈ x ∧ p ∉ y ↔ p = vert hc h 0 0 ∨ p = vert hc h L n) ∧
      (p ∈ y ∧ p ∉ x ↔ p = vert hc h L 0 ∨ p = vert hc h 0 n) := by
  have hL := T.width_pos
  have hn := T.height_pos
  have e : alternation (box (codeMap hc) h 0 L 0 n) p =
      (μ : ℤ) * ((if p ∈ y then 1 else 0) - (if p ∈ x then 1 else 0)) := by
    rw [← hA.2.2 p]
    simp only [alternation, T.box_eq]
    ring
  rw [alternation_box hc hh (Nat.zero_le L) (Nat.zero_le n)] at e
  have a1 : vert hc h 0 0 ≠ vert hc h L 0 := fun q => by
    rcases T.vert_eq 0 L 0 0 (Nat.zero_le L) le_rfl (Nat.zero_le n) (Nat.zero_le n) q with h | h <;>
      omega
  have a2 : vert hc h 0 0 ≠ vert hc h 0 n := fun q => by
    rcases T.vert_eq 0 0 0 n (Nat.zero_le L) (Nat.zero_le L) (Nat.zero_le n) le_rfl q with h | h <;>
      omega
  have a3 : vert hc h L n ≠ vert hc h L 0 := fun q => by
    rcases T.vert_eq L L n 0 le_rfl le_rfl le_rfl (Nat.zero_le n) q with h | h <;> omega
  have a4 : vert hc h L n ≠ vert hc h 0 n := fun q => by
    rcases T.vert_eq L 0 n n le_rfl (Nat.zero_le L) le_rfl le_rfl q with h | h <;> omega
  simp only [@eq_comm _ _ p] at e
  rcases T.times with rfl | rfl <;>
    by_cases p1 : p = vert hc h 0 0 <;> by_cases p2 : p = vert hc h L n <;>
    by_cases p3 : p = vert hc h L 0 <;> by_cases p4 : p = vert hc h 0 n <;>
    by_cases px : p ∈ x <;> by_cases py : p ∈ y <;>
    simp [p1, p2, p3, p4, px, py] at e ⊢ <;> simp_all

end FloerTheory.BorderedUniqueness.CodeSquare

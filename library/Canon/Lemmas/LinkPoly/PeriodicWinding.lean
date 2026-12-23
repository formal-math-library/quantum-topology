/-
The parity of the invariant circles of a periodic diagram.
-/
import Canon.Lemmas.LinkPoly.PeriodicBracket
import Canon.Lemmas.Diagram.CircleWinding
import Canon.Lemmas.Diagram.CircleCard
import Canon.Lemmas.StateCircles.TwoCycles

/-!
# Invariant circles of periodic diagrams

A cyclic covering is given by sheets: a label in `ZMod p` on the darts upstairs that the symmetry
raises by one and that changes along an arc by the signed number `u` of times that the arc crosses
a cut from the axis to infinity.  A circle of a state downstairs lifts to one invariant circle when
it crosses the cut once and to `p` circles when it crosses it zero times in all, so the invariant
circles are congruent modulo two to all crossings with the cut.

* `Diagram.PD.CyclicCover.odd_fixedCircles`: with an odd number of crossings with the cut every
  lifted state has an odd number of invariant circles.
-/

namespace Diagram

namespace PD

namespace CyclicCover

variable {D D' : PD} {p : ℕ} (C : CyclicCover D D' p)

/-- With an odd number of crossings with a cut from the axis to infinity, every lifted state has an
odd number of invariant circles; `sheet` numbers the lifts and `u` records the signed crossings of
the cut with the arcs, at most one in all with every circle of every state. -/
theorem odd_fixedCircles (hp : p ≠ 1) (sheet : D.Dart → ZMod p)
    (hdeck : ∀ d, sheet (C.deck d) = sheet d + 1) (hrot : ∀ d, sheet (D.rot d) = sheet d)
    {χ : D'.Dart → Bool} (h1 : ∀ d, χ (D'.rot (D'.edge d)) = χ d)
    (h2 : ∀ d, χ (D'.edge d) = !χ d) (u : D'.Dart → ℤ)
    (hsheet : ∀ d, sheet (D.edge d) = sheet d + (u (C.proj d) : ZMod p))
    (hle : ∀ (s : D'.State) (C' : D'.Circle s), |D'.crossingNumber χ u s C'| ≤ 1)
    (hodd : Odd ((∑ d, if χ d = true then u d else 0) + C.fixedLoops)) (s : D'.State) :
    Odd (C.fixedCircles s) := by
  classical
  let S := StateCircles.circleSetoid D.edge (D.smooth (s ∘ C.crossing))
  let S' := StateCircles.circleSetoid D'.edge (D'.smooth s)
  let Q : Equiv.Perm D.Dart := D.smoothPerm (s ∘ C.crossing) * D.edgePerm
  let P : Equiv.Perm D'.Dart := D'.smoothPerm s * D'.edgePerm
  have hproj : ∀ x, C.proj (Q x) = P (C.proj x) := fun x => by
    show C.proj (D.smooth _ (D.edge x)) = D'.smooth s (D'.edge (C.proj x))
    rw [C.proj_smooth, C.proj_edge]
  have hχP : ∀ d, χ (P d) = χ d := fun d => by
    show χ (D'.smooth s (D'.edge d)) = χ d
    rw [D'.checkerboard_smooth h1 h2, h2, Bool.not_not]
  have hQsheet : ∀ x, sheet (Q x) = sheet x + (u (C.proj x) : ZMod p) := fun x => by
    show sheet (D.smooth _ (D.edge x)) = _
    rw [← hsheet]
    rcases D.smooth_eq_rot_or (s ∘ C.crossing) (D.edge x) with h | h
    · rw [h, hrot]
    · rw [← hrot, h]
  have hinj : ∀ x y, C.proj x = C.proj y → sheet x = sheet y → x = y := by
    intro x y h hs
    obtain ⟨k, rfl⟩ := C.exists_iterate x y h
    have hk : ∀ j : ℕ, sheet (C.deck^[j] x) = sheet x + j := fun j => by
      induction j with
      | zero => simp
      | succ j ih => rw [Function.iterate_succ_apply', hdeck, ih]; push_cast; ring
    rw [hk, eq_comm, add_eq_left] at hs
    obtain ⟨j, rfl⟩ := (ZMod.natCast_eq_zero_iff k p).1 hs
    rw [Function.iterate_mul]
    exact (Function.iterate_fixed (C.deck_iterate x) j).symm
  have hiter : ∀ (k : ℕ) x, C.proj ((Q ^ k) x) = (P ^ k) (C.proj x) ∧
      sheet ((Q ^ k) x) = sheet x + ((∑ i ∈ Finset.range k, u ((P ^ i) (C.proj x)) : ℤ) : ZMod p) := by
    intro k x
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ']
      show C.proj (Q ((Q ^ k) x)) = P ((P ^ k) (C.proj x)) ∧ sheet (Q ((Q ^ k) x)) = _
      rw [hproj, hQsheet, ih.1, ih.2, Finset.sum_range_succ]
      exact ⟨rfl, by push_cast; ring⟩
  have hrel : ∀ x y, S x y ↔ Q.SameCycle x y ∨ Q.SameCycle (D.edge x) y := fun x y =>
    StateCircles.circleSetoid_iff_sameCycle (α := D.edgePerm) (τ := D.smoothPerm (s ∘ C.crossing))
      D.edge_edge (D.smooth_involutive _) x y
  have hrel' : ∀ x y, S' x y ↔ P.SameCycle x y ∨ P.SameCycle (D'.edge x) y := fun x y =>
    StateCircles.circleSetoid_iff_sameCycle (α := D'.edgePerm) (τ := D'.smoothPerm s)
      D'.edge_edge (D'.smooth_involutive _) x y
  have hsame : ∀ {a b}, P.SameCycle a b → χ b = χ a := by
    intro a b h
    obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ']; exact (hχP ((P ^ k) a)).trans ih
  let n : D'.Dart → ℤ := fun a => ∑ b, if S' a b ∧ χ b = true then u b else 0
  have hperiod : ∀ a, χ a = true →
      n a = ∑ i ∈ Finset.range (Function.minimalPeriod P a), u ((P ^ i) a) := by
    intro a ha
    show (∑ b, if S' a b ∧ χ b = true then u b else 0) = _
    rw [← Finset.sum_filter]
    have he : (Finset.univ.filter fun b => S' a b ∧ χ b = true) =
        (Finset.range (Function.minimalPeriod P a)).image fun i => (P ^ i) a := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hab, hb⟩
        rcases (hrel' a b).1 hab with h | h
        · obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
          have hper : Function.IsPeriodicPt P (orderOf P) a := by
            show (⇑P)^[orderOf P] a = a
            rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one, Equiv.Perm.one_apply]
          refine ⟨k % Function.minimalPeriod P a,
            Nat.mod_lt _ (hper.minimalPeriod_pos (orderOf_pos P)), ?_⟩
          rw [← Equiv.Perm.iterate_eq_pow, Function.iterate_mod_minimalPeriod_eq,
            Equiv.Perm.iterate_eq_pow]
        · rw [hsame h, h2, ha] at hb
          exact absurd hb (by decide)
      · rintro ⟨i, -, rfl⟩
        exact ⟨(hrel' _ _).2 (.inl ⟨i, by rw [zpow_natCast]⟩),
          (hsame ⟨i, by rw [zpow_natCast]⟩).trans ha⟩
    rw [he, Finset.sum_image]
    intro i hi j hj hij
    exact Function.iterate_injOn_Iio_minimalPeriod (Finset.mem_range.1 hi)
      (Finset.mem_range.1 hj) (by simpa [Equiv.Perm.iterate_eq_pow] using hij)
  have hbound : ∀ a, |n a| ≤ 1 := fun a => by
    refine (le_of_eq (congrArg abs ?_)).trans (hle s (D'.dartCircle s a))
    refine Finset.sum_congr rfl fun b _ => if_congr (and_congr_left fun _ => ?_) rfl rfl
    rw [D'.dartCircle_eq_iff_circleSetoid]
    exact ⟨fun h => S'.symm' h, fun h => S'.symm' h⟩
  have hfix : ∀ x, χ (C.proj x) = true → (S x (C.deck x) ↔ Odd (n (C.proj x))) := by
    intro x hx
    set m := Function.minimalPeriod P (C.proj x)
    have hm : (P ^ m) (C.proj x) = C.proj x := by
      rw [← Equiv.Perm.iterate_eq_pow]
      exact Function.isPeriodicPt_minimalPeriod _ _
    have hQm := hiter m x
    rw [hm, ← hperiod _ hx] at hQm
    have hcases : n (C.proj x) = 0 ∨ n (C.proj x) = 1 ∨ n (C.proj x) = -1 := by
      have := abs_le.1 (hbound (C.proj x))
      omega
    constructor
    · intro h
      rcases (hrel _ _).1 h with h | h
      · obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
        rcases hcases with h0 | h0 | h0
        · exfalso
          have hQmx : (Q ^ m) x = x := hinj _ _ hQm.1 (by rw [hQm.2, h0]; simp)
          have hkP : (P ^ k) (C.proj x) = C.proj x := by rw [← (hiter k x).1, hk, C.proj_deck]
          obtain ⟨j, rfl⟩ : m ∣ k := by
            rw [← Equiv.Perm.iterate_eq_pow] at hkP
            exact Function.IsPeriodicPt.minimalPeriod_dvd hkP
          rw [← Equiv.Perm.iterate_eq_pow, Function.iterate_mul,
            Function.iterate_fixed (show (⇑Q)^[m] x = x by rw [Equiv.Perm.iterate_eq_pow, hQmx]) j]
            at hk
          exact C.deck_ne hp x hk.symm
        · exact h0 ▸ odd_one
        · exact h0 ▸ odd_one.neg
      · exfalso
        obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
        have := hsame (a := D'.edge (C.proj x)) (b := C.proj x) ⟨k, by
          rw [zpow_natCast, ← C.proj_edge, ← (hiter k (D.edge x)).1, hk, C.proj_deck]⟩
        rw [h2, hx] at this
        exact absurd this (by decide)
    · intro h
      rcases hcases with h0 | h0 | h0
      · rw [h0] at h
        exact absurd h (by decide)
      · refine (hrel _ _).2 (.inl ⟨m, ?_⟩)
        rw [zpow_natCast]
        exact hinj _ _ (hQm.1.trans (C.proj_deck x).symm) (by rw [hQm.2, h0, hdeck]; simp)
      · refine S.symm' ((hrel _ _).2 (.inl ⟨m, ?_⟩))
        have hQm' := hiter m (C.deck x)
        rw [C.proj_deck, hm, ← hperiod _ hx] at hQm'
        rw [zpow_natCast]
        exact hinj _ _ hQm'.1 (by rw [hQm'.2, h0, hdeck]; simp)
  let N : Quotient S' → ℤ := Quotient.lift n fun a b hab =>
    Finset.sum_congr rfl fun c _ => if_congr (and_congr_left fun _ =>
      ⟨fun h => S'.trans' (S'.symm' hab) h, fun h => S'.trans' hab h⟩) rfl rfl
  have hcolour : ∀ q : Quotient S, ∃ x, ⟦x⟧ = q ∧ χ (C.proj x) = true := by
    intro q
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
    by_cases hx : χ (C.proj x) = true
    · exact ⟨x, rfl, hx⟩
    · exact ⟨D.edge x, Quotient.sound (S.symm' (.rel _ _ (.inl rfl))),
        by rw [C.proj_edge, h2]; simpa using hx⟩
  have hπS : ∀ a b, S a b → S' (C.proj a) (C.proj b) := fun a b h => by
    induction h with
    | rel a b h =>
      rcases h with rfl | rfl
      · exact .rel _ _ (.inl (C.proj_edge a))
      · exact .rel _ _ (.inr (C.proj_smooth s a))
    | refl a => exact S'.refl' _
    | symm a b _ ih => exact S'.symm' ih
    | trans a b c _ _ ih ih' => exact S'.trans' ih ih'
  have hdeckS : ∀ a b, S a b → S (C.deck a) (C.deck b) := fun a b h => by
    induction h with
    | rel a b h =>
      rcases h with rfl | rfl
      · exact .rel _ _ (.inl (C.deck_edge a))
      · exact .rel _ _ (.inr (C.deck_smooth s a))
    | refl a => exact S.refl' _
    | symm a b _ ih => exact S.symm' ih
    | trans a b c _ _ ih ih' => exact S.trans' ih ih'
  have hfixq : ∀ x, χ (C.proj x) = true →
      ((∃ d, (⟦d⟧ : Quotient S) = ⟦x⟧ ∧ (⟦C.deck d⟧ : Quotient S) = ⟦x⟧) ↔
        Odd (n (C.proj x))) := by
    intro x hx
    rw [← hfix x hx]
    constructor
    · rintro ⟨d, hd, hd'⟩
      exact S.trans' (S.symm' (Quotient.exact hd')) (hdeckS _ _ (Quotient.exact hd))
    · exact fun h => ⟨x, rfl, Quotient.sound (S.symm' h)⟩
  let f : {q : Quotient S // ∃ d, ⟦d⟧ = q ∧ ⟦C.deck d⟧ = q} → {q : Quotient S' // Odd (N q)} :=
    fun q => ⟨Quotient.map C.proj hπS q.1, by
      obtain ⟨x, hx, hχ⟩ := hcolour q.1
      rw [← hx]
      exact (hfixq x hχ).1 (hx ▸ q.2)⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨q, hq⟩ ⟨q', hq'⟩ h
      obtain ⟨x, rfl, hx⟩ := hcolour q
      obtain ⟨y, rfl, hy⟩ := hcolour q'
      have h' : S' (C.proj x) (C.proj y) := Quotient.exact (congrArg Subtype.val h)
      rcases (hrel' _ _).1 h' with hc | hc
      swap
      · have := hsame hc
        rw [h2, hx, hy] at this
        exact absurd this (by decide)
      obtain ⟨k, hk⟩ := hc.exists_nat_pow_eq
      obtain ⟨j, hj⟩ := C.exists_iterate ((Q ^ k) x) y ((hiter k x).1.trans hk)
      have hxx : S x ((Q ^ k) x) := (hrel _ _).2 (.inl ⟨k, by rw [zpow_natCast]⟩)
      have hstep : ∀ j z, S x z → S x (C.deck^[j] z) := fun j => by
        induction j with
        | zero => exact fun z hz => hz
        | succ j ih =>
          intro z hz
          refine ih (C.deck z) (S.trans' ((hfix x hx).2 ?_) (hdeckS _ _ hz))
          exact (hfixq x hx).1 hq
      exact Subtype.ext (Quotient.sound (hj ▸ hstep j _ hxx))
    · rintro ⟨q, hq⟩
      obtain ⟨a, rfl⟩ := Quotient.mk_surjective q
      obtain ⟨x₀, rfl⟩ := C.proj_surjective a
      obtain ⟨x, hxq, hx⟩ := hcolour ⟦x₀⟧
      have hS' : S' (C.proj x) (C.proj x₀) := hπS _ _ (Quotient.exact hxq)
      exact ⟨⟨⟦x⟧, (hfixq x hx).2 (by
        rw [show n (C.proj x) = N ⟦C.proj x₀⟧ from congrArg N (Quotient.sound hS')]
        exact hq)⟩, Subtype.ext (Quotient.sound hS')⟩
  have := Fintype.ofFinite (Quotient S')
  rw [fixedCircles, Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  have htot : (∑ d, if χ d = true then u d else 0) = ∑ q : Quotient S', N q := by
    rw [← Finset.sum_fiberwise (g := Quotient.mk S')]
    refine Finset.sum_congr rfl fun q _ => ?_
    obtain ⟨a, rfl⟩ := Quotient.mk_surjective q
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← ite_and]
    exact if_congr (and_congr_left fun _ =>
      ⟨fun h => S'.symm' (Quotient.exact h), fun h => Quotient.sound (S'.symm' h)⟩) rfl rfl
  have key : ((Finset.univ.filter fun q : Quotient S' => Odd (N q)).card : ZMod 2) =
      ∑ q : Quotient S', (N q : ZMod 2) := by
    rw [Finset.natCast_card_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    rcases Int.even_or_odd (N q) with ⟨j, hj⟩ | ⟨j, hj⟩
    · rw [if_neg (by rw [hj, Int.not_odd_iff_even]; exact ⟨j, rfl⟩), hj]
      push_cast
      exact (CharTwo.add_self_eq_zero _).symm
    · rw [if_pos ⟨j, hj⟩, hj]
      push_cast
      rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]
  rw [htot] at hodd
  rw [← ZMod.natCast_eq_one_iff_odd]
  have h := (ZMod.intCast_eq_one_iff_odd).2 hodd
  push_cast at h ⊢
  rwa [key]

end CyclicCover

end PD

end Diagram

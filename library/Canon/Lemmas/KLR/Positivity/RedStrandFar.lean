import Canon.Lemmas.KLR.Positivity.RedStrandRelations

/-!
# Distant crossings when red strands are read as strands with labels

The values of two crossings at disjoint pairs of positions commute
(`KLR.StendhalAlgebra.imageCross_far`).
-/

universe u v

open Finset

namespace KLR

open KLRAlgebra (Seq lo hi)

namespace StendhalTriple

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

/-- Two given black strands in neighbouring positions have no red strand between them. -/
theorem adjacent_of_pos_eq (s : StendhalTriple lam ν) {c : Fin (Multiset.card ν - 1)}
    {p : Fin (Multiset.card (allLabels l ν) - 1)} (h1 : lo p = s.strandPos (Sum.inl (lo c)))
    (h2 : hi p = s.strandPos (Sum.inl (hi c))) : s.Adjacent c := by
  obtain ⟨c', hc, -, h⟩ := s.adjacent_of_pos h1 h2
  obtain rfl : c = c' := Fin.ext (by simpa using congrArg Fin.val hc)
  exact h

end StendhalTriple

namespace StendhalAlgebra

open StendhalTriple (allLabels)

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  (lam : Fin l → I → ℕ) {ν : Multiset I} {a b : Fin (Multiset.card (allLabels l ν) - 1)}

/-- Two distant pairs of positions are disjoint. -/
theorem pos_ne (hab : a.1 + 1 < b.1 ∨ b.1 + 1 < a.1) :
    lo a ≠ lo b ∧ lo a ≠ hi b ∧ hi a ≠ lo b ∧ hi a ≠ hi b := by
  simp only [ne_eq, Fin.ext_iff, KLRAlgebra.lo_val, KLRAlgebra.hi_val]
  omega

/-- Exchanges at distant pairs of positions commute on the sequences of labels. -/
theorem swap_comm_of_far (hab : a.1 + 1 < b.1 ∨ b.1 + 1 < a.1) (i : Seq (allLabels l ν)) :
    (i.swap b).swap a = (i.swap a).swap b := by
  rcases hab with h | h
  · exact KLRAlgebra.Seq.swap_swap_far h i
  · exact (KLRAlgebra.Seq.swap_swap_far h i).symm

/-- An exchange of labels does not change those of a distant pair of positions. -/
theorem swap_apply_far (hab : a.1 + 1 < b.1 ∨ b.1 + 1 < a.1) (i : Seq (allLabels l ν)) :
    i.swap b (lo a) = i (lo a) ∧ i.swap b (hi a) = i (hi a) :=
  ⟨KLRAlgebra.Seq.swap_apply_of_ne i (pos_ne hab).1 (pos_ne hab).2.1,
    KLRAlgebra.Seq.swap_apply_of_ne i (pos_ne hab).2.2.1 (pos_ne hab).2.2.2⟩

variable {s : StendhalTriple lam ν} {c d : Fin (Multiset.card ν - 1)} {m m' : Fin l}
  {t t' : StendhalTriple lam ν}

/-- Two distant crossings of black strands. -/
theorem far_black_black (hab : a.1 + 1 < b.1 ∨ b.1 + 1 < a.1) (hc : s.Adjacent c)
    (a1 : lo a = s.strandPos (Sum.inl (lo c))) (a2 : hi a = s.strandPos (Sum.inl (hi c)))
    (hd : s.Adjacent d) (b1 : lo b = s.strandPos (Sum.inl (lo d)))
    (b2 : hi b = s.strandPos (Sum.inl (hi d))) :
    imageCross Q lam a (s.withRedStrands.swap b) * imageCross Q lam b s.withRedStrands =
      imageCross Q lam b (s.withRedStrands.swap a) * imageCross Q lam a s.withRedStrands := by
  rw [← s.withRedStrands_swap b1 b2, ← s.withRedStrands_swap a1 a2, imageCross_black hd b1 b2,
    imageCross_black hc a1 a2, imageCross_black (s := s.swap d) hc a1 a2,
    imageCross_black (s := s.swap c) hd b1 b2]
  obtain ⟨n1, n2, n3, -⟩ := pos_ne hab
  exact cross_mul_cross_far Q lam s hc hd (fun e => n1 (by rw [a1, b1, e]))
    (fun e => n3 (by rw [a2, b1, e])) (fun e => n2 (by rw [a1, b2, e]))

/-- A crossing of black strands and a distant step towards the left. -/
theorem far_black_up (hab : a.1 + 1 < b.1 ∨ b.1 + 1 < a.1) (hc : s.Adjacent c)
    (a1 : lo a = s.strandPos (Sum.inl (lo c))) (a2 : hi a = s.strandPos (Sum.inl (hi c)))
    (h : s.Step m t) (hb : lo b = s.strandPos (Sum.inr m)) :
    imageCross Q lam a (s.withRedStrands.swap b) * imageCross Q lam b s.withRedStrands =
      imageCross Q lam b (s.withRedStrands.swap a) * imageCross Q lam a s.withRedStrands := by
  obtain ⟨n1, n2, n3, n4⟩ := pos_ne hab
  have t1 : lo a = t.strandPos (Sum.inl (lo c)) := by
    rw [h.strandPos_of_ne hb (a1 ▸ n1) (a1 ▸ n2), a1]
  have t2 : hi a = t.strandPos (Sum.inl (hi c)) := by
    rw [h.strandPos_of_ne hb (a2 ▸ n3) (a2 ▸ n4), a2]
  rw [← h.withRedStrands_eq hb, ← s.withRedStrands_swap a1 a2, imageCross_up h hb,
    imageCross_up (h.swap c) hb, imageCross_black hc a1 a2,
    imageCross_black (t.adjacent_of_pos_eq t1 t2) t1 t2]
  exact cross_mul_up Q lam c h hc _

/-- A crossing of black strands and a distant step towards the right. -/
theorem far_black_down (hab : a.1 + 1 < b.1 ∨ b.1 + 1 < a.1) (hc : t.Adjacent c)
    (a1 : lo a = t.strandPos (Sum.inl (lo c))) (a2 : hi a = t.strandPos (Sum.inl (hi c)))
    (h : s.Step m t) (hb : lo b = s.strandPos (Sum.inr m)) :
    imageCross Q lam a (t.withRedStrands.swap b) * imageCross Q lam b t.withRedStrands =
      imageCross Q lam b (t.withRedStrands.swap a) * imageCross Q lam a t.withRedStrands := by
  obtain ⟨n1, n2, n3, n4⟩ := pos_ne hab
  have s1 : lo a = s.strandPos (Sum.inl (lo c)) := by
    have he := congrArg (Equiv.swap (lo b) (hi b)) (h.strandPos_eq hb (Sum.inl (lo c)))
    rwa [Equiv.swap_apply_self, ← a1, Equiv.swap_apply_of_ne_of_ne n1 n2] at he
  have s2 : hi a = s.strandPos (Sum.inl (hi c)) := by
    have he := congrArg (Equiv.swap (lo b) (hi b)) (h.strandPos_eq hb (Sum.inl (hi c)))
    rwa [Equiv.swap_apply_self, ← a2, Equiv.swap_apply_of_ne_of_ne n3 n4] at he
  rw [← h.withRedStrands_eq' hb, ← t.withRedStrands_swap a1 a2, imageCross_down h hb,
    imageCross_down (h.swap c) hb, imageCross_black hc a1 a2,
    imageCross_black (s.adjacent_of_pos_eq s1 s2) s1 s2]
  exact cross_mul_down Q lam c h _ hc

/-- Two distant steps towards the left. -/
theorem far_up_up (hab : a.1 + 1 < b.1 ∨ b.1 + 1 < a.1) (ha' : s.Step m t')
    (ha : lo a = s.strandPos (Sum.inr m)) (hb' : s.Step m' t)
    (hb : lo b = s.strandPos (Sum.inr m')) :
    imageCross Q lam a (s.withRedStrands.swap b) * imageCross Q lam b s.withRedStrands =
      imageCross Q lam b (s.withRedStrands.swap a) * imageCross Q lam a s.withRedStrands := by
  obtain ⟨n1, n2, n3, n4⟩ := pos_ne hab
  have ta : lo a = t.strandPos (Sum.inr m) := by
    rw [hb'.strandPos_of_ne hb (ha ▸ n1) (ha ▸ n2), ha]
  have ta' : hi a = t.strandPos (Sum.inl ha'.strand) := by
    rw [hb'.strandPos_of_ne hb (ha'.hi_eq ha ▸ n3) (ha'.hi_eq ha ▸ n4), ha'.hi_eq ha]
  have tb : lo b = t'.strandPos (Sum.inr m') := by
    rw [ha'.strandPos_of_ne ha (hb ▸ n1.symm) (hb ▸ n3.symm), hb]
  have tb' : hi b = t'.strandPos (Sum.inl hb'.strand) := by
    rw [ha'.strandPos_of_ne ha (hb'.hi_eq hb ▸ n2.symm) (hb'.hi_eq hb ▸ n4.symm), hb'.hi_eq hb]
  obtain ⟨u, hu, -⟩ := t.exists_step_of_strandPos ta ta'
  obtain ⟨u', hu', -⟩ := t'.exists_step_of_strandPos tb tb'
  obtain rfl : u = u' := StendhalTriple.withRedStrands_injective (by
    rw [hu.withRedStrands_eq ta, hu'.withRedStrands_eq tb, hb'.withRedStrands_eq hb,
      ha'.withRedStrands_eq ha, swap_comm_of_far hab])
  rw [← hb'.withRedStrands_eq hb, ← ha'.withRedStrands_eq ha, imageCross_up hb' hb,
    imageCross_up ha' ha, imageCross_up hu ta, imageCross_up hu' tb]
  exact up_mul_up_comm Q lam hb' hu ha' hu' fun e => n1 (by rw [ha, hb, e])

/-- Two distant steps towards the right. -/
theorem far_down_down (hab : a.1 + 1 < b.1 ∨ b.1 + 1 < a.1) {r r' : StendhalTriple lam ν}
    (ha' : r'.Step m s) (ha : lo a = r'.strandPos (Sum.inr m)) (hb' : r.Step m' s)
    (hb : lo b = r.strandPos (Sum.inr m')) :
    imageCross Q lam a (s.withRedStrands.swap b) * imageCross Q lam b s.withRedStrands =
      imageCross Q lam b (s.withRedStrands.swap a) * imageCross Q lam a s.withRedStrands := by
  obtain ⟨n1, n2, n3, n4⟩ := pos_ne hab
  have key : ∀ x, r.strandPos x = Equiv.swap (lo b) (hi b) (s.strandPos x) := fun x => by
    rw [hb'.strandPos_eq hb, Equiv.swap_apply_self]
  have key' : ∀ x, r'.strandPos x = Equiv.swap (lo a) (hi a) (s.strandPos x) := fun x => by
    rw [ha'.strandPos_eq ha, Equiv.swap_apply_self]
  have ra : hi a = r.strandPos (Sum.inr m) := by
    rw [key, ← ha'.hi_eq_red ha, Equiv.swap_apply_of_ne_of_ne n3 n4]
  have ra' : lo a = r.strandPos (Sum.inl ha'.strand) := by
    rw [key, ← ha'.lo_eq ha, Equiv.swap_apply_of_ne_of_ne n1 n2]
  have rb : hi b = r'.strandPos (Sum.inr m') := by
    rw [key', ← hb'.hi_eq_red hb, Equiv.swap_apply_of_ne_of_ne n2.symm n4.symm]
  have rb' : lo b = r'.strandPos (Sum.inl hb'.strand) := by
    rw [key', ← hb'.lo_eq hb, Equiv.swap_apply_of_ne_of_ne n1.symm n3.symm]
  obtain ⟨u, hu, -⟩ := r.exists_step_left_of_pos ra' ra
  obtain ⟨u', hu', -⟩ := r'.exists_step_left_of_pos rb' rb
  have hua := hu.lo_eq_of_hi ra
  have hub := hu'.lo_eq_of_hi rb
  obtain rfl : u = u' := StendhalTriple.withRedStrands_injective (by
    rw [hu.withRedStrands_eq' hua, hu'.withRedStrands_eq' hub, hb'.withRedStrands_eq' hb,
      ha'.withRedStrands_eq' ha, swap_comm_of_far hab])
  rw [← hb'.withRedStrands_eq' hb, ← ha'.withRedStrands_eq' ha, imageCross_down hb' hb,
    imageCross_down ha' ha, imageCross_down hu hua, imageCross_down hu' hub]
  exact down_mul_down_comm Q lam hu hb' hu' ha' fun e =>
    n4 (by rw [ha'.hi_eq_red ha, hb'.hi_eq_red hb, e])

/-- A step towards the right and a distant step towards the left. -/
theorem far_down_up (hab : a.1 + 1 < b.1 ∨ b.1 + 1 < a.1) {r : StendhalTriple lam ν}
    (ha' : r.Step m s) (ha : lo a = r.strandPos (Sum.inr m)) (hb' : s.Step m' t)
    (hb : lo b = s.strandPos (Sum.inr m')) :
    imageCross Q lam a (s.withRedStrands.swap b) * imageCross Q lam b s.withRedStrands =
      imageCross Q lam b (s.withRedStrands.swap a) * imageCross Q lam a s.withRedStrands := by
  obtain ⟨n1, n2, n3, n4⟩ := pos_ne hab
  have key : ∀ x, r.strandPos x = Equiv.swap (lo a) (hi a) (s.strandPos x) := fun x => by
    rw [ha'.strandPos_eq ha, Equiv.swap_apply_self]
  have ta : hi a = t.strandPos (Sum.inr m) := by
    rw [hb'.strandPos_of_ne hb (ha'.hi_eq_red ha ▸ n3) (ha'.hi_eq_red ha ▸ n4),
      ha'.hi_eq_red ha]
  have ta' : lo a = t.strandPos (Sum.inl ha'.strand) := by
    rw [hb'.strandPos_of_ne hb (ha'.lo_eq ha ▸ n1) (ha'.lo_eq ha ▸ n2), ha'.lo_eq ha]
  have rb : lo b = r.strandPos (Sum.inr m') := by
    rw [key, ← hb, Equiv.swap_apply_of_ne_of_ne n1.symm n3.symm]
  have rb' : hi b = r.strandPos (Sum.inl hb'.strand) := by
    rw [key, ← hb'.hi_eq hb, Equiv.swap_apply_of_ne_of_ne n2.symm n4.symm]
  obtain ⟨u, hu, -⟩ := t.exists_step_left_of_pos ta' ta
  obtain ⟨v, hv, -⟩ := r.exists_step_of_strandPos rb rb'
  have hua := hu.lo_eq_of_hi ta
  obtain rfl : u = v := StendhalTriple.withRedStrands_injective (by
    rw [hu.withRedStrands_eq' hua, hv.withRedStrands_eq rb, hb'.withRedStrands_eq hb,
      ha'.withRedStrands_eq' ha, swap_comm_of_far hab])
  rw [← hb'.withRedStrands_eq hb, ← ha'.withRedStrands_eq' ha, imageCross_up hb' hb,
    imageCross_down ha' ha, imageCross_down hu hua, imageCross_up hv rb]
  exact down_mul_up_comm Q lam hb' hu ha' hv fun e =>
    n3 (by rw [hb, ha'.hi_eq_red ha, e])

/-- Crossings at disjoint pairs of positions commute. -/
theorem imageCross_far (hab : a.1 + 1 < b.1 ∨ b.1 + 1 < a.1) (i : Seq (allLabels l ν)) :
    imageCross Q lam a (i.swap b) * imageCross Q lam b i =
      imageCross Q lam b (i.swap a) * imageCross Q lam a i := by
  by_cases hi' : ∃ s : StendhalTriple lam ν, s.withRedStrands = i
  · obtain ⟨s, rfl⟩ := hi'
    have la := swap_apply_far hab s.withRedStrands
    have lb := swap_apply_far hab.symm s.withRedStrands
    rcases s.pos_cases a with ⟨c, hc, a1, a2⟩ | ⟨m, t', ha', ha⟩ | ⟨m, r', ha', ha⟩ |
      ⟨m, m', a1, a2⟩
    · rcases s.pos_cases b with ⟨d, hd, b1, b2⟩ | ⟨m, t, h, hb⟩ | ⟨m, r, h, hb⟩ |
        ⟨m, m', b1, b2⟩
      · exact far_black_black Q lam hab hc a1 a2 hd b1 b2
      · exact far_black_up Q lam hab hc a1 a2 h hb
      · exact far_black_down Q lam hab hc a1 a2 h hb
      · rw [imageCross_red Q lam b1 b2, mul_zero,
          imageCross_red Q lam (lb.1.trans b1) (lb.2.trans b2), zero_mul]
    · rcases s.pos_cases b with ⟨d, hd, b1, b2⟩ | ⟨m₁, t, h, hb⟩ | ⟨m₁, r, h, hb⟩ |
        ⟨m₁, m', b1, b2⟩
      · exact (far_black_up Q lam hab.symm hd b1 b2 ha' ha).symm
      · exact far_up_up Q lam hab ha' ha h hb
      · exact (far_down_up Q lam hab.symm h hb ha' ha).symm
      · rw [imageCross_red Q lam b1 b2, mul_zero,
          imageCross_red Q lam (lb.1.trans b1) (lb.2.trans b2), zero_mul]
    · rcases s.pos_cases b with ⟨d, hd, b1, b2⟩ | ⟨m₁, t, h, hb⟩ | ⟨m₁, r, h, hb⟩ |
        ⟨m₁, m', b1, b2⟩
      · exact (far_black_down Q lam hab.symm hd b1 b2 ha' ha).symm
      · exact far_down_up Q lam hab ha' ha h hb
      · exact far_down_down Q lam hab ha' ha h hb
      · rw [imageCross_red Q lam b1 b2, mul_zero,
          imageCross_red Q lam (lb.1.trans b1) (lb.2.trans b2), zero_mul]
    · rw [imageCross_red Q lam a1 a2, mul_zero,
        imageCross_red Q lam (la.1.trans a1) (la.2.trans a2), zero_mul]
  · rw [imageCross_eq_zero Q lam _ hi', imageCross_eq_zero Q lam _ hi', mul_zero, mul_zero]

end StendhalAlgebra

end KLR

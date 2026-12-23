import Canon.Lemmas.KLR.Positivity.RedStrandFar

/-!
# The braid relations when red strands are read as strands with labels

On three neighbouring positions the values of the crossings satisfy the braid relations of the
Khovanov–Lauda–Rouquier algebra: with one red strand they are the relations of Stendhal diagrams
between black strands and a red strand, with two or three red strands both sides are `0`
(`KLR.StendhalAlgebra.imageCross_braid`, `IsRedStrandDatum.imageCross_braid_of_eq`).
-/

universe u v

open Finset

namespace KLR

open KLRAlgebra (Seq lo hi evalTwo divDiff)

namespace StendhalAlgebra

open StendhalTriple (allLabels)

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  (lam : Fin l → I → ℕ) {ν : Multiset I} {a b : Fin (Multiset.card (allLabels l ν) - 1)}

/-- The left side of a braid relation. -/
noncomputable abbrev braidLeft (a b : Fin (Multiset.card (allLabels l ν) - 1))
    (i : Seq (allLabels l ν)) : StendhalAlgebra Q lam ν :=
  imageCross Q lam a ((i.swap a).swap b) * imageCross Q lam b (i.swap a) * imageCross Q lam a i

/-- The right side of a braid relation. -/
noncomputable abbrev braidRight (a b : Fin (Multiset.card (allLabels l ν) - 1))
    (i : Seq (allLabels l ν)) : StendhalAlgebra Q lam ν :=
  imageCross Q lam b ((i.swap b).swap a) * imageCross Q lam a (i.swap b) * imageCross Q lam b i

/-- With two red strands among the three, both sides of a braid relation are `0`. -/
theorem braid_eq_zero_of_red (hab : b.1 = a.1 + 1) {i : Seq (allLabels l ν)} {m m' : Fin l}
    (h : i (lo a) = Sum.inr m ∧ i (hi a) = Sum.inr m' ∨
      i (lo a) = Sum.inr m ∧ i (hi b) = Sum.inr m' ∨
      i (hi a) = Sum.inr m ∧ i (hi b) = Sum.inr m') :
    braidLeft Q lam a b i = 0 ∧ braidRight Q lam a b i = 0 := by
  have hb : lo b = hi a := Fin.ext (by simp [hab])
  have h1 : hi b ≠ lo a := fun e => by
    have := congrArg Fin.val e
    simp only [KLRAlgebra.lo_val, KLRAlgebra.hi_val] at this
    omega
  have h2 : hi b ≠ hi a := fun e => by
    have := congrArg Fin.val e
    simp only [KLRAlgebra.hi_val] at this
    omega
  have p1 : i.swap a (lo b) = i (lo a) := by rw [hb, KLRAlgebra.Seq.swap_apply_hi]
  have p2 : i.swap a (hi b) = i (hi b) := KLRAlgebra.Seq.swap_apply_of_ne i h1 h2
  have q1 : i.swap b (lo a) = i (lo a) :=
    KLRAlgebra.Seq.swap_apply_of_ne i (hb ▸ KLRAlgebra.lo_ne_hi a) h1.symm
  have q2 : i.swap b (hi a) = i (hi b) := by rw [← hb, KLRAlgebra.Seq.swap_apply_lo]
  have p3 : (i.swap a).swap b (lo a) = i (hi a) := by
    rw [KLRAlgebra.Seq.swap_apply_of_ne _ (hb ▸ KLRAlgebra.lo_ne_hi a) h1.symm,
      KLRAlgebra.Seq.swap_apply_lo]
  have p4 : (i.swap a).swap b (hi a) = i (hi b) := by
    rw [← hb, KLRAlgebra.Seq.swap_apply_lo, p2]
  have q3 : (i.swap b).swap a (lo b) = i (lo a) := by
    rw [hb, KLRAlgebra.Seq.swap_apply_hi, q1]
  have q4 : (i.swap b).swap a (hi b) = i (hi a) := by
    rw [KLRAlgebra.Seq.swap_apply_of_ne _ h1 h2, KLRAlgebra.Seq.swap_apply_hi, hb]
  unfold braidLeft braidRight
  rcases h with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩
  · rw [imageCross_red Q lam e e', mul_zero,
      imageCross_red Q lam (q3.trans e) (q4.trans e'), zero_mul, zero_mul]
    exact ⟨rfl, rfl⟩
  · rw [imageCross_red Q lam (p1.trans e) (p2.trans e'), mul_zero, zero_mul,
      imageCross_red Q lam (q1.trans e) (q2.trans e'), mul_zero, zero_mul]
    exact ⟨rfl, rfl⟩
  · rw [imageCross_red Q lam (p3.trans e) (p4.trans e'), zero_mul, zero_mul,
      imageCross_red Q lam (hb ▸ e) e', mul_zero]
    exact ⟨rfl, rfl⟩

variable {Q lam} {s : StendhalTriple lam ν}

/-- A red strand followed by two black strands. -/
theorem braid_red_black_black (hab : b.1 = a.1 + 1) {m : Fin l} {x y : Fin (Multiset.card ν)}
    (hm : lo a = s.strandPos (Sum.inr m)) (hx : hi a = s.strandPos (Sum.inl x))
    (hy : hi b = s.strandPos (Sum.inl y)) :
    braidLeft Q lam a b s.withRedStrands = braidRight Q lam a b s.withRedStrands := by
  have hb : lo b = hi a := Fin.ext (by simp [hab])
  obtain ⟨c, rfl, rfl, hs⟩ := s.adjacent_of_pos (hb.trans hx) hy
  obtain ⟨t, h1, hk⟩ := s.exists_step_of_strandPos hm hx
  have n1 : s.strandPos (Sum.inl (hi c)) ≠ lo a := by
    rw [← hy, ne_eq, Fin.ext_iff, KLRAlgebra.hi_val, KLRAlgebra.lo_val]
    omega
  have n2 : s.strandPos (Sum.inl (hi c)) ≠ hi a := by
    rw [← hy, ne_eq, Fin.ext_iff, KLRAlgebra.hi_val, KLRAlgebra.hi_val]
    omega
  have t1 : lo b = t.strandPos (Sum.inr m) := hb.trans (h1.hi_eq_red hm)
  have t2 : hi b = t.strandPos (Sum.inl (hi c)) := by
    rw [h1.strandPos_of_ne hm n1 n2, hy]
  obtain ⟨u, h2, -⟩ := t.exists_step_of_strandPos t1 t2
  have u1 : lo a = u.strandPos (Sum.inl (lo c)) := by
    have h3 : lo a = t.strandPos (Sum.inl (lo c)) := hk ▸ h1.lo_eq hm
    rw [h2.strandPos_of_ne t1, ← h3]
    all_goals rw [← h3, ne_eq, Fin.ext_iff]
    all_goals simp only [KLRAlgebra.lo_val, KLRAlgebra.hi_val]
    all_goals omega
  have u2 : hi a = u.strandPos (Sum.inl (hi c)) := by
    have h3 := h2.lo_eq t1
    rw [hb] at h3
    have h4 : h2.strand = hi c := Fin.ext (by
      rw [h1.strand_succ h2, hk, KLRAlgebra.lo_val, KLRAlgebra.hi_val])
    rwa [h4] at h3
  unfold braidLeft braidRight
  rw [← h1.withRedStrands_eq hm, ← h2.withRedStrands_eq t1, imageCross_up h1 hm,
    imageCross_up h2 t1, imageCross_black (u.adjacent_of_pos_eq u1 u2) u1 u2,
    imageCross_black hs (hb.trans hx) hy, ← s.withRedStrands_swap (hb.trans hx) hy,
    imageCross_up (h1.swap c) hm, ← (h1.swap c).withRedStrands_eq hm,
    imageCross_up (h2.swap c) t1]
  exact (up_mul_up_mul_cross Q lam c h1 h2 hs _ hk).symm

/-- Two black strands followed by a red strand. -/
theorem braid_black_black_red (hab : b.1 = a.1 + 1) {m : Fin l} {x y : Fin (Multiset.card ν)}
    (hx : lo a = s.strandPos (Sum.inl x)) (hy : hi a = s.strandPos (Sum.inl y))
    (hm : hi b = s.strandPos (Sum.inr m)) :
    braidLeft Q lam a b s.withRedStrands = braidRight Q lam a b s.withRedStrands := by
  have hb : lo b = hi a := Fin.ext (by simp [hab])
  obtain ⟨c, rfl, rfl, hu⟩ := s.adjacent_of_pos hx hy
  obtain ⟨t, h2, hk⟩ := s.exists_step_left_of_pos (hb.trans hy) hm
  have hq := h2.lo_eq_of_hi hm
  have key : ∀ z, t.strandPos z = Equiv.swap (lo b) (hi b) (s.strandPos z) := fun z => by
    rw [h2.strandPos_eq hq, Equiv.swap_apply_self]
  have t1 : lo a = t.strandPos (Sum.inl (lo c)) := by
    rw [key, ← hx, Equiv.swap_apply_of_ne_of_ne]
    all_goals rw [ne_eq, Fin.ext_iff]
    all_goals simp only [KLRAlgebra.lo_val, KLRAlgebra.hi_val]
    all_goals omega
  have t2 : hi a = t.strandPos (Sum.inr m) := hb.symm.trans hq
  obtain ⟨r, h1, hk1⟩ := t.exists_step_left_of_pos t1 t2
  have hq1 := h1.lo_eq_of_hi t2
  have key1 : ∀ z, r.strandPos z = Equiv.swap (lo a) (hi a) (t.strandPos z) := fun z => by
    rw [h1.strandPos_eq hq1, Equiv.swap_apply_self]
  have r1 : lo b = r.strandPos (Sum.inl (lo c)) := by
    rw [key1, ← t1, Equiv.swap_apply_left, hb]
  have r2 : hi b = r.strandPos (Sum.inl (hi c)) := by
    rw [key1, key, ← hy, ← hb, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne]
    all_goals rw [ne_eq, Fin.ext_iff]
    all_goals simp only [KLRAlgebra.lo_val, KLRAlgebra.hi_val]
    all_goals omega
  have hr := r.adjacent_of_pos_eq r1 r2
  unfold braidLeft braidRight
  rw [← h2.withRedStrands_eq' hq, ← h1.withRedStrands_eq' hq1, imageCross_down h2 hq,
    imageCross_down h1 hq1, imageCross_black hr r1 r2, imageCross_black hu hx hy,
    ← s.withRedStrands_swap hx hy, imageCross_down (h2.swap c) hq,
    ← (h2.swap c).withRedStrands_eq' hq, imageCross_down (h1.swap c) hq1]
  exact down_mul_down_mul_cross Q lam c h1 h2 hr hu hk1

/-- Two black strands with a red strand between them. -/
theorem braid_black_red_black (hab : b.1 = a.1 + 1) {m : Fin l} {x y : Fin (Multiset.card ν)}
    (hx : lo a = s.strandPos (Sum.inl x)) (hm : hi a = s.strandPos (Sum.inr m))
    (hy : hi b = s.strandPos (Sum.inl y)) :
    (s.seq x ≠ s.seq y →
        braidLeft Q lam a b s.withRedStrands = braidRight Q lam a b s.withRedStrands) ∧
      (s.seq x = s.seq y →
        braidLeft Q lam a b s.withRedStrands = braidRight Q lam a b s.withRedStrands +
          ∑ j ∈ range (lam m (s.seq x)),
            idem Q lam s * dot Q lam x s ^ j * dot Q lam y s ^ (lam m (s.seq x) - 1 - j)) := by
  have hb : lo b = hi a := Fin.ext (by simp [hab])
  obtain ⟨r, h1, hk1⟩ := s.exists_step_left_of_pos hx hm
  obtain ⟨t, h2, hk2⟩ := s.exists_step_of_strandPos (hb.trans hm) hy
  have hq := h1.lo_eq_of_hi hm
  have hsucc := h1.strand_succ h2
  rw [hk1, hk2] at hsucc
  obtain ⟨c, rfl⟩ : ∃ c : Fin (Multiset.card ν - 1), x = lo c :=
    ⟨⟨x, by have := y.isLt; omega⟩, rfl⟩
  obtain rfl : y = hi c := Fin.ext hsucc
  have key : ∀ z, r.strandPos z = Equiv.swap (lo a) (hi a) (s.strandPos z) := fun z => by
    rw [h1.strandPos_eq hq, Equiv.swap_apply_self]
  have r1 : lo b = r.strandPos (Sum.inl (lo c)) := by
    rw [key, ← hx, Equiv.swap_apply_left, hb]
  have r2 : hi b = r.strandPos (Sum.inl (hi c)) := by
    rw [key, ← hy, Equiv.swap_apply_of_ne_of_ne]
    all_goals rw [ne_eq, Fin.ext_iff]
    all_goals simp only [KLRAlgebra.lo_val, KLRAlgebra.hi_val]
    all_goals omega
  have t2 : hi a = t.strandPos (Sum.inl (hi c)) := by
    rw [← hb, h2.lo_eq (hb.trans hm), hk2]
  have t1 : lo a = t.strandPos (Sum.inl (lo c)) := by
    rw [h2.strandPos_of_ne (hb.trans hm), hx]
    all_goals rw [← hx, ne_eq, Fin.ext_iff]
    all_goals simp only [KLRAlgebra.lo_val, KLRAlgebra.hi_val]
    all_goals omega
  have hr := r.adjacent_of_pos_eq r1 r2
  have ht := t.adjacent_of_pos_eq t1 t2
  have hL : braidLeft Q lam a b s.withRedStrands =
      up Q lam (h1.swap c) * cross Q lam c r hr * down Q lam h1 := by
    unfold braidLeft
    rw [← h1.withRedStrands_eq' hq, imageCross_down h1 hq, imageCross_black hr r1 r2,
      ← r.withRedStrands_swap r1 r2, imageCross_up (h1.swap c) hq]
  have hR : braidRight Q lam a b s.withRedStrands =
      down Q lam (h2.swap c) * cross Q lam c t ht * up Q lam h2 := by
    unfold braidRight
    rw [← h2.withRedStrands_eq (hb.trans hm), imageCross_up h2 (hb.trans hm),
      imageCross_black ht t1 t2, ← t.withRedStrands_swap t1 t2,
      imageCross_down (h2.swap c) (hb.trans hm)]
  rw [hL, hR]
  exact ⟨fun h => up_mul_cross_mul_down_of_ne Q lam c h1 h2 hr ht hk1 h,
    fun h => up_mul_cross_mul_down_of_eq Q lam c h1 h2 hr ht hk1 h⟩

/-- Three black strands. -/
theorem braid_black_black_black (hab : b.1 = a.1 + 1) {x y z : Fin (Multiset.card ν)}
    (hx : lo a = s.strandPos (Sum.inl x)) (hy : hi a = s.strandPos (Sum.inl y))
    (hz : hi b = s.strandPos (Sum.inl z)) :
    ∃ c d : Fin (Multiset.card ν - 1), x = lo c ∧ y = hi c ∧ z = hi d ∧ hi c = lo d ∧
      ∃ hc : s.Adjacent c, ∃ hd : s.Adjacent d,
        braidLeft Q lam a b s.withRedStrands =
            cross Q lam c ((s.swap c).swap d) hc * cross Q lam d (s.swap c) hd *
              cross Q lam c s hc ∧
          braidRight Q lam a b s.withRedStrands =
            cross Q lam d ((s.swap d).swap c) hd * cross Q lam c (s.swap d) hc *
              cross Q lam d s hd := by
  have hb : lo b = hi a := Fin.ext (by simp [hab])
  obtain ⟨c, rfl, rfl, hc⟩ := s.adjacent_of_pos hx hy
  obtain ⟨d, hcd, rfl, hd⟩ := s.adjacent_of_pos (hb.trans hy) hz
  have hy' : lo b = s.strandPos (Sum.inl (lo d)) := by rw [hb, hy, hcd]
  refine ⟨c, d, rfl, rfl, rfl, hcd, hc, hd, ?_, ?_⟩
  · unfold braidLeft
    rw [← s.withRedStrands_swap hx hy, ← (s.swap c).withRedStrands_swap hy' hz,
      imageCross_black hc hx hy, imageCross_black (s := s.swap c) hd hy' hz,
      imageCross_black (s := (s.swap c).swap d) hc hx hy]
  · unfold braidRight
    rw [← s.withRedStrands_swap hy' hz, ← (s.swap d).withRedStrands_swap hx hy,
      imageCross_black hd hy' hz, imageCross_black (s := s.swap d) hc hx hy,
      imageCross_black (s := (s.swap d).swap c) hd hy' hz]

variable (Q lam) in
/-- The braid relation without a correction. -/
theorem imageCross_braid (hab : b.1 = a.1 + 1) (i : Seq (allLabels l ν))
    (hne : ¬(i (lo a) = i (hi b) ∧ i (lo a) ≠ i (hi a))) :
    braidLeft Q lam a b i = braidRight Q lam a b i := by
  by_cases hi' : ∃ s : StendhalTriple lam ν, s.withRedStrands = i
  · obtain ⟨s, rfl⟩ := hi'
    obtain ⟨x, hx⟩ := s.strandPos.surjective (lo a)
    obtain ⟨y, hy⟩ := s.strandPos.surjective (hi a)
    obtain ⟨z, hz⟩ := s.strandPos.surjective (hi b)
    have ex := hx ▸ s.withRedStrands_strandPos x
    have ey := hy ▸ s.withRedStrands_strandPos y
    have ez := hz ▸ s.withRedStrands_strandPos z
    rcases x with x | mx <;> rcases y with y | my <;> rcases z with z | mz
    · obtain ⟨c, d, rfl, rfl, rfl, hcd, hc, hd, hL, hR⟩ :=
        braid_black_black_black (Q := Q) hab hx.symm hy.symm hz.symm
      rw [hL, hR]
      refine braid Q lam s hc hd hcd fun h => hne ⟨?_, fun e => h.2 ?_⟩
      · rw [ex, ez, Sum.map_inl, Sum.map_inl, h.1]
      · rw [ex, ey] at e
        exact Sum.inl_injective e
    · exact braid_black_black_red hab hx.symm hy.symm hz.symm
    · refine (braid_black_red_black hab hx.symm hy.symm hz.symm).1 fun e => hne ⟨?_, ?_⟩
      · rw [ex, ez, Sum.map_inl, Sum.map_inl, e]
      · rw [ex, ey]
        exact Sum.inl_ne_inr
    · obtain ⟨h1, h2⟩ := braid_eq_zero_of_red Q lam hab (Or.inr (Or.inr ⟨ey, ez⟩))
      rw [h1, h2]
    · exact braid_red_black_black hab hx.symm hy.symm hz.symm
    · obtain ⟨h1, h2⟩ := braid_eq_zero_of_red Q lam hab (Or.inr (Or.inl ⟨ex, ez⟩))
      rw [h1, h2]
    · obtain ⟨h1, h2⟩ := braid_eq_zero_of_red Q lam hab (Or.inl ⟨ex, ey⟩)
      rw [h1, h2]
    · obtain ⟨h1, h2⟩ := braid_eq_zero_of_red Q lam hab (Or.inl ⟨ex, ey⟩)
      rw [h1, h2]
  · unfold braidLeft braidRight
    rw [imageCross_eq_zero Q lam a hi', imageCross_eq_zero Q lam b hi', mul_zero, mul_zero]

variable {Q' : I ⊕ Fin l → I ⊕ Fin l → MvPolynomial (Fin 2) k}

/-- The braid relation with the divided difference. -/
theorem IsRedStrandDatum.imageCross_braid_of_eq (hQ : IsRedStrandDatum Q lam Q')
    (hab : b.1 = a.1 + 1) (i : Seq (allLabels l ν)) (h1 : i (lo a) = i (hi b))
    (h2 : i (lo a) ≠ i (hi a)) :
    braidLeft Q lam a b i = braidRight Q lam a b i +
      divDiff (Q' (i (lo a)) (i (hi a))) (imageIdem Q lam i) (imageDot Q lam (lo a) i)
        (imageDot Q lam (hi a) i) (imageDot Q lam (hi b) i) := by
  by_cases hi' : ∃ s : StendhalTriple lam ν, s.withRedStrands = i
  · obtain ⟨s, rfl⟩ := hi'
    have hne : lo a ≠ hi b := by
      rw [ne_eq, Fin.ext_iff, KLRAlgebra.lo_val, KLRAlgebra.hi_val]
      omega
    obtain ⟨x, hx⟩ := s.strandPos.surjective (lo a)
    obtain ⟨y, hy⟩ := s.strandPos.surjective (hi a)
    obtain ⟨z, hz⟩ := s.strandPos.surjective (hi b)
    rw [← hx, ← hz, s.withRedStrands_strandPos, s.withRedStrands_strandPos] at h1
    rw [← hx, ← hy, s.withRedStrands_strandPos, s.withRedStrands_strandPos] at h2
    rw [← hx, ← hy, ← hz, s.withRedStrands_strandPos, s.withRedStrands_strandPos,
      imageIdem_withRedStrands]
    rcases x with x | mx <;> rcases z with z | mz
    · have h1' : s.seq x = s.seq z := Sum.inl_injective h1
      rcases y with y | my
      · obtain ⟨c, d, rfl, rfl, rfl, hcd, hc, hd, hL, hR⟩ :=
          braid_black_black_black (Q := Q) hab hx.symm hy.symm hz.symm
        have h2' : s.seq (lo c) ≠ s.seq (hi c) := fun e => h2 (congrArg Sum.inl e)
        rw [hL, hR, Sum.map_inl, Sum.map_inl, hQ.black _ _ h2', imageDot_black, imageDot_black,
          imageDot_black]
        exact braid_of_eq Q lam hc hd hcd h1' h2'
      · rw [(braid_black_red_black hab hx.symm hy.symm hz.symm).2 h1', Sum.map_inl, Sum.map_inr,
          imageDot_black, imageDot_black,
          imageDot_red Q lam (s.withRedStrands_strandPos (Sum.inr my)), id,
          divDiff_middle_zero (hQ.blackRed _ my)]
    · exact absurd h1 Sum.inl_ne_inr
    · exact absurd h1 Sum.inr_ne_inl
    · obtain rfl : mx = mz := Sum.inr_injective h1
      exact absurd (hx.symm.trans hz) hne
  · unfold braidLeft braidRight
    rw [imageCross_eq_zero Q lam a hi', imageCross_eq_zero Q lam b hi', mul_zero, mul_zero,
      imageIdem_eq_zero Q lam hi']
    simp [divDiff]

end StendhalAlgebra

end KLR

import Canon.Lemmas.KLR.Positivity.RedStrandImages

/-!
# The relations when red strands are read as strands with labels

The values `KLR.StendhalAlgebra.imageIdem`, `imageDot` and `imageCross` satisfy the relations of
the Khovanov–Lauda–Rouquier algebra of a matrix `Q'` on `I ⊕ Fin l` that extends `Q`, such that
`Q'` of a black and a red label `i`, `m` is the power `λ_m^i` of the variable of the black strand
when that of the red strand is `0`, and that of two red labels vanishes at `(0, 0)`
(`IsRedStrandDatum`).
-/

universe u v

open Finset

namespace KLR

open KLRAlgebra (Seq lo hi evalTwo divDiff)

namespace StendhalAlgebra

open StendhalTriple (allLabels)

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  (lam : Fin l → I → ℕ) (Q' : I ⊕ Fin l → I ⊕ Fin l → MvPolynomial (Fin 2) k)

/-- The matrix `Q'` on the labels of all strands extends `Q` and becomes, at dots `0` on the red
strands, the relations of Stendhal diagrams. -/
structure IsRedStrandDatum : Prop where
  /-- On black labels it is `Q`. -/
  black : ∀ i j, i ≠ j → Q' (Sum.inl i) (Sum.inl j) = Q i j
  /-- Black, then red: with `v = 0` it is `u ^ λ_m^i`. -/
  blackRed : ∀ i m r, (Q' (Sum.inl i) (Sum.inr m)).coeff (Finsupp.single 0 r) =
    if r = lam m i then 1 else 0
  /-- Red, then black: with `u = 0` it is `v ^ λ_m^i`. -/
  redBlack : ∀ i m r, (Q' (Sum.inr m) (Sum.inl i)).coeff (Finsupp.single 1 r) =
    if r = lam m i then 1 else 0
  /-- On two different red labels it has no constant term. -/
  red : ∀ m m', m ≠ m' → (Q' (Sum.inr m) (Sum.inr m')).coeff 0 = 0

section Eval

variable {A : Type*} [Semiring A] [Algebra k A] {p : MvPolynomial (Fin 2) k} {r : ℕ}

/-- A monomial with no `v` is a power of `u`. -/
theorem eq_single_zero {m : Fin 2 →₀ ℕ} (h : m 1 = 0) : m = Finsupp.single 0 (m 0) := by
  refine Finsupp.ext fun a => ?_
  fin_cases a <;> simp [h]

/-- A monomial with no `u` is a power of `v`. -/
theorem eq_single_one {m : Fin 2 →₀ ℕ} (h : m 0 = 0) : m = Finsupp.single 1 (m 1) := by
  refine Finsupp.ext fun a => ?_
  fin_cases a <;> simp [h]

/-- The value at `(x, 0)` of a polynomial whose part free of `v` is `u ^ r`. -/
theorem evalTwo_right_zero (hp : ∀ n, p.coeff (Finsupp.single 0 n) = if n = r then 1 else 0)
    (e x : A) : evalTwo p e x 0 = e * x ^ r := by
  unfold evalTwo
  rw [Finset.sum_eq_single (Finsupp.single 0 r)]
  · rw [hp, if_pos rfl, one_smul]
    simp
  · intro m _ hne
    rcases Nat.eq_zero_or_pos (m 1) with h1 | h1
    · rw [eq_single_zero h1, hp, if_neg fun e => hne ((eq_single_zero h1).trans (by rw [e])),
        zero_smul]
    · rw [zero_pow h1.ne', mul_zero, smul_zero]
  · intro hm
    rw [MvPolynomial.notMem_support_iff.1 hm, zero_smul]

/-- The value at `(0, y)` of a polynomial whose part free of `u` is `v ^ r`. -/
theorem evalTwo_left_zero (hp : ∀ n, p.coeff (Finsupp.single 1 n) = if n = r then 1 else 0)
    (e y : A) : evalTwo p e 0 y = e * y ^ r := by
  unfold evalTwo
  rw [Finset.sum_eq_single (Finsupp.single 1 r)]
  · rw [hp, if_pos rfl, one_smul]
    simp
  · intro m _ hne
    rcases Nat.eq_zero_or_pos (m 0) with h0 | h0
    · rw [eq_single_one h0, hp, if_neg fun e => hne ((eq_single_one h0).trans (by rw [e])),
        zero_smul]
    · rw [zero_pow h0.ne', mul_zero, zero_mul, smul_zero]
  · intro hm
    rw [MvPolynomial.notMem_support_iff.1 hm, zero_smul]

/-- The value at `(0, 0)` of a polynomial without constant term. -/
theorem evalTwo_zero_zero (hp : p.coeff 0 = 0) (e : A) : evalTwo p e 0 0 = 0 := by
  refine Finset.sum_eq_zero fun m hm => ?_
  rcases Nat.eq_zero_or_pos (m 0) with h0 | h0
  · rcases Nat.eq_zero_or_pos (m 1) with h1 | h1
    · have hm0 : m = 0 := by rw [eq_single_zero h1, h0, Finsupp.single_zero]
      rw [hm0, hp, zero_smul]
    · rw [zero_pow h1.ne', mul_zero, smul_zero]
  · rw [zero_pow h0.ne', mul_zero, zero_mul, smul_zero]

/-- The divided difference at `(x, 0, z)` of a polynomial whose part free of `v` is `u ^ r`. -/
theorem divDiff_middle_zero (hp : ∀ n, p.coeff (Finsupp.single 0 n) = if n = r then 1 else 0)
    (e x z : A) : divDiff p e x 0 z = ∑ j ∈ range r, e * x ^ j * z ^ (r - 1 - j) := by
  unfold divDiff
  rw [Finset.sum_eq_single (Finsupp.single 0 r)]
  · rw [hp, if_pos rfl, one_smul]
    simp
  · intro m _ hne
    rcases Nat.eq_zero_or_pos (m 1) with h1 | h1
    · rw [eq_single_zero h1, hp, if_neg fun e => hne ((eq_single_zero h1).trans (by rw [e])),
        zero_smul]
    · rw [Finset.sum_eq_zero fun j _ => by rw [zero_pow h1.ne', mul_zero], smul_zero]
  · intro hm
    rw [MvPolynomial.notMem_support_iff.1 hm, zero_smul]

end Eval

variable {ν : Multiset I}

/-- Two of the images of the idempotents are orthogonal. -/
theorem imageIdem_mul_of_ne {i j : Seq (allLabels l ν)} (h : i ≠ j) :
    imageIdem Q lam i * imageIdem Q lam j = 0 := by
  by_cases hi' : ∃ s : StendhalTriple lam ν, s.withRedStrands = i
  · by_cases hj : ∃ t : StendhalTriple lam ν, t.withRedStrands = j
    · obtain ⟨s, rfl⟩ := hi'
      obtain ⟨t, rfl⟩ := hj
      rw [imageIdem_withRedStrands, imageIdem_withRedStrands,
        idem_mul_idem_of_ne _ _ fun e => h (by rw [e])]
    · rw [imageIdem_eq_zero Q lam hj, mul_zero]
  · rw [imageIdem_eq_zero Q lam hi', zero_mul]

/-- The image of an idempotent is idempotent. -/
theorem imageIdem_mul_self (i : Seq (allLabels l ν)) :
    imageIdem Q lam i * imageIdem Q lam i = imageIdem Q lam i := by
  by_cases hi' : ∃ s : StendhalTriple lam ν, s.withRedStrands = i
  · obtain ⟨s, rfl⟩ := hi'
    rw [imageIdem_withRedStrands, idem_mul_idem]
  · rw [imageIdem_eq_zero Q lam hi', mul_zero]

/-- The images of the idempotents add up to `1`. -/
theorem finsum_imageIdem : ∑ᶠ i : Seq (allLabels l ν), imageIdem Q lam i = 1 := by
  have hsupp : Function.support (imageIdem Q lam (ν := ν)) ⊆
      Set.range StendhalTriple.withRedStrands := fun i hi => by
    by_contra hcon
    exact hi (imageIdem_eq_zero Q lam hcon)
  rw [← finsum_mem_univ, finsum_mem_inter_support_eq' _ _ (Set.range
      (StendhalTriple.withRedStrands (lam := lam))) fun i hi => by simp [hsupp hi],
    finsum_mem_range StendhalTriple.withRedStrands_injective]
  simp only [imageIdem_withRedStrands]
  exact finsum_idem Q lam

/-- The image of a dot is a diagram on its sequence of labels. -/
theorem imageIdem_mul_imageDot (p : Fin (Multiset.card (allLabels l ν)))
    (i : Seq (allLabels l ν)) :
    imageIdem Q lam i * imageDot Q lam p i * imageIdem Q lam i = imageDot Q lam p i := by
  by_cases hi' : ∃ s : StendhalTriple lam ν, s.withRedStrands = i
  · obtain ⟨s, rfl⟩ := hi'
    obtain ⟨x | m, rfl⟩ := s.strandPos.surjective p
    · rw [imageIdem_withRedStrands, imageDot_black, idem_mul_dot_mul_idem]
    · rw [imageDot_red Q lam (s.withRedStrands_strandPos (Sum.inr m)), mul_zero, zero_mul]
  · rw [imageDot_eq_zero Q lam p hi', mul_zero, zero_mul]

/-- The images of two dots commute. -/
theorem imageDot_mul_comm (p q : Fin (Multiset.card (allLabels l ν)))
    (i : Seq (allLabels l ν)) :
    imageDot Q lam p i * imageDot Q lam q i = imageDot Q lam q i * imageDot Q lam p i := by
  by_cases hi' : ∃ s : StendhalTriple lam ν, s.withRedStrands = i
  · obtain ⟨s, rfl⟩ := hi'
    obtain ⟨x | m, rfl⟩ := s.strandPos.surjective p
    · obtain ⟨y | m, rfl⟩ := s.strandPos.surjective q
      · rw [imageDot_black, imageDot_black, dot_mul_dot_comm]
      · rw [imageDot_red Q lam (s.withRedStrands_strandPos (Sum.inr m)), mul_zero, zero_mul]
    · rw [imageDot_red Q lam (s.withRedStrands_strandPos (Sum.inr m)), mul_zero, zero_mul]
  · rw [imageDot_eq_zero Q lam p hi', imageDot_eq_zero Q lam q hi']

variable {p : Fin (Multiset.card (allLabels l ν) - 1)}

/-- The image of a crossing goes from a sequence of labels to the exchanged one. -/
theorem imageIdem_mul_imageCross (i : Seq (allLabels l ν)) :
    imageIdem Q lam (i.swap p) * imageCross Q lam p i * imageIdem Q lam i =
      imageCross Q lam p i := by
  by_cases hi' : ∃ s : StendhalTriple lam ν, s.withRedStrands = i
  · obtain ⟨s, rfl⟩ := hi'
    rcases s.pos_cases p with ⟨c, h, h1, h2⟩ | ⟨m, t, h, hp⟩ | ⟨m, r, h, hp⟩ | ⟨m, m', h1, h2⟩
    · rw [← s.withRedStrands_swap h1 h2, imageCross_black h h1 h2, imageIdem_withRedStrands,
        imageIdem_withRedStrands, idem_mul_cross_mul_idem]
    · rw [← h.withRedStrands_eq hp, imageCross_up h hp, imageIdem_withRedStrands,
        imageIdem_withRedStrands, idem_mul_up_mul_idem]
    · rw [← h.withRedStrands_eq' hp, imageCross_down h hp, imageIdem_withRedStrands,
        imageIdem_withRedStrands, idem_mul_down_mul_idem]
    · rw [imageCross_red Q lam h1 h2, mul_zero, zero_mul]
  · rw [imageCross_eq_zero Q lam p hi', mul_zero, zero_mul]

/-- The double crossing of equal labels goes to `0`. -/
theorem imageCross_square_of_eq {i : Seq (allLabels l ν)} (he : i (lo p) = i (hi p)) :
    imageCross Q lam p (i.swap p) * imageCross Q lam p i = 0 := by
  by_cases hi' : ∃ s : StendhalTriple lam ν, s.withRedStrands = i
  · obtain ⟨s, rfl⟩ := hi'
    rcases s.pos_cases p with ⟨c, h, h1, h2⟩ | ⟨m, t, h, hp⟩ | ⟨m, r, h, hp⟩ | ⟨m, m', h1, h2⟩
    · rw [← s.withRedStrands_swap h1 h2, imageCross_black h h1 h2,
        imageCross_black (s := s.swap c) h h1 h2]
      refine cross_mul_cross_of_eq Q lam h (Sum.inl_injective (β := Fin l) ?_)
      rwa [h1, h2, s.withRedStrands_strandPos, s.withRedStrands_strandPos] at he
    · rw [hp, h.hi_eq hp, s.withRedStrands_strandPos, s.withRedStrands_strandPos] at he
      exact absurd he Sum.inr_ne_inl
    · rw [h.lo_eq hp, h.hi_eq_red hp, s.withRedStrands_strandPos,
        s.withRedStrands_strandPos] at he
      exact absurd he Sum.inl_ne_inr
    · rw [imageCross_red Q lam h1 h2, mul_zero]
  · rw [imageCross_eq_zero Q lam p hi', mul_zero]

variable {Q lam Q'}

/-- The double crossing of different labels goes to the value of `Q'`. -/
theorem IsRedStrandDatum.imageCross_square (hQ : IsRedStrandDatum Q lam Q')
    {i : Seq (allLabels l ν)} (hne : i (lo p) ≠ i (hi p)) :
    imageCross Q lam p (i.swap p) * imageCross Q lam p i =
      evalTwo (Q' (i (lo p)) (i (hi p))) (imageIdem Q lam i) (imageDot Q lam (lo p) i)
        (imageDot Q lam (hi p) i) := by
  by_cases hi' : ∃ s : StendhalTriple lam ν, s.withRedStrands = i
  · obtain ⟨s, rfl⟩ := hi'
    rcases s.pos_cases p with ⟨c, h, h1, h2⟩ | ⟨m, t, h, hp⟩ | ⟨m, r, h, hp⟩ | ⟨m, m', h1, h2⟩
    · rw [← s.withRedStrands_swap h1 h2, imageCross_black h h1 h2,
        imageCross_black (s := s.swap c) h h1 h2, imageIdem_withRedStrands]
      rw [h1, h2, s.withRedStrands_strandPos, s.withRedStrands_strandPos] at hne ⊢
      have hne' : s.seq (lo c) ≠ s.seq (hi c) := fun e => hne (congrArg Sum.inl e)
      rw [Sum.map_inl, Sum.map_inl, hQ.black _ _ hne', imageDot_black, imageDot_black]
      exact cross_mul_cross_of_ne Q lam h hne'
    · rw [← h.withRedStrands_eq hp, imageCross_up h hp, imageCross_down h hp,
        imageIdem_withRedStrands, hp, h.hi_eq hp, imageDot_black,
        imageDot_red Q lam (s.withRedStrands_strandPos (Sum.inr m)),
        s.withRedStrands_strandPos, s.withRedStrands_strandPos, Sum.map_inr, Sum.map_inl, id,
        evalTwo_left_zero (hQ.redBlack _ m), down_mul_up]
      exact ((show Commute (dot Q lam h.strand s) (idem Q lam s) from
        (dot_mul_idem ..).trans (idem_mul_dot ..).symm).pow_left _).eq
    · rw [← h.withRedStrands_eq' hp, imageCross_up h hp, imageCross_down h hp,
        imageIdem_withRedStrands, h.lo_eq hp, h.hi_eq_red hp, imageDot_black,
        imageDot_red Q lam (s.withRedStrands_strandPos (Sum.inr m)),
        s.withRedStrands_strandPos, s.withRedStrands_strandPos, Sum.map_inr, Sum.map_inl, id,
        evalTwo_right_zero (hQ.blackRed _ m), up_mul_down, h.seq_eq]
      exact ((show Commute (dot Q lam h.strand s) (idem Q lam s) from
        (dot_mul_idem ..).trans (idem_mul_dot ..).symm).pow_left _).eq
    · rw [imageCross_red Q lam h1 h2, mul_zero, imageDot_red Q lam h1, imageDot_red Q lam h2,
        h1, h2, evalTwo_zero_zero (hQ.red m m' fun e => hne (by rw [h1, h2, e]))]
  · rw [imageCross_eq_zero Q lam p hi', mul_zero, imageIdem_eq_zero Q lam hi']
    simp [evalTwo]

variable (Q lam)

/-- A dot on a strand that is not in a crossing of equal labels slides through the crossing. -/
theorem imageCross_mul_imageDot {i : Seq (allLabels l ν)}
    (q : Fin (Multiset.card (allLabels l ν)))
    (h : i (lo p) ≠ i (hi p) ∨ (q ≠ lo p ∧ q ≠ hi p)) :
    imageCross Q lam p i * imageDot Q lam q i =
      imageDot Q lam (Equiv.swap (lo p) (hi p) q) (i.swap p) * imageCross Q lam p i := by
  by_cases hi' : ∃ s : StendhalTriple lam ν, s.withRedStrands = i
  · obtain ⟨s, rfl⟩ := hi'
    obtain ⟨x, rfl⟩ := s.strandPos.surjective q
    rcases x with a | mq
    · rcases s.pos_cases p with ⟨c, hc, h1, h2⟩ | ⟨m, t, ht, hp⟩ | ⟨m, r, hr, hp⟩ |
        ⟨m, m', h1, h2⟩
      · rw [← s.withRedStrands_swap h1 h2, imageCross_black hc h1 h2, imageDot_black]
        rcases eq_or_ne a (lo c) with ha | ha
        · subst ha
          rw [← h1, Equiv.swap_apply_left, h2, ← s.strandPos_swap c, imageDot_black]
          refine cross_mul_dot_lo_of_ne Q lam hc fun e => ?_
          rcases h with h | h
          · exact h (by rw [h1, h2, s.withRedStrands_strandPos, s.withRedStrands_strandPos,
              Sum.map_inl, Sum.map_inl, e])
          · exact h.1 h1.symm
        · rcases eq_or_ne a (hi c) with hb | hb
          · subst hb
            rw [← h2, Equiv.swap_apply_right, h1, ← s.strandPos_swap c, imageDot_black]
            refine cross_mul_dot_hi_of_ne Q lam hc fun e => ?_
            rcases h with h | h
            · exact h (by rw [h1, h2, s.withRedStrands_strandPos, s.withRedStrands_strandPos,
                Sum.map_inl, Sum.map_inl, e])
            · exact h.2 h2.symm
          · rw [h1, h2, Equiv.swap_apply_of_ne_of_ne
              (fun e => ha (Sum.inl_injective (s.strandPos.injective e)))
              (fun e => hb (Sum.inl_injective (s.strandPos.injective e))),
              ← s.strandPos_swap c, imageDot_black]
            exact cross_mul_dot_far Q lam s hc ha hb
      · rw [← ht.withRedStrands_eq hp, imageCross_up ht hp, ← ht.strandPos_eq hp, imageDot_black,
          imageDot_black]
        exact up_mul_dot Q lam a ht
      · rw [← hr.withRedStrands_eq' hp, imageCross_down hr hp, imageDot_black, hr.strandPos_eq hp,
          Equiv.swap_apply_self, imageDot_black]
        exact down_mul_dot Q lam a hr
      · rw [imageCross_red Q lam h1 h2, zero_mul, mul_zero]
    · have hz := s.withRedStrands_strandPos (Sum.inr mq)
      rw [imageDot_red Q lam hz, mul_zero, imageDot_red Q lam (m := mq), zero_mul]
      rw [KLRAlgebra.Seq.swap_apply, Equiv.swap_apply_self]
      exact hz
  · rw [imageCross_eq_zero Q lam p hi', zero_mul, mul_zero]

/-- For equal labels a dot slides through a crossing up to the idempotent. -/
theorem imageCross_mul_imageDot_of_eq {i : Seq (allLabels l ν)} (he : i (lo p) = i (hi p)) :
    imageCross Q lam p i * imageDot Q lam (lo p) i =
        imageDot Q lam (hi p) i * imageCross Q lam p i + imageIdem Q lam i ∧
      imageCross Q lam p i * imageDot Q lam (hi p) i + imageIdem Q lam i =
        imageDot Q lam (lo p) i * imageCross Q lam p i := by
  by_cases hi' : ∃ s : StendhalTriple lam ν, s.withRedStrands = i
  · obtain ⟨s, rfl⟩ := hi'
    rcases s.pos_cases p with ⟨c, h, h1, h2⟩ | ⟨m, t, h, hp⟩ | ⟨m, r, h, hp⟩ | ⟨m, m', h1, h2⟩
    · rw [h1, h2, s.withRedStrands_strandPos, s.withRedStrands_strandPos] at he
      have he' : s.seq (lo c) = s.seq (hi c) := Sum.inl_injective he
      rw [imageCross_black h h1 h2, h1, h2, imageDot_black, imageDot_black,
        imageIdem_withRedStrands]
      exact ⟨cross_mul_dot_lo_of_eq Q lam h he', cross_mul_dot_hi_of_eq Q lam h he'⟩
    · rw [hp, h.hi_eq hp, s.withRedStrands_strandPos, s.withRedStrands_strandPos] at he
      exact absurd he Sum.inr_ne_inl
    · rw [h.lo_eq hp, h.hi_eq_red hp, s.withRedStrands_strandPos,
        s.withRedStrands_strandPos] at he
      exact absurd he Sum.inl_ne_inr
    · have e1 := s.eq_strandPos_of_red h1
      have e2 := s.eq_strandPos_of_red h2
      rw [h1, h2] at he
      rw [Sum.inr_injective he] at e1
      exact absurd (e1.trans e2.symm) (KLRAlgebra.lo_ne_hi p)
  · rw [imageCross_eq_zero Q lam p hi', imageDot_eq_zero Q lam _ hi',
      imageDot_eq_zero Q lam _ hi', imageIdem_eq_zero Q lam hi']
    simp

end StendhalAlgebra

end KLR

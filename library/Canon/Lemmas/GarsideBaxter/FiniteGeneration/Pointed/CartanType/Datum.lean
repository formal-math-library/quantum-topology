/-
The Cartan datum of a large braiding with finite Nichols algebra.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.CartanType.Pair
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.CartanType.PositiveVector

/-!
# The Cartan datum of a braiding

A large braiding with finite Nichols algebra is of Cartan type and its reflections keep the
diagonal and the edges.  The sum of the centres over all such braidings is a positive vector which
the Cartan matrix makes positive, so the matrix is symmetrisable and of finite type.

## Main definitions

* `GarsideBaxter.FiniteGeneration.Pointed.stringMatrix`: the matrix of the strings.
* `GarsideBaxter.FiniteGeneration.Pointed.HasSameDiagram`: same diagonal and edges.

## Main statements

* `GarsideBaxter.FiniteGeneration.Pointed.isCartanBraiding_stringMatrix`: Cartan type.
* `GarsideBaxter.FiniteGeneration.Pointed.hasSameDiagram_reflect`: invariance under reflections.
* `GarsideBaxter.FiniteGeneration.Pointed.exists_cartanDatum`: a datum of finite type, with roots
  of the diagonal entries constant along the edges.
-/

noncomputable section

namespace GarsideBaxter.FiniteGeneration.Pointed

variable {k ι : Type*} [Field k] [DecidableEq ι] {q : ι → ι → k}

/-- The matrix of the strings. -/
def stringMatrix (q : ι → ι → k) : Matrix ι ι ℤ :=
  Matrix.of fun i j => if i = j then 2 else -(stringLength q i j : ℤ)

/-- Two braidings with the same diagonal and edges. -/
def HasSameDiagram (f g : ι → ι → k) : Prop :=
  (∀ a, f a a = g a a) ∧ ∀ a b, f a b * f b a = g a b * g b a

omit [DecidableEq ι] in
/-- Such braidings have the same strings. -/
theorem HasSameDiagram.stringLength_eq {f g : ι → ι → k} (h : HasSameDiagram f g) (a b : ι) :
    stringLength f a b = stringLength g a b := by
  simp only [stringLength, h.1, h.2]

variable [Fintype ι] [CharZero k] [Module.Finite k (NullQuotient q)]

/-- **Cartan type.** -/
theorem isCartanBraiding_stringMatrix (hq : IsLargeBraiding q) :
    IsCartanBraiding q (stringMatrix q) where
  diag i := by simp [stringMatrix]
  off_diag i j h := by simp [stringMatrix, h]
  eq_zero i j h := by
    by_cases hij : i = j
    · simp [stringMatrix, hij] at h
    · have hp := isCartanPair hq hij
      simp only [stringMatrix, Matrix.of_apply, hij, if_false, neg_eq_zero, Nat.cast_eq_zero] at h
      have he := (hp.edge hq (diag_ne_one i)).2
      have hN := (hq.orderOf_diag (diag_ne_one (q := q) j)).1
      rw [h, Nat.cast_zero, neg_zero, zpow_zero] at he
      simp only [stringMatrix, Matrix.of_apply, Ne.symm hij, if_false, neg_eq_zero,
        Nat.cast_eq_zero]
      exact stringLength_eq_of_edge (diag_ne_one j) (hq.ne_zero j j)
        (by omega : 0 < orderOf (q j j)) (by rw [mul_comm, he]; simp)
  edge i j := by
    by_cases hij : i = j
    · simp [stringMatrix, hij, sq]
    · rw [((isCartanPair hq hij).edge hq (diag_ne_one i)).2]
      simp [stringMatrix, hij]

/-- The entries of the matrix are bounded. -/
theorem stringMatrix_bounds (hq : IsLargeBraiding q) {i j : ι} (hij : i ≠ j) :
    stringMatrix q i j * stringMatrix q j i ≤ 3 ∧ -3 ≤ stringMatrix q i j := by
  obtain ⟨a, b, hab, ha, hb, -, h1, h2⟩ := isCartanPair hq hij
  have hNi := (hq.orderOf_diag (diag_ne_one (q := q) i)).1
  have hNj := (hq.orderOf_diag (diag_ne_one (q := q) j)).1
  have hi := stringLength_eq_of_edge (diag_ne_one i) (hq.ne_zero i i)
    (by omega : a < orderOf (q i i)) h1
  have hj := stringLength_eq_of_edge (diag_ne_one j) (hq.ne_zero j j)
    (by omega : b < orderOf (q j j)) (by rw [mul_comm]; exact h2)
  simp only [stringMatrix, Matrix.of_apply, hij, hij.symm, if_false, hi, hj, neg_mul_neg]
  exact ⟨by exact_mod_cast hab, by omega⟩

/-- **Reflections keep the diagonal and the edges.** -/
theorem hasSameDiagram_reflect (hq : IsLargeBraiding q) (i : ι) :
    HasSameDiagram (reflect q i) q := by
  have hq0 := hq.ne_zero
  have hedge : ∀ a, a ≠ i → q i a * q a i = q i i ^ (-(stringLength q i a : ℤ)) :=
    fun a ha => ((isCartanPair hq (Ne.symm ha)).edge hq (diag_ne_one i)).2
  have hdiag : ∀ a, reflect q i a a = q a a := fun a => by
    by_cases ha : a = i
    · rw [ha, reflect_diag]
    · exact reflect_diag_of_edge hq0 ha (hedge a ha)
  refine ⟨hdiag, fun a b => ?_⟩
  by_cases ha : a = i
  · subst ha
    by_cases hb : b = a
    · rw [hb, hdiag]
    · exact reflect_edge_eq hq0 hb (hedge b hb)
  by_cases hb : b = i
  · subst hb
    rw [mul_comm, mul_comm (q a b)]
    exact reflect_edge_eq hq0 ha (hedge a ha)
  have h1 : ∀ c, c ≠ i → q i c * q c i * q i i ^ stringLength q i c = 1 := fun c hc => by
    rw [hedge c hc, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ (hq0 i i))]
  calc reflect q i a b * reflect q i b a
      = q a b * q b a * (q i b * q b i * q i i ^ stringLength q i b) ^ stringLength q i a *
        (q i a * q a i * q i i ^ stringLength q i a) ^ stringLength q i b := by
        rw [reflect_apply hq0 ha hb, reflect_apply hq0 hb ha]
        simp only [mul_pow, ← pow_mul]
        ring
    _ = q a b * q b a := by rw [h1 a ha, h1 b hb, one_pow, one_pow, mul_one, mul_one]

/-- **The datum**: finite type, with roots of the diagonal entries constant along the edges. -/
theorem exists_cartanDatum (hq : IsLargeBraiding q) :
    ∃ C : QuantumGroup.CartanDatum ι, C.cartan = stringMatrix q ∧ C.IsFiniteType ∧
      (∀ i (p : ℕ), p.Prime → p ∣ C.d i → p ≤ 3) ∧
      ∃ ζ : ι → k, (∀ i, q i i = ζ i ^ (2 * C.d i) ∧ orderOf (ζ i) = orderOf (q i i)) ∧
        ∀ i j, C.cartan i j ≠ 0 → ζ i = ζ j := by
  classical
  obtain ⟨e, he, hep, hqe⟩ := id hq
  set A := stringMatrix q with hAdef
  have hA := isCartanBraiding_stringMatrix hq
  let T : Set (ι → ι → k) :=
    {f | (∀ a b, f a b ^ e = 1) ∧ Module.Finite k (NullQuotient f) ∧ HasSameDiagram f q}
  have hT : T.Finite := (finite_setOf_pow_eq_one he).subset fun f hf => hf.1
  have hqT : q ∈ hT.toFinset :=
    hT.mem_toFinset.2 ⟨hqe, inferInstance, fun _ => rfl, fun _ _ => rfl⟩
  have hN : ∀ i, 11 ≤ orderOf (q i i) := fun i => (hq.orderOf_diag (diag_ne_one i)).1
  set x : ι → ℚ := fun a => ∑ f ∈ hT.toFinset, centre f a with hx
  have hxpos : ∀ a, 0 < x a := fun a => Finset.sum_pos (fun f hf => by
    have := (hT.mem_toFinset.1 hf).2.1
    exact centre_pos a) ⟨q, hqT⟩
  have hmem : ∀ i, ∀ f ∈ hT.toFinset, reflect f i ∈ hT.toFinset := fun i f hf => by
    obtain ⟨h1, h2, h3⟩ := hT.mem_toFinset.1 hf
    have hl : IsLargeBraiding f := ⟨e, he, hep, h1⟩
    have hd := hasSameDiagram_reflect hl i
    exact hT.mem_toFinset.2 ⟨fun a b => reflect_pow_eq_one h1 i a b,
      (exists_hilbert_factor (i := i) hl).1,
      fun a => (hd.1 a).trans (h3.1 a), fun a b => (hd.2 a b).trans (h3.2 a b)⟩
  have hinv : ∀ i, ∀ f ∈ hT.toFinset, reflect (reflect f i) i = f := fun i f hf => by
    obtain ⟨h1, h2, -⟩ := hT.mem_toFinset.1 hf
    exact reflect_reflect ⟨e, he, hep, h1⟩ (diag_ne_one i)
  have hAx : ∀ i, 0 < ∑ j, (A i j : ℚ) * x j := fun i => by
    have hswap : ∑ f ∈ hT.toFinset, centre (reflect f i) i = x i :=
      Finset.sum_nbij' (fun f => reflect f i) (fun f => reflect f i) (hmem i) (hmem i) (hinv i)
        (hinv i) fun f _ => rfl
    have hsum : 2 * x i = hT.toFinset.card * (2 * ((orderOf (q i i) : ℚ) - 1)) +
        ∑ a ∈ Finset.univ.erase i, (stringLength q i a : ℚ) * x a := by
      rw [two_mul]
      nth_rewrite 1 [← hswap]
      rw [hx, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun f hf => (?_ :
        centre (reflect f i) i + centre f i = 2 * ((orderOf (q i i) : ℚ) - 1) +
          ∑ a ∈ Finset.univ.erase i, (stringLength q i a : ℚ) * centre f a)]
      · simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
      · obtain ⟨h1, h2, h3⟩ := hT.mem_toFinset.1 hf
        rw [centre_reflect_self ⟨e, he, hep, h1⟩ i, h3.1]
        simp only [h3.stringLength_eq]
    have hrow : ∑ j, (A i j : ℚ) * x j =
        2 * x i - ∑ a ∈ Finset.univ.erase i, (stringLength q i a : ℚ) * x a := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · simp [hAdef, stringMatrix]
      · refine Finset.sum_congr rfl fun a ha => ?_
        simp [hAdef, stringMatrix, (Finset.ne_of_mem_erase ha).symm]
    have h1 : (11 : ℚ) ≤ orderOf (q i i) := by exact_mod_cast hN i
    have h2 : (1 : ℚ) ≤ hT.toFinset.card := by
      exact_mod_cast Finset.card_pos.2 ⟨q, hqT⟩
    rw [hrow, hsum, add_sub_cancel_right]
    nlinarith
  obtain ⟨d, hd, hsym⟩ := exists_symmetrizer hA.diag hA.off_diag hA.eq_zero
    (fun i j h => (stringMatrix_bounds hq h).1) hxpos hAx
  let C : QuantumGroup.CartanDatum ι := ⟨A, d, hA.diag, hA.off_diag, fun i => (hd i).1, hsym⟩
  have hcop : ∀ i (n : ℕ), (∀ p : ℕ, p.Prime → p ∣ n → p ≤ 3) → n.Coprime (orderOf (q i i)) :=
    fun i n hn => Nat.coprime_of_dvd fun p hp h1 h2 =>
      (hq.orderOf_diag (diag_ne_one i)).2 p hp ((hn p hp h1).trans_lt (by norm_num)) h2
  have htwo : ∀ i (p : ℕ), p.Prime → p ∣ 2 * d i → p ≤ 3 := fun i p hp h =>
    (hp.dvd_mul.1 h).elim (fun h => (Nat.le_of_dvd two_pos h).trans (by norm_num))
      fun h => (hd i).2 p hp h
  choose m hm using fun i => exists_pow_eq_self_of_coprime (hcop i (2 * d i) (htwo i))
  have hζ : ∀ i, q i i = (q i i ^ m i) ^ (2 * d i) := fun i => by
    rw [← pow_mul, mul_comm, pow_mul, hm]
  have hord : ∀ i, orderOf (q i i ^ m i) = orderOf (q i i) := fun i =>
    Nat.dvd_antisymm (orderOf_pow_dvd _) ((congrArg orderOf (hζ i)).dvd.trans (orderOf_pow_dvd _))
  refine ⟨C, rfl, isFiniteType_of_positive C hxpos hAx, fun i => (hd i).2,
    fun i => q i i ^ m i, fun i => ⟨hζ i, hord i⟩, fun i j hij => ?_⟩
  rcases eq_or_ne i j with rfl | hne
  · rfl
  set ζi := q i i ^ m i with hζi
  set ζj := q j j ^ m j with hζj
  set n := stringLength q i j with hn
  have hn0 : n ≠ 0 := fun h => hij (by simp [C, hAdef, stringMatrix, hne, ← hn, h])
  have hn3 : n ≤ 3 := by
    have := (stringMatrix_bounds hq hne).2
    simp only [stringMatrix, Matrix.of_apply, hne, if_false, ← hn] at this
    omega
  -- the edge, from both ends
  have hpow : ζi ^ (2 * d i * n) = ζj ^ (2 * d i * n) := by
    have h1 := hA.edge i j
    have h2 := hA.edge j i
    rw [mul_comm, h1, hζ i, hζ j, ← zpow_natCast, ← zpow_natCast (q j j ^ m j), ← zpow_mul,
      ← zpow_mul, Nat.cast_mul, Nat.cast_mul, mul_assoc, mul_assoc, ← hsym i j, ← hζi, ← hζj,
      show stringMatrix q i j = -(n : ℤ) by simp [stringMatrix, hne, hn], mul_neg, mul_neg,
      zpow_neg, zpow_neg, inv_inj] at h2
    rw [← zpow_natCast, ← zpow_natCast ζj]
    push_cast
    rwa [mul_assoc]
  have hj0 : ζj ≠ 0 := pow_ne_zero _ (hq.ne_zero j j)
  have hr : ζi / ζj = 1 := by
    have hp1 : (ζi / ζj) ^ (2 * d i * n) = 1 := by
      rw [div_pow, hpow, div_self (pow_ne_zero _ hj0)]
    have hp2 : (ζi / ζj) ^ (orderOf (q i i) * orderOf (q j j)) = 1 := by
      have hi1 : ζi ^ orderOf (q i i) = 1 := by rw [← hord i]; exact pow_orderOf_eq_one _
      have hj1 : ζj ^ orderOf (q j j) = 1 := by rw [← hord j]; exact pow_orderOf_eq_one _
      rw [div_pow, pow_mul, hi1, one_pow, mul_comm (orderOf _), pow_mul, hj1, one_pow, div_one]
    have hcop' : ∀ p : ℕ, p.Prime → p ∣ 2 * d i * n → p ≤ 3 := fun p hp h =>
      (hp.dvd_mul.1 h).elim (htwo i p hp) fun h => (Nat.le_of_dvd (by omega) h).trans hn3
    have hg := pow_gcd_eq_one.2 ⟨hp1, hp2⟩
    rwa [Nat.Coprime.gcd_eq_one (Nat.Coprime.mul_right (hcop i _ hcop') (hcop j _ hcop')),
      pow_one] at hg
  exact (div_eq_one_iff_eq hj0).1 hr

end GarsideBaxter.FiniteGeneration.Pointed

/-
Two indices of a large braiding with finite Nichols algebra are of finite Cartan type.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.CartanType.Moment
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Pairs of indices

Alternate reflections at two indices make the centre a positive periodic sequence which is too
convex unless some braiding on the way is of Cartan type at the pair with product at most three.
Such a pair is fixed by both reflections, so the first braiding already is.

## Main definitions

* `GarsideBaxter.FiniteGeneration.Pointed.IsCartanPair`: Cartan type at a pair, product at most
  three.

## Main statements

* `GarsideBaxter.FiniteGeneration.Pointed.isCartanPair`: every pair is such a pair.
-/

noncomputable section

namespace GarsideBaxter.FiniteGeneration.Pointed

variable {k ι : Type*} [Field k] {q : ι → ι → k}

/-- The braiding is of Cartan type at a pair, with entries of product at most three. -/
def IsCartanPair (q : ι → ι → k) (i j : ι) : Prop :=
  ∃ a b : ℕ, a * b ≤ 3 ∧ a ≤ 3 ∧ b ≤ 3 ∧ (a = 0 ↔ b = 0) ∧
    q i j * q j i = q i i ^ (-(a : ℤ)) ∧ q i j * q j i = q j j ^ (-(b : ℤ))

/-- The notion is symmetric. -/
theorem IsCartanPair.symm {i j : ι} (h : IsCartanPair q i j) : IsCartanPair q j i := by
  obtain ⟨a, b, hab, ha, hb, hz, h1, h2⟩ := h
  exact ⟨b, a, mul_comm a b ▸ hab, hb, ha, hz.symm, mul_comm (q i j) _ ▸ h2,
    mul_comm (q i j) _ ▸ h1⟩

/-- At such a pair the string gives the edge. -/
theorem IsCartanPair.edge (hq : IsLargeBraiding q) {i j : ι} (hi : q i i ≠ 1)
    (h : IsCartanPair q i j) :
    stringLength q i j ≤ 3 ∧ q i j * q j i = q i i ^ (-(stringLength q i j : ℤ)) := by
  obtain ⟨a, b, -, ha, -, -, h1, -⟩ := h
  have hN := (hq.orderOf_diag hi).1
  rw [stringLength_eq_of_edge hi (hq.ne_zero i i) (by omega : a < orderOf (q i i)) h1]
  exact ⟨ha, h1⟩

/-- Short strings of small product make a pair of Cartan type. -/
theorem isCartanPair_of_stringLength_le (hq : IsLargeBraiding q) {i j : ι} (hi : q i i ≠ 1)
    (hj : q j j ≠ 1) (hij : stringLength q i j ≤ 3) (hji : stringLength q j i ≤ 3)
    (h : stringLength q i j * stringLength q j i ≤ 3) : IsCartanPair q i j := by
  have h1 := edge_eq_zpow hq hi (hij.trans (by omega))
  have h2 := edge_eq_zpow hq hj (hji.trans (by omega))
  rw [mul_comm] at h2
  refine ⟨_, _, h, hij, hji, ⟨fun ha => ?_, fun hb => ?_⟩, h1, h2⟩
  · refine stringLength_eq_of_edge hj (hq.ne_zero j j)
      ((zero_le.trans_lt (show 0 < 11 by omega)).trans_le (hq.orderOf_diag hj).1) ?_
    rw [mul_comm, h1, ha]
    simp
  · refine stringLength_eq_of_edge hi (hq.ne_zero i i)
      ((zero_le.trans_lt (show 0 < 11 by omega)).trans_le (hq.orderOf_diag hi).1) ?_
    rw [h2, hb]
    simp

/-- A trivial edge makes a pair of Cartan type. -/
theorem isCartanPair_of_stringLength_eq_zero (hq : IsLargeBraiding q) {i j : ι} (hi : q i i ≠ 1)
    (hij : stringLength q i j = 0) : IsCartanPair q i j := by
  have h := edge_eq_zpow hq hi (hij.le.trans (by omega))
  rw [hij] at h
  exact ⟨0, 0, by omega, by omega, by omega, Iff.rfl, h, by simpa using h⟩

variable [DecidableEq ι] [Fintype ι]

/-- A reflection keeps a diagonal entry joined to its index by an edge of Cartan type. -/
theorem reflect_diag_of_edge (hq : ∀ a b, q a b ≠ 0) {i a : ι} (ha : a ≠ i)
    (he : q i a * q a i = q i i ^ (-(stringLength q i a : ℤ))) :
    reflect q i a a = q a a := by
  rw [reflect_apply hq ha ha, mul_assoc, mul_assoc, pow_mul, ← mul_pow, ← mul_pow, ← mul_assoc, he,
    ← zpow_natCast (q i i) (stringLength q i a), ← zpow_add₀ (hq i i), neg_add_cancel, zpow_zero,
    one_pow, mul_one]

/-- A reflection keeps an edge of Cartan type at its index. -/
theorem reflect_edge_eq (hq : ∀ a b, q a b ≠ 0) {i a : ι} (ha : a ≠ i)
    (he : q i a * q a i = q i i ^ (-(stringLength q i a : ℤ))) :
    reflect q i i a * reflect q i a i = q i a * q a i := by
  rw [reflect_edge_self hq ha, he, ← zpow_natCast, ← zpow_add₀ (hq i i), ← zpow_neg]
  congr 1
  push_cast
  ring

/-- The reflection at one of its indices keeps a pair of Cartan type. -/
theorem IsCartanPair.reflect (hq : IsLargeBraiding q) {i j : ι} (hij : i ≠ j) (hi : q i i ≠ 1)
    (h : IsCartanPair q i j) :
    IsCartanPair (Pointed.reflect q i) i j := by
  obtain ⟨-, he⟩ := h.edge hq hi
  obtain ⟨a, b, hab, ha, hb, hz, h1, h2⟩ := h
  refine ⟨a, b, hab, ha, hb, hz, ?_, ?_⟩
  · rw [reflect_edge_eq hq.ne_zero hij.symm he, reflect_diag, h1]
  · rw [reflect_edge_eq hq.ne_zero hij.symm he, reflect_diag_of_edge hq.ne_zero hij.symm he, h2]

/-- The bound of the entries of a large braiding passes to its reflections. -/
theorem reflect_pow_eq_one {e : ℕ} (h : ∀ a b, q a b ^ e = 1) (i a b : ι) :
    reflect q i a b ^ e = 1 := by
  simp only [reflect, bichar, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun x _ => Finset.prod_eq_one fun y _ => ?_
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h, one_zpow]

omit [DecidableEq ι] in
/-- There are only finitely many braidings with entries of bounded order. -/
theorem finite_setOf_pow_eq_one {e : ℕ} (he : 0 < e) :
    {f : ι → ι → k | ∀ a b, f a b ^ e = 1}.Finite := by
  classical
  refine (Set.Finite.pi' fun _ : ι => Set.Finite.pi' fun _ : ι =>
    (Polynomial.nthRootsFinset e (1 : k)).finite_toSet).subset fun f hf a b => ?_
  exact (Polynomial.mem_nthRootsFinset he 1).2 (hf a b)

variable [CharZero k] [Module.Finite k (NullQuotient q)]

/-- **Pairs**: any two indices are of Cartan type, with entries of product at most three. -/
theorem isCartanPair (hq : IsLargeBraiding q) {i j : ι} (hij : i ≠ j) : IsCartanPair q i j := by
  obtain ⟨e, he, hep, hqe⟩ := id hq
  obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → ι, ∀ n, σ n = if Even n then i else j := ⟨_, fun _ => rfl⟩
  have hσ2 : ∀ n d, σ (n + 2 * d) = σ n := fun n d => by simp [hσ, parity_simps]
  have hσne : ∀ n, σ (n + 1) ≠ σ n := fun n => by
    by_cases hn : Even n <;> simp [hσ, hn, parity_simps, hij, hij.symm]
  obtain ⟨f, hf0, hfs⟩ : ∃ f : ℕ → ι → ι → k, f 0 = q ∧ ∀ n, f (n + 1) = reflect (f n) (σ n) :=
    ⟨fun n => Nat.rec q (fun m p => reflect p (σ m)) n, rfl, fun _ => rfl⟩
  have hinv : ∀ n, (∀ a b, f n a b ^ e = 1) ∧ Module.Finite k (NullQuotient (f n)) := by
    intro n
    induction n with
    | zero => exact hf0 ▸ ⟨hqe, inferInstance⟩
    | succ n ih =>
      have := ih.2
      rw [hfs]
      exact ⟨fun a b => reflect_pow_eq_one ih.1 _ a b,
        (exists_hilbert_factor ⟨e, he, hep, ih.1⟩).1⟩
  have hfin : ∀ n, Module.Finite k (NullQuotient (f n)) := fun n => (hinv n).2
  have hlarge : ∀ n, IsLargeBraiding (f n) := fun n => ⟨e, he, hep, (hinv n).1⟩
  have hne : ∀ n a, f n a a ≠ 1 := fun n a => by have := hfin n; exact diag_ne_one a
  have hback : ∀ n, reflect (f (n + 1)) (σ n) = f n := fun n => by
    rw [hfs, reflect_reflect (hlarge n) (hne n _)]
  -- the orbit is periodic
  obtain ⟨d, hd, hper⟩ : ∃ d, 0 < d ∧ ∀ n, f (n + 2 * d) = f n := by
    have hrange : (Set.range fun n => f (2 * n)).Finite :=
      (finite_setOf_pow_eq_one (k := k) (ι := ι) he).subset
        (Set.range_subset_iff.2 fun n => (hinv _).1)
    obtain ⟨m, -, l, -, hne', heq⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo
      (f := fun n => f (2 * n)) (fun n _ => Set.mem_range_self n) hrange
    wlog hlt : m < l generalizing m l
    · exact this l m hne'.symm heq.symm (by omega)
    refine ⟨l - m, by omega, fun n => ?_⟩
    have hdown : ∀ p, p ≤ 2 * m → f (2 * m - p + 2 * (l - m)) = f (2 * m - p) := by
      intro p
      induction p with
      | zero =>
        intro _
        rw [Nat.sub_zero, heq]
        congr 1
        omega
      | succ p ih =>
        intro hp
        rw [← hback (2 * m - (p + 1)), ← hback (2 * m - (p + 1) + 2 * (l - m)), hσ2,
          show 2 * m - (p + 1) + 2 * (l - m) + 1 = 2 * m - p + 2 * (l - m) by omega,
          show 2 * m - (p + 1) + 1 = 2 * m - p by omega, ih (by omega)]
    induction n with
    | zero => simpa using hdown (2 * m) le_rfl
    | succ n ih => rw [hfs, add_right_comm, hfs, hσ2, ih]
  -- a pair of Cartan type anywhere comes back to the start
  have hpair : ∀ n, IsCartanPair (f n) (σ n) (σ (n + 1)) → IsCartanPair q i j := by
    intro n
    induction n with
    | zero => simp [hσ, hf0]
    | succ n ih =>
      intro h
      have h' := h.symm
      rw [show n + 1 + 1 = n + 2 * 1 by ring, hσ2] at h'
      have := h'.reflect (hlarge _) (hσne n).symm (hne _ _)
      rw [hback] at this
      exact ih this
  by_contra hcon
  set c : ℕ → ℕ := fun n => stringLength (f n) (σ n) (σ (n + 1)) with hc
  set y : ℕ → ℚ := fun n => centre (f n) (σ (n + 1)) with hy
  have hy0 : ∀ n, 0 < y n := fun n => by have := hfin n; exact centre_pos _
  have hc0 : ∀ n, 1 ≤ c n := fun n => Nat.one_le_iff_ne_zero.2 fun h =>
    hcon (hpair n (isCartanPair_of_stringLength_eq_zero (hlarge n) (hne n _) h))
  have hnext : ∀ n, stringLength (f (n + 1)) (σ n) (σ (n + 1)) = c n := fun n => by
    rw [hfs, stringLength_reflect (hlarge n) (hne n _) _ (hσne n)]
  have hbig : ∀ n, 3 < c n ∨ 3 < c (n + 1) ∨ 3 < c n * c (n + 1) := fun n => by
    by_contra! hle
    obtain ⟨hle1, hle2, hle3⟩ := hle
    refine hcon (hpair (n + 1) ?_)
    have h' := isCartanPair_of_stringLength_le (hlarge (n + 1)) (hne _ (σ (n + 1)))
      (hne _ (σ (n + 2 * 1))) hle2 (by rw [hσ2]; exact (hnext n).le.trans hle1)
      (by rw [hσ2, hnext, mul_comm]; simpa only [hc, show n + 1 + 1 = n + 2 * 1 by ring, hσ2]
        using hle3)
    exact h'
  have hrec : ∀ m, (c (m + 1) : ℚ) * y (m + 1) < y (m + 2) + y m := by
    intro m
    have := hfin (m + 1)
    have hN : (11 : ℚ) ≤ orderOf (f (m + 1) (σ (m + 1)) (σ (m + 1))) := by
      exact_mod_cast ((hlarge (m + 1)).orderOf_diag (hne _ _)).1
    have hs := centre_reflect_self (hlarge (m + 1)) (σ (m + 1))
    rw [← hfs (m + 1)] at hs
    have h2 : y (m + 2) = centre (f (m + 2)) (σ (m + 1)) := by
      simp only [hy]
      rw [show m + 2 + 1 = m + 1 + 2 * 1 by ring, hσ2]
    have h0 : y m = centre (f (m + 1)) (σ (m + 1)) := by
      have := hfin m
      rw [hfs m, centre_reflect_of_ne (hlarge m) (hσne m)]
    have hterm : (c (m + 1) : ℚ) * y (m + 1) ≤ ∑ a ∈ Finset.univ.erase (σ (m + 1)),
        (stringLength (f (m + 1)) (σ (m + 1)) a : ℚ) * centre (f (m + 1)) a :=
      Finset.single_le_sum (f := fun a =>
          (stringLength (f (m + 1)) (σ (m + 1)) a : ℚ) * centre (f (m + 1)) a)
        (fun a _ => mul_nonneg (Nat.cast_nonneg _) (centre_pos a).le)
        (Finset.mem_erase.2 ⟨hσne (m + 1), Finset.mem_univ _⟩)
    rw [show m + 1 + 1 = m + 2 by ring] at hs
    linarith
  -- periodicity of the two sequences
  have hcper : Function.Periodic c (2 * d) := fun n => by
    simp only [hc, hper, add_right_comm n (2 * d) 1, hσ2]
  have hyper : Function.Periodic y (2 * d) := fun n => by
    simp only [hy, hper, add_right_comm n (2 * d) 1, hσ2]
  have hmod : ∀ n, c (n % (2 * d)) = c n ∧ y (n % (2 * d)) = y n :=
    fun n => ⟨hcper.map_mod_nat n, hyper.map_mod_nat n⟩
  obtain ⟨n₀, hn₀⟩ : ∃ n, c n ≠ 1 := by
    by_contra! hall
    have := hbig 0
    rw [hall 0, hall 1] at this
    omega
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image
    ((Finset.range (2 * d)).filter fun n => c n ≠ 1) y
    ⟨n₀ % (2 * d), Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.mod_lt _ (by omega)),
      by rwa [(hmod n₀).1]⟩⟩
  obtain ⟨m, hm⟩ : ∃ m, M + 2 * d = m + 2 := ⟨M + 2 * d - 2, by omega⟩
  have hcM : 2 ≤ c (m + 2) := by
    rw [← hm, hcper]
    have := hc0 M
    have := (Finset.mem_filter.1 hM).2
    omega
  set Y := y (m + 2) with hY
  have hle : ∀ n, c n ≠ 1 → y n ≤ Y := fun n hn => by
    rw [hY, ← hm, hyper, ← (hmod n).2]
    exact hmax _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.mod_lt _ (by omega)),
      by rwa [(hmod n).1]⟩)
  have hone : ∀ n, c (n + 1) = 1 → 4 ≤ c n ∧ 4 ≤ c (n + 2) ∧ y (n + 1) < 2 * Y := fun n hn => by
    have h1 := hbig n
    have h2 : 3 < c (n + 1) ∨ 3 < c (n + 2) ∨ 3 < c (n + 1) * c (n + 2) := hbig (n + 1)
    rw [hn] at h1 h2
    have h3 := hrec n
    rw [hn, Nat.cast_one, one_mul] at h3
    have h4 := hle n (by omega)
    have h5 := hle (n + 2) (by omega)
    exact ⟨by omega, by omega, by linarith⟩
  have hcY := hrec (m + 1)
  rw [show m + 1 + 1 = m + 2 by ring, show m + 1 + 2 = m + 3 by ring] at hcY
  have hY0 : 0 < Y := hy0 _
  by_cases hA : c (m + 1) = 1 ∨ c (m + 3) = 1
  · have h4 : (4 : ℚ) ≤ c (m + 2) := by
      refine Nat.cast_le.2 ?_
      rcases hA with hA | hA
      · exact (hone m hA).2.1
      · exact (hone (m + 2) hA).1
    have h1 : y (m + 1) < 2 * Y := by
      by_cases h : c (m + 1) = 1
      · exact (hone m h).2.2
      · linarith [hle _ h]
    have h3 : y (m + 3) < 2 * Y := by
      by_cases h : c (m + 3) = 1
      · exact (hone (m + 2) h).2.2
      · linarith [hle _ h]
    nlinarith
  · rw [not_or] at hA
    have h2 : (2 : ℚ) ≤ c (m + 2) := by exact_mod_cast hcM
    nlinarith [hle _ hA.1, hle _ hA.2]

end GarsideBaxter.FiniteGeneration.Pointed

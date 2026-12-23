import Canon.LambdaLattice.StronglyAmenable
import Canon.Lemmas.TensorTower.TemperleyLieb

/-!
# Extremality of the trace by mixing

The trace of a λ-lattice is extremal on a star-subalgebra `S` when every trace on `S` that is
positive and dominated by it is a multiple of it. This file gives a criterion and the facts
about the Temperley-Lieb algebras of modulus `2` that verify it.

* Positive functionals: a linear functional that is real and non-negative on the elements
  `star x * x` is hermitian and satisfies the Cauchy-Schwarz inequality
  (`LambdaLattice.normSq_apply_le`).
* The criterion (`LambdaLattice.isExtremalOn_of_forall_exists_orthogonal`): if every element of
  trace zero of `S` has conjugates by isometries of `S` that are pairwise orthogonal for the
  trace, the trace is extremal on `S`.
* In the infinite tensor power of `M_2(ℂ)` the unitaries `1 - 2 e k` satisfy the relations of
  transpositions. Products of them conjugate `e k` to `e (k + 1)`, so on each Temperley-Lieb
  algebra every power of the shift is conjugation by a unitary of the Temperley-Lieb algebras
  (`TensorTower.exists_unitary_iterate_shift`), and far shifts of an element are independent of
  it for the trace (`TensorTower.tr_mul_of_mem_interval`).
-/

namespace LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-! ### Positive functionals -/

/-- A linear functional on a star-subalgebra whose values at the elements `star x * x` are real
takes real values at self-adjoint elements. -/
theorem im_apply_eq_zero_of_star_eq {S : StarSubalgebra ℂ 𝔄} (φ : S →ₗ[ℂ] ℂ)
    (hφ : ∀ x : S, ∃ r : ℝ, φ (star x * x) = r) {a : S} (ha : star a = a) : (φ a).im = 0 := by
  obtain ⟨r₁, hr₁⟩ := hφ (1 + a)
  obtain ⟨r₂, hr₂⟩ := hφ (1 - a)
  have e : a + a + a + a = star (1 + a) * (1 + a) - star (1 - a) * (1 - a) := by
    rw [star_add, star_sub, star_one, ha]
    noncomm_ring
  have h1 := congrArg φ e
  rw [map_add, map_add, map_add, map_sub, hr₁, hr₂] at h1
  have h2 := congrArg Complex.im h1
  simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, sub_zero] at h2
  linarith

/-- A linear functional on a star-subalgebra whose values at the elements `star x * x` are real
is hermitian: its value at `star z` is the conjugate of its value at `z`. -/
theorem apply_star_eq_conj {S : StarSubalgebra ℂ 𝔄} (φ : S →ₗ[ℂ] ℂ)
    (hφ : ∀ x : S, ∃ r : ℝ, φ (star x * x) = r) (z : S) :
    φ (star z) = (starRingEnd ℂ) (φ z) := by
  have h1 := im_apply_eq_zero_of_star_eq φ hφ (a := z + star z)
    (by rw [star_add, star_star, add_comm])
  have h2 := im_apply_eq_zero_of_star_eq φ hφ (a := Complex.I • (z - star z))
    (by rw [star_smul, star_sub, star_star, Complex.star_def, Complex.conj_I, neg_smul,
      ← smul_neg, neg_sub])
  rw [map_add] at h1
  rw [map_smul, map_sub, smul_eq_mul] at h2
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.sub_re,
    Complex.sub_im, zero_mul, one_mul, zero_add] at h1 h2
  apply Complex.ext
  · rw [Complex.conj_re]
    linarith
  · rw [Complex.conj_im]
    linarith

/-- The Cauchy-Schwarz inequality for a linear functional `φ` on a star-subalgebra that is real
and non-negative at the elements `star x * x`: `|φ z|² ≤ φ 1 * φ (star z * z)`. -/
theorem normSq_apply_le {S : StarSubalgebra ℂ 𝔄} (φ : S →ₗ[ℂ] ℂ)
    (hφ : ∀ x : S, ∃ r : ℝ, 0 ≤ r ∧ φ (star x * x) = r) (z : S) :
    Complex.normSq (φ z) ≤ (φ 1).re * (φ (star z * z)).re := by
  have hherm := apply_star_eq_conj φ (fun x => let ⟨r, _, h⟩ := hφ x; ⟨r, h⟩)
  have hC : 0 ≤ (φ 1).re := by
    obtain ⟨r, hr, h⟩ := hφ 1
    rw [star_one, one_mul] at h
    rw [h, Complex.ofReal_re]
    exact hr
  have key : ∀ t : ℝ, 0 ≤ (φ (star z * z)).re - 2 * t * Complex.normSq (φ z) +
      t ^ 2 * Complex.normSq (φ z) * (φ 1).re := by
    intro t
    obtain ⟨r, hr, hrx⟩ := hφ (z - ((t : ℂ) * φ z) • 1)
    have e : star (z - ((t : ℂ) * φ z) • (1 : S)) * (z - ((t : ℂ) * φ z) • 1) =
        star z * z - ((t : ℂ) * φ z) • star z - ((starRingEnd ℂ) ((t : ℂ) * φ z)) • z +
          ((starRingEnd ℂ) ((t : ℂ) * φ z) * ((t : ℂ) * φ z)) • 1 := by
      rw [star_sub, star_smul, star_one, sub_mul, mul_sub, mul_sub, smul_mul_assoc, one_mul,
        mul_smul_comm, mul_one, smul_mul_smul_comm, one_mul, Complex.star_def]
      abel
    rw [e, map_add, map_sub, map_sub, map_smul, map_smul, map_smul, hherm] at hrx
    have h1 := congrArg Complex.re hrx
    rw [Complex.ofReal_re] at h1
    have h2 : (φ (star z * z) - ((t : ℂ) * φ z) • (starRingEnd ℂ) (φ z) -
        (starRingEnd ℂ) ((t : ℂ) * φ z) • φ z +
        ((starRingEnd ℂ) ((t : ℂ) * φ z) * ((t : ℂ) * φ z)) • φ 1).re =
        (φ (star z * z)).re - 2 * t * Complex.normSq (φ z) +
          t ^ 2 * Complex.normSq (φ z) * (φ 1).re := by
      simp only [smul_eq_mul, map_mul, Complex.conj_ofReal, Complex.add_re, Complex.sub_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
        Complex.mul_im, Complex.normSq_apply]
      ring
    rw [← h2, h1]
    exact hr
  rcases hC.eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
    by_contra hB
    have hB' : 0 < Complex.normSq (φ z) :=
      lt_of_le_of_ne (Complex.normSq_nonneg _) (fun h => hB h.symm.le)
    have := key (((φ (star z * z)).re + 1) / (2 * Complex.normSq (φ z)))
    rw [← h0, mul_zero, add_zero] at this
    have e : 2 * (((φ (star z * z)).re + 1) / (2 * Complex.normSq (φ z))) * Complex.normSq (φ z) =
        (φ (star z * z)).re + 1 := by
      field_simp
    rw [e] at this
    linarith
  · have := key (1 / (φ 1).re)
    have e : (φ (star z * z)).re - 2 * (1 / (φ 1).re) * Complex.normSq (φ z) +
        (1 / (φ 1).re) ^ 2 * Complex.normSq (φ z) * (φ 1).re =
        (φ (star z * z)).re - Complex.normSq (φ z) / (φ 1).re := by
      field_simp
      ring
    rw [e] at this
    have h3 : Complex.normSq (φ z) / (φ 1).re ≤ (φ (star z * z)).re := by linarith
    rw [div_le_iff₀ hpos] at h3
    linarith

/-! ### A mixing criterion for extremality -/

/-- **A mixing criterion for extremality of the trace.** Suppose that for every `y` of trace zero
in the star-subalgebra `S` there are isometries `v 0, v 1, …` in `S` whose conjugates
`v n * y * star (v n)` are pairwise orthogonal for the trace. Then the trace of the λ-lattice is
extremal on `S`: a trace on `S` dominated by it takes the same value at `y` as at the average of
`N` conjugates, whose square has trace `tr (star y * y) / N`. -/
theorem isExtremalOn_of_forall_exists_orthogonal (L : LambdaLattice 𝔄) (S : StarSubalgebra ℂ 𝔄)
    (h : ∀ y ∈ S, L.tr y = 0 → ∃ v : ℕ → 𝔄, (∀ n, v n ∈ S) ∧ (∀ n, star (v n) * v n = 1) ∧
      ∀ n m, n ≠ m → L.tr (star (v n * y * star (v n)) * (v m * y * star (v m))) = 0) :
    L.IsExtremalOn S := by
  intro φ hφ hd
  have hpos : ∀ x : S, ∃ r : ℝ, 0 ≤ r ∧ φ (star x * x) = r := fun x => by
    obtain ⟨r, hr, hx⟩ := hd x
    exact ⟨r, hr.1, hx⟩
  have key : ∀ y : S, L.tr (y : 𝔄) = 0 → φ y = 0 := by
    intro y hy
    obtain ⟨v, hvS, hv1, hvo⟩ := h y y.2 hy
    let w : ℕ → S := fun n =>
      ⟨v n * y * star (v n), mul_mem (mul_mem (hvS n) y.2) (star_mem (hvS n))⟩
    have hφw : ∀ n, φ (w n) = φ y := by
      intro n
      have e1 : w n = ⟨v n, hvS n⟩ * (y * star (⟨v n, hvS n⟩ : S)) :=
        Subtype.ext (mul_assoc _ _ _)
      have e2 : star (⟨v n, hvS n⟩ : S) * ⟨v n, hvS n⟩ = 1 := Subtype.ext (hv1 n)
      rw [e1, hφ, mul_assoc, e2, mul_one]
    have htr : ∀ n, L.tr (star (w n : 𝔄) * (w n : 𝔄)) = L.tr (star (y : 𝔄) * y) := by
      intro n
      show L.tr (star (v n * y * star (v n)) * (v n * y * star (v n))) = _
      have e : star (v n * (y : 𝔄) * star (v n)) * (v n * y * star (v n)) =
          v n * (star (y : 𝔄) * y * star (v n)) := by
        rw [star_mul, star_mul, star_star]
        calc v n * (star (y : 𝔄) * star (v n)) * (v n * y * star (v n))
            = v n * (star (y : 𝔄) * (star (v n) * v n) * y * star (v n)) := by
              simp only [mul_assoc]
          _ = v n * (star (y : 𝔄) * y * star (v n)) := by rw [hv1 n, mul_one]
      rw [e, L.tr_mul_comm, mul_assoc, hv1 n, mul_one]
    have hsum : ∀ N : ℕ, (N : ℝ) ^ 2 * Complex.normSq (φ y) ≤
        (φ 1).re * (N * (L.tr (star (y : 𝔄) * y)).re) := by
      intro N
      have h1 : φ (∑ n ∈ Finset.range N, w n) = N * φ y := by
        rw [map_sum, Finset.sum_congr rfl (fun n _ => hφw n), Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
      have hzc : ((∑ n ∈ Finset.range N, w n : S) : 𝔄) = ∑ n ∈ Finset.range N, (w n : 𝔄) := by
        simp
      have h2 : L.tr (star ((∑ n ∈ Finset.range N, w n : S) : 𝔄) *
          ((∑ n ∈ Finset.range N, w n : S) : 𝔄)) = N * L.tr (star (y : 𝔄) * y) := by
        rw [hzc, star_sum, Finset.sum_mul_sum, map_sum]
        simp_rw [map_sum]
        rw [Finset.sum_congr rfl (fun n hn => Finset.sum_eq_single n
          (fun m _ hmn => hvo n m (Ne.symm hmn)) (fun hn' => absurd hn hn')),
          Finset.sum_congr rfl (fun n _ => htr n), Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
      have h3 := normSq_apply_le φ hpos (∑ n ∈ Finset.range N, w n)
      obtain ⟨r, hr, hrz⟩ := hd (∑ n ∈ Finset.range N, w n)
      have h4 : (L.tr (star ((∑ n ∈ Finset.range N, w n : S) : 𝔄) *
          ((∑ n ∈ Finset.range N, w n : S) : 𝔄))).re = N * (L.tr (star (y : 𝔄) * y)).re := by
        rw [h2, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
      have h5 : r ≤ N * (L.tr (star (y : 𝔄) * y)).re := by
        rw [← h4]
        exact hr.2
      rw [h1, hrz, Complex.ofReal_re, Complex.normSq_mul, Complex.normSq_natCast] at h3
      have hC : 0 ≤ (φ 1).re := by
        obtain ⟨r', hr', h'⟩ := hpos 1
        rw [star_one, one_mul] at h'
        rw [h', Complex.ofReal_re]
        exact hr'
      calc (N : ℝ) ^ 2 * Complex.normSq (φ y) = N * N * Complex.normSq (φ y) := by ring
        _ ≤ (φ 1).re * r := h3
        _ ≤ (φ 1).re * (N * (L.tr (star (y : 𝔄) * y)).re) := mul_le_mul_of_nonneg_left h5 hC
    -- let `N` grow
    by_contra hne
    have hB : 0 < Complex.normSq (φ y) := Complex.normSq_pos.2 hne
    obtain ⟨N, hN⟩ := exists_nat_gt ((φ 1).re * (L.tr (star (y : 𝔄) * y)).re / Complex.normSq (φ y))
    have hN0 : (0 : ℝ) < N + 1 := by positivity
    have h6 := hsum (N + 1)
    rw [div_lt_iff₀ hB] at hN
    push_cast at h6
    nlinarith
  refine ⟨φ 1, fun x => ?_⟩
  have hx0 : L.tr ((x - L.tr (x : 𝔄) • (1 : S) : S) : 𝔄) = 0 := by
    show L.tr ((x : 𝔄) - L.tr (x : 𝔄) • (1 : 𝔄)) = 0
    rw [map_sub, map_smul, L.tr_one, smul_eq_mul, mul_one, sub_self]
  have h1 := key _ hx0
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h1
  rw [h1, mul_comm]

end LambdaLattice

namespace TensorTower

/-! ### The Temperley-Lieb algebra of modulus `2`: transpositions -/

/-- The self-adjoint unitary `1 - 2 e k` of the infinite tensor power of `M_2(ℂ)`. It exchanges
the sites `k - 1` and `k`, up to a twist, and these unitaries satisfy the relations of the
transpositions of adjacent sites. -/
noncomputable def twist (k : ℕ) : TensorTower 2 := 1 - jones 2 k - jones 2 k

/-- `1 - 2 e k` is self-adjoint. -/
theorem star_twist {k : ℕ} (hk : 1 ≤ k) : star (twist k) = twist k := by
  unfold twist
  rw [star_sub, star_sub, star_one, (isStarProjection_jones k hk).isSelfAdjoint.star_eq]

/-- `1 - 2 e k` is an involution. -/
theorem twist_mul_twist {k : ℕ} (hk : 1 ≤ k) : twist k * twist k = 1 := by
  have h := (isStarProjection_jones (n := 2) k hk).isIdempotentElem.eq
  unfold twist
  have e : (1 - jones 2 k - jones 2 k) * (1 - jones 2 k - jones 2 k) =
      1 - (jones 2 k + jones 2 k + jones 2 k + jones 2 k) +
        (jones 2 k * jones 2 k + jones 2 k * jones 2 k + jones 2 k * jones 2 k +
          jones 2 k * jones 2 k) := by
    noncomm_ring
  rw [e, h]
  abel

/-- `1 - 2 e k` lies in the Temperley-Lieb algebra of `[i, j)` for `i < k < j`. -/
theorem twist_mem_tl {i j k : ℕ} (h1 : i + 1 ≤ k) (h2 : k + 1 ≤ j) : twist k ∈ tl 2 i j :=
  sub_mem (sub_mem (one_mem _) (jones_mem_tl h1 h2)) (jones_mem_tl h1 h2)

/-- `1 - 2 e k` commutes with `e m` when `k + 2 ≤ m`. -/
theorem twist_mul_jones_comm {k m : ℕ} (hk : 1 ≤ k) (hkm : k + 2 ≤ m) :
    twist k * jones 2 m = jones 2 m * twist k := by
  have h := jones_mul_comm (n := 2) k m hk hkm
  unfold twist
  rw [sub_mul, sub_mul, mul_sub, mul_sub, one_mul, mul_one, h]

/-- `1 - 2 e m` commutes with `e k` when `k + 2 ≤ m`. -/
theorem twist_mul_jones_comm' {k m : ℕ} (hk : 1 ≤ k) (hkm : k + 2 ≤ m) :
    twist m * jones 2 k = jones 2 k * twist m := by
  have h := jones_mul_comm (n := 2) k m hk hkm
  unfold twist
  rw [sub_mul, sub_mul, mul_sub, mul_sub, one_mul, mul_one, h]

/-- Four times `e k e (k + 1) e k` is `e k`. -/
theorem four_jones_mul_jones_succ_mul_jones {k : ℕ} (hk : 1 ≤ k) :
    jones 2 k * jones 2 (k + 1) * jones 2 k + jones 2 k * jones 2 (k + 1) * jones 2 k +
      jones 2 k * jones 2 (k + 1) * jones 2 k + jones 2 k * jones 2 (k + 1) * jones 2 k =
        jones 2 k := by
  rw [jones_mul_jones_succ_mul_jones k hk, ← add_smul, ← add_smul, ← add_smul]
  norm_num

/-- Four times `e (k + 1) e k e (k + 1)` is `e (k + 1)`. -/
theorem four_jones_succ_mul_jones_mul_jones_succ {k : ℕ} (hk : 1 ≤ k) :
    jones 2 (k + 1) * jones 2 k * jones 2 (k + 1) + jones 2 (k + 1) * jones 2 k * jones 2 (k + 1) +
      jones 2 (k + 1) * jones 2 k * jones 2 (k + 1) +
        jones 2 (k + 1) * jones 2 k * jones 2 (k + 1) = jones 2 (k + 1) := by
  rw [jones_succ_mul_jones_mul_jones_succ k hk, ← add_smul, ← add_smul, ← add_smul]
  norm_num

/-- The braid relation: conjugating `e k` by `1 - 2 e (k + 1)` gives the same as conjugating
`e (k + 1)` by `1 - 2 e k`. -/
theorem twist_succ_mul_jones_mul_twist_succ {k : ℕ} (hk : 1 ≤ k) :
    twist (k + 1) * jones 2 k * twist (k + 1) = twist k * jones 2 (k + 1) * twist k := by
  have h1 := four_jones_mul_jones_succ_mul_jones hk
  have h2 := four_jones_succ_mul_jones_mul_jones_succ hk
  unfold twist
  have e1 : (1 - jones 2 (k + 1) - jones 2 (k + 1)) * jones 2 k *
      (1 - jones 2 (k + 1) - jones 2 (k + 1)) =
      jones 2 k - (jones 2 (k + 1) * jones 2 k + jones 2 (k + 1) * jones 2 k) -
        (jones 2 k * jones 2 (k + 1) + jones 2 k * jones 2 (k + 1)) +
        (jones 2 (k + 1) * jones 2 k * jones 2 (k + 1) +
          jones 2 (k + 1) * jones 2 k * jones 2 (k + 1) +
          jones 2 (k + 1) * jones 2 k * jones 2 (k + 1) +
          jones 2 (k + 1) * jones 2 k * jones 2 (k + 1)) := by
    noncomm_ring
  have e2 : (1 - jones 2 k - jones 2 k) * jones 2 (k + 1) * (1 - jones 2 k - jones 2 k) =
      jones 2 (k + 1) - (jones 2 k * jones 2 (k + 1) + jones 2 k * jones 2 (k + 1)) -
        (jones 2 (k + 1) * jones 2 k + jones 2 (k + 1) * jones 2 k) +
        (jones 2 k * jones 2 (k + 1) * jones 2 k + jones 2 k * jones 2 (k + 1) * jones 2 k +
          jones 2 k * jones 2 (k + 1) * jones 2 k + jones 2 k * jones 2 (k + 1) * jones 2 k) := by
    noncomm_ring
  rw [e1, e2, h1, h2]
  abel

/-- The product `(1 - 2 e (i + 1)) (1 - 2 e (i + 2)) ⋯ (1 - 2 e (i + l))`: a cyclic permutation
of the sites `i, …, i + l`, up to twists. -/
noncomputable def cycle (i : ℕ) : ℕ → TensorTower 2
  | 0 => 1
  | l + 1 => cycle i l * twist (i + l + 1)

/-- The empty product is the unit. -/
theorem cycle_zero (i : ℕ) : cycle i 0 = 1 := rfl

/-- The recursion for the cyclic permutations. -/
theorem cycle_succ (i l : ℕ) : cycle i (l + 1) = cycle i l * twist (i + l + 1) := rfl

/-- The cyclic permutation of the sites `i, …, i + l` lies in the Temperley-Lieb algebra of
`[i, j)` for `j > i + l`. -/
theorem cycle_mem_tl (i l : ℕ) {j : ℕ} (hj : i + l + 1 ≤ j) : cycle i l ∈ tl 2 i j := by
  induction l with
  | zero => exact one_mem _
  | succ l ih =>
    rw [cycle_succ]
    exact mul_mem (ih (by omega)) (twist_mem_tl (by omega) (by omega))

/-- The cyclic permutations are isometries. -/
theorem star_cycle_mul_cycle (i l : ℕ) : star (cycle i l) * cycle i l = 1 := by
  induction l with
  | zero => rw [cycle_zero, star_one, one_mul]
  | succ l ih =>
    rw [cycle_succ, star_mul, star_twist (by omega), mul_assoc, ← mul_assoc (star (cycle i l)), ih,
      one_mul, twist_mul_twist (by omega)]

/-- The cyclic permutations are unitary. -/
theorem cycle_mul_star_cycle (i l : ℕ) : cycle i l * star (cycle i l) = 1 := by
  induction l with
  | zero => rw [cycle_zero, star_one, one_mul]
  | succ l ih =>
    rw [cycle_succ, star_mul, star_twist (by omega), mul_assoc, ← mul_assoc (twist (i + l + 1)),
      twist_mul_twist (by omega), one_mul, ih]

/-- The cyclic permutation of the sites `i, …, i + l` commutes with `e k` for `k ≥ i + l + 2`. -/
theorem cycle_mul_jones_comm (i l : ℕ) {k : ℕ} (hk : i + l + 2 ≤ k) :
    cycle i l * jones 2 k = jones 2 k * cycle i l := by
  induction l with
  | zero => rw [cycle_zero, one_mul, mul_one]
  | succ l ih =>
    rw [cycle_succ, mul_assoc, twist_mul_jones_comm (by omega) (by omega), ← mul_assoc,
      ih (by omega), mul_assoc]

/-- Conjugation by the cyclic permutation of the sites `i, …, i + l` moves `e k` to `e (k + 1)`,
for `i < k < i + l`. -/
theorem cycle_mul_jones_mul_star_cycle (i l : ℕ) {k : ℕ} (h1 : i + 1 ≤ k) (h2 : k + 1 ≤ i + l) :
    cycle i l * jones 2 k * star (cycle i l) = jones 2 (k + 1) := by
  induction l with
  | zero => omega
  | succ l ih =>
    rw [cycle_succ, star_mul, star_twist (by omega)]
    rcases Nat.lt_or_ge k (i + l) with hlt | hge
    · -- the last transposition commutes with `e k`
      calc cycle i l * twist (i + l + 1) * jones 2 k * (twist (i + l + 1) * star (cycle i l))
          = cycle i l * (twist (i + l + 1) * jones 2 k) * twist (i + l + 1) * star (cycle i l) := by
            simp only [mul_assoc]
        _ = cycle i l * jones 2 k * (twist (i + l + 1) * twist (i + l + 1)) * star (cycle i l) := by
            rw [twist_mul_jones_comm' (by omega) (by omega)]
            simp only [mul_assoc]
        _ = jones 2 (k + 1) := by
            rw [twist_mul_twist (by omega), mul_one]
            exact ih (by omega)
    · -- `k = i + l`
      have hk : k = i + l := by omega
      subst hk
      obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
      have hb := twist_succ_mul_jones_mul_twist_succ (k := i + (l' + 1)) (by omega)
      calc cycle i (l' + 1) * twist (i + (l' + 1) + 1) * jones 2 (i + (l' + 1)) *
            (twist (i + (l' + 1) + 1) * star (cycle i (l' + 1)))
          = cycle i (l' + 1) * (twist (i + (l' + 1) + 1) * jones 2 (i + (l' + 1)) *
              twist (i + (l' + 1) + 1)) * star (cycle i (l' + 1)) := by
            simp only [mul_assoc]
        _ = cycle i (l' + 1) * (twist (i + (l' + 1)) * jones 2 (i + (l' + 1) + 1) *
              twist (i + (l' + 1))) * star (cycle i (l' + 1)) := by rw [hb]
        _ = cycle i l' * (twist (i + l' + 1) * twist (i + l' + 1)) * jones 2 (i + (l' + 1) + 1) *
              (twist (i + l' + 1) * twist (i + l' + 1)) * star (cycle i l') := by
            rw [cycle_succ, star_mul, star_twist (by omega)]
            simp only [mul_assoc, add_assoc]
        _ = jones 2 (i + (l' + 1) + 1) := by
            rw [twist_mul_twist (by omega), mul_one, mul_one,
              cycle_mul_jones_comm i l' (by omega), mul_assoc, cycle_mul_star_cycle, mul_one]

/-- On the Temperley-Lieb algebra of `[i, i + l)` the shift is conjugation by the cyclic
permutation of the sites `i, …, i + l`. -/
theorem cycle_mul_mul_star_cycle (i l : ℕ) {y : TensorTower 2} (hy : y ∈ tl 2 i (i + l)) :
    cycle i l * y * star (cycle i l) = shift 2 y := by
  induction hy using StarAlgebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨m, h1, h2, rfl⟩ := hy
    rw [cycle_mul_jones_mul_star_cycle i l h1 h2, shift_jones (by omega)]
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc,
      cycle_mul_star_cycle, map_smul, map_one]
  | add x y _ _ ihx ihy => rw [mul_add, add_mul, ihx, ihy, map_add]
  | mul x y _ _ ihx ihy =>
    rw [map_mul, ← ihx, ← ihy]
    calc cycle i l * (x * y) * star (cycle i l)
        = cycle i l * x * 1 * y * star (cycle i l) := by simp only [mul_assoc, one_mul]
      _ = cycle i l * x * star (cycle i l) * (cycle i l * y * star (cycle i l)) := by
          rw [← star_cycle_mul_cycle i l]
          simp only [mul_assoc]
  | star x _ ihx =>
    rw [map_star, ← ihx, star_mul, star_mul, star_star, mul_assoc]

/-- Powers of the shift move the Temperley-Lieb algebra of `[i, j)` to that of
`[i + s, j + s)`. -/
theorem iterate_shift_mem_tl (i j s : ℕ) {y : TensorTower 2} (hy : y ∈ tl 2 i j) :
    (shift 2)^[s] y ∈ tl 2 (i + s) (j + s) := by
  induction s with
  | zero => exact hy
  | succ s ih =>
    rw [Function.iterate_succ_apply']
    have h : shift 2 ((shift 2)^[s] y) ∈ (tl 2 (i + s) (j + s)).map (shift 2) := ⟨_, ih, rfl⟩
    rw [map_shift_tl] at h
    exact h

/-- Powers of the shift preserve the trace. -/
theorem tr_iterate_shift (s : ℕ) (y : TensorTower 2) : tr ((shift 2)^[s] y) = tr y := by
  induction s with
  | zero => rfl
  | succ s ih => rw [Function.iterate_succ_apply', tr_shift, ih]

/-- On the Temperley-Lieb algebra of `[i, j)` every power of the shift is conjugation by a
unitary of a Temperley-Lieb algebra with the same left end `i`. -/
theorem exists_unitary_iterate_shift (i j s : ℕ) :
    ∃ v : TensorTower 2, v ∈ tl 2 i (i + j + s + 1) ∧ star v * v = 1 ∧ v * star v = 1 ∧
      ∀ y ∈ tl 2 i j, v * y * star v = (shift 2)^[s] y := by
  induction s with
  | zero => exact ⟨1, one_mem _, by simp, by simp, fun y _ => by simp⟩
  | succ s ih =>
    obtain ⟨v, hv, hv1, hv2, hvy⟩ := ih
    refine ⟨cycle i (j + s) * v, mul_mem (cycle_mem_tl i (j + s) (by omega))
      (tl_mono _ _ _ _ le_rfl (by omega) hv), ?_, ?_, fun y hy => ?_⟩
    · rw [star_mul, mul_assoc, ← mul_assoc (star (cycle i (j + s))), star_cycle_mul_cycle,
        one_mul, hv1]
    · rw [star_mul, mul_assoc, ← mul_assoc v, hv2, one_mul, cycle_mul_star_cycle]
    · have hmem : v * y * star v ∈ tl 2 i (i + (j + s)) := by
        rw [hvy y hy]
        exact tl_mono _ _ _ _ (by omega) (by omega) (iterate_shift_mem_tl i j s hy)
      rw [Function.iterate_succ_apply', ← hvy y hy, ← cycle_mul_mul_star_cycle i (j + s) hmem,
        star_mul]
      simp only [mul_assoc]

/-- The trace is multiplicative on the algebras of two intervals of sites, the first ending
before the second begins. -/
theorem tr_mul_of_mem_interval {n : ℕ} [NeZero n] {p q r s : ℕ} (hqr : q ≤ r)
    {a b : TensorTower n} (ha : a ∈ interval n p q) (hb : b ∈ interval n r s) :
    tr (a * b) = tr a * tr b := by
  have h1 : cond (Finset.Ico p q) b ∈ loc n (Finset.Ico p q ∩ Finset.Ico r s) :=
    cond_mem_loc_inter _ hb
  have hempty : Finset.Ico p q ∩ Finset.Ico r s = ∅ := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_Ico, Finset.notMem_empty, iff_false]
    omega
  rw [hempty, loc_empty, StarSubalgebra.mem_bot] at h1
  obtain ⟨c, hc⟩ := h1
  have h2 : tr b = c := by
    rw [← tr_cond (Finset.Ico p q) b, ← hc, Algebra.algebraMap_eq_smul_one, map_smul, tr_one,
      smul_eq_mul, mul_one]
  rw [tr_mul_comm, ← tr_cond_mul (Finset.Ico p q) b ha, ← hc, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, map_smul, smul_eq_mul, h2, mul_comm]

end TensorTower

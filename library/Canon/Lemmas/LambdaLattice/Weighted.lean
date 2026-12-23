import Canon.Lemmas.TensorTower.Weighted
import Canon.Lemmas.LambdaLattice.Tensor
import Canon.Lemmas.LambdaLattice.OfCommutingSquares

/-!
# A λ-lattice of commuting squares without a trace

For `0 < t < 1` the interval algebras of the infinite tensor power of `M_2(ℂ)`, with the
expectations that integrate out a site against the diagonal state of weights `1 - s`, `s`
(horizontal) or `s`, `1 - s` (vertical), where `s` is `t` at the even sites and `1 - t` at the
odd ones, and with the projections onto the weighted entangled vectors of neighbouring sites,
form a standard λ-lattice of commuting squares of modulus `(t (1 - t))^(-1/2)`. For `t = 1/2`
it is the tensor λ-lattice of modulus `2`; for `t ≠ 1/2` the two states of `A 0 1` differ, so
no trace is preserved by all the expectations.

## Main definitions

* `CommutingSquareLattice.weighted t ht ht'`: the weighted tensor lattice.
-/

open Module TensorTower

namespace CommutingSquareLattice

/-- The horizontal expectation of the weighted tensor lattice: integrate out the site `j`
against the horizontal density. -/
noncomputable def weightedCondR (t : ℝ) (i j : ℕ) :
    interval 2 i (j + 1) →ₗ[ℂ] interval 2 i j where
  toFun x := ⟨TensorTower.cond (Finset.Ico i j) ((x : TensorTower 2) * hdens t j), cond_mem_loc _ _⟩
  map_add' x y := Subtype.ext (by
    show TensorTower.cond _ (((x : TensorTower 2) + (y : TensorTower 2)) * hdens t j) =
      TensorTower.cond _ ((x : TensorTower 2) * hdens t j) +
        TensorTower.cond _ ((y : TensorTower 2) * hdens t j)
    rw [add_mul, map_add])
  map_smul' c x := Subtype.ext (by
    show TensorTower.cond _ ((c • (x : TensorTower 2)) * hdens t j) =
      c • TensorTower.cond _ ((x : TensorTower 2) * hdens t j)
    rw [smul_mul_assoc, map_smul])

/-- The vertical expectation of the weighted tensor lattice: integrate out the site `i` against
the vertical density. -/
noncomputable def weightedCondL (t : ℝ) (i j : ℕ) :
    interval 2 i j →ₗ[ℂ] interval 2 (i + 1) j where
  toFun x := ⟨TensorTower.cond (Finset.Ico (i + 1) j) ((x : TensorTower 2) * vdens t i), cond_mem_loc _ _⟩
  map_add' x y := Subtype.ext (by
    show TensorTower.cond _ (((x : TensorTower 2) + (y : TensorTower 2)) * vdens t i) =
      TensorTower.cond _ ((x : TensorTower 2) * vdens t i) +
        TensorTower.cond _ ((y : TensorTower 2) * vdens t i)
    rw [add_mul, map_add])
  map_smul' c x := Subtype.ext (by
    show TensorTower.cond _ ((c • (x : TensorTower 2)) * vdens t i) =
      c • TensorTower.cond _ ((x : TensorTower 2) * vdens t i)
    rw [smul_mul_assoc, map_smul])

/-- The constant `λ = d⁻²` of the weighted tensor lattice is `t (1 - t)`. -/
theorem inv_sqrt_inv_sq {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    (((Real.sqrt (t * (1 - t)))⁻¹ : ℝ) : ℂ)⁻¹ ^ 2 = ((t * (1 - t) : ℝ) : ℂ) := by
  rw [Complex.ofReal_inv, inv_inv, ← Complex.ofReal_pow,
    Real.sq_sqrt (mul_nonneg ht.le (by linarith))]

/-- **The weighted tensor lattice.** For `0 < t < 1`: `A i j` is the algebra of the sites
`i, …, j - 1` of the infinite tensor power of `M_2(ℂ)`; the horizontal expectation integrates
out the last site, the vertical one the first site, against the diagonal states of weights
`1 - s`, `s` and `s`, `1 - s`, where `s` is `t` at the even sites and `1 - t` at the odd ones;
`e j` is the projection onto the vector `√(1 - s) |00⟩ + √s |11⟩` of the sites `j - 1`, `j`.
The modulus is `(t (1 - t))^(-1/2)`. -/
noncomputable def weighted (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    CommutingSquareLattice (TensorTower 2) where
  alg := interval 2
  condR := weightedCondR t
  condL := weightedCondL t
  e := wjones t
  modulus := (Real.sqrt (t * (1 - t)))⁻¹
  alg_eq_bot := interval_eq_bot
  alg_mono := interval_mono
  nontrivial := (LambdaLattice.tensorLattice 2).nontrivial
  alg_finite := fun _ _ => inferInstance
  exists_mem_alg := exists_mem_interval
  condR_of_mem i j x hx := by
    have hs : (((2 * (1 - wt t j) : ℝ) : ℂ)) + ((2 * wt t j : ℝ) : ℂ) = 2 := by
      rw [← Complex.ofReal_add]
      have : (2 * (1 - wt t j) + 2 * wt t j : ℝ) = 2 := by ring
      rw [this]
      norm_num
    exact cond_mul_diag_of_mem (by simp) hs hx
  condR_mul_mul i j a b x y h := by
    show TensorTower.cond _ ((y : TensorTower 2) * hdens t j) =
      (a : TensorTower 2) * TensorTower.cond _ ((x : TensorTower 2) * hdens t j) * (b : TensorTower 2)
    rw [h]
    exact cond_mul_mul_diag (by simp) _ _ a.2 b.2 _
  condR_nonneg i j x := by
    have h0 : 0 ≤ 2 * (1 - wt t j) := by have := wt_lt_one ht ht' j; linarith
    have h1 : 0 ≤ 2 * wt t j := by have := wt_pos ht ht' j; linarith
    obtain ⟨y, hy, h⟩ := (LambdaLattice.tensorLattice 2).exists_cond_star_mul_self i j
      ((x : TensorTower 2) * diag j (Real.sqrt (2 * (1 - wt t j)) : ℝ) (Real.sqrt (2 * wt t j) : ℝ))
    refine ⟨⟨y, hy⟩, Subtype.ext ?_⟩
    show TensorTower.cond (Finset.Ico i j)
      (star (x : TensorTower 2) * (x : TensorTower 2) * hdens t j) = star y * y
    unfold hdens
    rw [cond_star_mul_self_diag (by simp) h0 h1]
    exact h
  condR_faithful i j x h := by
    have h0 : 0 < 2 * (1 - wt t j) := by have := wt_lt_one ht ht' j; linarith
    have h1 : 0 < 2 * wt t j := by have := wt_pos ht ht' j; linarith
    exact Subtype.ext (eq_zero_of_cond_star_mul_self_diag (S := Finset.Ico i j) (by simp) h0 h1
      (congrArg Subtype.val h))
  condL_of_mem i j x hx := by
    have hs : (((2 * wt t i : ℝ) : ℂ)) + ((2 * (1 - wt t i) : ℝ) : ℂ) = 2 := by
      rw [← Complex.ofReal_add]
      have : (2 * wt t i + 2 * (1 - wt t i) : ℝ) = 2 := by ring
      rw [this]
      norm_num
    exact cond_mul_diag_of_mem (by simp) hs hx
  condL_mul_mul i j a b x y h := by
    show TensorTower.cond _ ((y : TensorTower 2) * vdens t i) =
      (a : TensorTower 2) * TensorTower.cond _ ((x : TensorTower 2) * vdens t i) * (b : TensorTower 2)
    rw [h]
    exact cond_mul_mul_diag (by simp) _ _ a.2 b.2 _
  condL_nonneg i j x := by
    have h0 : 0 ≤ 2 * (1 - wt t i) := by have := wt_lt_one ht ht' i; linarith
    have h1 : 0 ≤ 2 * wt t i := by have := wt_pos ht ht' i; linarith
    obtain ⟨y, hy, h⟩ := (LambdaLattice.tensorLattice 2).exists_cond_star_mul_self (i + 1) j
      ((x : TensorTower 2) * diag i (Real.sqrt (2 * wt t i) : ℝ) (Real.sqrt (2 * (1 - wt t i)) : ℝ))
    refine ⟨⟨y, hy⟩, Subtype.ext ?_⟩
    show TensorTower.cond (Finset.Ico (i + 1) j)
      (star (x : TensorTower 2) * (x : TensorTower 2) * vdens t i) = star y * y
    unfold vdens
    rw [cond_star_mul_self_diag (by simp) h1 h0]
    exact h
  condL_faithful i j x h := by
    have h0 : 0 < 2 * (1 - wt t i) := by have := wt_lt_one ht ht' i; linarith
    have h1 : 0 < 2 * wt t i := by have := wt_pos ht ht' i; linarith
    exact Subtype.ext (eq_zero_of_cond_star_mul_self_diag (S := Finset.Ico (i + 1) j) (by simp)
      h1 h0 (congrArg Subtype.val h))
  condL_condR i j hij x := by
    refine Subtype.ext ?_
    show TensorTower.cond (Finset.Ico (i + 1) j) (TensorTower.cond (Finset.Ico i j) ((x : TensorTower 2) * hdens t j) *
        vdens t i) =
      TensorTower.cond (Finset.Ico (i + 1) j) (TensorTower.cond (Finset.Ico (i + 1) (j + 1)) ((x : TensorTower 2) *
        vdens t i) * hdens t j)
    have hv : vdens t i ∈ loc 2 (Finset.Ico i j) :=
      loc_mono (Finset.singleton_subset_iff.2 (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩))
        (vdens_mem_loc t i)
    have hh : hdens t j ∈ loc 2 (Finset.Ico (i + 1) (j + 1)) :=
      loc_mono (Finset.singleton_subset_iff.2 (Finset.mem_Ico.2 ⟨by omega, by omega⟩))
        (hdens_mem_loc t j)
    have h1 := cond_mul_mul (Finset.Ico i j) (one_mem _) hv ((x : TensorTower 2) * hdens t j)
    rw [one_mul, one_mul] at h1
    have h2 := cond_mul_mul (Finset.Ico (i + 1) (j + 1)) (one_mem _) hh
      ((x : TensorTower 2) * vdens t i)
    rw [one_mul, one_mul] at h2
    have hc : hdens t j * vdens t i = vdens t i * hdens t j :=
      diag_commute_diag (by omega) _ _ _ _
    rw [← h1, ← h2, cond_cond, cond_cond, mul_assoc, hc, ← mul_assoc]
    congr 2
    ext a
    simp only [Finset.mem_inter, Finset.mem_Ico]
    omega
  e_zero := wjones_zero t
  e_mem j hj := by
    obtain ⟨a, rfl⟩ : ∃ a, j = a + 1 := ⟨j - 1, by omega⟩
    rw [wjones_succ, Nat.add_sub_cancel]
    refine loc_mono ?_ (wjonesAt_mem_loc t a)
    intro m hm
    rw [Finset.mem_insert, Finset.mem_singleton] at hm
    rw [Finset.mem_Ico]
    omega
  e_isStarProjection j hj := by
    obtain ⟨a, rfl⟩ : ∃ a, j = a + 1 := ⟨j - 1, by omega⟩
    rw [wjones_succ]
    exact ⟨wjonesAt_mul_self ht ht' a, star_wjonesAt t a⟩
  e_mul_comm i j hi hij := by
    obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, j = b + 1 := ⟨j - 1, by omega⟩
    rw [wjones_succ, wjones_succ]
    refine commute_of_mem_loc ?_ (wjonesAt_mem_loc t a) (wjonesAt_mem_loc t b)
    rw [Finset.disjoint_left]
    intro m hm hm'
    rw [Finset.mem_insert, Finset.mem_singleton] at hm hm'
    omega
  modulus_pos := inv_pos.2 (Real.sqrt_pos.2 (mul_pos ht (by linarith)))
  e_mul_e_succ_mul_e j hj := by
    obtain ⟨a, rfl⟩ : ∃ a, j = a + 1 := ⟨j - 1, by omega⟩
    rw [wjones_succ, wjones_succ, inv_sqrt_inv_sq ht ht']
    exact wjonesAt_mul_wjonesAt_succ_mul_wjonesAt ht ht' a
  e_succ_mul_e_mul_e_succ j hj := by
    obtain ⟨a, rfl⟩ : ∃ a, j = a + 1 := ⟨j - 1, by omega⟩
    rw [wjones_succ, wjones_succ, inv_sqrt_inv_sq ht ht']
    exact wjonesAt_succ_mul_wjonesAt_mul_wjonesAt_succ ht ht' a
  e_mul_mul_e i j hij x := by
    show wjones t (j + 1) * (x : TensorTower 2) * wjones t (j + 1) =
      TensorTower.cond (Finset.Ico i j) ((x : TensorTower 2) * hdens t j) * wjones t (j + 1)
    rw [wjones_succ]
    have he : (Finset.Ico i (j + 1)).erase j = Finset.Ico i j := by
      ext a
      rw [Finset.mem_erase, Finset.mem_Ico, Finset.mem_Ico]
      omega
    rw [← he]
    exact wjonesAt_mul_mul_wjonesAt ht ht' (Finset.mem_Ico.2 ⟨hij, by omega⟩)
      (by rw [Finset.mem_Ico]; omega) x.2
  e_mul_mul_e' i j hi hij x := by
    obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
    show wjones t (a + 1) * (x : TensorTower 2) * wjones t (a + 1) =
      TensorTower.cond (Finset.Ico (a + 1 + 1) j) ((x : TensorTower 2) * vdens t (a + 1)) * wjones t (a + 1)
    rw [wjones_succ]
    have he : (Finset.Ico (a + 1) j).erase (a + 1) = Finset.Ico (a + 1 + 1) j := by
      ext b
      rw [Finset.mem_erase, Finset.mem_Ico, Finset.mem_Ico]
      omega
    rw [← he]
    exact wjonesAt_mul_mul_wjonesAt' ht ht' (by rw [Finset.mem_Ico]; omega)
      (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩) x.2
  finrank_alg_succ := finrank_interval_succ
  finrank_alg_mul_e i j hij := by
    obtain ⟨a, rfl⟩ : ∃ a, j = a + 1 := ⟨j - 1, by omega⟩
    have ha : a ∈ Finset.Ico i (a + 1 + 1) := Finset.mem_Ico.2 ⟨by omega, by omega⟩
    rw [wjones_succ, finrank_map_mulRight_wjonesAt ht ht' (interval 2 i (a + 1 + 1))
      (loc_mono (Finset.singleton_subset_iff.2 ha) (wroot_mem_loc t a))
      (loc_mono (Finset.singleton_subset_iff.2 ha) (wrootInv_mem_loc t a))]
    have h := finrank_interval_mul_jones (n := 2) i (a + 1) hij
    rwa [jones_of_pos (by omega : 1 ≤ a + 1), Nat.add_sub_cancel] at h
  condR_e i j hij x hx := by
    obtain ⟨a, rfl⟩ : ∃ a, j = a + 1 := ⟨j - 1, by omega⟩
    show TensorTower.cond (Finset.Ico i (a + 1)) ((x : TensorTower 2) * hdens t (a + 1)) = _
    rw [hx, wjones_succ, inv_sqrt_inv_sq ht ht']
    exact cond_wjonesAt_mul_hdens ht ht' (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
      (by rw [Finset.mem_Ico]; omega)
  condL_e i j hij x hx := by
    show TensorTower.cond (Finset.Ico (i + 1) j) ((x : TensorTower 2) * vdens t i) = _
    rw [hx, wjones_succ, inv_sqrt_inv_sq ht ht']
    exact cond_wjonesAt_mul_vdens ht ht' (by rw [Finset.mem_Ico]; omega)
      (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)

variable {t : ℝ} (ht : 0 < t) (ht' : t < 1)

/-- The modulus of the weighted tensor lattice is the inverse of `√(t * (1 - t))`. -/
@[simp] theorem weighted_modulus :
    (weighted t ht ht').modulus = (Real.sqrt (t * (1 - t)))⁻¹ := rfl

/-- The weighted tensor lattice is standard: algebras of disjoint intervals of sites commute. -/
theorem weighted_isStandard : (weighted t ht ht').IsStandard := by
  intro i j k l h1 h2 h3 x hx y hy
  exact interval_commute i j k l (by omega) hx hy

/-- The diagonal matrices at the site `0` lie in `A 0 1`. -/
theorem diag_mem_weighted_alg (c₀ c₁ : ℂ) : diag 0 c₀ c₁ ∈ (weighted t ht ht').alg 0 1 :=
  diag_mem_loc_of_mem (by simp) c₀ c₁

/-- The horizontal state of `A 0 1` has the weights `1 - t`, `t`. -/
theorem weighted_condR_diag (c₀ c₁ : ℂ) (x : (weighted t ht ht').alg 0 1)
    (hx : (x : TensorTower 2) = diag 0 c₀ c₁) :
    ((weighted t ht ht').condR 0 0 x : TensorTower 2) = ((1 - t) * c₀ + t * c₁) • 1 := by
  have h : ((weighted t ht ht').condR 0 0 x : TensorTower 2) =
      TensorTower.cond (Finset.Ico 0 0) ((x : TensorTower 2) * hdens t 0) := rfl
  rw [h, hx]
  unfold hdens
  rw [diag_mul_diag, cond_diag (by simp), wt_zero]
  congr 1
  push_cast
  ring

/-- The vertical state of `A 0 1` has the weights `t`, `1 - t`. -/
theorem weighted_condL_diag (c₀ c₁ : ℂ) (x : (weighted t ht ht').alg 0 1)
    (hx : (x : TensorTower 2) = diag 0 c₀ c₁) :
    ((weighted t ht ht').condL 0 1 x : TensorTower 2) = (t * c₀ + (1 - t) * c₁) • 1 := by
  have h : ((weighted t ht ht').condL 0 1 x : TensorTower 2) =
      TensorTower.cond (Finset.Ico (0 + 1) 1) ((x : TensorTower 2) * vdens t 0) := rfl
  rw [h, hx]
  unfold vdens
  rw [diag_mul_diag, cond_diag (by simp), wt_zero]
  congr 1
  push_cast
  ring

/-- Unless `t = 1/2`, the horizontal and the vertical state of `A 0 1` differ. -/
theorem exists_weighted_condR_ne_condL (h : t ≠ 1 / 2) :
    ∃ x : (weighted t ht ht').alg 0 1,
      ((weighted t ht ht').condR 0 0 x : TensorTower 2) ≠ (weighted t ht ht').condL 0 1 x := by
  refine ⟨⟨diag 0 1 0, diag_mem_weighted_alg ht ht' 1 0⟩, fun h' => h ?_⟩
  rw [weighted_condR_diag ht ht' 1 0 _ rfl, weighted_condL_diag ht ht' 1 0 _ rfl] at h'
  have h1 := congrArg TensorTower.tr h'
  rw [map_smul, map_smul, TensorTower.tr_one, smul_eq_mul, smul_eq_mul] at h1
  have h2 : ((1 - t : ℝ) : ℂ) = ((t : ℝ) : ℂ) := by
    push_cast
    linear_combination h1
  have h3 : 1 - t = t := Complex.ofReal_injective h2
  linarith

/-- A trace of the weighted tensor lattice forces `t = 1/2`: it takes the value `1 - t`, and
the value `t`, on the matrix unit `E₀₀` of the site `0`. -/
theorem eq_half_of_isTrace {tr : TensorTower 2 →ₗ[ℂ] ℂ} (h : (weighted t ht ht').IsTrace tr) :
    t = 1 / 2 := by
  by_contra hne
  let x : (weighted t ht ht').alg 0 1 := ⟨diag 0 1 0, diag_mem_weighted_alg ht ht' 1 0⟩
  have h1 := h.tr_condR 0 0 x
  have h2 := h.tr_condL 0 1 x
  rw [weighted_condR_diag ht ht' 1 0 x rfl, map_smul, h.tr_one] at h1
  rw [weighted_condL_diag ht ht' 1 0 x rfl, map_smul, h.tr_one] at h2
  have h3 : ((1 - t : ℝ) : ℂ) = ((t : ℝ) : ℂ) := by
    push_cast
    linear_combination h1 - h2
  have h4 : 1 - t = t := Complex.ofReal_injective h3
  exact hne (by linarith)

/-- For `t = 1/2` the weighted tensor lattice is the λ-lattice of commuting squares under the
tensor λ-lattice of modulus `2`. -/
theorem weighted_half :
    weighted (1 / 2) (by norm_num) (by norm_num) =
      (LambdaLattice.tensorLattice 2).toCommutingSquareLattice := by
  refine ext_of_er_el rfl wjones_half ?_ (fun i j x hx => ?_) (fun i j x hx => ?_)
  · show (Real.sqrt (1 / 2 * (1 - 1 / 2)))⁻¹ = ((2 : ℕ) : ℝ)
    have h : (1 / 2 * (1 - 1 / 2) : ℝ) = (1 / 2) ^ 2 := by norm_num
    rw [h, Real.sqrt_sq (by norm_num)]
    norm_num
  · rw [er_eq _ hx, (LambdaLattice.tensorLattice 2).toCommutingSquareLattice_er hx]
    show TensorTower.cond (Finset.Ico i j) (x * hdens (1 / 2) j) = TensorTower.cond _ x
    rw [hdens_half, mul_one]
  · rw [el_eq _ hx, (LambdaLattice.tensorLattice 2).toCommutingSquareLattice_el hx]
    show TensorTower.cond (Finset.Ico (i + 1) j) (x * vdens (1 / 2) i) = TensorTower.cond _ x
    rw [vdens_half, mul_one]

/-- **The weighted tensor lattice has a trace exactly for `t = 1/2`.** -/
theorem exists_isTrace_weighted_iff :
    (∃ tr, (weighted t ht ht').IsTrace tr) ↔ t = 1 / 2 := by
  constructor
  · rintro ⟨tr, h⟩
    exact eq_half_of_isTrace ht ht' h
  · rintro rfl
    exact (exists_toCommutingSquareLattice_eq_iff _).1 ⟨_, weighted_half.symm⟩

/-- The weighted tensor lattice lies under a tracial λ-lattice exactly for `t = 1/2`. -/
theorem exists_toCommutingSquareLattice_eq_weighted_iff :
    (∃ G : LambdaLattice (TensorTower 2), G.toCommutingSquareLattice = weighted t ht ht') ↔
      t = 1 / 2 := by
  rw [exists_toCommutingSquareLattice_eq_iff, exists_isTrace_weighted_iff]

/-- Every real number `d ≥ 2` is the modulus of a weighted tensor lattice. -/
theorem exists_weighted_modulus_eq {d : ℝ} (hd : 2 ≤ d) :
    ∃ (t : ℝ) (ht : 0 < t) (ht' : t < 1), (weighted t ht ht').modulus = d := by
  have hd0 : 0 < d := by linarith
  have h4 : 4 / d ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have hs0 : 0 ≤ 1 - 4 / d ^ 2 := by linarith
  have hs1 : Real.sqrt (1 - 4 / d ^ 2) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    have : 0 < 4 / d ^ 2 := by positivity
    linarith
  have hs2 : 0 ≤ Real.sqrt (1 - 4 / d ^ 2) := Real.sqrt_nonneg _
  refine ⟨(1 - Real.sqrt (1 - 4 / d ^ 2)) / 2, by linarith, by linarith, ?_⟩
  rw [weighted_modulus]
  have hprod : (1 - Real.sqrt (1 - 4 / d ^ 2)) / 2 * (1 - (1 - Real.sqrt (1 - 4 / d ^ 2)) / 2) =
      (d⁻¹) ^ 2 := by
    have hsq := Real.mul_self_sqrt hs0
    field_simp
    field_simp at hsq
    nlinarith
  rw [hprod, Real.sqrt_sq (inv_nonneg.2 hd0.le), inv_inv]

/-! ### Lattices whose two states of `A 0 1` differ -/

section General

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]

/-- If a normalised linear functional is preserved by the horizontal and by the vertical
expectation of `A 0 1` onto the scalars, then these agree at each element: both are its value
there. -/
theorem condR_eq_condL_of_tr (G : CommutingSquareLattice 𝔄) (tr : 𝔄 →ₗ[ℂ] ℂ) (h1 : tr 1 = 1)
    (x : G.alg 0 1) (hR : tr (G.condR 0 0 x : 𝔄) = tr (x : 𝔄))
    (hL : tr (G.condL 0 1 x : 𝔄) = tr (x : 𝔄)) :
    (G.condR 0 0 x : 𝔄) = G.condL 0 1 x := by
  have key : ∀ y : 𝔄, y ∈ (⊥ : StarSubalgebra ℂ 𝔄) → y = tr y • (1 : 𝔄) := by
    rintro y hy
    obtain ⟨c, rfl⟩ := StarSubalgebra.mem_bot.1 hy
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_eq_mul, mul_one]
  have hRb : (G.condR 0 0 x : 𝔄) ∈ (⊥ : StarSubalgebra ℂ 𝔄) :=
    G.alg_eq_bot 0 0 le_rfl ▸ (G.condR 0 0 x).2
  have hLb : (G.condL 0 1 x : 𝔄) ∈ (⊥ : StarSubalgebra ℂ 𝔄) :=
    G.alg_eq_bot 1 1 le_rfl ▸ (G.condL 0 1 x).2
  rw [key _ hRb, key _ hLb, hR, hL]

/-- In the λ-lattice of commuting squares under a tracial λ-lattice, the horizontal and the
vertical expectation of `A 0 1` onto the scalars agree. -/
theorem _root_.LambdaLattice.toCommutingSquareLattice_condR_eq_condL (G : LambdaLattice 𝔄)
    (x : G.toCommutingSquareLattice.alg 0 1) :
    (G.toCommutingSquareLattice.condR 0 0 x : 𝔄) = G.toCommutingSquareLattice.condL 0 1 x :=
  have h := G.isTrace_toCommutingSquareLattice
  condR_eq_condL_of_tr _ G.tr h.tr_one x (h.tr_condR 0 0 x) (h.tr_condL 0 1 x)

/-- A λ-lattice of commuting squares whose two expectations of `A 0 1` onto the scalars differ
is not isomorphic to the λ-lattice of commuting squares under a tracial λ-lattice. -/
theorem not_isomorphic_toCommutingSquareLattice_of_condR_ne_condL {L : CommutingSquareLattice 𝔄}
    {x : L.alg 0 1} (h : (L.condR 0 0 x : 𝔄) ≠ L.condL 0 1 x) (G : LambdaLattice 𝔅) :
    ¬L.Isomorphic G.toCommutingSquareLattice := fun hiso => by
  obtain ⟨tr, htr⟩ := hiso.exists_isTrace.2 ⟨G.tr, G.isTrace_toCommutingSquareLattice⟩
  exact h (condR_eq_condL_of_tr L tr htr.tr_one x (htr.tr_condR 0 0 x) (htr.tr_condL 0 1 x))

end General

/-- For `0 < s < 1` the tensor powers of `M_2(ℂ)` carry a standard λ-lattice of commuting
squares of modulus `(s (1 - s))^(-1/2)` whose horizontal expectation of `A 0 1` is the state of
weights `s`, `1 - s` on the diagonal matrix units of the first site, and whose vertical
expectation is the state of weights `1 - s`, `s`; it lies under a tracial λ-lattice exactly
for `s = 1/2`. -/
theorem exists_isStandard_condR_condL (s : ℝ) (hs : 0 < s) (hs' : s < 1) :
    ∃ L : CommutingSquareLattice (TensorTower 2), L.IsStandard ∧
      L.modulus = (Real.sqrt (s * (1 - s)))⁻¹ ∧
      (∀ i j, finrank ℂ (L.alg i j) = (2 ^ (j - i)) ^ 2) ∧
      (∀ (c₀ c₁ : ℂ) (x : L.alg 0 1),
        (x : TensorTower 2) = c₀ • siteUnit 0 0 0 + c₁ • siteUnit 0 1 1 →
          (L.condR 0 0 x : TensorTower 2) = (s * c₀ + (1 - s) * c₁) • 1 ∧
            (L.condL 0 1 x : TensorTower 2) = ((1 - s) * c₀ + s * c₁) • 1) ∧
      ((∃ G : LambdaLattice (TensorTower 2), G.toCommutingSquareLattice = L) ↔ s = 1 / 2) := by
  have ht : 0 < 1 - s := by linarith
  have ht' : 1 - s < 1 := by linarith
  refine ⟨weighted (1 - s) ht ht', weighted_isStandard ht ht', ?_, fun i j => ?_,
    fun c₀ c₁ x hx => ⟨?_, ?_⟩, ?_⟩
  · rw [weighted_modulus]
    congr 2
    ring
  · show finrank ℂ (loc 2 (Finset.Ico i j)) = _
    rw [finrank_loc, Nat.card_Ico]
  · rw [weighted_condR_diag ht ht' c₀ c₁ x hx]
    congr 1
    push_cast
    ring
  · rw [weighted_condL_diag ht ht' c₀ c₁ x hx]
    congr 1
    push_cast
    ring
  · rw [exists_toCommutingSquareLattice_eq_weighted_iff]
    constructor <;> intro h <;> linarith

/-- There is a standard λ-lattice of commuting squares whose horizontal and vertical
expectations of `A 0 1` onto the scalars differ. -/
theorem exists_isStandard_condR_ne_condL :
    ∃ L : CommutingSquareLattice (TensorTower 2), L.IsStandard ∧
      ∃ x : L.alg 0 1, (L.condR 0 0 x : TensorTower 2) ≠ L.condL 0 1 x :=
  have ht : (0 : ℝ) < 1 / 3 := by norm_num
  have ht' : (1 / 3 : ℝ) < 1 := by norm_num
  ⟨weighted (1 / 3) ht ht', weighted_isStandard ht ht',
    exists_weighted_condR_ne_condL ht ht' (by norm_num)⟩

/-- Every real number `d ≥ 2` is the modulus of a standard λ-lattice of commuting squares. -/
theorem exists_isStandard_modulus_eq {d : ℝ} (hd : 2 ≤ d) :
    ∃ L : CommutingSquareLattice (TensorTower 2), L.IsStandard ∧ L.modulus = d := by
  obtain ⟨t, ht, ht', h⟩ := exists_weighted_modulus_eq hd
  exact ⟨weighted t ht ht', weighted_isStandard ht ht', h⟩

end CommutingSquareLattice

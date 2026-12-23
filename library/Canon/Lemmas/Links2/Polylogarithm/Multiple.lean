/-
The recursion for the Taylor coefficients of multiple polylogarithms, and their power series.
-/
import Canon.Published2.Polylogarithm.Multiple
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The power series of a multiple polylogarithm

* `Published2.Polylogarithm.coefficient_concat`: the coefficient of degree `m` for the exponents
  `a₁, …, aₙ, s` is `m⁻ˢ` times the sum of the coefficients of degree below `m` for `a₁, …, aₙ`.
* `Published2.Polylogarithm.hasSum_multiple`: in the open unit disc a multiple polylogarithm is the
  sum of its Taylor series at zero.
-/

open Finset

namespace Published2.Polylogarithm

variable {n : ℕ}

/-- The largest entry of a tuple of positive integers, and zero for the empty tuple. -/
private def top (k : Fin n ↪o ℕ+) : ℕ := univ.sup fun i => (k i : ℕ)

private theorem le_top (k : Fin n ↪o ℕ+) (i : Fin n) : (k i : ℕ) ≤ top k :=
  le_sup (f := fun i => (k i : ℕ)) (mem_univ i)

private theorem finite_le (n m : ℕ) : {k : Fin n ↪o ℕ+ | top k ≤ m}.Finite := by
  have h : Function.Injective fun (k : Fin n ↪o ℕ+) (i : Fin n) => (k i : ℕ) := fun k k' h =>
    DFunLike.ext _ _ fun i => PNat.coe_injective (congrFun h i)
  refine ((Set.Finite.pi fun _ : Fin n => Set.finite_Iic m).preimage h.injOn).subset ?_
  exact fun k hk i _ => (le_top k i).trans hk

private theorem finite_eq (n m : ℕ) : {k : Fin n ↪o ℕ+ | top k = m}.Finite :=
  (finite_le n m).subset fun _ hk => le_of_eq hk

/-- The largest entry of a tuple with one entry more is the last one. -/
private theorem top_succ (k : Fin (n + 1) ↪o ℕ+) : top k = k (Fin.last n) :=
  le_antisymm (Finset.sup_le fun i _ => k.monotone (Fin.le_last i)) (le_top k _)

private theorem top_init_lt (k : Fin (n + 1) ↪o ℕ+) :
    top (Fin.castSuccOrderEmb.trans k) < top k := by
  rw [top_succ]
  refine (Finset.sup_lt_iff (k _).pos).2 fun i _ => ?_
  exact k.strictMono (Fin.castSucc_lt_last i)

private theorem exists_init {k : Fin n ↪o ℕ+} {m : ℕ} (h : top k < m) :
    ∃ k' : Fin (n + 1) ↪o ℕ+, top k' = m ∧ Fin.castSuccOrderEmb.trans k' = k := by
  lift m to ℕ+ using (Nat.zero_le _).trans_lt h
  have hmono : StrictMono (Fin.snoc (α := fun _ => ℕ+) k m) := by
    intro i j hij
    induction j using Fin.lastCases with
    | last =>
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hij.ne
      rw [Fin.snoc_castSucc, Fin.snoc_last]
      exact (le_top k i).trans_lt h
    | cast j =>
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (hij.trans (Fin.castSucc_lt_last j)).ne
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact k.strictMono (Fin.castSucc_lt_castSucc_iff.1 hij)
  refine ⟨OrderEmbedding.ofStrictMono _ hmono, ?_, DFunLike.ext _ _ fun i => ?_⟩
  · rw [top_succ]
    exact congrArg PNat.val (Fin.snoc_last (α := fun _ => ℕ+) _ _)
  · exact Fin.snoc_castSucc (α := fun _ => ℕ+) _ _ i

/-- The coefficient for exponents given as a function on `Fin n`. -/
private noncomputable def coeff (a : Fin n → ℕ) (m : ℕ) : ℚ :=
  ∑ᶠ k ∈ {k : Fin n ↪o ℕ+ | top k = m}, ∏ i, (((k i : ℕ) : ℚ) ^ a i)⁻¹

private theorem coefficient_eq (a : List ℕ) (m : ℕ) : coefficient a m = coeff a.get m := rfl

private theorem coeff_succ (a : Fin (n + 1) → ℕ) (m : ℕ) :
    coeff a m = (∑ j ∈ range m, coeff (fun i => a i.castSucc) j) *
      ((m : ℚ) ^ a (Fin.last n))⁻¹ := by
  have h1 : Set.BijOn (fun k : Fin (n + 1) ↪o ℕ+ => Fin.castSuccOrderEmb.trans k)
      {k | top k = m} {k | top k < m} := by
    refine ⟨fun k hk => (top_init_lt k).trans_eq hk, fun k hk k' hk' h => ?_, fun k hk => ?_⟩
    · refine DFunLike.ext _ _ fun i => ?_
      induction i using Fin.lastCases with
      | last => exact PNat.coe_injective ((top_succ k).symm.trans ((hk.trans hk'.symm).trans
          (top_succ k')))
      | cast i => exact DFunLike.congr_fun h i
    · obtain ⟨k', h1, h2⟩ := exists_init hk
      exact ⟨k', h1, h2⟩
  have h2 : {k : Fin n ↪o ℕ+ | top k < m} = ⋃ j ∈ (range m : Set ℕ), {k | top k = j} := by
    ext k
    simp
  have h3 : ∀ k ∈ {k : Fin (n + 1) ↪o ℕ+ | top k = m}, ∏ i, (((k i : ℕ) : ℚ) ^ a i)⁻¹ =
      (∏ i : Fin n, (((Fin.castSuccOrderEmb.trans k i : ℕ) : ℚ) ^ a i.castSucc)⁻¹) *
        ((m : ℚ) ^ a (Fin.last n))⁻¹ := fun k hk => by
    rw [Fin.prod_univ_castSucc, ← top_succ, show top k = m from hk]
    rfl
  unfold coeff
  rw [finsum_mem_eq_of_bijOn (g := fun k : Fin n ↪o ℕ+ =>
      (∏ i, (((k i : ℕ) : ℚ) ^ a i.castSucc)⁻¹) * ((m : ℚ) ^ a (Fin.last n))⁻¹) _ h1 h3,
    ← finsum_mem_mul, h2, finsum_mem_biUnion ?_ (Finset.finite_toSet _)
      fun j _ => finite_eq n j, finsum_mem_coe_finset]
  exact fun i _ j _ hij => Set.disjoint_left.2 fun k hk hk' => hij (hk.symm.trans hk')

/-- For the empty list of exponents the polylogarithm is the constant `1`. -/
theorem coefficient_nil (m : ℕ) : coefficient [] m = if m = 0 then 1 else 0 := by
  let u : Unique (Fin 0 ↪o ℕ+) :=
    { default := OrderEmbedding.ofIsEmpty, uniq := fun k => DFunLike.ext _ _ fun i => i.elim0 }
  have h (k : Fin 0 ↪o ℕ+) : top k = 0 := by simp [top]
  rw [coefficient_eq]
  show coeff (n := 0) _ m = _
  rw [coeff, finsum_unique, Set.mem_ofPred_eq, h, finsum_eq_if]
  simp [eq_comm]

/-- The coefficient of degree `m` for the exponents `a₁, …, aₙ, s` is `m⁻ˢ` times the sum of the
coefficients of degree below `m` for the exponents `a₁, …, aₙ`. -/
theorem coefficient_concat (a : List ℕ) (s m : ℕ) :
    coefficient (a ++ [s]) m = (∑ j ∈ range m, coefficient a j) * ((m : ℚ) ^ s)⁻¹ := by
  have key : ∀ {p q : ℕ} (h : p = q) (b : Fin p → ℕ),
      coeff b m = coeff (fun i => b (Fin.cast h.symm i)) m := by
    rintro p _ rfl b
    rfl
  rw [coefficient_eq, key (List.length_append (as := a) (bs := [s])), coeff_succ]
  congr 1
  · refine sum_congr rfl fun j _ => congrArg (fun b : Fin a.length → ℕ => coeff b j) ?_
    exact funext fun i => List.getElem_append_left i.2
  · exact congrArg (fun t => ((m : ℚ) ^ t)⁻¹) (List.getElem_concat_length rfl _)

private theorem summable_top (n : ℕ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    Summable fun k : Fin n ↪o ℕ+ => r ^ top k := by
  have h2 (m : ℕ) : Finite {k : Fin n ↪o ℕ+ // top k = m} := finite_eq n m
  have h3 (m : ℕ) : Nat.card {k : Fin n ↪o ℕ+ // top k = m} ≤ m ^ n := by
    refine (Nat.card_le_card_of_injective
      (fun (k : {k : Fin n ↪o ℕ+ // top k = m}) (i : Fin n) =>
        (⟨k.1 i, mem_Icc.2 ⟨(k.1 i).pos, (le_top k.1 i).trans_eq k.2⟩⟩ : Icc 1 m)) ?_).trans_eq ?_
    · exact fun k k' h => Subtype.ext (DFunLike.ext _ _ fun i =>
        PNat.coe_injective (congrArg (fun x : Icc 1 m => (x : ℕ)) (congrFun h i)))
    · rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_Icc,
        Nat.add_sub_cancel]
  refine (Equiv.sigmaFiberEquiv (top (n := n))).summable_iff.1
    ((summable_sigma_of_nonneg fun _ => pow_nonneg h0 _).2 ⟨fun m => Summable.of_finite, ?_⟩)
  have h4 (m : ℕ) : ∑' k : {k : Fin n ↪o ℕ+ // top k = m},
      ((fun k => r ^ top k) ∘ Equiv.sigmaFiberEquiv (top (n := n))) ⟨m, k⟩ =
        Nat.card {k : Fin n ↪o ℕ+ // top k = m} * r ^ m := by
    have := Fintype.ofFinite {k : Fin n ↪o ℕ+ // top k = m}
    rw [tsum_fintype, Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ]
    exact sum_eq_card_nsmul fun k _ => congrArg (r ^ ·) k.2
  refine Summable.of_nonneg_of_le (fun m => tsum_nonneg fun _ => pow_nonneg h0 _)
    (fun m => (h4 m).trans_le (mul_le_mul_of_nonneg_right ?_ (pow_nonneg h0 m)))
    (summable_pow_mul_geometric_of_norm_lt_one n (by rwa [Real.norm_of_nonneg h0]))
  exact_mod_cast h3 m

/-- In the open unit disc a multiple polylogarithm is the sum of its Taylor series at zero. -/
theorem hasSum_multiple (a : List ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun m => (coefficient a m : ℂ) * z ^ m) (multiple a z) := by
  have h1 : Summable fun k : Fin a.length ↪o ℕ+ =>
      z ^ top k * ∏ i : Fin a.length, (((k i : ℕ) : ℂ) ^ a[i])⁻¹ := by
    refine Summable.of_norm_bounded (summable_top a.length (norm_nonneg z) hz) fun k => ?_
    rw [norm_mul, norm_pow]
    refine mul_le_of_le_one_right (pow_nonneg (norm_nonneg z) _) ?_
    rw [norm_prod]
    refine prod_le_one (fun i _ => norm_nonneg _) fun i _ => ?_
    rw [norm_inv, norm_pow, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast (k i).pos))
  have h2 (m : ℕ) : (coefficient a m : ℂ) * z ^ m = ∑' k : top (n := a.length) ⁻¹' {m},
      z ^ top k.1 * ∏ i : Fin a.length, (((k.1 i : ℕ) : ℂ) ^ a[i])⁻¹ := by
    have h3 : top (n := a.length) ⁻¹' {m} = (finite_eq a.length m).toFinset :=
      ((finite_eq a.length m).coe_toFinset).symm
    rw [h3, Finset.tsum_subtype' _ fun k : Fin a.length ↪o ℕ+ =>
        z ^ top k * ∏ i : Fin a.length, (((k i : ℕ) : ℂ) ^ a[i])⁻¹,
      coefficient_eq, coeff, finsum_mem_eq_finite_toFinset_sum _ (finite_eq _ m), Rat.cast_sum,
      sum_mul]
    refine sum_congr rfl fun k hk => ?_
    rw [show top k = m from (finite_eq a.length m).mem_toFinset.1 hk, mul_comm, Rat.cast_prod]
    exact congrArg (z ^ m * ·) (prod_congr rfl fun i _ => by push_cast; rfl)
  exact (funext h2) ▸ h1.hasSum.tsum_fiberwise top

end Published2.Polylogarithm

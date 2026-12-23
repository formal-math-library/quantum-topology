import Canon.Lemmas.VonNeumann.HyperfiniteUnique.Unique

/-!
# Almost invariant families of a hyperfinite factor

Let `p` be a non-zero projection of a hyperfinite factor `M` of type II₁. For finitely many
operators `x` of `M` there is a finite orthonormal family of `p M`, for the inner product of the
trace, whose span is almost invariant under left multiplication by the operators `p * x`.

## Main results

* `VonNeumannAlgebra.IsDyadicTower.eq_sum_append`
* `FurtherTheorems.FiniteIndex.exists_almostInvariant`
-/

open VonNeumannAlgebra

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} {Ξ : lp (fun _ : ℕ => H) 2}

/-- A unit of a dyadic tower is the sum of its extensions by a given number of letters. -/
theorem VonNeumannAlgebra.IsDyadicTower.eq_sum_append
    {E : ∀ n : ℕ, (Fin n → Bool) → (Fin n → Bool) → H →L[ℂ] H} (hE : IsDyadicTower M E) {j : ℕ}
    (a b : Fin j → Bool) (l : ℕ) :
    E j a b = ∑ c : Fin l → Bool, E (j + l) (Fin.append a c) (Fin.append b c) := by
  induction l with
  | zero =>
    have hc : ∀ (a : Fin j → Bool) (c : Fin 0 → Bool), Fin.append a c = a := fun a c => by
      rw [Subsingleton.elim c Fin.elim0, Fin.append_elim0]
      rfl
    rw [Fintype.sum_unique, hc, hc]
    rfl
  | succ l ih =>
    rw [ih, ← (Fin.snocEquiv fun _ : Fin (l + 1) => Bool).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hE.refine]
    refine Finset.sum_congr rfl fun x _ => ?_
    change _ = E (j + (l + 1)) (Fin.append a (Fin.snoc c x)) (Fin.append b (Fin.snoc c x))
    rw [Fin.append_snoc, Fin.append_snoc]
    rfl

namespace FurtherTheorems.FiniteIndex

section Units

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → ι → H →L[ℂ] H}

/-- A unit is fixed on the left by a sum of diagonal units that contains its own one. -/
theorem sum_diag_mul {p : H →L[ℂ] H} (he : IsMatrixUnitsOf e p) {T : Finset ι} {a : ι} (ha : a ∈ T)
    (b : ι) : (∑ c ∈ T, e c c) * e a b = e a b := by
  rw [Finset.sum_mul, Finset.sum_eq_single a]
  · rw [he.mul, if_pos rfl]
  · exact fun c _ hc => by rw [he.mul, if_neg hc]
  · exact fun h => absurd ha h

/-- The columns of matrix units with sum `1` are orthogonal for the trace: the squares of the trace
norms of the operators `z * e a o` add up to the one of `z * ∑ a, e a a`. -/
theorem sum_norm_sq_mul_unit (hΞ : M.IsTraceSeq Ξ) (he : IsMatrixUnitsOf e 1)
    (hemem : ∀ a b, e a b ∈ M) (T : Finset ι) (o : ι) {z : H →L[ℂ] H} (hz : z ∈ M) :
    ∑ a ∈ T, ‖ampApply Ξ (z * e a o)‖ ^ 2 = ‖ampApply Ξ (z * ∑ a ∈ T, e a a)‖ ^ 2 := by
  have hg : star (∑ a ∈ T, e a a) = ∑ a ∈ T, e a a := by
    rw [star_sum]
    exact Finset.sum_congr rfl fun a _ => he.star_eq a a
  have hgg : (∑ a ∈ T, e a a) * ∑ a ∈ T, e a a = ∑ a ∈ T, e a a := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a ha => sum_diag_mul he ha a
  have hgM : ∑ a ∈ T, e a a ∈ M := sum_mem fun a _ => hemem a a
  have hzz : star z * z ∈ M := mul_mem (star_mem hz) hz
  have h1 : ∀ a, ((‖ampApply Ξ (z * e a o)‖ ^ 2 : ℝ) : ℂ) = vecSum Ξ (star z * z * e a a) :=
    fun a => by
      rw [← vecSum_star_mul_self, star_mul, he.star_eq, show e o a * star z * (z * e a o) =
        e o a * (star z * z * e a o) by simp only [mul_assoc], hΞ.mul_comm _ (hemem o a) _
        (mul_mem hzz (hemem a o)), mul_assoc, he.mul, if_pos rfl]
  have h2 : ((‖ampApply Ξ (z * ∑ a ∈ T, e a a)‖ ^ 2 : ℝ) : ℂ) =
      vecSum Ξ (star z * z * ∑ a ∈ T, e a a) := by
    rw [← vecSum_star_mul_self, star_mul, hg, show (∑ a ∈ T, e a a) * star z *
      (z * ∑ a ∈ T, e a a) = (∑ a ∈ T, e a a) * (star z * z * ∑ a ∈ T, e a a) by
        simp only [mul_assoc], hΞ.mul_comm _ hgM _ (mul_mem hzz hgM), mul_assoc, hgg]
  have h3 : ((∑ a ∈ T, ‖ampApply Ξ (z * e a o)‖ ^ 2 : ℝ) : ℂ) =
      ((‖ampApply Ξ (z * ∑ a ∈ T, e a a)‖ ^ 2 : ℝ) : ℂ) := by
    rw [h2, Finset.mul_sum, vecSum_sum, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun a _ => h1 a
  exact_mod_cast h3

/-- The images of a column of matrix units under an operator `v` whose initial projection is a sum
of diagonal units are an orthonormal family, up to a factor. An operator `z` that `v` nearly
intertwines with an element of the span of the units almost maps the family into its span. -/
theorem exists_family_of_units (hΞ : M.IsTraceSeq Ξ) (he : IsMatrixUnitsOf e 1)
    (hemem : ∀ a b, e a b ∈ M) {T : Finset ι} (hT : T.Nonempty) {v : H →L[ℂ] H} (hv : v ∈ M)
    (hvg : star v * v = ∑ a ∈ T, e a a) {m : ℕ} {z y : Fin m → H →L[ℂ] H} (hz : ∀ i, z i ∈ M)
    (hy : ∀ i, y i ∈ unitsSpan e) {ε : ℝ} (hε : ∀ i, Fintype.card ι *
      ‖ampApply Ξ ((z i * v - v * y i) * ∑ a ∈ T, e a a)‖ ^ 2 ≤ ε ^ 2 * T.card) :
    ∃ (W : Fin T.card → H →L[ℂ] H) (α : Fin m → Fin T.card → Fin T.card → ℂ),
      (∀ a, ∃ b ∈ M, W a = v * b) ∧
      (∀ a b, vecSum Ξ (star (W a) * W b) = if a = b then 1 else 0) ∧
      ∀ i, ∑ a, ‖ampApply Ξ (z i * W a - ∑ b, α i b a • W b)‖ ^ 2 ≤ ε ^ 2 * T.card := by
  obtain ⟨o, -⟩ := hT
  choose Y hY using fun i => he.mem_unitsSpan_iff.1 (hy i)
  set n : ℝ := ((Fintype.card ι : ℕ) : ℝ) with hn
  have hn0 : 0 < n := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨o⟩)
  set c : ℂ := (Real.sqrt n : ℂ) with hc
  have hcc : star c * c = n := by
    rw [hc, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hn0.le]
  have hcn : ‖c‖ ^ 2 = n := by
    rw [hc, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hn0.le]
  let f : Fin T.card ≃ T := T.equivFin.symm
  have hg : IsStarProjection (∑ a ∈ T, e a a) := isStarProjection_sum T
    (fun a _ => ⟨he.mul_same a a a, he.star_eq a a⟩) fun a _ b _ hab => by rw [he.mul, if_neg hab]
  have hv' : v * ∑ a ∈ T, e a a = v := mul_eq_self_of_star_mul_self hvg hg
  refine ⟨fun a => c • (v * e (f a) o), fun i b a => Y i (f b) (f a), fun a =>
    ⟨c • e (f a) o, M.smul_mem c (hemem _ _), (mul_smul_comm _ _ _).symm⟩, fun a b => ?_,
    fun i => ?_⟩
  · rw [star_smul, smul_mul_smul_comm, hcc, star_mul, he.star_eq, show e o (f a) * star v *
      (v * e (f b) o) = e o (f a) * (star v * v * e (f b) o) by simp only [mul_assoc], hvg,
      sum_diag_mul he (f b).2, he.mul, vecSum_smul]
    by_cases hab : a = b
    · rw [if_pos hab, hab, if_pos rfl, he.vecSum_unit hΞ hemem, if_pos rfl, hn,
        Complex.ofReal_natCast,
        mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨o⟩).ne')]
    · rw [if_neg hab, if_neg fun h => hab (f.injective (Subtype.ext h)), vecSum_zero, mul_zero]
  · have key : ∀ a, z i * (c • (v * e (f a) o)) - ∑ b, Y i (f b) (f a) • c • (v * e (f b) o) =
        c • ((z i * v - v * y i) * e (f a) o) := fun a => by
      have h1 : v * y i * e (f a) o = ∑ b, Y i (f b) (f a) • (v * e (f b) o) := by
        calc v * y i * e (f a) o = (v * ∑ b ∈ T, e b b) * y i * e (f a) o := by rw [hv']
          _ = ∑ b ∈ T, v * (e b b * y i * e (f a) o) := by
              simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          _ = ∑ b, v * (e (f b) (f b) * y i * e (f a) o) := by
              rw [← Finset.sum_coe_sort T, ← f.sum_comp]
          _ = _ := Finset.sum_congr rfl fun b _ => by
              have h2 := he.unit_mul_matrixHom_mul_unit (Y i) (f b) (f a)
              rw [hY] at h2
              rw [← he.mul_same (f a) (f a) o, ← mul_assoc (_ * y i), h2, smul_mul_assoc,
                he.mul_same, mul_smul_comm]
      rw [sub_mul, smul_sub, h1, mul_smul_comm, mul_assoc, Finset.smul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun b _ => smul_comm _ _ _)
    have hzM : z i * v - v * y i ∈ M :=
      sub_mem (mul_mem (hz i) hv) (mul_mem hv (mem_of_mem_unitsSpan hemem (hy i)))
    calc _ = ∑ a, n * ‖ampApply Ξ ((z i * v - v * y i) * e (f a) o)‖ ^ 2 :=
          Finset.sum_congr rfl fun a _ => by rw [key, ampApply_smul, norm_smul, mul_pow, hcn]
      _ = n * ∑ a ∈ T, ‖ampApply Ξ ((z i * v - v * y i) * e a o)‖ ^ 2 := by
          rw [← Finset.mul_sum, f.sum_comp (fun a : T => ‖ampApply Ξ ((z i * v - v * y i) *
            e a o)‖ ^ 2), Finset.sum_coe_sort T fun a => ‖ampApply Ξ ((z i * v - v * y i) *
            e a o)‖ ^ 2]
      _ ≤ _ := by
          rw [sum_norm_sq_mul_unit hΞ he hemem T o hzM]
          exact hε i

end Units

/-- A hyperfinite factor of type II₁ has a dyadic tower of matrix units that is dense in trace
norm. -/
theorem exists_isDyadicTower_dense (hM : M.IsIIOneFactor) (hyp : M.IsHyperfiniteB)
    (hΞ : M.IsTraceSeq Ξ) :
    ∃ E : ∀ n : ℕ, (Fin n → Bool) → (Fin n → Bool) → H →L[ℂ] H, IsDyadicTower M E ∧
      ∀ x ∈ M, ∀ ε : ℝ, 0 < ε → ∃ n, ∃ y ∈ unitsSpan (E n), ‖ampApply Ξ (x - y)‖ < ε := by
  obtain ⟨S, -, hfin, hmem, hdense⟩ := hyp.exists_chain_dense Ξ
  exact exists_isDyadicTower_dense_of_refinement hM.2.1 hΞ
    (fun _ _ he hemem _ x hx _ hε => hΞ.exists_refinement_near_of
      (fun _ x hx k₀ _ hε => hM.exists_dyadic_units_near hyp hΞ x hx k₀ hε)
      (fun _ _ he hemem _ hp hpp _ hj hpj _ hy =>
        hΞ.exists_isStarProjection_near he hemem hp hpp hj hpj hy)
      (fun _ hp _ hf hpp hff htr => hΞ.exists_partialIsometry_near hM.1 hp hf hpp hff htr)
      he hemem x hx hε)
    S hfin hmem hdense

/-- **Almost invariant families.** For a non-zero projection `p` of a hyperfinite factor of type II₁
and finitely many of its operators `x i` there is a finite orthonormal family of `p M`, for the
inner product of the trace, that the operators `p * x i` almost map into its span. -/
theorem exists_almostInvariant (hM : M.IsIIOneFactor) (hyp : M.IsHyperfiniteB)
    (hΞ : M.IsTraceSeq Ξ) {p : H →L[ℂ] H} (hp : p ∈ M) (hpp : IsStarProjection p) (hp0 : p ≠ 0)
    {m : ℕ} (x : Fin m → H →L[ℂ] H) (hx : ∀ i, x i ∈ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (W : Fin d → H →L[ℂ] H) (α : Fin m → Fin d → Fin d → ℂ), d ≠ 0 ∧
      (∀ a, W a ∈ M) ∧ (∀ a, p * W a = W a) ∧
      (∀ a b, vecSum Ξ (star (W a) * W b) = if a = b then 1 else 0) ∧
      ∀ i, ∑ a, ‖ampApply Ξ (p * x i * W a - ∑ b, α i b a • W b)‖ ^ 2 ≤ ε ^ 2 * d := by
  classical
  obtain ⟨E, hE, hdense⟩ := exists_isDyadicTower_dense hM hyp hΞ
  -- the trace of `p` and the fineness of the tower
  set t : ℝ := ‖ampApply Ξ p‖ ^ 2 with ht
  have htp : vecSum Ξ p = (t : ℂ) := vecSum_eq_norm_sq_of_isStarProjection Ξ hpp
  have ht0 : 0 < t := by
    have : ampApply Ξ p ≠ 0 := fun h => hp0 (hΞ.faithful p hp h)
    positivity
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 < C ∧ ∀ i, ‖x i‖ ≤ C :=
    ⟨∑ i, ‖x i‖ + 1, by positivity, fun i => (Finset.single_le_sum (f := fun i => ‖x i‖)
      (fun j _ => norm_nonneg _) (Finset.mem_univ i)).trans (by linarith)⟩
  set η : ℝ := ε * Real.sqrt (t / 2) / 2 with hη
  have hη0 : 0 < η := by positivity
  have hη2 : (2 * η) ^ 2 = ε ^ 2 * (t / 2) := by
    rw [hη, mul_div_cancel₀ _ two_ne_zero, mul_pow, Real.sq_sqrt (by positivity)]
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (lt_min (half_pos ht0) (pow_pos (div_pos hη0 hC0) 2))
    one_half_lt_one
  obtain ⟨hj1, hj2⟩ := lt_min_iff.1 hj
  -- a projection under `p` of dyadic trace, and one of the tower of the same trace
  have h2j : (0 : ℝ) < 2 ^ j := by positivity
  set r : ℕ := ⌊2 ^ j * t⌋₊ with hr
  have hr1 : (r : ℝ) ≤ 2 ^ j * t := Nat.floor_le (by positivity)
  have hr2 : 2 ^ j * t < r + 1 := Nat.lt_floor_add_one _
  have hrt : (r : ℝ) / 2 ^ j ≤ t := by rw [div_le_iff₀ h2j]; linarith
  have hrt' : t - (1 / 2) ^ j < r / 2 ^ j := by
    rw [one_div, inv_pow, lt_div_iff₀ h2j, sub_mul, inv_mul_cancel₀ h2j.ne']
    linarith
  obtain ⟨q, hq, hqq, hpq, hqt⟩ := hM.exists_isStarProjection_vecSum_eq hΞ hp hpp
    (t := r / 2 ^ j) (by positivity) (by rw [htp]; exact hrt)
  have ht1 : t ≤ 1 := by
    have h1 := hΞ.norm_ampApply_le_norm p
    have h2 := hpp.norm_le
    exact pow_le_one₀ (norm_nonneg _) (h1.trans h2)
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin j → Bool)))
    (n := r) (by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      have : (r : ℝ) ≤ 2 ^ j := hr1.trans (mul_le_of_le_one_right h2j.le ht1)
      exact_mod_cast this)
  have hgE : IsStarProjection (∑ c ∈ S, E j c c) := isStarProjection_sum S
    (fun c _ => ⟨(hE.units j).mul_same c c c, (hE.units j).star_eq c c⟩)
    fun a _ b _ hab => by rw [(hE.units j).mul, if_neg hab]
  obtain ⟨v, hv, hvg, hvq⟩ := hΞ.exists_partialIsometry_of_vecSum_eq hM.1
    (sum_mem fun c _ => hE.mem j c c : ∑ c ∈ S, E j c c ∈ M) hq hgE hqq (by
      rw [hqt, vecSum_sum,
        Finset.sum_congr rfl fun c _ => (hE.units j).vecSum_unit hΞ (hE.mem j) c c]
      simp [hS, div_eq_mul_inv])
  have hv1 : ‖v‖ ≤ 1 := norm_le_one_of_star_mul_self hvg hgE
  have hvg' : v * ∑ c ∈ S, E j c c = v := mul_eq_self_of_star_mul_self hvg hgE
  -- the elements of the tower near the operators moved under the projection of the tower
  choose n y hy hlt using fun i => hdense (star v * x i * v)
    (mul_mem (mul_mem (star_mem hv) (hx i)) hv) η hη0
  set l : ℕ := ∑ i, n i with hl
  have hnl : ∀ i, n i ≤ j + l := fun i =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (Nat.le_add_left l j)
  let T : Finset (Fin (j + l) → Bool) :=
    (S ×ˢ (Finset.univ : Finset (Fin l → Bool))).map (Fin.appendEquiv j l).toEmbedding
  have hTg : ∑ a ∈ T, E (j + l) a a = ∑ c ∈ S, E j c c := by
    rw [Finset.sum_map, Finset.sum_product]
    exact Finset.sum_congr rfl fun c _ => (hE.eq_sum_append c c l).symm
  have hTcard : (T.card : ℝ) = r * 2 ^ l := by
    rw [Finset.card_map, Finset.card_product, hS, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
    push_cast
    ring
  have hr0 : (0 : ℝ) < r / 2 ^ j := by linarith
  have hT : T.Nonempty := by
    rw [← Finset.card_pos, ← Nat.cast_pos (α := ℝ), hTcard]
    have : (0 : ℝ) < r := (div_pos_iff_of_pos_right h2j).1 hr0
    positivity
  have hpv : p * v = v := by
    rw [← hvg', ← hvg, ← mul_assoc v, hvq, ← mul_assoc, hpq]
  have hpqn : ‖ampApply Ξ (p - q)‖ ≤ η / C := by
    have hpq' : IsStarProjection (p - q) := isStarProjection_sub_of_mul_eq hpp hqq (by
      have h1 := congrArg star hpq
      rwa [star_mul, hpp.isSelfAdjoint.star_eq, hqq.isSelfAdjoint.star_eq] at h1)
    have h1 := vecSum_eq_norm_sq_of_isStarProjection Ξ hpq'
    rw [vecSum_sub, htp, hqt, ← Complex.ofReal_sub, Complex.ofReal_inj] at h1
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [← h1]
    linarith
  obtain ⟨W, α, hW, hWo, hWn⟩ := exists_family_of_units hΞ (hE.units (j + l)) (hE.mem (j + l)) hT hv
    (hvg.trans hTg.symm) (z := fun i => p * x i) (y := y) (fun i => mul_mem hp (hx i))
    (fun i => hE.monotone_unitsSpan (hnl i) (hy i)) (ε := ε) fun i => by
      have hyM : y i ∈ M := mem_of_mem_unitsSpan (hE.mem _) (hy i)
      have h1 : (p * x i * v - v * y i) * ∑ a ∈ T, E (j + l) a a =
          (p - q) * (x i * v) + v * (star v * x i * v - y i) * ∑ c ∈ S, E j c c := by
        rw [hTg, mul_sub, show v * (star v * x i * v) = v * star v * (x i * v) by
          simp only [mul_assoc], hvq, sub_mul, sub_mul, sub_mul, mul_assoc q, mul_assoc (x i), hvg',
          mul_assoc p, mul_assoc p, mul_assoc (x i), hvg']
        abel
      have h2 : ‖ampApply Ξ ((p - q) * (x i * v))‖ ≤ η := by
        refine (norm_ampApply_mul_le hΞ.mul_comm (sub_mem hp hq) (mul_mem (hx i) hv)).trans ?_
        calc ‖x i * v‖ * ‖ampApply Ξ (p - q)‖ ≤ C * (η / C) := mul_le_mul
              ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hv1).trans (hC i)))
              hpqn (norm_nonneg _) hC0.le
          _ = η := mul_div_cancel₀ _ hC0.ne'
      have h3 : ‖ampApply Ξ (v * (star v * x i * v - y i) * ∑ c ∈ S, E j c c)‖ ≤ η := by
        have hdM : star v * x i * v - y i ∈ M :=
          sub_mem (mul_mem (mul_mem (star_mem hv) (hx i)) hv) hyM
        refine (norm_ampApply_mul_le hΞ.mul_comm (mul_mem hv hdM)
          (sum_mem fun c _ => hE.mem j c c)).trans ((mul_le_of_le_one_left (norm_nonneg _)
          hgE.norm_le).trans ((norm_ampApply_mul_left_le Ξ _ _).trans
          ((mul_le_of_le_one_left (norm_nonneg _) hv1).trans (hlt i).le)))
      have h4 : ‖ampApply Ξ ((p * x i * v - v * y i) * ∑ a ∈ T, E (j + l) a a)‖ ^ 2 ≤
          ε ^ 2 * (r / 2 ^ j) := by
        rw [h1, ampApply_add]
        refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add h2 h3))
          2).trans ?_
        rw [← two_mul, hη2]
        exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hTcard]
      calc ((2 ^ (j + l) : ℕ) : ℝ) * _ ≤ ((2 ^ (j + l) : ℕ) : ℝ) * (ε ^ 2 * (r / 2 ^ j)) := by
            gcongr
        _ = ε ^ 2 * (r * 2 ^ l) := by
          push_cast
          rw [pow_add]
          field_simp
  refine ⟨T.card, W, α, hT.card_ne_zero, fun a => ?_, fun a => ?_, hWo, hWn⟩
  · obtain ⟨b, hb, h⟩ := hW a
    exact h ▸ mul_mem hv hb
  · obtain ⟨b, -, h⟩ := hW a
    rw [h, ← mul_assoc, hpv]

end FurtherTheorems.FiniteIndex

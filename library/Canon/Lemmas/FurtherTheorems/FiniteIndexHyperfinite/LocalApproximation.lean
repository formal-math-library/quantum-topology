import Canon.Lemmas.FurtherTheorems.FiniteIndexHyperfinite.AlmostInvariant
import Canon.Lemmas.FurtherTheorems.FiniteIndexHyperfinite.LocalQuantization
import Canon.Lemmas.FurtherTheorems.FiniteIndexHyperfinite.NearIsometries
import Canon.Lemmas.Subfactor.CouplingConstant

/-!
# Matrix units in a subfactor of finite index of a hyperfinite factor

Let `N ≤ M` be factors of type II₁ of finite index, with `M` hyperfinite. Under every non-zero
projection `p` of `N` there are matrix units of `N`, with a sum `s`, such that the operators
`p * x * s`, for finitely many `x` of `N`, are near the span of the matrix units. A Pimsner–Popa
basis carries an almost invariant family of `M` into finitely many copies of `N`, and a projection
of `N` that quantizes its inner products turns it into partial isometries of `N`.

## Main results

* `FurtherTheorems.FiniteIndex.exists_matrixUnits_near`
-/

open VonNeumannAlgebra Subfactor

universe u

namespace FurtherTheorems.FiniteIndex

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {Ξ : lp (fun _ : ℕ => H) 2}

/-- Under a non-zero projection of a factor of type II₁ there are the ranges of `r` orthogonal
partial isometries with the same initial projection. -/
theorem exists_column (hM : M.IsIIOneFactor) (hΞ : M.IsTraceSeq Ξ) {q : H →L[ℂ] H} (hq : q ∈ M)
    (hqq : IsStarProjection q) (hq0 : q ≠ 0) (r : ℕ) :
    ∃ f ∈ M, IsStarProjection f ∧ f ≠ 0 ∧ ∃ z : Fin r → H →L[ℂ] H, (∀ k, z k ∈ M) ∧
      (∀ k l, star (z k) * z l = if k = l then f else 0) ∧ ∀ k, q * z k = z k := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨q, hq, hqq, hq0, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0⟩
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 hr
  set t : ℝ := ‖ampApply Ξ q‖ ^ 2 with ht
  have ht0 : 0 < t := by
    have : ampApply Ξ q ≠ 0 := fun h => hq0 (hΞ.faithful q hq h)
    positivity
  have htq : vecSum Ξ q = (t : ℂ) := vecSum_eq_norm_sq_of_isStarProjection Ξ hqq
  obtain ⟨f, hf, hff, hqf, hfo, hft, -⟩ := hM.exists_orthogonal_family hΞ (c := t / r)
    (by positivity) r hq hqq (by rw [htq, mul_div_cancel₀ _ hr0.ne'])
  let o : Fin r := ⟨0, hr⟩
  choose z hz hzz hzf using fun k => hΞ.exists_partialIsometry_of_vecSum_eq hM.1 (hf o) (hf k)
    (hff o) (hff k) ((hft o).trans (hft k).symm)
  have hfz : ∀ k, f k * z k = z k := fun k => by
    rw [← hzf, mul_assoc, hzz, mul_eq_self_of_star_mul_self (hzz k) (hff o)]
  refine ⟨f o, hf o, hff o, fun h0 => ?_, z, hz, fun k l => ?_, fun k => ?_⟩
  · have h1 := hft o
    rw [h0, vecSum_zero, eq_comm, Complex.ofReal_eq_zero] at h1
    exact (div_pos ht0 hr0).ne' h1
  · split_ifs with hkl
    · rw [← hkl, hzz]
    · rw [← hfz k, ← hfz l, star_mul, (hff k).isSelfAdjoint.star_eq,
        show star (z k) * f k * (f l * z l) = star (z k) * (f k * f l) * z l by
          simp only [mul_assoc], hfo k l hkl, mul_zero, zero_mul]
  · rw [← hfz k, ← mul_assoc, hqf]

/-- A projection that quantizes the products of two families turns them into operators whose product
is near their inner product. -/
theorem norm_star_sum_mul_sum_sub_le {r : ℕ} {q f : H →L[ℂ] H} (hqq : IsStarProjection q)
    {z : Fin r → H →L[ℂ] H} (hzz : ∀ k l, star (z k) * z l = if k = l then f else 0)
    (hff : IsStarProjection f) (hqz : ∀ k, q * z k = z k) {x y : Fin r → H →L[ℂ] H}
    {c : Fin r → Fin r → ℂ} {η : ℝ}
    (h : ∀ k l, ‖q * (star (x k) * y l) * q - c k l • q‖ ≤ η) :
    ‖star (∑ k, x k * z k) * (∑ k, y k * z k) - (∑ k, c k k) • f‖ ≤ r ^ 2 * η := by
  have hz1 : ∀ k, ‖z k‖ ≤ 1 := fun k =>
    norm_le_one_of_star_mul_self ((hzz k k).trans (if_pos rfl)) hff
  have hqs : star q = q := hqq.isSelfAdjoint.star_eq
  have hzq : ∀ k, star (z k) * q = star (z k) := fun k => by rw [← hqs, ← star_mul, hqz]
  have h1 : star (∑ k, x k * z k) * (∑ k, y k * z k) - (∑ k, c k k) • f =
      ∑ k, ∑ l, star (z k) * (q * (star (x k) * y l) * q - c k l • q) * z l := by
    have h2 : ∀ k l, star (z k) * (q * (star (x k) * y l) * q - c k l • q) * z l =
        star (x k * z k) * (y l * z l) - if k = l then c k l • f else 0 := fun k l => by
      rw [mul_sub, sub_mul, star_mul, mul_smul_comm, smul_mul_assoc, hzq, hzz, smul_ite, smul_zero,
        show star (z k) * (q * (star (x k) * y l) * q) * z l =
          star (z k) * q * star (x k) * (y l * (q * z l)) by simp only [mul_assoc], hzq, hqz]
    simp only [h2, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      ← Finset.sum_smul, star_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [h1]
  calc _ ≤ ∑ _k : Fin r, ∑ _l : Fin r, η := norm_sum_le_of_le _ fun k _ =>
        norm_sum_le_of_le _ fun l _ => ?_
    _ = r ^ 2 * η := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  calc _ ≤ ‖star (z k)‖ * ‖q * (star (x k) * y l) * q - c k l • q‖ * ‖z l‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * η * 1 := by
        have h3 := h k l
        have h4 := hz1 k
        have h5 : 0 ≤ η := (norm_nonneg _).trans h3
        rw [norm_star]
        gcongr
        exact hz1 l
    _ = η := by ring

/-- The inner product of the trace in coordinates of a Pimsner–Popa basis. -/
theorem sum_vecSum_expectation (hΞ : M.IsTraceSeq Ξ) (hNM : N ≤ M) {r : ℕ} {b : Fin r → H →L[ℂ] H}
    (hb : IsQuasiBasis M (traceExpectation N (vecSum Ξ)) b) {x y : H →L[ℂ] H} (hx : x ∈ M)
    (hy : y ∈ M) : ∑ k, vecSum Ξ (star (traceExpectation N (vecSum Ξ) (x * b k)) *
      traceExpectation N (vecSum Ξ) (y * b k)) = vecSum Ξ (star x * y) := by
  have hE := hΞ.isTrace.isExpectation_traceExpectation hNM
  conv_rhs => rw [← hb.expansion_right hE hy]
  rw [Finset.mul_sum, vecSum_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hxb : x * b k ∈ M := mul_mem hx (hb.1 k)
  have hyb : y * b k ∈ M := mul_mem hy (hb.1 k)
  rw [← hE.map_star hxb, hΞ.isTrace.traceExpectation_mul hNM (star_mem hxb) (hE.map_mem hyb),
    star_mul, mul_assoc, hΞ.mul_comm _ (star_mem (hb.1 k)) _
      (mul_mem (star_mem hx) (hE.map_mem' hyb)), mul_assoc]

/-- Operators followed by the adjoints of orthogonal partial isometries are orthogonal for the
trace. -/
theorem norm_ampApply_sum_mul_star_sq (hΞ : M.IsTraceSeq Ξ) {d : ℕ} {f : H →L[ℂ] H}
    {V Y : Fin d → H →L[ℂ] H} (hV : ∀ a, V a ∈ M) (hY : ∀ a, Y a ∈ M)
    (hVV : ∀ a b, star (V a) * V b = if a = b then f else 0) (hYf : ∀ a, Y a * f = Y a) :
    ‖ampApply Ξ (∑ a, Y a * star (V a))‖ ^ 2 = ∑ a, ‖ampApply Ξ (Y a)‖ ^ 2 := by
  have h1 : ((‖ampApply Ξ (∑ a, Y a * star (V a))‖ ^ 2 : ℝ) : ℂ) =
      ((∑ a, ‖ampApply Ξ (Y a)‖ ^ 2 : ℝ) : ℂ) := by
    rw [← vecSum_star_mul_self, star_sum, Finset.sum_mul, vecSum_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, vecSum_sum, Finset.sum_eq_single a]
    · rw [← vecSum_star_mul_self, star_mul, star_star, show V a * star (Y a) * (Y a * star (V a)) =
        V a * (star (Y a) * Y a * star (V a)) by simp only [mul_assoc], hΞ.mul_comm _ (hV a) _
        (mul_mem (mul_mem (star_mem (hY a)) (hY a)) (star_mem (hV a))), mul_assoc, hVV, if_pos rfl,
        mul_assoc, hYf]
    · intro b _ hb
      rw [star_mul, star_star, show V a * star (Y a) * (Y b * star (V b)) =
        V a * (star (Y a) * Y b * star (V b)) by simp only [mul_assoc], hΞ.mul_comm _ (hV a) _
        (mul_mem (mul_mem (star_mem (hY a)) (hY b)) (star_mem (hV b))), mul_assoc, hVV, if_neg hb,
        mul_zero, vecSum_zero]
    · exact fun h => absurd (Finset.mem_univ a) h
  exact_mod_cast h1

/-- **Carrying vectors into a subfactor.** Let `N ≤ M` be factors of type II₁ of finite index. For
finitely many operators of `M` there is a left `N`-linear map from `M` to the left ideal of `N` of a
non-zero projection `f` that nearly turns their inner products into multiples of `f`. -/
theorem exists_carry (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
    (hfin : jonesIndex N M ≠ ⊤) (hΞ : M.IsTraceSeq Ξ) {ι : Type*} [Finite ι] (T : ι → H →L[ℂ] H)
    (hT : ∀ i, T i ∈ M) {η : ℝ} (hη : 0 < η) :
    ∃ f ∈ N, IsStarProjection f ∧ f ≠ 0 ∧ ∃ Φ : (H →L[ℂ] H) → H →L[ℂ] H,
      (∀ x ∈ M, Φ x ∈ N ∧ Φ x * f = Φ x) ∧
      (∀ a ∈ N, ∀ x ∈ M, ∀ (d : ℕ) (c : Fin d → ℂ) (w : Fin d → H →L[ℂ] H), (∀ b, w b ∈ M) →
        Φ (a * x - ∑ b, c b • w b) = a * Φ x - ∑ b, c b • Φ (w b)) ∧
      ∀ i j, ‖star (Φ (T i)) * Φ (T j) - vecSum Ξ (star (T i) * T j) • f‖ ≤ η := by
  have hΞN : N.IsTraceSeq Ξ := ⟨hΞ.norm_eq, fun a ha b hb => hΞ.mul_comm a (hNM ha) b (hNM hb),
    fun a ha => hΞ.faithful a (hNM ha)⟩
  have hE := hΞ.isTrace.isExpectation_traceExpectation hNM
  obtain ⟨r, b, hb⟩ := exists_isQuasiBasis_of_jonesIndex_ne_top hM.1 hNM hΞ.isTrace hfin
  have hsum := fun x (hx : x ∈ M) y (hy : y ∈ M) => sum_vecSum_expectation hΞ hNM hb hx hy
  obtain ⟨E, hEdef⟩ : ∃ E, E = traceExpectation N (vecSum Ξ) := ⟨_, rfl⟩
  rw [← hEdef] at hE hsum
  have hEb : ∀ x ∈ M, ∀ k, E (x * b k) ∈ N := fun x hx k => hE.map_mem (mul_mem hx (hb.1 k))
  obtain ⟨q, hq, hqq, hq0, hqn⟩ := exists_isStarProjection_norm_quantize hN hΞN
    (fun t : (ι × Fin r) × ι × Fin r => star (E (T t.1.1 * b t.1.2)) * E (T t.2.1 * b t.2.2))
    (fun t => mul_mem (star_mem (hEb _ (hT _) _)) (hEb _ (hT _) _)) (ε := η / (r ^ 2 + 1))
    (by positivity)
  obtain ⟨f, hf, hff, hf0, z, hz, hzz, hqz⟩ := exists_column hN hΞN hq hqq hq0 r
  have hzf : ∀ k, z k * f = z k := fun k =>
    mul_eq_self_of_star_mul_self ((hzz k k).trans (if_pos rfl)) hff
  refine ⟨f, hf, hff, hf0, fun x => ∑ k, E (x * b k) * z k, fun x hx =>
    ⟨sum_mem fun k _ => mul_mem (hEb x hx k) (hz k), ?_⟩, fun a ha x hx d c w hw => ?_,
    fun i j => ?_⟩
  · rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc, hzf]
  · have h1 : ∀ k, E ((a * x - ∑ l, c l • w l) * b k) =
        a * E (x * b k) - ∑ l, c l • E (w l * b k) :=
      fun k => by
        have h2 : ∀ l, c l • (w l * b k) ∈ M := fun l => M.smul_mem _ (mul_mem (hw l) (hb.1 k))
        rw [sub_mul, mul_assoc, Finset.sum_mul,
          Finset.sum_congr rfl fun l _ => smul_mul_assoc _ _ _,
          hE.map_sub (mul_mem (hNM ha) (mul_mem hx (hb.1 k))) (sum_mem fun l _ => h2 l),
          hE.map_mul_left ha (mul_mem hx (hb.1 k)), hE.map_sum _ fun l _ => h2 l]
        exact congrArg _ (Finset.sum_congr rfl fun l _ => hE.map_smul _ (mul_mem (hw l) (hb.1 k)))
    calc _ = ∑ k, (a * E (x * b k) - ∑ l, c l • E (w l * b k)) * z k :=
          Finset.sum_congr rfl fun k _ => by rw [h1]
      _ = _ := by
          simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc,
            Finset.smul_sum, smul_mul_assoc]
          rw [Finset.sum_comm]
  · have h1 := norm_star_sum_mul_sum_sub_le hqq hzz hff hqz (x := fun k => E (T i * b k))
      (y := fun k => E (T j * b k))
      (c := fun k l => vecSum Ξ (star (E (T i * b k)) * E (T j * b l)))
      fun k l => hqn ((i, k), j, l)
    rw [hsum _ (hT i) _ (hT j)] at h1
    refine h1.trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith

/-- The trace of an operator under a projection `f` is at most its norm times the trace of `f`. -/
theorem norm_vecSum_le_norm_mul (Ξ : lp (fun _ : ℕ => H) 2) {K f : H →L[ℂ] H}
    (hff : IsStarProjection f) (hfK : f * K = K) (hKf : K * f = K) :
    ‖vecSum Ξ K‖ ≤ ‖K‖ * ‖ampApply Ξ f‖ ^ 2 := by
  have h1 : vecSum Ξ K = inner ℂ (ampApply Ξ f) (ampApply Ξ (K * f)) := by
    rw [inner_ampApply, hff.isSelfAdjoint.star_eq, hKf, hfK]
  rw [h1]
  calc _ ≤ ‖ampApply Ξ f‖ * (‖K‖ * ‖ampApply Ξ f‖) := (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (norm_ampApply_mul_left_le Ξ _ _) (norm_nonneg _))
    _ = _ := by ring

/-- **Local approximation.** Let `N ≤ M` be factors of type II₁ of finite index, with `M`
hyperfinite. Under every non-zero projection `p` of `N` there are matrix units of `N` with a sum `s`
such that `p * x * s` is near their span, for finitely many `x` of `N`. -/
theorem exists_matrixUnits_near (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
    (hfin : jonesIndex N M ≠ ⊤) (hyp : M.IsHyperfiniteB) (hΞ : M.IsTraceSeq Ξ) {p : H →L[ℂ] H}
    (hp : p ∈ N) (hpp : IsStarProjection p) (hp0 : p ≠ 0) {m : ℕ} (x : Fin m → H →L[ℂ] H)
    (hx : ∀ i, x i ∈ N) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (e : Fin n → Fin n → H →L[ℂ] H) (s : H →L[ℂ] H), IsMatrixUnitsOf e s ∧
      (∀ a b, e a b ∈ N) ∧ s ≠ 0 ∧ p * s = s ∧
      ∀ i, ∃ y ∈ unitsSpan e, ‖ampApply Ξ (p * x i * s - y)‖ ≤ ε * ‖ampApply Ξ s‖ := by
  have hΞN : N.IsTraceSeq Ξ := ⟨hΞ.norm_eq, fun a ha b hb => hΞ.mul_comm a (hNM ha) b (hNM hb),
    fun a ha => hΞ.faithful a (hNM ha)⟩
  obtain ⟨d, W, α, hd, hW, hpW, hWW, hWα⟩ := exists_almostInvariant hM hyp hΞ (hNM hp) hpp hp0 x
    (fun i => hNM (hx i)) (ε := ε / 4) (by positivity)
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 < C ∧ ∀ i a, ‖p * x i‖ + ∑ b, ‖α i b a‖ ≤ C := by
    refine ⟨∑ i, ∑ a, (‖p * x i‖ + ∑ b, ‖α i b a‖) + 1, by positivity, fun i a => ?_⟩
    have h1 := Finset.single_le_sum (f := fun a => ‖p * x i‖ + ∑ b, ‖α i b a‖)
      (fun _ _ => by positivity) (Finset.mem_univ a)
    have h2 := Finset.single_le_sum (f := fun i => ∑ a, (‖p * x i‖ + ∑ b, ‖α i b a‖))
      (fun _ _ => by positivity) (Finset.mem_univ i)
    exact (h1.trans h2).trans (by linarith)
  obtain ⟨δ, hδ, hnear⟩ := exists_partialIsometries_near hΞN d (ε := ε / (4 * C)) (by positivity)
  let Z : Fin m → Fin d → H →L[ℂ] H := fun i a => p * x i * W a - ∑ b, α i b a • W b
  have hZ : ∀ i a, Z i a ∈ M := fun i a => sub_mem (mul_mem (mul_mem (hNM hp) (hNM (hx i))) (hW a))
    (sum_mem fun b _ => M.smul_mem _ (hW b))
  obtain ⟨f, hf, hff, hf0, Φ, hΦ, hΦl, hΦn⟩ := exists_carry hN hM hNM hfin hΞ
    (Sum.elim W fun t : Fin m × Fin d => Z t.1 t.2)
    (fun t => by rcases t with a | t; exacts [hW a, hZ t.1 t.2]) (η := min δ ((ε / 4) ^ 2))
    (lt_min hδ (by positivity))
  have hfs : star f = f := hff.isSelfAdjoint.star_eq
  -- the exact partial isometries
  obtain ⟨V, hV, hVV, hVn, hVl⟩ := hnear f hf hff (fun a => Φ (W a)) (fun a => (hΦ _ (hW a)).1)
    (fun a => (hΦ _ (hW a)).2) fun a b => by
      have h1 := hΦn (Sum.inl a) (Sum.inl b)
      simp only [Sum.elim_inl, hWW, ite_smul, one_smul, zero_smul] at h1
      exact h1.trans (min_le_left _ _)
  have hpV := hVl p hp fun a => by
    have h1 := hΦl p hp (W a) (hW a) 0 Fin.elim0 Fin.elim0 fun b => b.elim0
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, hpW] at h1
    exact h1.symm
  have hVf : ∀ a, V a * f = V a := fun a =>
    mul_eq_self_of_star_mul_self ((hVV a a).trans (if_pos rfl)) hff
  have hVnorm : ∀ a, ‖ampApply Ξ (V a)‖ ^ 2 = ‖ampApply Ξ f‖ ^ 2 := fun a => by
    have h1 := vecSum_star_mul_self Ξ (V a)
    rw [hVV, if_pos rfl, vecSum_eq_norm_sq_of_isStarProjection Ξ hff] at h1
    exact_mod_cast h1.symm
  have hsnorm : ‖ampApply Ξ (∑ a, V a * star (V a))‖ ^ 2 = d * ‖ampApply Ξ f‖ ^ 2 := by
    rw [norm_ampApply_sum_mul_star_sq hΞN hV hV hVV hVf, Finset.sum_congr rfl fun a _ => hVnorm a,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine ⟨d, fun a b => V a * star (V b), ∑ a, V a * star (V a),
    .of_partialIsometries hff (fun a => (hVV a a).trans (if_pos rfl)) (fun a b hab => ?_) rfl,
    fun a b => mul_mem (hV a) (star_mem (hV b)), fun h0 => ?_, ?_, fun i => ?_⟩
  · rw [show V a * star (V a) * (V b * star (V b)) = V a * (star (V a) * V b) * star (V b) by
      simp only [mul_assoc], hVV, if_neg hab, mul_zero, zero_mul]
  · have h1 : ampApply Ξ f ≠ 0 := fun h => hf0 (hΞN.faithful f hf h)
    have h2 : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero hd)
    rw [h0, ← sub_self (0 : H →L[ℂ] H), ampApply_sub, sub_self, norm_zero] at hsnorm
    have h3 : 0 < d * ‖ampApply Ξ f‖ ^ 2 := by positivity
    rw [← hsnorm] at h3
    norm_num at h3
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [← mul_assoc, hpV]
  · let Y : Fin d → H →L[ℂ] H := fun a => p * x i * V a - ∑ b, α i b a • V b
    have hY : ∀ a, Y a ∈ N := fun a => sub_mem (mul_mem (mul_mem hp (hx i)) (hV a))
      (sum_mem fun b _ => N.smul_mem _ (hV b))
    have hYf : ∀ a, Y a * f = Y a := fun a => by
      simp only [Y, sub_mul, mul_assoc, hVf, Finset.sum_mul, smul_mul_assoc]
    refine ⟨∑ a, ∑ b, α i b a • (V b * star (V a)), sum_mem fun a _ => sum_mem fun b _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(b, a), rfl⟩), ?_⟩
    have h1 : p * x i * ∑ a, V a * star (V a) - ∑ a, ∑ b, α i b a • (V b * star (V a)) =
        ∑ a, Y a * star (V a) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by
        simp only [Y, sub_mul, Finset.sum_mul, smul_mul_assoc, mul_assoc]
    -- the distance of one column
    have h2 : ∀ a, ‖ampApply Ξ (Y a)‖ ^ 2 ≤
        2 * ((‖ampApply Ξ (Z i a)‖ ^ 2 + (ε / 4) ^ 2) * ‖ampApply Ξ f‖ ^ 2) +
          2 * ((ε / 4) ^ 2 * ‖ampApply Ξ f‖ ^ 2) := fun a => by
      have hy : Φ (Z i a) = p * x i * Φ (W a) - ∑ b, α i b a • Φ (W b) :=
        hΦl (p * x i) (mul_mem hp (hx i)) (W a) (hW a) d (fun b => α i b a) W hW
      have hZf : Φ (Z i a) * f = Φ (Z i a) := (hΦ _ (hZ i a)).2
      have h3 : ‖ampApply Ξ (Φ (Z i a))‖ ^ 2 ≤
          (‖ampApply Ξ (Z i a)‖ ^ 2 + (ε / 4) ^ 2) * ‖ampApply Ξ f‖ ^ 2 := by
        have h4 := (hΦn (Sum.inr (i, a)) (Sum.inr (i, a))).trans (min_le_right _ _)
        simp only [Sum.elim_inr, vecSum_star_mul_self] at h4
        have h5 := norm_vecSum_le_norm_mul Ξ (K := star (Φ (Z i a)) * Φ (Z i a) -
          ((‖ampApply Ξ (Z i a)‖ ^ 2 : ℝ) : ℂ) • f) hff (by
            rw [mul_sub, ← mul_assoc, mul_smul_comm, hff.isIdempotentElem.eq, ← hfs, ← star_mul,
              hZf]) (by rw [sub_mul, mul_assoc, hZf, smul_mul_assoc, hff.isIdempotentElem.eq])
        rw [vecSum_sub, vecSum_smul, vecSum_star_mul_self,
          vecSum_eq_norm_sq_of_isStarProjection Ξ hff, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs] at h5
        have h6 := (le_abs_self _).trans (h5.trans (mul_le_mul_of_nonneg_right h4 (sq_nonneg _)))
        linarith
      have h7 : ‖ampApply Ξ (Y a - Φ (Z i a))‖ ^ 2 ≤ (ε / 4) ^ 2 * ‖ampApply Ξ f‖ ^ 2 := by
        have h8 : Y a - Φ (Z i a) =
            p * x i * (V a - Φ (W a)) - ∑ b, α i b a • (V b - Φ (W b)) := by
          simp only [Y, hy, mul_sub, smul_sub, Finset.sum_sub_distrib]
          abel
        have h9 : ‖Y a - Φ (Z i a)‖ ≤ ε / 4 := by
          rw [h8]
          calc _ ≤ ‖p * x i‖ * (ε / (4 * C)) + ∑ b, ‖α i b a‖ * (ε / (4 * C)) := by
                refine (norm_sub_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
                  (mul_le_mul_of_nonneg_left (hVn a) (norm_nonneg _))) (norm_sum_le_of_le _
                  fun b _ => ?_))
                rw [norm_smul]
                exact mul_le_mul_of_nonneg_left (hVn b) (norm_nonneg _)
            _ = (‖p * x i‖ + ∑ b, ‖α i b a‖) * (ε / (4 * C)) := by rw [add_mul, Finset.sum_mul]
            _ ≤ C * (ε / (4 * C)) := mul_le_mul_of_nonneg_right (hC i a) (by positivity)
            _ = ε / 4 := by field_simp
        rw [← mul_pow]
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        have h10 : Y a - Φ (Z i a) = (Y a - Φ (Z i a)) * f := by rw [sub_mul, hYf, hZf]
        rw [h10]
        exact (norm_ampApply_mul_left_le Ξ _ _).trans
          (mul_le_mul_of_nonneg_right h9 (norm_nonneg _))
      have h11 : ‖ampApply Ξ (Y a)‖ ≤
          ‖ampApply Ξ (Φ (Z i a))‖ + ‖ampApply Ξ (Y a - Φ (Z i a))‖ := by
        rw [ampApply_sub]
        exact norm_le_norm_add_norm_sub' _ _
      nlinarith [norm_nonneg (ampApply Ξ (Y a)), sq_nonneg (‖ampApply Ξ (Φ (Z i a))‖ -
        ‖ampApply Ξ (Y a - Φ (Z i a))‖), norm_nonneg (ampApply Ξ (Φ (Z i a))),
        norm_nonneg (ampApply Ξ (Y a - Φ (Z i a)))]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [h1, norm_ampApply_sum_mul_star_sq hΞN hV hY hVV hYf, mul_pow, hsnorm]
    refine (Finset.sum_le_sum fun a _ => h2 a).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h12 := hWα i
    have h13 : 0 ≤ ‖ampApply Ξ f‖ ^ 2 := sq_nonneg _
    have h14 : 0 ≤ (d : ℝ) * ‖ampApply Ξ f‖ ^ 2 * ε ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h12 h13]

end FurtherTheorems.FiniteIndex

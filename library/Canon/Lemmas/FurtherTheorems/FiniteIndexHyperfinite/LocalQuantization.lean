import Canon.Lemmas.VonNeumann.HyperfiniteUnique.Unique

/-!
# Local quantization

For finitely many operators `x` of a factor of type II₁ there is a non-zero projection `q` for which
`q * x * q` is near `τ x • q` in the operator norm. The scalars to which such compressions are near
form a convex set, because small projections have orthogonal copies, and the traces lie in its
closure, because a self-adjoint operator is nearly above its trace on some projection.

## Main results

* `FurtherTheorems.FiniteIndex.exists_isStarProjection_norm_quantize`
-/

open VonNeumannAlgebra
open scoped ComplexOrder

universe u

namespace FurtherTheorems.FiniteIndex

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} {Ξ : lp (fun _ : ℕ => H) 2}

/-- A self-adjoint operator that is not negative is positive on a non-zero projection. -/
theorem exists_isStarProjection_nonneg (hΞ : M.IsTraceSeq Ξ) {p A : H →L[ℂ] H} (hp : p ∈ M)
    (hpp : IsStarProjection p) (hA : A ∈ M) (hAs : IsSelfAdjoint A) (hpA : p * A = A)
    (h : ¬ A ≤ 0) :
    ∃ q ∈ M, IsStarProjection q ∧ q ≠ 0 ∧ p * q = q ∧ 0 ≤ q * A * q := by
  have hps : star p = p := hpp.isSelfAdjoint.star_eq
  -- the positive and the negative part
  obtain ⟨y, hy⟩ : ∃ y, y = cfc (fun t : ℝ => max t 0) A := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = cfc (fun t : ℝ => max (-t) 0) A := ⟨_, rfl⟩
  have hyM : y ∈ M := hy ▸ cfc_mem M hA _
  have hzM : z ∈ M := hz ▸ cfc_mem M hA _
  have hy0 : 0 ≤ y := hy ▸ cfc_nonneg fun t _ => le_max_right t 0
  have hz0 : 0 ≤ z := hz ▸ cfc_nonneg fun t _ => le_max_right (-t) 0
  have hyz : y - z = A := by
    rw [hy, hz, ← cfc_sub (fun t : ℝ => max t 0) (fun t : ℝ => max (-t) 0) A]
    conv_rhs => rw [← cfc_id' ℝ A]
    refine cfc_congr fun t _ => ?_
    rcases le_total t 0 with h | h <;> simp [h]
  have hzy : z * y = 0 := by
    rw [hy, hz, ← cfc_mul (fun t : ℝ => max (-t) 0) (fun t : ℝ => max t 0) A,
      ← cfc_zero (R := ℝ) A]
    refine cfc_congr fun t _ => ?_
    rcases le_total t 0 with h | h <;> simp [h]
  have hpy : p * y = y := by
    have h1 : y * y = A * y := by rw [← hyz, sub_mul, hzy, sub_zero]
    have h2 : (p * y - y) * star (p * y - y) = 0 := by
      rw [star_sub, star_mul, hy0.isSelfAdjoint.star_eq, hps]
      calc (p * y - y) * (y * p - y) = (p * (y * y) - y * y) * p - (p * (y * y) - y * y) := by
            noncomm_ring
        _ = 0 := by rw [h1, ← mul_assoc, hpA, sub_self, zero_mul, sub_zero]
    exact sub_eq_zero.1 ((CStarRing.mul_star_self_eq_zero_iff _).1 h2)
  have hy1 : y ≠ 0 := fun h0 => h (by rw [← hyz, h0, zero_sub]; exact neg_nonpos.2 hz0)
  -- the range projection of the positive part
  obtain ⟨u, hu, huy, huu, -, hul, -⟩ := hΞ.exists_polar hyM
  have hu1 : u * star u * u = u := by rw [mul_assoc, mul_star_mul_self_of_isStarProjection huu]
  have hzu : z * u = 0 := by
    have h1 := hul (1 - z) (sub_mem (one_mem M) hzM) (by rw [sub_mul, one_mul, hzy, sub_zero])
    rwa [sub_mul, one_mul, sub_eq_self] at h1
  have hq : IsStarProjection (u * star u) :=
    ⟨by rw [IsIdempotentElem, ← mul_assoc, hu1], IsSelfAdjoint.mul_star_self u⟩
  refine ⟨u * star u, mul_mem hu (star_mem hu), hq, fun h0 => hy1 ?_,
    by rw [← mul_assoc, hul p hp hpy], ?_⟩
  · rw [← huy, ← hu1, h0, zero_mul, zero_mul]
  · have h1 : u * star u * A * (u * star u) = u * star u * y * (u * star u) := by
      rw [← hyz, mul_sub, sub_mul, mul_assoc _ z, ← mul_assoc z, hzu, zero_mul, mul_zero, sub_zero]
    have h2 := star_left_conjugate_nonneg hy0 (u * star u)
    rw [hq.isSelfAdjoint.star_eq] at h2
    rwa [h1]

/-- A self-adjoint operator is nearly a scalar on a non-zero projection under a given one. -/
theorem exists_isStarProjection_near_smul (hΞ : M.IsTraceSeq Ξ) {p h : H →L[ℂ] H} (hp : p ∈ M)
    (hpp : IsStarProjection p) (hp0 : p ≠ 0) (hh : h ∈ M) (hhs : IsSelfAdjoint h) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ q ∈ M, IsStarProjection q ∧ q ≠ 0 ∧ p * q = q ∧ ∃ t : ℝ, ‖q * h * q - (t : ℂ) • q‖ ≤ ε := by
  have hps : star p = p := hpp.isSelfAdjoint.star_eq
  have hpi : p * p = p := hpp.isIdempotentElem.eq
  have hp1 : 0 < ‖ampApply Ξ p‖ ^ 2 := by
    have : ampApply Ξ p ≠ 0 := fun h => hp0 (hΞ.faithful p hp h)
    positivity
  -- the least multiple of `p` above `p * h * p`, up to `ε`
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = {t : ℝ | p * h * p ≤ (t : ℂ) • p} := ⟨_, rfl⟩
  have hSn : S.Nonempty := ⟨‖h‖, by
    have h1 := star_left_conjugate_le_conjugate hhs.le_algebraMap_norm_self p
    rw [hps, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc, hpi] at h1
    rw [hS]
    exact h1⟩
  have hSb : BddBelow S := ⟨(vecSum Ξ (p * h * p)).re / ‖ampApply Ξ p‖ ^ 2, fun t ht => by
    rw [hS] at ht
    have h1 := (Complex.le_def.1 (vecSum_nonneg Ξ (sub_nonneg.2 ht))).1
    rw [vecSum_sub, vecSum_smul, vecSum_eq_norm_sq_of_isStarProjection Ξ hpp, Complex.sub_re,
      Complex.re_ofReal_mul, Complex.ofReal_re, Complex.zero_re] at h1
    rw [div_le_iff₀ hp1]
    linarith⟩
  obtain ⟨t, htS, ht⟩ := exists_lt_of_csInf_lt hSn (lt_add_of_pos_right (sInf S) hε)
  have htε : t - ε ∉ S := notMem_of_lt_csInf (by linarith) hSb
  rw [hS] at htS htε
  obtain ⟨q, hq, hqq, hq0, hpq, hqA⟩ := exists_isStarProjection_nonneg hΞ hp hpp
    (A := p * h * p - ((t - ε : ℝ) : ℂ) • p)
    (sub_mem (mul_mem (mul_mem hp hh) hp) (M.smul_mem _ hp))
    (by
      rw [IsSelfAdjoint, star_sub, star_mul, star_mul, hps, hhs.star_eq, star_smul, hps,
        Complex.star_def, Complex.conj_ofReal, mul_assoc])
    (by rw [mul_sub, ← mul_assoc, ← mul_assoc, hpi, mul_smul_comm, hpi])
    (fun h1 => htε (sub_nonpos.1 h1))
  have hqs : star q = q := hqq.isSelfAdjoint.star_eq
  have hqi : q * q = q := hqq.isIdempotentElem.eq
  have hqp : q * p = q := by
    have h1 := congrArg star hpq
    rwa [star_mul, hqs, hps] at h1
  have hqhq : q * (p * h * p) * q = q * h * q := by
    rw [mul_assoc q, mul_assoc _ p, hpq, mul_assoc p, ← mul_assoc, hqp, mul_assoc]
  refine ⟨q, hq, hqq, hq0, hpq, t, ?_⟩
  have h1 := star_left_conjugate_le_conjugate htS q
  rw [hqs, hqhq, mul_smul_comm, smul_mul_assoc, hqp, hqi] at h1
  rw [mul_sub, sub_mul, hqhq, mul_smul_comm, smul_mul_assoc, hqp, hqi, Complex.ofReal_sub,
    sub_smul] at hqA
  rw [norm_sub_rev]
  refine (CStarAlgebra.norm_le_norm_of_nonneg_of_le (sub_nonneg.2 h1)
    (b := (ε : ℂ) • q) ?_).trans ?_
  · rw [← sub_nonneg]
    refine hqA.trans_eq ?_
    abel
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
    exact mul_le_of_le_one_right hε.le hqq.norm_le

/-- Compressing further does not spoil nearness to a scalar. -/
theorem norm_conjugate_sub_smul_le {p w x : H →L[ℂ] H} (hp : IsStarProjection p) (hw : ‖w‖ ≤ 1)
    (hpw : p * w = w) {c : ℂ} :
    ‖star w * x * w - c • (star w * w)‖ ≤ ‖p * x * p - c • p‖ := by
  have hwp : star w * p = star w := by
    have h1 := congrArg star hpw
    rwa [star_mul, hp.isSelfAdjoint.star_eq] at h1
  have h1 : star w * x * w - c • (star w * w) = star w * (p * x * p - c • p) * w := by
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hwp, ← mul_assoc, ← mul_assoc, hwp,
      mul_assoc _ p w, hpw]
  rw [h1]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hw).trans
    ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (by rwa [norm_star]))))

/-- Finitely many self-adjoint operators are nearly scalars on a non-zero projection under a given
one. -/
theorem exists_isStarProjection_near_smul_finset (hΞ : M.IsTraceSeq Ξ) {p : H →L[ℂ] H} (hp : p ∈ M)
    (hpp : IsStarProjection p) (hp0 : p ≠ 0) {ι : Type*} (s : Finset ι) {y : ι → H →L[ℂ] H}
    (hy : ∀ i, y i ∈ M) (hys : ∀ i, IsSelfAdjoint (y i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ q ∈ M, IsStarProjection q ∧ q ≠ 0 ∧ p * q = q ∧
      ∃ t : ι → ℝ, ∀ i ∈ s, ‖q * y i * q - (t i : ℂ) • q‖ ≤ ε := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨p, hp, hpp, hp0, hpp.isIdempotentElem.eq, 0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨q, hq, hqq, hq0, hpq, t, ht⟩ := ih
    obtain ⟨r, hr, hrr, hr0, hqr, u, hu⟩ :=
      exists_isStarProjection_near_smul hΞ hq hqq hq0 (hy a) (hys a) hε
    refine ⟨r, hr, hrr, hr0, by rw [← hqr, ← mul_assoc, hpq], Function.update t a u, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · rwa [Function.update_self]
    · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)]
      have h1 := (norm_conjugate_sub_smul_le hqq hrr.norm_le hqr).trans (ht i hi)
      rwa [hrr.isSelfAdjoint.star_eq, hrr.isIdempotentElem.eq] at h1

/-- The trace of a projection is non-negative. -/
theorem re_vecSum_nonneg_of_isStarProjection (Ξ : lp (fun _ : ℕ => H) 2) {e : H →L[ℂ] H}
    (he : IsStarProjection e) : 0 ≤ (vecSum Ξ e).re := by
  rw [vecSum_eq_norm_sq_of_isStarProjection Ξ he, Complex.ofReal_re]
  positivity

/-- A projection `g` has a subprojection whose trace is smaller by at most that of a given
projection `f`, and which is orthogonal to the range of `y * f`. -/
theorem exists_isStarProjection_mul_eq_zero (hΞ : M.IsTraceSeq Ξ) {f g y : H →L[ℂ] H} (hf : f ∈ M)
    (hff : IsStarProjection f) (hg : g ∈ M) (hgg : IsStarProjection g) (hy : y ∈ M) :
    ∃ g' ∈ M, IsStarProjection g' ∧ g' * g = g' ∧ g' * y * f = 0 ∧
      (vecSum Ξ g).re - (vecSum Ξ f).re ≤ (vecSum Ξ g').re := by
  obtain ⟨u, hu, hux, huu, -, hl, hr⟩ :=
    hΞ.exists_polar (mul_mem (mul_mem hg hy) hf : g * y * f ∈ M)
  have huf : u * f = u := by
    refine hr f hf ?_ (by rw [mul_assoc, hff.isIdempotentElem.eq])
    have e : star (g * y * f) * (g * y * f) = f * (star (g * y) * (g * y)) * f := by
      rw [star_mul _ f, hff.isSelfAdjoint.star_eq]
      noncomm_ring
    rw [e]
    show f * _ = _ * f
    rw [← mul_assoc, ← mul_assoc, hff.isIdempotentElem.eq, mul_assoc _ f f,
      hff.isIdempotentElem.eq]
  have hgu : g * u = u := hl g hg (by rw [← mul_assoc, ← mul_assoc, hgg.isIdempotentElem.eq])
  have huuu := mul_star_mul_self_of_isStarProjection huu
  have hr1 : IsStarProjection (u * star u) :=
    ⟨by rw [IsIdempotentElem, ← mul_assoc, mul_assoc u, huuu], by
      rw [IsSelfAdjoint, star_mul, star_star]⟩
  have hrg : u * star u * g = u * star u := by
    have h := congrArg star hgu
    rw [star_mul, hgg.isSelfAdjoint.star_eq] at h
    rw [mul_assoc, h]
  have hx : u * star u * (g * y * f) = g * y * f := by
    rw [← hux, ← mul_assoc, mul_assoc u, huuu]
  have hle : (vecSum Ξ (u * star u)).re ≤ (vecSum Ξ f).re := by
    have h := re_vecSum_nonneg_of_isStarProjection Ξ
      (isStarProjection_sub_of_mul_eq hff huu (by rw [mul_assoc, huf]))
    rw [hΞ.mul_comm u hu _ (star_mem hu)]
    rw [vecSum_sub, Complex.sub_re] at h
    linarith
  refine ⟨g - u * star u, sub_mem hg (mul_mem hu (star_mem hu)),
    isStarProjection_sub_of_mul_eq hgg hr1 hrg, by rw [sub_mul, hgg.isIdempotentElem.eq, hrg],
    ?_, ?_⟩
  · rw [sub_mul, sub_mul, ← hrg, mul_assoc _ g, mul_assoc _ (g * y), hx, sub_self]
  · rw [vecSum_sub, Complex.sub_re]
    linarith

/-- Under two projections there are equivalent projections between which given operators vanish. -/
theorem exists_partialIsometry_orthogonal (hM : M.IsIIOneFactor) (hΞ : M.IsTraceSeq Ξ)
    {ι : Type*} [Finite ι] (y : ι → H →L[ℂ] H) (hy : ∀ i, y i ∈ M) {p q : H →L[ℂ] H} (hp : p ∈ M)
    (hpp : IsStarProjection p) (hp0 : p ≠ 0) (hq : q ∈ M) (hqq : IsStarProjection q) (hq0 : q ≠ 0) :
    ∃ f ∈ M, IsStarProjection f ∧ f ≠ 0 ∧ q * f = f ∧
      ∃ w ∈ M, star w * w = f ∧ p * w = w ∧ ∀ i, star w * y i * f = 0 := by
  classical
  cases nonempty_fintype ι
  have hpos : ∀ e ∈ M, IsStarProjection e → e ≠ 0 → 0 < (vecSum Ξ e).re := fun e he hee he0 => by
    rw [vecSum_eq_norm_sq_of_isStarProjection Ξ hee, Complex.ofReal_re]
    exact pow_pos (norm_pos_iff.2 fun h => he0 (hΞ.faithful e he h)) 2
  set t := min (vecSum Ξ q).re ((vecSum Ξ p).re / (Fintype.card ι + 1)) with ht
  have ht0 : 0 < t := lt_min (hpos q hq hqq hq0) (div_pos (hpos p hp hpp hp0) (by positivity))
  obtain ⟨f, hf, hff, hqf, hft⟩ := hM.exists_isStarProjection_vecSum_eq hΞ hq hqq ht0.le
    (min_le_left _ _)
  have hfr : (vecSum Ξ f).re = t := by rw [hft, Complex.ofReal_re]
  have key : ∀ s : Finset ι, ∃ g ∈ M, IsStarProjection g ∧ g * p = g ∧ (∀ i ∈ s, g * y i * f = 0) ∧
      (vecSum Ξ p).re - s.card * t ≤ (vecSum Ξ g).re := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨p, hp, hpp, hpp.isIdempotentElem.eq, by simp, by simp⟩
    | insert i s hi ih =>
      obtain ⟨g, hg, hgg, hgp, hgy, hgt⟩ := ih
      obtain ⟨g', hg', hgg', hgg'', hgy', hgt'⟩ :=
        exists_isStarProjection_mul_eq_zero hΞ hf hff hg hgg (hy i)
      refine ⟨g', hg', hgg', by rw [← hgg'', mul_assoc, hgp], fun j hj => ?_, ?_⟩
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · exact hgy'
        · rw [← hgg'', mul_assoc g', mul_assoc g', hgy j hj, mul_zero]
      · rw [Finset.card_insert_of_notMem hi]
        push_cast
        linarith
  obtain ⟨g, hg, hgg, hgp, hgy, hgt⟩ := key Finset.univ
  have hle : (vecSum Ξ f).re ≤ (vecSum Ξ g).re := by
    have h := min_le_right (vecSum Ξ q).re ((vecSum Ξ p).re / (Fintype.card ι + 1))
    rw [← ht, le_div_iff₀ (by positivity)] at h
    rw [Finset.card_univ] at hgt
    linarith
  obtain ⟨w, hw, -, hwf, hgw⟩ := hΞ.exists_partialIsometry_of_vecSum_le hM.1 hf hg hff hgg hle
  refine ⟨f, hf, hff, fun h => ht0.ne' ?_, hqf, w, hw, hwf, ?_, fun i => ?_⟩
  · rw [← hfr, h, vecSum_zero, Complex.zero_re]
  · have h := congrArg star hgp
    rw [star_mul, hpp.isSelfAdjoint.star_eq, hgg.isSelfAdjoint.star_eq] at h
    rw [← hgw, ← mul_assoc, h]
  · rw [← hgw, star_mul, hgg.isSelfAdjoint.star_eq, mul_assoc (star w), mul_assoc (star w),
      hgy i (Finset.mem_univ i), mul_zero]

/-- The scalars to which compressions of self-adjoint operators are near form a convex set. -/
theorem convex_near_smul (hM : M.IsIIOneFactor) (hΞ : M.IsTraceSeq Ξ) {ι : Type*} [Finite ι]
    {y : ι → H →L[ℂ] H} (hy : ∀ i, y i ∈ M) (hys : ∀ i, IsSelfAdjoint (y i)) (ε : ℝ) :
    Convex ℝ {t : ι → ℝ | ∃ q ∈ M, IsStarProjection q ∧ q ≠ 0 ∧
      ∀ i, ‖q * y i * q - (t i : ℂ) • q‖ ≤ ε} := by
  rintro t ⟨p, hp, hpp, hp0, hpt⟩ u ⟨q, hq, hqq, hq0, hqu⟩ a b ha hb hab
  have hps : star p = p := hpp.isSelfAdjoint.star_eq
  obtain ⟨f, hf, hff, hf0, hqf, w, hw, hwf, hpw, hwy⟩ := exists_partialIsometry_orthogonal hM hΞ
    (fun i : Option ι => i.elim 1 y) (fun i => i.casesOn (one_mem M) hy) hp hpp hp0 hq hqq hq0
  have hfs : star f = f := hff.isSelfAdjoint.star_eq
  have hfi : f * f = f := hff.isIdempotentElem.eq
  have hwf0 : star w * f = 0 := by simpa using hwy none
  have hfw0 : f * w = 0 := by simpa [hfs] using congrArg star hwf0
  have hwy0 : ∀ i, star w * y i * f = 0 := fun i => hwy (some i)
  have hyw0 : ∀ i, f * y i * w = 0 := fun i => by
    simpa [hfs, (hys i).star_eq, mul_assoc] using congrArg star (hwy0 i)
  -- the two copies of `f`, in the proportion `a : b`
  obtain ⟨v, hv⟩ : ∃ v, v = ((√a : ℝ) : ℂ) • w + ((√b : ℝ) : ℂ) • f := ⟨_, rfl⟩
  have hvs : star v = ((√a : ℝ) : ℂ) • star w + ((√b : ℝ) : ℂ) • f := by
    rw [hv, star_add, star_smul, star_smul, hfs, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_ofReal]
  have hvM : v ∈ M := hv ▸ add_mem (M.smul_mem _ hw) (M.smul_mem _ hf)
  have haa : ((√a : ℝ) : ℂ) * ((√a : ℝ) : ℂ) = a := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt ha]
  have hbb : ((√b : ℝ) : ℂ) * ((√b : ℝ) : ℂ) = b := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hb]
  have hvxv : ∀ x, star w * x * f = 0 → f * x * w = 0 →
      star v * x * v = (a : ℂ) • (star w * x * w) + (b : ℂ) • (f * x * f) := fun x h1 h2 => by
    rw [hvs, hv, add_mul, add_mul, mul_add, mul_add]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, h1, h2, smul_zero, haa, hbb, add_zero,
      zero_add]
  have hvv : star v * v = f := by
    have h1 := hvxv 1 (by rwa [mul_one]) (by rwa [mul_one])
    rw [mul_one, mul_one, mul_one, hwf, hfi, ← add_smul, ← Complex.ofReal_add, hab,
      Complex.ofReal_one, one_smul] at h1
    exact h1
  have hvf : v * f = v := by
    have h1 : v * (star v * v) = v := mul_star_mul_self_of_isStarProjection (hvv ▸ hff)
    rwa [hvv] at h1
  refine ⟨v * star v, mul_mem hvM (star_mem hvM), ⟨?_, IsSelfAdjoint.mul_star_self v⟩,
    fun h0 => hf0 ?_, fun i => ?_⟩
  · rw [IsIdempotentElem, ← mul_assoc, mul_assoc v, hvv, hvf]
  · rw [← hvv, (CStarRing.mul_star_self_eq_zero_iff v).1 h0, mul_zero]
  · have h1 : v * star v * y i * (v * star v) - (((a • t + b • u) i : ℝ) : ℂ) • (v * star v) =
        v * ((a : ℂ) • (star w * y i * w - (t i : ℂ) • (star w * w)) +
          (b : ℂ) • (star f * y i * f - (u i : ℂ) • (star f * f))) * star v := by
      have h2 : v * star v * y i * (v * star v) = v * (star v * y i * v) * star v := by
        simp only [mul_assoc]
      have h3 : (((a • t + b • u) i : ℝ) : ℂ) • (v * star v) =
          v * ((((a • t + b • u) i : ℝ) : ℂ) • f) * star v := by
        rw [mul_smul_comm, smul_mul_assoc, hvf]
      rw [h2, h3, hvxv _ (hwy0 i) (hyw0 i), hwf, hfs, hfi, ← sub_mul, ← mul_sub]
      congr 2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
      module
    have hvn : ‖v‖ ≤ 1 := norm_le_one_of_partialIsometry (by rw [mul_assoc, hvv, hvf])
    have hwn : ‖w‖ ≤ 1 := norm_le_one_of_partialIsometry
      (mul_assoc w _ w ▸ mul_star_mul_self_of_isStarProjection (hwf.symm ▸ hff))
    rw [h1]
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (by rwa [norm_star])).trans ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      hvn).trans ((norm_add_le _ _).trans ?_))))
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb]
    have h3 := (norm_conjugate_sub_smul_le hpp hwn hpw).trans (hpt i)
    have h4 := (norm_conjugate_sub_smul_le hqq hff.norm_le hqf).trans (hqu i)
    calc _ ≤ a * ε + b * ε := add_le_add (mul_le_mul_of_nonneg_left h3 ha)
          (mul_le_mul_of_nonneg_left h4 hb)
      _ = ε := by rw [← add_mul, hab, one_mul]

/-- Finitely many self-adjoint operators are nearly their traces on a non-zero projection. -/
theorem exists_isStarProjection_quantize_of_isSelfAdjoint (hM : M.IsIIOneFactor)
    (hΞ : M.IsTraceSeq Ξ) {ι : Type*} [Fintype ι] {y : ι → H →L[ℂ] H} (hy : ∀ i, y i ∈ M)
    (hys : ∀ i, IsSelfAdjoint (y i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ q ∈ M, IsStarProjection q ∧ q ≠ 0 ∧ ∀ i, ‖q * y i * q - vecSum Ξ (y i) • q‖ ≤ ε := by
  classical
  have hτ : ∀ i, vecSum Ξ (y i) = ((vecSum Ξ (y i)).re : ℂ) := fun i => by
    have h1 := vecSum_star Ξ (y i)
    rw [(hys i).star_eq] at h1
    exact (Complex.conj_eq_iff_re.1 h1.symm).symm
  obtain ⟨L, hL⟩ : ∃ L : Set (ι → ℝ), L = {t | ∃ q ∈ M, IsStarProjection q ∧ q ≠ 0 ∧
      ∀ i, ‖q * y i * q - (t i : ℂ) • q‖ ≤ ε / 2} := ⟨_, rfl⟩
  have hLc : Convex ℝ L := hL ▸ convex_near_smul hM hΞ hy hys (ε / 2)
  suffices h : (fun i => (vecSum Ξ (y i)).re) ∈ closure L by
    obtain ⟨t, ht, htd⟩ := Metric.mem_closure_iff.1 h (ε / 2) (half_pos hε)
    rw [hL] at ht
    obtain ⟨q, hq, hqq, hq0, hqt⟩ := ht
    refine ⟨q, hq, hqq, hq0, fun i => ?_⟩
    have h1 : q * y i * q - vecSum Ξ (y i) • q =
        q * y i * q - (t i : ℂ) • q - (((vecSum Ξ (y i)).re - t i : ℝ) : ℂ) • q := by
      rw [Complex.ofReal_sub, ← hτ]
      module
    have h2 : |(vecSum Ξ (y i)).re - t i| ≤ ε / 2 := ((dist_le_pi_dist _ _ i).trans htd.le)
    rw [h1]
    refine (norm_sub_le _ _).trans ((add_le_add (hqt i) ?_).trans_eq (add_halves ε))
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) hqq.norm_le).trans h2
  by_contra hn
  obtain ⟨φ, u, hφL, hφ⟩ := geometric_hahn_banach_closed_point hLc.closure isClosed_closure hn
  obtain ⟨c, hc⟩ : ∃ c : ι → ℝ, ∀ t : ι → ℝ, φ t = ∑ i, t i * c i :=
    ⟨_, fun t => LinearMap.pi_apply_eq_sum_univ φ.toLinearMap t⟩
  obtain ⟨h, hh⟩ : ∃ h : H →L[ℂ] H, h = ∑ i, (c i : ℂ) • y i := ⟨_, rfl⟩
  obtain ⟨u', hu, hu'⟩ := exists_between hφ
  -- a projection on which `h` is above `u'`
  have hhs : star h = h := by
    rw [hh, star_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [star_smul, (hys i).star_eq, Complex.star_def, Complex.conj_ofReal]
  have hhτ : (vecSum Ξ h).re = φ fun i => (vecSum Ξ (y i)).re := by
    rw [hh, hc, vecSum_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [vecSum_smul, Complex.re_ofReal_mul, mul_comm]
  obtain ⟨p, hp, hpp, hp0, -, hpA⟩ := exists_isStarProjection_nonneg hΞ (one_mem M) (.one _)
    (A := h - (u' : ℂ) • 1)
    (sub_mem (hh ▸ sum_mem fun i _ => M.smul_mem _ (hy i)) (M.smul_mem _ (one_mem M)))
    (by rw [IsSelfAdjoint, star_sub, hhs, star_smul, star_one, Complex.star_def,
      Complex.conj_ofReal]) (one_mul _) (fun h0 => hu'.not_ge (by
      have h1 := (Complex.le_def.1 (vecSum_mono Ξ (sub_nonpos.1 h0))).1
      rw [vecSum_smul, Complex.re_ofReal_mul, hΞ.vecSum_one, Complex.one_re, mul_one] at h1
      rwa [← hhτ]))
  -- below it, a projection on which the `y i` are nearly scalars
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (ε / 2) ((u' - u) / (∑ i, |c i| + 1)) := ⟨_, rfl⟩
  have hc0 : 0 ≤ ∑ i, |c i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hδ0 : 0 < δ := hδ ▸ lt_min (half_pos hε) (div_pos (sub_pos.2 hu) (by positivity))
  obtain ⟨q, hq, hqq, hq0, hpq, t, ht⟩ :=
    exists_isStarProjection_near_smul_finset hΞ hp hpp hp0 Finset.univ hy hys hδ0
  have htu : φ t < u := hφL t (subset_closure (by
    rw [hL]
    exact ⟨q, hq, hqq, hq0, fun i => (ht i (Finset.mem_univ i)).trans (hδ ▸ min_le_left _ _)⟩))
  have hqs : star q = q := hqq.isSelfAdjoint.star_eq
  have hqi : q * q = q := hqq.isIdempotentElem.eq
  have hqp : q * p = q := by
    have h1 := congrArg star hpq
    rwa [star_mul, hqs, hpp.isSelfAdjoint.star_eq] at h1
  have h2 : 0 ≤ q * h * q - (u' : ℂ) • q := by
    have h3 := star_left_conjugate_nonneg hpA q
    rw [hqs] at h3
    refine h3.trans_eq ?_
    rw [← mul_assoc, ← mul_assoc, hqp, mul_assoc _ p, hpq, mul_sub, sub_mul, mul_smul_comm, mul_one,
      smul_mul_assoc, hqi]
  have h3 : q * h * q - (φ t : ℂ) • q = ∑ i, (c i : ℂ) • (q * y i * q - (t i : ℂ) • q) := by
    rw [hh, hc, Finset.mul_sum, Finset.sum_mul, Complex.ofReal_sum, Finset.sum_smul,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul, Complex.ofReal_mul, mul_comm (c i : ℂ)]
  have h4 : ‖q * h * q - (φ t : ℂ) • q‖ ≤ u' - u := by
    rw [h3]
    calc _ ≤ ∑ i, |c i| * δ := norm_sum_le_of_le _ fun i hi => by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (ht i hi) (abs_nonneg _)
      _ ≤ (∑ i, |c i| + 1) * δ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (by linarith) hδ0.le
      _ ≤ u' - u := (le_div_iff₀' (by positivity)).1 (hδ ▸ min_le_right _ _)
  have h5 : ‖((u' - φ t : ℝ) : ℂ) • q‖ ≤ ‖q * h * q - (φ t : ℂ) • q‖ := by
    refine CStarAlgebra.norm_le_norm_of_nonneg_of_le ?_ ?_
    · have h6 := star_left_conjugate_nonneg (zero_le_one' (H →L[ℂ] H)) q
      rw [hqs, mul_one, hqi] at h6
      exact smul_nonneg (Complex.zero_le_real.2 (by linarith)) h6
    · rw [← sub_nonneg]
      refine h2.trans_eq ?_
      rw [Complex.ofReal_sub]
      module
  rw [norm_smul, norm_eq_one_of_isStarProjection hqq hq0, mul_one, Complex.norm_real,
    Real.norm_eq_abs] at h5
  linarith [le_abs_self (u' - φ t)]

/-- **Local quantization.** For finitely many operators of a factor of type II₁ there is a non-zero
projection that nearly compresses each of them to its trace. -/
theorem exists_isStarProjection_norm_quantize (hM : M.IsIIOneFactor) (hΞ : M.IsTraceSeq Ξ)
    {ι : Type*} [Finite ι] (x : ι → H →L[ℂ] H) (hx : ∀ i, x i ∈ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ q ∈ M, IsStarProjection q ∧ q ≠ 0 ∧ ∀ i, ‖q * x i * q - vecSum Ξ (x i) • q‖ ≤ ε := by
  cases nonempty_fintype ι
  have hre : ∀ i, (realPart (x i) : H →L[ℂ] H) ∈ M := fun i => by
    rw [realPart_apply_coe, ← Complex.coe_smul]
    exact M.smul_mem _ (add_mem (hx i) (star_mem (hx i)))
  have him : ∀ i, (imaginaryPart (x i) : H →L[ℂ] H) ∈ M := fun i => by
    rw [imaginaryPart_apply_coe, ← Complex.coe_smul]
    exact M.smul_mem _ (M.smul_mem _ (sub_mem (hx i) (star_mem (hx i))))
  obtain ⟨q, hq, hqq, hq0, h⟩ := exists_isStarProjection_quantize_of_isSelfAdjoint hM hΞ
    (y := Sum.elim (fun i => (realPart (x i) : H →L[ℂ] H))
      fun i => (imaginaryPart (x i) : H →L[ℂ] H))
    (Sum.rec hre him) (Sum.rec (fun i => (realPart (x i)).2) fun i => (imaginaryPart (x i)).2)
    (half_pos hε)
  refine ⟨q, hq, hqq, hq0, fun i => ?_⟩
  have h1 : q * x i * q - vecSum Ξ (x i) • q =
      (q * realPart (x i) * q - vecSum Ξ (realPart (x i)) • q) +
        Complex.I • (q * imaginaryPart (x i) * q - vecSum Ξ (imaginaryPart (x i)) • q) := by
    conv_lhs => rw [← realPart_add_I_smul_imaginaryPart (x i)]
    rw [vecSum_add, vecSum_smul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    module
  rw [h1]
  refine (norm_add_le _ _).trans ((add_le_add (h (Sum.inl i)) ?_).trans_eq (add_halves ε))
  rw [norm_smul, Complex.norm_I, one_mul]
  exact h (Sum.inr i)

end FurtherTheorems.FiniteIndex

import Canon.Lemmas.GarsideBaxter.Orthoscheme.Fan.Basic

/-!
# The centre of a fan

Shifts and scalings of weighted flags act on a fan, as they keep chambers. Centring splits the
fan as the product of its centred part and the line of constant flags: the square of the distance
is that of the centred points plus that of the means.

* `GarsideBaxter.Orthoscheme.Fan.shift`, `scale`, `centre`: the operations.
* `GarsideBaxter.Orthoscheme.Fan.dist_sq_eq_centre_add`: the splitting.
-/

open Module
open scoped NNReal

namespace GarsideBaxter.Orthoscheme

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

namespace WeightedFlag

/-- Monotone maps of the values keep two flags in one chamber. -/
theorem Comonotone.mapValues {v w : WeightedFlag K V} (h : v.Comonotone w) {f g : ℝ → ℝ}
    (hf : Monotone f) (hg : Monotone g) : (v.mapValues f hf).Comonotone (w.mapValues g hg) :=
  fun _ _ hxy => hg.withTop_map (h (hf.withTop_map.reflect_lt hxy))

/-- Shifts keep two flags in one chamber. -/
theorem Comonotone.shift {v w : WeightedFlag K V} (h : v.Comonotone w) (r s : ℝ) :
    (v.shift r).Comonotone (w.shift s) :=
  h.mapValues (fun _ _ h => add_le_add_left h r) fun _ _ h => add_le_add_left h s

/-- Scalings keep two flags in one chamber. -/
theorem Comonotone.scale {v w : WeightedFlag K V} (h : v.Comonotone w) (r s : ℝ≥0) :
    (v.scale r).Comonotone (w.scale s) :=
  h.mapValues (fun _ _ h => mul_le_mul_of_nonneg_left h r.coe_nonneg)
    fun _ _ h => mul_le_mul_of_nonneg_left h s.coe_nonneg

variable [Finite V]

/-- A shift by `0` does nothing. -/
@[simp]
theorem shift_zero (v : WeightedFlag K V) : v.shift 0 = v := by
  obtain ⟨b, a, -, hv, -⟩ := exists_common_adapted v v
  exact (hv.shift 0).eq (by simpa using hv)

/-- Two shifts compose. -/
theorem shift_shift (r s : ℝ) (v : WeightedFlag K V) :
    (v.shift r).shift s = v.shift (r + s) := by
  obtain ⟨b, a, -, hv, -⟩ := exists_common_adapted v v
  exact ((hv.shift r).shift s).eq (by simpa [add_assoc] using hv.shift (r + s))

/-- The factor `0` gives the constant flag `0`. -/
@[simp]
theorem scale_zero (v : WeightedFlag K V) : v.scale 0 = const 0 := by
  obtain ⟨b, a, -, hv, -⟩ := exists_common_adapted v v
  exact (hv.scale 0).eq (by simpa using adapted_const b 0)

/-- The factor `1` does nothing. -/
@[simp]
theorem scale_one (v : WeightedFlag K V) : v.scale 1 = v := by
  obtain ⟨b, a, -, hv, -⟩ := exists_common_adapted v v
  exact (hv.scale 1).eq (by simpa using hv)

/-- Two scalings compose. -/
theorem scale_scale (r s : ℝ≥0) (v : WeightedFlag K V) :
    (v.scale r).scale s = v.scale (s * r) := by
  obtain ⟨b, a, -, hv, -⟩ := exists_common_adapted v v
  exact ((hv.scale r).scale s).eq (by simpa [mul_assoc] using hv.scale (s * r))

/-- The mean of a shifted flag, in a space that is not zero. -/
theorem mean_shift (hV : 0 < finrank K V) (s : ℝ) (v : WeightedFlag K V) :
    (v.shift s).mean = v.mean + s := by
  obtain ⟨b, a, -, hv, -⟩ := exists_common_adapted v v
  rw [mean_eq_of_adapted (hv.shift s), mean_eq_of_adapted hv, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hV.ne']

/-- Centring forgets shifts. -/
theorem centre_shift (hV : 0 < finrank K V) (s : ℝ) (v : WeightedFlag K V) :
    (v.shift s).centre = v.centre := by
  rw [centre, centre, shift_shift, mean_shift hV]
  ring_nf

end WeightedFlag

namespace Fan

variable {P : Set (Submodule K V)} [Finite V] {p q : Fan P}

/-- The point with the values raised by `s`. -/
noncomputable def shift (s : ℝ) (p : Fan P) : Fan P where
  flag := p.flag.shift s
  level_mem t := by
    rw [WeightedFlag.level_shift]
    exact p.level_mem _

/-- The point with the values multiplied by `r ≥ 0`. -/
noncomputable def scale (r : ℝ≥0) (p : Fan P) : Fan P where
  flag := p.flag.scale r
  level_mem t := by
    rcases eq_or_ne r 0 with rfl | hr
    · rw [WeightedFlag.scale_zero]
      exact (p.const 0).level_mem t
    · rw [WeightedFlag.level_scale hr]
      exact p.level_mem _

/-- The point moved to mean zero. -/
noncomputable def centre (p : Fan P) : Fan P :=
  p.shift (-p.flag.mean)

omit [Finite V] in
/-- The flag of a shifted point. -/
@[simp]
theorem flag_shift (s : ℝ) (p : Fan P) : (p.shift s).flag = p.flag.shift s := rfl

/-- The flag of a scaled point. -/
@[simp]
theorem flag_scale (r : ℝ≥0) (p : Fan P) : (p.scale r).flag = p.flag.scale r := rfl

/-- The flag of a centred point. -/
@[simp]
theorem flag_centre (p : Fan P) : p.centre.flag = p.flag.centre := rfl

/-- Two shifts compose. -/
theorem shift_shift (r s : ℝ) (p : Fan P) : (p.shift r).shift s = p.shift (r + s) :=
  Fan.ext (p.flag.shift_shift r s)

/-- A shift by `0` does nothing. -/
@[simp]
theorem shift_zero (p : Fan P) : p.shift 0 = p :=
  Fan.ext p.flag.shift_zero

/-- Two scalings compose. -/
theorem scale_scale (r s : ℝ≥0) (p : Fan P) : (p.scale r).scale s = p.scale (s * r) :=
  Fan.ext (p.flag.scale_scale r s)

/-- The factor `1` does nothing. -/
@[simp]
theorem scale_one (p : Fan P) : p.scale 1 = p :=
  Fan.ext p.flag.scale_one

/-- A centred point has mean zero. -/
theorem mean_flag_centre (p : Fan P) : p.centre.flag.mean = 0 :=
  p.flag.mean_centre

/-- A point is its centre shifted by its mean. -/
theorem shift_mean_centre (p : Fan P) : p.centre.shift p.flag.mean = p := by
  rw [centre, shift_shift, neg_add_cancel, shift_zero]

/-- A centred point is its own centre. -/
@[simp]
theorem centre_centre (p : Fan P) : p.centre.centre = p.centre :=
  Fan.ext (WeightedFlag.centre_eq_self p.flag.mean_centre)

/-- A broken line, centred and then moved along the constant flags at the rate `β`. -/
private theorem exists_isBrokenLine_shift (hV : 0 < finrank K V) {L : ℝ}
    (h : IsBrokenLine p q L) (α β : ℝ) :
    ∃ L', IsBrokenLine (p.centre.shift α) (q.centre.shift (α + β * L)) L' ∧
      L' ≤ L * √(1 + finrank K V * β ^ 2) := by
  induction h generalizing α with
  | refl p => exact ⟨0, by simpa using IsBrokenLine.refl _, by simp⟩
  | @cons a b c L hab _ ih =>
    obtain ⟨L', hL', hle⟩ := ih (α + β * dist a.flag b.flag)
    refine ⟨dist (a.centre.shift α).flag (b.centre.shift (α + β * dist a.flag b.flag)).flag + L',
      .cons ((hab.shift _ _).shift _ _) ?_, ?_⟩
    · rwa [mul_add, ← add_assoc]
    rw [add_mul]
    refine add_le_add (le_of_sq_le_sq ?_ (by positivity)) hle
    rw [mul_pow, Real.sq_sqrt (by positivity), WeightedFlag.dist_sq_eq_centre_add]
    simp only [flag_shift, flag_centre, WeightedFlag.centre_shift hV, WeightedFlag.mean_shift hV,
      WeightedFlag.mean_centre, WeightedFlag.centre_eq_self]
    nlinarith [WeightedFlag.dist_sq_eq_centre_add a.flag b.flag,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (finrank K V)) (sq_nonneg (a.flag.mean - b.flag.mean))]

/-- A broken line is at least as long as its projections to the centre and to the constants. -/
private theorem exists_isBrokenLine_centre {L : ℝ} (h : IsBrokenLine p q L) :
    ∃ L', 0 ≤ L' ∧ IsBrokenLine p.centre q.centre L' ∧
      √(L' ^ 2 + finrank K V * (p.flag.mean - q.flag.mean) ^ 2) ≤ L := by
  induction h with
  | refl p => exact ⟨0, le_rfl, .refl _, by simp⟩
  | @cons a b c L hab _ ih =>
    obtain ⟨L', h0, hL', hle⟩ := ih
    refine ⟨_, add_nonneg dist_nonneg h0,
      .cons (p := a.centre) (q := b.centre) (hab.shift (-a.flag.mean) (-b.flag.mean)) hL', ?_⟩
    set n : ℝ := √(finrank K V)
    have hn : (finrank K V : ℝ) = n ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
    set d := dist a.centre.flag b.centre.flag
    set μ := a.flag.mean - b.flag.mean
    set ν := b.flag.mean - c.flag.mean
    have key := norm_add_le (⟨d, n * μ⟩ : ℂ) ⟨L', n * ν⟩
    simp only [Complex.norm_eq_sqrt_sq_add_sq, Complex.add_re, Complex.add_im, ← mul_add, mul_pow,
      ← hn, show μ + ν = a.flag.mean - c.flag.mean from sub_add_sub_cancel _ _ _] at key
    refine key.trans (add_le_add (le_of_eq ?_) hle)
    rw [← Real.sqrt_sq (dist_nonneg (x := a.flag) (y := b.flag)),
      WeightedFlag.dist_sq_eq_centre_add a.flag b.flag]
    rfl

/-- The fan splits as the product of its centred part and the line of constants. -/
theorem dist_sq_eq_centre_add (p q : Fan P) :
    dist p q ^ 2 =
      dist p.centre q.centre ^ 2 + finrank K V * (p.flag.mean - q.flag.mean) ^ 2 := by
  set N : ℝ := (finrank K V : ℝ)
  set D := dist p.centre q.centre
  set μ := p.flag.mean - q.flag.mean
  have hR : 0 ≤ D ^ 2 + N * μ ^ 2 := by positivity
  suffices h : dist p q = √(D ^ 2 + N * μ ^ 2) by rw [h, Real.sq_sqrt hR]
  refine le_antisymm ?_ ?_
  · rcases (finrank K V).eq_zero_or_pos with hN | hV
    · have := Module.finrank_zero_iff.1 hN
      have hpq : p.flag = q.flag := WeightedFlag.eq_of_level_eq fun _ => Subsingleton.elim _ _
      rw [Fan.ext hpq, dist_self]
      positivity
    refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
    have hc0 := (Real.sqrt_nonneg _).trans_lt hc
    have hlt : D < √(c ^ 2 - N * μ ^ 2) := by
      rw [Real.lt_sqrt dist_nonneg]
      nlinarith [(Real.sqrt_lt' hc0).1 hc]
    obtain ⟨L, hL, h⟩ := exists_isBrokenLine_lt p.centre q.centre hlt
    rcases (h.dist_flag_le.trans' dist_nonneg).eq_or_lt with hL0 | hL0
    · have heq : p.centre.flag = q.centre.flag :=
        dist_le_zero.1 (h.dist_flag_le.trans_eq hL0.symm)
      have hco : p.flag.Comonotone q.flag := by
        rw [← shift_mean_centre p, ← shift_mean_centre q, flag_shift, flag_shift, heq]
        exact (WeightedFlag.comonotone_self _).shift _ _
      rw [dist_eq_of_comonotone hco, ← Real.sqrt_sq dist_nonneg,
        WeightedFlag.dist_sq_eq_centre_add, ← flag_centre, ← flag_centre, heq, dist_self]
      exact le_trans (Real.sqrt_le_sqrt (by linarith [sq_nonneg D])) hc.le
    obtain ⟨L', h', hle⟩ := exists_isBrokenLine_shift hV h p.flag.mean (-μ / L)
    rw [centre_centre, centre_centre, shift_mean_centre, div_mul_cancel₀ _ hL0.ne',
      show p.flag.mean + -μ = q.flag.mean by ring, shift_mean_centre] at h'
    refine ((dist_le_of_isBrokenLine h').trans hle).trans ?_
    refine le_of_sq_le_sq ?_ hc0.le
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_add, mul_one, div_pow,
      show L ^ 2 * ((finrank K V : ℝ) * ((-μ) ^ 2 / L ^ 2)) = N * μ ^ 2 by
        simp only [N]; field_simp]
    linarith [(Real.lt_sqrt hL0.le).1 hL]
  · refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
    obtain ⟨L, hL, h⟩ := exists_isBrokenLine_lt p q hc
    obtain ⟨L', h0, h', hle⟩ := exists_isBrokenLine_centre h
    refine (Real.sqrt_le_sqrt ?_).trans (hle.trans hL.le)
    gcongr
    exact dist_le_of_isBrokenLine h'

end Fan

end GarsideBaxter.Orthoscheme

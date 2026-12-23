/-
Transverse flags and metrics over the flow space of the integers.
-/
import Canon.FockGoncharov.HigherTeichmuller.FlagDuality
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Dynamics.WindowFlag
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Flags.Standard
import Canon.Lemmas.FurtherNotions.FlowSpace.IntegerFlowSpace

/-!
# Flags and metrics for the integers

The standard flag at the upper end of the integers and the opposite flag at the lower end are
transverse and fixed by the diagonal matrices.  The lengths of the vectors of the axes that are
multiplied by exponential functions of the place on a line give metrics over the flow space.

## Main definitions

* `FurtherNotions.IntegerLines.endFlag m x`: the flag at the end `x`.
* `FurtherNotions.IntegerLines.expNorm a x`: the norm with the factor `exp (a i * x)` on the axis `i`.
-/

open FockGoncharov Matrix

namespace FurtherNotions.IntegerLines

variable {m : ℕ}

/-! ### Flags -/

open Classical in
/-- The standard flag at the upper end of the integers, the opposite one at the lower end. -/
noncomputable def endFlag (m : ℕ) (x : GromovBoundary gens) : RealFlag m :=
  if x = intEnd true then plusFlag m else minusFlag m

theorem endFlag_true : endFlag m (intEnd true) = plusFlag m :=
  if_pos rfl

theorem endFlag_false : endFlag m (intEnd false) = minusFlag m :=
  if_neg fun h => by simpa using bijective_intEnd.1 h

theorem continuous_endFlag : Continuous (endFlag m) :=
  have := discreteTopology_gromovBoundary
  continuous_of_discreteTopology

theorem hasRelativePosition_endFlag {x y : GromovBoundary gens} (h : x ≠ y) :
    HasRelativePosition (endFlag m x) (endFlag m y) Fin.revPerm := by
  obtain ⟨a, rfl⟩ := bijective_intEnd.2 x
  obtain ⟨b, rfl⟩ := bijective_intEnd.2 y
  cases a <;> cases b
  · exact absurd rfl h
  · rw [endFlag_false, endFlag_true]
    refine ⟨_, 1, rfl, rfl, ?_⟩
    ext i j
    simp [one_apply]
  · rw [endFlag_false, endFlag_true]
    refine ⟨1, _, rfl, rfl, ?_⟩
    ext i j
    simp [one_apply, Fin.rev_eq_iff]
  · exact absurd rfl h

/-- The lifts of a diagonal class fix the flags. -/
theorem endFlag_smul {A B : GL (Fin m) ℝ} (h : (A : RealPGL m) = B) (hB : B.val.IsDiag)
    (g : Multiplicative ℤ) (x : GromovBoundary gens) :
    endFlag m (g • x) = A • endFlag m x := by
  rw [smul_eq_self, GarsideBaxter.HigherTeichmuller.smul_eq_of_coe_eq h, endFlag]
  split_ifs
  · exact (GarsideBaxter.HigherTeichmuller.smul_plusFlag_of_isDiag hB).symm
  · exact (GarsideBaxter.HigherTeichmuller.smul_minusFlag_of_isDiag hB).symm

/-- The first vectors of a frame of the standard flag have their last coordinates zero. -/
theorem apply_eq_zero_of_mem_plusFlag {a : ℕ} {v : Fin m → ℝ}
    (hv : v ∈ Submodule.span ℝ (flagFrame (plusFlag m) '' {j | j < a})) {i : Fin m} (hi : a ≤ i) :
    v i = 0 := by
  refine Submodule.span_le (p := LinearMap.ker (LinearMap.proj i)).2 ?_ hv
  rintro _ ⟨j, hj, rfl⟩
  have h : (1⁻¹ * Quotient.out (plusFlag m)).val.BlockTriangular id :=
    QuotientGroup.eq.1 (Quotient.out_eq' (plusFlag m)).symm
  rw [inv_one, one_mul] at h
  exact h (Fin.lt_def.2 (lt_of_lt_of_le hj hi))

/-- The first vectors of a frame of the opposite flag have their first coordinates zero. -/
theorem apply_eq_zero_of_mem_minusFlag {a : ℕ} {v : Fin m → ℝ}
    (hv : v ∈ Submodule.span ℝ (flagFrame (minusFlag m) '' {j | j < a})) {i : Fin m}
    (hi : i + a < m) : v i = 0 := by
  refine Submodule.span_le (p := LinearMap.ker (LinearMap.proj i)).2 ?_ hv
  rintro _ ⟨j, hj, rfl⟩
  have h : ((1 : Matrix (Fin m) (Fin m) ℝ).submatrix Fin.rev id *
      (Quotient.out (minusFlag m)).val).BlockTriangular id :=
    QuotientGroup.eq.1 (Quotient.out_eq' (minusFlag m)).symm
  have h1 := h (i := i.rev) (j := j) (by
    have : (j : ℕ) < a := hj
    rw [id, id, Fin.lt_def, Fin.val_rev]
    omega)
  rw [mul_apply, Finset.sum_eq_single i (fun k _ hk => ?_) (by simp)] at h1
  · rw [submatrix_apply, Fin.rev_rev, id, one_apply_eq, one_mul] at h1
    exact h1
  · simp [one_apply, hk.symm]

/-- A line of the flow space goes to the upper end and up, or to the lower end and down. -/
theorem ends_flowSpace (u : flowSpace.Point) :
    ((flowSpace.ends u).1 = (intEnd true, intEnd false) ∧
      ∀ t, (flowSpace.flow t u).2 = u.2 + t) ∨
    ((flowSpace.ends u).1 = (intEnd false, intEnd true) ∧
      ∀ t, (flowSpace.flow t u).2 = u.2 - t) := by
  have h (t : ℝ) : (flowSpace.flow t u).2 = u.2 + ((u.1 : ℤ) : ℝ) * t := rfl
  have h' : (flowSpace.ends u).1 =
      (intEnd (decide ((u.1 : ℤ) = 1)), intEnd (!decide ((u.1 : ℤ) = 1))) := rfl
  rcases sign_eq u.1 with hu | hu
  · exact Or.inl ⟨by rw [h', hu]; rfl, fun t => by rw [h, hu, Int.cast_one, one_mul]⟩
  · exact Or.inr ⟨by rw [h', hu]; rfl, fun t => by
      rw [h, hu, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg]⟩

/-! ### Metrics -/

/-- The norm with the factor `exp (a i * x)` on the axis `i`. -/
noncomputable def expNorm (a : Fin m → ℝ) (x : ℝ) : Seminorm ℝ (Fin m → ℝ) :=
  (normSeminorm ℝ (Fin m → ℝ)).comp (toLin' (diagonal fun i => Real.exp (a i * x)))

theorem expNorm_apply (a : Fin m → ℝ) (x : ℝ) (v : Fin m → ℝ) :
    expNorm a x v = ‖fun i => Real.exp (a i * x) * v i‖ := by
  rw [expNorm, Seminorm.comp_apply, toLin'_apply, coe_normSeminorm]
  exact congrArg norm (funext fun i => mulVec_diagonal _ _ i)

theorem eq_zero_of_expNorm_eq_zero {a : Fin m → ℝ} {x : ℝ} {v : Fin m → ℝ}
    (h : expNorm a x v = 0) : v = 0 := by
  rw [expNorm_apply, norm_eq_zero] at h
  exact funext fun i => (mul_eq_zero_iff_left (Real.exp_ne_zero _)).1 (congrFun h i)

theorem continuous_expNorm (a : Fin m → ℝ) :
    Continuous fun p : flowSpace.Point × (Fin m → ℝ) => expNorm a p.1.2 p.2 := by
  have h : Continuous fun p : flowSpace.Point × (Fin m → ℝ) => (p.1.2 : ℝ) :=
    (continuous_snd (X := Metric.sphere (0 : ℤ) 1) (Y := ℝ)).comp continuous_fst
  simp only [expNorm_apply]
  fun_prop

/-- The length of a vector of an axis. -/
theorem expNorm_of_axis {a : Fin m → ℝ} {v : Fin m → ℝ} {i : Fin m} (h : ∀ j, j ≠ i → v j = 0)
    (x : ℝ) : expNorm a x v = Real.exp (a i * x) * |v i| := by
  have : (fun j => Real.exp (a j * x) * v j) = Pi.single i (Real.exp (a i * x) * v i) := by
    ext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [h j hj, hj]
  rw [expNorm_apply, this, Pi.norm_single, norm_mul, Real.norm_eq_abs, Real.abs_exp,
    Real.norm_eq_abs]

/-- The lengths of the vectors of two axes change against each other by an exponential factor. -/
theorem expNorm_mul_expNorm {a : Fin m → ℝ} {v w : Fin m → ℝ} {i j : Fin m}
    (hv : ∀ k, k ≠ i → v k = 0) (hw : ∀ k, k ≠ j → w k = 0) (x y : ℝ) :
    expNorm a y v * expNorm a x w =
      Real.exp ((a i - a j) * (y - x)) * (expNorm a x v * expNorm a y w) := by
  have h : Real.exp (a i * y) * Real.exp (a j * x) = Real.exp ((a i - a j) * (y - x)) *
      (Real.exp (a i * x) * Real.exp (a j * y)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [expNorm_of_axis hv, expNorm_of_axis hv, expNorm_of_axis hw, expNorm_of_axis hw]
  linear_combination |v i| * |w j| * h

/-- Two lifts of a class with the determinant `1` or `-1` change the length of vectors alike. -/
theorem seminorm_mulVec_eq (N : Seminorm ℝ (Fin m → ℝ)) {A B : GL (Fin m) ℝ}
    (h : (A : RealPGL m) = B) (hA : |A.val.det| = 1) (hB : |B.val.det| = 1) (v : Fin m → ℝ) :
    N (A.val *ᵥ v) = N (B.val *ᵥ v) := by
  obtain rfl | hm := eq_or_ne m 0
  · rw [Subsingleton.elim (A.val *ᵥ v) (B.val *ᵥ v)]
  have h' := QuotientGroup.eq.1 h.symm
  rw [GeneralLinearGroup.center_eq_range_scalar] at h'
  obtain ⟨u, hu⟩ := h'
  have h1 : A.val = (u : ℝ) • B.val := by
    rw [← mul_inv_cancel_left B A, ← hu]
    ext i j
    simp [mul_comm]
  rw [h1, det_smul, abs_mul, hB, mul_one, Fintype.card_fin, abs_pow,
    pow_eq_one_iff_of_nonneg (abs_nonneg _) hm] at hA
  rw [h1, smul_mulVec, map_smul_eq_mul, Real.norm_eq_abs, hA, one_mul]

/-! ### Powers of diagonal matrices -/

/-- The diagonal matrices in `GL_m(ℝ)`. -/
noncomputable def diagGL (m : ℕ) : (Fin m → ℝˣ) →* GL (Fin m) ℝ :=
  (Units.map (diagonalRingHom (Fin m) ℝ).toMonoidHom).comp MulEquiv.piUnits.symm.toMonoidHom

/-- The powers of a diagonal matrix. -/
noncomputable def diagPowers (d : Fin m → ℝˣ) : Multiplicative ℤ →* RealPGL m :=
  (QuotientGroup.mk' _).comp ((diagGL m).comp (zpowersHom _ d))

theorem coe_diagGL (d : Fin m → ℝˣ) : (diagGL m d).val = diagonal fun i => (d i : ℝ) :=
  rfl

theorem diagPowers_apply (d : Fin m → ℝˣ) (n : Multiplicative ℤ) :
    diagPowers d n = diagGL m (d ^ n.toAdd) :=
  rfl

/-- The powers of a diagonal matrix of determinant `1` or `-1` preserve a metric. -/
theorem expNorm_mulVec {d : Fin m → ℝˣ} (hd : |∏ i, (d i : ℝ)| = 1) {n : Multiplicative ℤ}
    {A : GL (Fin m) ℝ} (hA : (A : RealPGL m) = diagPowers d n) (hA' : |A.val.det| = 1) (x : ℝ)
    (v : Fin m → ℝ) : expNorm (fun i => -Real.log (d i)) (n.toAdd + x) (A.val *ᵥ v) =
      expNorm (fun i => -Real.log (d i)) x v := by
  have h1 : |(diagGL m (d ^ n.toAdd)).val.det| = 1 := by
    have : ∏ i, ((d ^ n.toAdd) i : ℝ) = (∏ i, (d i : ℝ)) ^ n.toAdd := by
      simp [Finset.prod_zpow]
    rw [coe_diagGL, det_diagonal, this, abs_zpow, hd, _root_.one_zpow]
  have h2 (i) : |Real.exp (-Real.log (d i) * (n.toAdd + x)) * (((d ^ n.toAdd) i : ℝ) * v i)| =
      |Real.exp (-Real.log (d i) * x) * v i| := by
    have h3 : |((d ^ n.toAdd) i : ℝ)| = Real.exp (Real.log (d i) * n.toAdd) := by
      rw [← Real.log_abs, ← Real.rpow_def_of_pos (abs_pos.2 (d i).ne_zero), Real.rpow_intCast]
      simp [abs_zpow]
    rw [abs_mul, abs_mul, abs_mul, h3, Real.abs_exp, Real.abs_exp, ← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [seminorm_mulVec_eq _ (hA.trans (diagPowers_apply d n)) hA' h1, expNorm_apply, expNorm_apply,
    coe_diagGL]
  simp only [mulVec_diagonal]
  refine le_antisymm ?_ ?_ <;> refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  · exact (h2 i).trans_le (norm_le_pi_norm (fun i => Real.exp (-Real.log (d i) * x) * v i) i)
  · exact (h2 i).symm.trans_le (norm_le_pi_norm
      (fun i => Real.exp (-Real.log (d i) * (n.toAdd + x)) * (((d ^ n.toAdd) i : ℝ) * v i)) i)

end FurtherNotions.IntegerLines

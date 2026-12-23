/-
The flags of a Borel–Anosov representation at the endpoints of the closed geodesics.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Closed.Linking
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Dynamics.LimitMap
import Canon.Lemmas.FurtherNotions.Anosov.BorelAnosov

/-!
# The boundary flags of a Borel–Anosov representation

Over a unit vector that is asymptotic to a closed geodesic the first lines of the splitting span
the same subspaces as over the geodesic, where they are sums of eigenlines.  So the splitting gives
a flag for each endpoint, the attracting flag of each element whose axis ends there, and the flags
of two endpoints are transverse.

## Main results

* `FurtherNotions.Anosov.exists_boundaryFlag`
-/

open Matrix FockGoncharov Topology Filter GarsideBaxter.Anosov GarsideBaxter.HigherTeichmuller
open scoped MatrixGroups LinearAlgebra.Projectivization

namespace FurtherNotions.Anosov

variable {m : ℕ}

/-! ### Frames of a splitting -/

/-- The columns of `F` span, in order, the lines to which the projections `P` project. -/
def IsLineFrame (P : Fin m → Matrix (Fin m) (Fin m) ℝ) (F : GL (Fin m) ℝ) : Prop :=
  ∀ i, P i * F.val = F.val * single i i 1

theorem exists_isLineFrame {P : Fin m → Matrix (Fin m) (Fin m) ℝ}
    (hP : ∀ i j, P i * P j = if i = j then P i else 0) (htr : ∀ i, (P i).trace = 1) :
    ∃ F, IsLineFrame P F := by
  have h1 : ∀ i, ∃ w, P i *ᵥ w ≠ 0 := fun i => by
    by_contra! h
    have h0 : P i = 0 := Matrix.ext_of_mulVec_single fun j => by rw [h, zero_mulVec]
    have := htr i
    rw [h0, trace_zero] at this
    exact zero_ne_one this
  choose w hw using h1
  have h2 : ∀ i j, P i *ᵥ P j *ᵥ w j = if i = j then P j *ᵥ w j else 0 := fun i j => by
    rw [mulVec_mulVec, hP]
    split_ifs with h
    · rw [h]
    · rw [zero_mulVec]
  let M : Matrix (Fin m) (Fin m) ℝ := of fun a j => (P j *ᵥ w j) a
  have hcol : ∀ c : Fin m → ℝ, M *ᵥ c = ∑ j, c j • P j *ᵥ w j := fun c => by
    ext a
    simp [M, mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hM : M.det ≠ 0 := fun h => by
    obtain ⟨c, hc, hc'⟩ := exists_mulVec_eq_zero_iff.2 h
    refine hc (funext fun i => ?_)
    have h3 := congrArg (P i *ᵥ ·) ((hcol c).symm.trans hc')
    simp only [mulVec_sum, mulVec_smul, h2, mulVec_zero, smul_ite, smul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true] at h3
    exact (smul_eq_zero.1 h3).resolve_right (hw i)
  refine ⟨GeneralLinearGroup.mkOfDetNeZero M hM, fun i => ?_⟩
  ext a j
  have h3 : (P i * M) a j = (P i *ᵥ P j *ᵥ w j) a := rfl
  show (P i * M) a j = (M * single i i 1 : Matrix (Fin m) (Fin m) ℝ) a j
  rw [h3, h2, mul_apply]
  simp only [single_apply, M, of_apply]
  split_ifs with h
  · subst h
    simp
  · simp [h]

/-- Two frames of one splitting differ by a diagonal matrix. -/
theorem IsLineFrame.isDiag {P : Fin m → Matrix (Fin m) (Fin m) ℝ} {F F' : GL (Fin m) ℝ}
    (h : IsLineFrame P F) (h' : IsLineFrame P F') : (F⁻¹ * F').val.IsDiag := by
  intro i j hij
  have h1 : single i i 1 * (F⁻¹ * F').val = (F⁻¹ * F').val * single i i 1 := by
    rw [Units.val_mul, mul_assoc, ← h' i, ← mul_assoc, ← mul_assoc]
    congr 1
    rw [Units.eq_inv_mul_iff_mul_eq, ← mul_assoc, ← h i, Units.mul_inv_cancel_right]
  have h2 := congrFun (congrFun h1 i) j
  simpa [mul_apply, single_apply, hij] using h2

/-! ### The axes and the geodesic flow -/

/-- A diagonal element is a time of the geodesic flow. -/
theorem coe_eq_geodesicFlow {a : SL(2, ℝ)} (h01 : a.1 0 1 = 0) (h10 : a.1 1 0 = 0) :
    (a : PSL(2, ℝ)) = geodesicFlow (2 * Real.log |a.1 0 0|) := by
  have hdet := a.2
  rw [det_fin_two, h01, zero_mul, sub_zero] at hdet
  have h0 : a.1 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
  have h1 : a.1 1 1 = (a.1 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hdet
  have h2 : Real.exp (2 * Real.log |a.1 0 0| / 2) = |a.1 0 0| := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log (abs_pos.2 h0)]
  have hb : (boost (2 * Real.log |a.1 0 0|)).1 = !![|a.1 0 0|, 0; 0, |a.1 0 0|⁻¹] := by
    show !![_, _; _, _] = _
    rw [neg_div, Real.exp_neg, h2]
  have ha : a.1 = !![a.1 0 0, 0; 0, (a.1 0 0)⁻¹] := by
    refine (eta_fin_two _).trans ?_
    rw [h1, h01, h10]
  rcases lt_or_gt_of_ne h0 with h | h
  · have h4 : -a = boost (2 * Real.log |a.1 0 0|) := Subtype.ext (by
      rw [hb, abs_of_neg h, Matrix.SpecialLinearGroup.coe_neg, ha]
      ext i j
      fin_cases i <;> fin_cases j <;> simp)
    rw [geodesicFlow, ← h4, ← neg_one_mul, QuotientGroup.mk_mul, mk_neg_one, one_mul]
  · have h4 : a = boost (2 * Real.log |a.1 0 0|) := Subtype.ext (by
      rw [hb, abs_of_pos h]
      exact ha)
    rw [geodesicFlow, ← h4]

variable {M N : SL(2, ℝ)} {lam : ℝ}

/-- Along its axis an element acts as the geodesic flow. -/
theorem coe_pow_mul_eq (h : IsAxisFrame M N lam) (n : ℕ) :
    (M : PSL(2, ℝ)) ^ n * N = N * geodesicFlow (n * (2 * Real.log |lam|)) := by
  have h1 : (N⁻¹ * M ^ n * N).1 = axisMatrix (lam ^ n) := by
    rw [mul_assoc, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      h.coe_pow_mul, ← mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, one_mul]
  have h2 := coe_eq_geodesicFlow (a := N⁻¹ * M ^ n * N) (by simp [h1, axisMatrix])
    (by simp [h1, axisMatrix])
  rw [h1, show axisMatrix (lam ^ n) 0 0 = lam ^ n from rfl, abs_pow, Real.log_pow] at h2
  rw [show (n : ℝ) * (2 * Real.log |lam|) = 2 * (n * Real.log |lam|) by ring, ← h2]
  simp [mul_assoc]

variable {Γ : Type*} [Group Γ] {ρ₀ : Γ →* PSL(2, ℝ)} {ρ : Γ →* RealPGL m}
  {P : Fin m → PSL(2, ℝ) → Matrix (Fin m) (Fin m) ℝ}

/-- Over an axis a frame of the splitting makes the matrices of the element diagonal. -/
theorem exists_eq_diagonal (hflow : ∀ i u t, P i (u * geodesicFlow t) = P i u)
    (hhol : ∀ i γ (A : GL (Fin m) ℝ), (A : RealPGL m) = ρ γ → ∀ u,
      P i (ρ₀ γ * u) = A.val * P i u * A⁻¹.val)
    (h : IsAxisFrame M N lam) {η : Γ} (hM : (M : PSL(2, ℝ)) = ρ₀ η) {A : GL (Fin m) ℝ}
    (hA : (A : RealPGL m) = ρ η) {F : GL (Fin m) ℝ} (hF : IsLineFrame (P · N) F) :
    ∃ d : Fin m → ℝ, (F⁻¹ * A * F).val = diagonal d := by
  refine ⟨_, (IsDiag.diagonal_diag (A := (F⁻¹ * A * F).val) ?_).symm⟩
  rw [mul_assoc]
  refine hF.isDiag fun i => ?_
  have h1 := hhol i η A hA N
  rw [← hM, ← pow_one (M : PSL(2, ℝ)), coe_pow_mul_eq h 1, hflow, Units.eq_mul_inv_iff_mul_eq] at h1
  rw [Units.val_mul, ← mul_assoc, h1, mul_assoc, hF i, mul_assoc]

/-- If the flow contracts the lengths in an earlier line against those in a later one, then the
eigenvalues of the elements fall in absolute value along the lines over their axes. -/
theorem strictAnti_abs_of_contraction {Q : PSL(2, ℝ) → Matrix (Fin m) (Fin m) ℝ}
    (hQp : ∀ u, (Q u).PosDef)
    (hQ : ∀ γ (A : GL (Fin m) ℝ), (A : RealPGL m) = ρ γ → |A.val.det| = 1 → ∀ u,
      A.valᵀ * Q (ρ₀ γ * u) * A.val = Q u) {c C : ℝ} (hc : 0 < c)
    (hcon : ∀ u t, 0 ≤ t → ∀ i j, i < j → ∀ v w : Fin m → ℝ, P i u *ᵥ v = v → P j u *ᵥ w = w →
      (v ⬝ᵥ Q (u * geodesicFlow t) *ᵥ v) * (w ⬝ᵥ Q u *ᵥ w) ≤
        C * Real.exp (-c * t) * ((v ⬝ᵥ Q u *ᵥ v) * (w ⬝ᵥ Q (u * geodesicFlow t) *ᵥ w)))
    (h : IsAxisFrame M N lam) {η : Γ} (hM : (M : PSL(2, ℝ)) = ρ₀ η) {A : GL (Fin m) ℝ}
    (hA : (A : RealPGL m) = ρ η) {F : GL (Fin m) ℝ} (hF : IsLineFrame (P · N) F)
    {d : Fin m → ℝ} (hd : (F⁻¹ * A * F).val = diagonal d) : StrictAnti fun i => |d i| := by
  obtain ⟨B, hB, hB1⟩ := exists_mem_liftGroup ρ η
  obtain ⟨s, hs, hsB⟩ := exists_smul_eq_of_mk_eq (hA.trans hB.symm)
  let v : Fin m → Fin m → ℝ := fun k => F.val *ᵥ Pi.single k 1
  have hv0 : ∀ k, v k ≠ 0 := fun k hk => by
    have h1 := congrArg (F⁻¹.val *ᵥ ·) hk
    simp only [v, mulVec_mulVec, Units.inv_mul, one_mulVec, mulVec_zero] at h1
    simpa using congrFun h1 k
  have hPv : ∀ k, P k N *ᵥ v k = v k := fun k => by
    rw [mulVec_mulVec, hF k, ← mulVec_mulVec]
    congr 1
    ext a
    simp [single_apply, Pi.single_apply, eq_comm]
  have hBv : ∀ k (n : ℕ), (B ^ n).val *ᵥ v k = (d k / s) ^ n • v k := fun k n => by
    have h1 : A.val *ᵥ v k = d k • v k := by
      have h2 : A.val * F.val = F.val * diagonal d := by
        rw [← hd, ← Units.val_mul, ← Units.val_mul]
        group
      rw [mulVec_mulVec, h2, ← mulVec_mulVec, ← mulVec_smul]
      congr 1
      ext a
      by_cases hak : a = k <;> simp [mulVec_diagonal, hak]
    rw [hsB, smul_mulVec] at h1
    have h2 : B.val *ᵥ v k = (d k / s) • v k := by
      rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hs, one_smul]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Units.val_mul, ← mulVec_mulVec, h2, mulVec_smul, ih, smul_smul, pow_succ']
  have hq : ∀ k (n : ℕ), v k ⬝ᵥ Q N *ᵥ v k =
      (d k / s) ^ (2 * n) * (v k ⬝ᵥ Q (N * geodesicFlow (n * (2 * Real.log |lam|))) *ᵥ v k) := by
    intro k n
    have h1 := hQ (η ^ n) (B ^ n) (by rw [QuotientGroup.mk_pow, hB, map_pow])
      (by rw [Units.val_pow_eq_pow_val, det_pow, abs_pow, hB1, one_pow]) N
    rw [map_pow, ← hM, coe_pow_mul_eq h] at h1
    rw [← h1, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hBv,
      mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← pow_add, ← two_mul]
  have hT : 0 < 2 * Real.log |lam| := mul_pos two_pos (Real.log_pos h.1)
  have hpos : ∀ k u, 0 < v k ⬝ᵥ Q u *ᵥ v k := fun k u => by
    simpa using (hQp u).dotProduct_mulVec_pos (hv0 k)
  have hd0 : ∀ k, 0 < (d k / s) ^ 2 := fun k => by
    have h1 := hpos k N
    rw [hq k 1, mul_one] at h1
    exact (pos_iff_pos_of_mul_pos h1).2 (hpos k _)
  intro i j hij
  by_contra! hle
  have hij' : (d i / s) ^ 2 ≤ (d j / s) ^ 2 := by
    rw [sq_le_sq, abs_div, abs_div]
    exact div_le_div_of_nonneg_right hle (abs_nonneg s)
  have h1 : ∀ n : ℕ, 1 ≤ C * Real.exp (-c * (n * (2 * Real.log |lam|))) := fun n => by
    have h2 := hcon N (n * (2 * Real.log |lam|)) (by positivity) i j hij (v i) (v j) (hPv i) (hPv j)
    rw [hq i n, hq j n, pow_mul, pow_mul] at h2
    have h3 := mul_pos (hpos i (N * geodesicFlow (n * (2 * Real.log |lam|))))
      (hpos j (N * geodesicFlow (n * (2 * Real.log |lam|))))
    have h4 : ((d i / s) ^ 2) ^ n ≤ ((d j / s) ^ 2) ^ n := pow_le_pow_left₀ (sq_nonneg _) hij' n
    have h5 := pow_pos (hd0 i) n
    have h6 := mul_pos h5 h3
    refine le_of_mul_le_mul_right ?_ h6
    nlinarith
  have h2 : Tendsto (fun n : ℕ => C * Real.exp (-c * (n * (2 * Real.log |lam|)))) atTop (𝓝 0) := by
    rw [← mul_zero C]
    refine (Real.tendsto_exp_atBot.comp ?_).const_mul C
    exact (tendsto_natCast_atTop_atTop.atTop_mul_const hT).const_mul_atTop_of_neg
      (neg_lt_zero.2 hc)
  exact absurd (ge_of_tendsto' h2 h1) (not_le.2 one_pos)

/-- The flow makes the difference of two asymptotic vectors diagonal. -/
theorem exists_tendsto_conj_boost {b : SL(2, ℝ)} (hb : b.1 1 0 = 0) {t : ℕ → ℝ}
    (ht : Tendsto t atTop atTop) : ∃ (b' : SL(2, ℝ)) (s : ℝ), (b' : PSL(2, ℝ)) = geodesicFlow s ∧
      Tendsto (fun n => boost (-t n) * b * boost (t n)) atTop (𝓝 b') := by
  have hdet := b.2
  rw [det_fin_two, hb, mul_zero, sub_zero] at hdet
  let b' : SL(2, ℝ) := ⟨!![b.1 0 0, 0; 0, b.1 1 1], by rw [det_fin_two_of, hdet]; ring⟩
  have hval : ∀ s : ℝ, (boost (-s) * b * boost s).1 =
      !![b.1 0 0, b.1 0 1 * Real.exp (-s); 0, b.1 1 1] := fun s => by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    have h1 : Real.exp (-s / 2) * Real.exp (s / 2) = 1 := by
      rw [← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
    have h2 : Real.exp (-s / 2) * Real.exp (-s / 2) = Real.exp (-s) := by
      rw [← Real.exp_add, add_halves]
    ext i j
    fin_cases i <;> fin_cases j
    · simp [boost, mul_apply, vecMul, dotProduct, Fin.sum_univ_two]
      linear_combination b.1 0 0 * h1
    · simp [boost, mul_apply, vecMul, dotProduct, Fin.sum_univ_two]
      linear_combination b.1 0 1 * h2
    · simp [boost, mul_apply, vecMul, dotProduct, Fin.sum_univ_two, hb]
    · simp [boost, mul_apply, vecMul, dotProduct, Fin.sum_univ_two]
      linear_combination b.1 1 1 * h1
  have hexp : Tendsto (fun n => b.1 0 1 * Real.exp (-t n)) atTop (𝓝 0) := by
    rw [← mul_zero (b.1 0 1)]
    exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul _
  refine ⟨b', _, coe_eq_geodesicFlow rfl rfl, tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun i =>
    tendsto_pi_nhds.2 fun j => ?_)⟩
  simp only [hval]
  fin_cases i <;> fin_cases j
  exacts [tendsto_const_nhds, hexp, tendsto_const_nhds, tendsto_const_nhds]

theorem geodesicFlow_mul_conj_boost (N e : SL(2, ℝ)) (t : ℝ) :
    (N : PSL(2, ℝ)) * geodesicFlow t * ((boost (-t) * (N⁻¹ * e) * boost t : SL(2, ℝ)) :
      PSL(2, ℝ)) = e * geodesicFlow t := by
  have h0 : boost 0 = 1 := by
    have h1 := boost_add 0 0
    rwa [add_zero, left_eq_mul] at h1
  have h1 : boost t * boost (-t) = 1 := by rw [← boost_add, add_neg_cancel, h0]
  have h2 : N * boost t * (boost (-t) * (N⁻¹ * e) * boost t) = e * boost t := by
    rw [← mul_assoc, ← mul_assoc (N * boost t), mul_assoc N, h1, mul_one, mul_inv_cancel_left]
  exact congrArg ((↑) : SL(2, ℝ) → PSL(2, ℝ)) h2

/-- **Asymptotic vectors.**  Over a unit vector `e` asymptotic to an axis the first lines span the
same subspaces as over the axis. -/
theorem blockTriangular_of_asymptotic (hPc : ∀ i, Continuous (P i))
    (hflow : ∀ i u t, P i (u * geodesicFlow t) = P i u)
    (hhol : ∀ i γ (A : GL (Fin m) ℝ), (A : RealPGL m) = ρ γ → ∀ u,
      P i (ρ₀ γ * u) = A.val * P i u * A⁻¹.val)
    (h : IsAxisFrame M N lam) {η : Γ} (hM : (M : PSL(2, ℝ)) = ρ₀ η) {A : GL (Fin m) ℝ}
    (hA : (A : RealPGL m) = ρ η) {F F' : GL (Fin m) ℝ} (hF : IsLineFrame (P · N) F)
    {d : Fin m → ℝ} (hd : (F⁻¹ * A * F).val = diagonal d) (hanti : StrictAnti fun i => |d i|)
    {e : SL(2, ℝ)} (he : (N⁻¹ * e).1 1 0 = 0) (hF' : IsLineFrame (P · e) F') :
    (F⁻¹ * F').val.BlockTriangular id := by
  have hT : 0 < 2 * Real.log |lam| := mul_pos two_pos (Real.log_pos h.1)
  obtain ⟨b', s, hs, hb'⟩ := exists_tendsto_conj_boost he
    (tendsto_natCast_atTop_atTop.atTop_mul_const hT)
  have hd0 : ∀ i, d i ≠ 0 := fun i h0 => by
    have h1 : (F⁻¹ * A * F).val.det ≠ 0 := ((F⁻¹ * A * F).isUnit.map detMonoidHom).ne_zero
    rw [hd, det_diagonal] at h1
    exact h1 (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  let R : Fin m → Matrix (Fin m) (Fin m) ℝ := fun i => F⁻¹.val * P i e * F.val
  let Z : Fin m → ℕ → Matrix (Fin m) (Fin m) ℝ := fun i n => P i (N *
    ((boost (-(n * (2 * Real.log |lam|))) * (N⁻¹ * e) * boost (n * (2 * Real.log |lam|)) :
      SL(2, ℝ)) : PSL(2, ℝ)))
  let S : Fin m → ℕ → Matrix (Fin m) (Fin m) ℝ := fun i n => F⁻¹.val * Z i n * F.val
  have hS : ∀ i, Tendsto (S i) atTop (𝓝 (single i i 1)) := fun i => by
    have h1 : F⁻¹.val * P i (N * (b' : PSL(2, ℝ))) * F.val = single i i 1 := by
      rw [hs, hflow, mul_assoc, hF i, ← mul_assoc, Units.inv_mul, one_mul]
    rw [← h1]
    exact ((((hPc i).tendsto _).comp
      (((QuotientGroup.continuous_mk.tendsto b').comp hb').const_mul _)).const_mul _).mul_const _
  have hRS : ∀ i n a, d a ^ n * S i n a i = R i a i * d i ^ n := fun i n a => by
    have h1 : P i e * (A ^ n).val = (A ^ n).val * Z i n := by
      rw [← Units.eq_mul_inv_iff_mul_eq, ← hhol i (η ^ n) (A ^ n)
        (by rw [QuotientGroup.mk_pow, hA, map_pow]), map_pow, ← hM, ← mul_assoc,
        coe_pow_mul_eq h, geodesicFlow_mul_conj_boost, hflow]
    have h2 : (F⁻¹ * A ^ n * F).val = diagonal (d ^ n) := by
      have h3 : F⁻¹ * A ^ n * F = (F⁻¹ * A * F) ^ n := by
        have h4 := conj_pow (a := F⁻¹) (b := A) (i := n)
        rwa [inv_inv, eq_comm] at h4
      rw [h3, Units.val_pow_eq_pow_val, hd, diagonal_pow]
    have h3 : (F⁻¹ * A ^ n * F).val * S i n = R i * (F⁻¹ * A ^ n * F).val := by
      have h4 : ∀ X : Matrix (Fin m) (Fin m) ℝ, F.val * (F⁻¹.val * X) = X := fun X => by
        rw [← mul_assoc, Units.mul_inv, one_mul]
      simp only [R, S, Units.val_mul, mul_assoc, h4]
      rw [← mul_assoc (P i e), h1, mul_assoc]
    rw [h2] at h3
    simpa using congrFun (congrFun h3 a) i
  have hSa : ∀ i a, Tendsto (fun n => S i n a i) atTop (𝓝 (single i i 1 a i)) := fun i a =>
    ((hS i).apply_nhds a).apply_nhds i
  have hR1 : ∀ i, R i i i = 1 := fun i => by
    have h1 := hSa i i
    rw [single_apply_same] at h1
    refine tendsto_nhds_unique (tendsto_const_nhds.congr fun n => ?_) h1
    have h2 := hRS i n i
    rw [mul_comm] at h2
    exact (mul_right_cancel₀ (pow_ne_zero n (hd0 i)) h2).symm
  have hR0 : ∀ i a, i < a → R i a i = 0 := fun i a hia => by
    have h1 := (hSa i a).abs
    rw [single_apply_of_ne (h := fun h => hia.ne h.1), abs_zero] at h1
    refine abs_nonpos_iff.1 (ge_of_tendsto' h1 fun n => ?_)
    have h2 := congrArg abs (hRS i n a)
    rw [abs_mul, abs_mul, abs_pow, abs_pow] at h2
    have h3 : |d a| ^ n ≤ |d i| ^ n := pow_le_pow_left₀ (abs_nonneg _) (hanti hia).le n
    refine le_of_mul_le_mul_right (h2.symm.le.trans ?_) (pow_pos (abs_pos.2 (hd0 i)) n)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
  intro a i hia
  have h1 : ∀ a, R i a i = (F⁻¹ * F').val a i * (F'⁻¹ * F).val i i := fun a => by
    have h2 : R i = (F⁻¹ * F').val * single i i 1 * (F'⁻¹ * F).val := by
      rw [Units.val_mul, mul_assoc F⁻¹.val, ← hF' i, Units.val_mul, ← mul_assoc, ← mul_assoc,
        mul_assoc _ F'.val, Units.mul_inv, mul_one]
    rw [h2, mul_apply, Finset.sum_eq_single i (fun b _ hb => ?_) (by simp)]
    · simp
    · simp [hb]
  have h2 := hR1 i
  rw [h1] at h2
  have h3 := hR0 i a hia
  rw [h1] at h3
  exact (mul_eq_zero.1 h3).resolve_right (right_ne_zero_of_mul_eq_one h2)

/-! ### The flags -/

/-- Two distinct points are the ends of a frame. -/
theorem exists_smul_eq_smul_eq {x y : ℙ ℝ (Fin 2 → ℝ)} (h : x ≠ y) :
    ∃ e : SL(2, ℝ), e • slopeInfty = x ∧ e • slopePoint 0 = y := by
  obtain ⟨e, rfl⟩ := exists_axisPoint_eq x
  obtain hy | ⟨t, ht⟩ := eq_slopeInfty_or_eq_slopePoint (e⁻¹ • y)
  · exact absurd (inv_smul_eq_iff.1 hy).symm h
  · let u : SL(2, ℝ) := ⟨!![1, t; 0, 1], by simp⟩
    refine ⟨e * u, ?_, ?_⟩
    · rw [mul_smul, (smul_slopeInfty_eq_self_iff u).2 rfl]
      rfl
    · rw [mul_smul, smul_slopePoint_zero u one_ne_zero, ← smul_inv_smul e y, ht]
      exact congrArg (e • slopePoint ·) (div_one t)

variable {S : Set Γ}

/-- **The boundary flags of a Borel–Anosov representation**: an equivariant map of the endpoints of
the closed geodesics to the flags, transverse at distinct endpoints, that sends the attracting point
of each element to the attracting flag of its matrices. -/
theorem exists_boundaryFlag (h₀ : IsDiscreteFaithful ρ₀) {K : Set PSL(2, ℝ)} (hK : IsCompact K)
    (hcov : ∀ u, ∃ γ, (ρ₀ γ)⁻¹ * u ∈ K) (h : IsBorelAnosov S ρ) :
    ∃ Ψ : ℙ ℝ (Fin 2 → ℝ) → RealFlag m,
      (∀ (γ : Γ) (M : SL(2, ℝ)) (A : GL (Fin m) ℝ), (M : PSL(2, ℝ)) = ρ₀ γ →
        (A : RealPGL m) = ρ γ → ∀ x ∈ geodesicEndpoints ρ₀, Ψ (M • x) = A • Ψ x) ∧
      (∀ x ∈ geodesicEndpoints ρ₀, ∀ y ∈ geodesicEndpoints ρ₀, x ≠ y →
        IsTransverse (Ψ x) (Ψ y)) ∧
      ∀ (η : Γ) (M N : SL(2, ℝ)) (lam : ℝ) (A : GL (Fin m) ℝ), (M : PSL(2, ℝ)) = ρ₀ η →
        IsAxisFrame M N lam → (A : RealPGL m) = ρ η → ∃ (g : GL (Fin m) ℝ) (d : Fin m → ℝ),
          (g * A * g⁻¹).val = diagonal d ∧ StrictAnti (fun i => |d i|) ∧
            g • Ψ (N • slopeInfty) = plusFlag m := by
  obtain ⟨P, Q, c, C, hc, hPc, hP, -, htr, hflow, hflip, hhol, -, hQp, hQ, hcon⟩ :=
    exists_splitting_halfTurn h₀ hK hcov h
  choose F hF using fun e : SL(2, ℝ) => exists_isLineFrame (hP e) (fun i => htr i e)
  choose e he using exists_axisPoint_eq
  have haxis : ∀ (η : Γ) (M N : SL(2, ℝ)) (lam : ℝ) (A : GL (Fin m) ℝ), (M : PSL(2, ℝ)) = ρ₀ η →
      IsAxisFrame M N lam → (A : RealPGL m) = ρ η → ∃ d : Fin m → ℝ,
        ((F N)⁻¹ * A * F N).val = diagonal d ∧ StrictAnti (fun i => |d i|) ∧
          ∀ e' F', axisPoint e' = axisPoint N → IsLineFrame (P · e') F' →
            F' • plusFlag m = F N • plusFlag m := by
    intro η M N lam A hM hN hA
    obtain ⟨d, hd⟩ := exists_eq_diagonal hflow hhol hN hM hA (hF N)
    have hanti := strictAnti_abs_of_contraction hQp hQ hc hcon hN hM hA (hF N) hd
    refine ⟨d, hd, hanti, fun e' F' he' hF' => ?_⟩
    have h1 := blockTriangular_of_asymptotic hPc hflow hhol hN hM hA (hF N) hd hanti
      (apply_one_zero_of_axisPoint_eq he') hF'
    have h2 := (smul_plusFlag_eq_self_iff _).2 h1
    rwa [mul_smul, inv_smul_eq_iff] at h2
  have key : ∀ e' F', axisPoint e' ∈ geodesicEndpoints ρ₀ → IsLineFrame (P · e') F' →
      F (e (axisPoint e')) • plusFlag m = F' • plusFlag m := by
    intro e' F' he' hF'
    obtain ⟨η, M, N, lam, hM, hN, hx⟩ := exists_isAxisFrame_of_mem he'
    obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (ρ η)
    obtain ⟨-, -, -, h1⟩ := haxis η M N lam A hM hN hA
    rw [h1 e' F' hx.symm hF', h1 _ _ ((he _).trans hx.symm) (hF _)]
  refine ⟨fun x => F (e x) • plusFlag m, ?_, ?_, ?_⟩
  · intro γ M A hM hA x hx
    have h1 : axisPoint (M * e x) = M • x := by
      rw [axisPoint, mul_smul]
      exact congrArg (M • ·) (he x)
    have h2 := key (M * e x) (A * F (e x)) (h1 ▸ smul_mem_endpoints hM hx) fun i => by
      show P i ((M : PSL(2, ℝ)) * e x) * _ = _
      rw [hM, hhol i γ A hA, Units.val_mul, mul_assoc, ← mul_assoc A⁻¹.val, Units.inv_mul, one_mul,
        mul_assoc, hF (e x) i, mul_assoc]
    rwa [h1, mul_smul] at h2
  · intro x hx y hy hxy
    obtain ⟨e', he'x, he'y⟩ := exists_smul_eq_smul_eq hxy
    replace he'x : axisPoint e' = x := he'x
    have h1 : axisPoint (e' * planeRotation (Real.pi / 2)) = y := by
      rw [← he'y, axisPoint, mul_smul, smul_mk_eq (planeRotation (Real.pi / 2))]
      refine congrArg (e' • ·) (mk_eq_of_eq_smul _ _ 1 (funext fun i => ?_))
      fin_cases i <;> simp [coe_planeRotation]
    have h2 := key e' (F e') (he'x ▸ hx) (hF e')
    rw [he'x] at h2
    have h3 := key (e' * planeRotation (Real.pi / 2)) (F e' * revFrame) (h1 ▸ hy) fun i => by
      have h4 := hflip i.rev e'
      rw [Fin.rev_rev] at h4
      show P i (e' * halfTurn) * _ = _
      rw [h4, Units.val_mul, ← mul_assoc, hF e' i.rev, mul_assoc, mul_assoc, mul_coe_revFrame,
        coe_revFrame_mul]
      congr 1
      ext a b
      simp [single_apply, Fin.rev_eq_iff]
    rw [h1, mul_smul, ← minusFlag_eq_smul_plusFlag] at h3
    exact ⟨(F e')⁻¹, inv_smul_eq_iff.2 h2, inv_smul_eq_iff.2 h3⟩
  · intro η M N lam A hM hN hA
    obtain ⟨d, hd, hanti, -⟩ := haxis η M N lam A hM hN hA
    refine ⟨(F N)⁻¹, d, by rwa [inv_inv], hanti, ?_⟩
    rw [inv_smul_eq_iff]
    exact key N (F N) (hN.infty_mem hM) (hF N)

end FurtherNotions.Anosov

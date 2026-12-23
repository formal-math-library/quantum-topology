/-
The parabolic fixed points of a group with a cusp basis are the centres of its horoballs.
-/
import Canon.Lemmas.Hyperbolic.CuspBound
import Canon.Lemmas.Hyperbolic.CuspidalHalfSpace
import Canon.Lemmas.Hyperbolic.MoebiusAction
import Canon.Lemmas.Hyperbolic.SiteCells.CuspSites

/-!
# Parabolic fixed points and horoball vectors

A null vector of the future cone has a point at infinity. For a complete structure with a cusp
basis this is a bijection, compatible with the group, from the orbit of the vectors of the
horoballs onto the parabolic fixed points; a structure whose orbits all meet a compact set has no
parabolic fixed point. Both rest on one fact: a parabolic element moves some points arbitrarily
little.

## Main results

* `Hyperbolic.CompleteStructure.not_isParabolicFixedPoint_of_cocompact`
-/

noncomputable section

open Complex ComplexConjugate Matrix Set OnePoint
open scoped MatrixGroups OnePoint

namespace Hyperbolic

namespace SiteCells

/-- The point at infinity of a null vector. -/
def nullPoint (v : Space) : OnePoint ℂ :=
  if v.2.1 = 0 then ∞ else ((v.2.2 / v.2.1 : ℂ) : OnePoint ℂ)

/-- The entries of the vector of a horoball. -/
theorem horoballVector_eq (g : SL(2, ℂ)) :
    horoballVector g = (normSq (g 0 0), normSq (g 1 0), g 0 0 * conj (g 1 0)) := by
  refine (ofMatrix_toMatrix _).symm.trans ?_
  rw [horoballVector, toMatrix_congruence]
  show ((_ : ℂ).re, (_ : ℂ).re, _) = _
  simp [toMatrix, Matrix.mul_apply, normSq_apply]

/-- The point of the vector of a horoball is its centre. -/
theorem nullPoint_horoballVector (g : SL(2, ℂ)) :
    nullPoint (horoballVector g) = moebiusAtInfinity g ∞ := by
  classical
  rw [horoballVector_eq, moebiusAtInfinity, smul_infty_eq_ite, nullPoint]
  by_cases hc : g 1 0 = 0
  · simp [hc]
  · rw [if_neg (by simpa [normSq_eq_zero] using hc),
      if_neg (by simpa [Matrix.SpecialLinearGroup.toGL] using hc)]
    refine congrArg OnePoint.some ?_
    show g 0 0 * conj (g 1 0) / ((normSq (g 1 0) : ℝ) : ℂ) = g 0 0 / g 1 0
    rw [← mul_conj, mul_div_mul_right _ _ ((map_ne_zero _).2 hc)]

/-- Null vectors with the same point are orthogonal. -/
theorem polar_eq_zero_of_nullPoint_eq {v v' : Space} (hv : quad v = 0) (hv' : quad v' = 0)
    (h : nullPoint v = nullPoint v') : polar v v' = 0 := by
  rw [polar_apply]
  rw [quad] at hv hv'
  by_cases hb : v.2.1 = 0 <;> by_cases hb' : v'.2.1 = 0 <;>
    simp only [nullPoint, hb, hb', if_true, if_false] at h
  · have hw : v.2.2 = 0 := by simpa [hb, normSq_eq_zero] using hv
    simp [hb, hb', hw]
  · exact absurd h (infty_ne_coe _)
  · exact absurd h (coe_ne_infty _)
  · rw [OnePoint.coe_eq_coe, div_eq_div_iff (by exact_mod_cast hb) (by exact_mod_cast hb')] at h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp [normSq_apply] at hre him hv hv' ⊢
    refine mul_left_cancel₀ (mul_ne_zero hb hb') ?_
    linear_combination v'.2.1 ^ 2 * hv + v.2.1 ^ 2 * hv' +
      (v.2.2.re * v'.2.1 - v'.2.2.re * v.2.1) * hre + (v.2.2.im * v'.2.1 - v'.2.2.im * v.2.1) * him

/-- A parabolic matrix fixing a point acts as a translation in a coordinate centred there. -/
theorem exists_eq_shift_of_isParabolic {B : SL(2, ℂ)} {p : OnePoint ℂ}
    (hB : (B : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic) (hp : moebiusAtInfinity B p = p) :
    ∃ (h : SL(2, ℂ)) (w : ℂ), moebiusAtInfinity h ∞ = p ∧ w ≠ 0 ∧
      ∀ q, moebius B (h • q) = h • UpperHalfSpace.shift w q := by
  obtain ⟨h, hh⟩ := exists_moebiusAtInfinity_infty_eq p
  set C := h⁻¹ * B * h with hC
  have hfix : moebiusAtInfinity C ∞ = ∞ := by
    rw [hC, moebiusAtInfinity_mul, moebiusAtInfinity_mul, hh, hp, ← hh, ← moebiusAtInfinity_mul,
      inv_mul_cancel, moebiusAtInfinity_one]
  have hc : C 1 0 = 0 := by
    simpa [Matrix.SpecialLinearGroup.toGL] using smul_infty_eq_self_iff.1 hfix
  have hCp : (C : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic := by
    have e : (C : Matrix (Fin 2) (Fin 2) ℂ) = (Matrix.SpecialLinearGroup.toGL h).val⁻¹ *
        (B : Matrix _ _ ℂ) * (Matrix.SpecialLinearGroup.toGL h).val := by
      rw [← Matrix.coe_units_inv, ← map_inv]
      simp [hC, Matrix.inv_def]
    rw [e, Matrix.isParabolic_conj'_iff]
    exact hB
  obtain ⟨had, hb⟩ := (Matrix.isParabolic_iff_of_upperTriangular hc).1 hCp
  have hdet := HalfSpaceAux.det_entries C
  rw [hc, mul_zero, sub_zero, ← had] at hdet
  refine ⟨h, C 0 0 * C 0 1, hh, mul_ne_zero (left_ne_zero_of_mul_eq_one hdet) hb, fun q => ?_⟩
  have hCT : C = translationMatrix (C 0 0 * C 0 1) ∨ C = -translationMatrix (C 0 0 * C 0 1) := by
    rcases mul_self_eq_one_iff.1 hdet with ha | ha
    · exact Or.inl (Subtype.ext (by
        ext i j; fin_cases i <;> fin_cases j <;> simp [translationMatrix, ha, hc, ← had]))
    · exact Or.inr (Subtype.ext (by
        rw [Matrix.SpecialLinearGroup.coe_neg]
        ext i j; fin_cases i <;> fin_cases j <;> simp [translationMatrix, ha, hc, ← had]))
  have hCq : C • q = UpperHalfSpace.shift (C 0 0 * C 0 1) q := by
    generalize hv : C 0 0 * C 0 1 = v at hCT
    rcases hCT with e | e <;> rw [e]
    · exact DFunLike.congr_fun (moebius_translationMatrix v) q
    · rw [UpperHalfSpace.sl_neg_smul]
      exact DFunLike.congr_fun (moebius_translationMatrix v) q
  show B • h • q = _
  rw [← hCq, hC, ← mul_smul, ← mul_smul, mul_assoc, mul_inv_cancel_left]

/-- Matrices with the same isometry act alike at infinity. -/
theorem moebiusAtInfinity_eq_of_moebius_eq {A A' : SL(2, ℂ)} (h : moebius A = moebius A')
    (p : OnePoint ℂ) : moebiusAtInfinity A p = moebiusAtInfinity A' p := by
  rcases (moebius_eq_one_iff (A'⁻¹ * A)).1 (by rw [map_mul, map_inv, h, inv_mul_cancel]) with e | e
  · rw [inv_mul_eq_one.1 e]
  · rw [inv_mul_eq_iff_eq_mul] at e
    subst e
    rw [moebiusAtInfinity_mul]
    classical
    congr 1
    induction p using OnePoint.rec with
    | infty => simp [moebiusAtInfinity, smul_infty_eq_ite, Matrix.SpecialLinearGroup.toGL]
    | coe z => simp [moebiusAtInfinity, smul_some_eq_ite, Matrix.SpecialLinearGroup.toGL]

/-- A nontrivial translation in a coordinate fixes only its centre. -/
theorem eq_of_shift_of_moebiusAtInfinity_eq {A g : SL(2, ℂ)} {w : ℂ} (hw : w ≠ 0)
    (hA : ∀ q, moebius A (g • q) = g • UpperHalfSpace.shift w q) {p : OnePoint ℂ}
    (hp : moebiusAtInfinity A p = p) : p = moebiusAtInfinity g ∞ := by
  classical
  have e : moebius A = moebius (g * translationMatrix w * g⁻¹) := by
    rw [eq_conj_translation hA, map_mul, map_mul, moebius_translationMatrix, map_inv]
  rw [moebiusAtInfinity_eq_of_moebius_eq e, moebiusAtInfinity_mul, moebiusAtInfinity_mul] at hp
  set x := moebiusAtInfinity g⁻¹ p with hx
  have hback : ∀ y, moebiusAtInfinity g⁻¹ (moebiusAtInfinity g y) = y := fun y => by
    rw [← moebiusAtInfinity_mul, inv_mul_cancel, moebiusAtInfinity_one]
  have hfix : moebiusAtInfinity (translationMatrix w) x = x := by
    rw [← hback (moebiusAtInfinity (translationMatrix w) x), hp]
  have hpx : p = moebiusAtInfinity g x := by
    rw [hx, ← moebiusAtInfinity_mul, mul_inv_cancel, moebiusAtInfinity_one]
  rw [hpx]
  clear_value x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    simp [moebiusAtInfinity, smul_some_eq_ite, translationMatrix,
      Matrix.SpecialLinearGroup.toGL, hw] at hfix

/-- A translation in a coordinate moves its high points arbitrarily little. -/
theorem exists_forall_dist_lt (w : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : UpperHalfSpace, dist q (UpperHalfSpace.shift w q) < ε := by
  set T : ℝ := ‖w‖ / ε + 1
  have hT : 0 < T := by positivity
  refine ⟨UpperHalfSpace.mk 0 T hT, ?_⟩
  by_contra! hle
  have h1 := one_add_sq_div_two_le_cosh dist_nonneg (x := dist (UpperHalfSpace.mk 0 T hT)
    (UpperHalfSpace.shift w (UpperHalfSpace.mk 0 T hT)))
  have h2 : Real.cosh (dist (UpperHalfSpace.mk 0 T hT)
      (UpperHalfSpace.shift w (UpperHalfSpace.mk 0 T hT))) = 1 + normSq w / (2 * T ^ 2) :=
    cosh_dist_mk_add _ w
  rw [h2, Complex.normSq_eq_norm_sq] at h1
  have h3 : ε ^ 2 ≤ ‖w‖ ^ 2 / T ^ 2 := by
    have := pow_le_pow_left₀ hε.le hle 2
    have e : ‖w‖ ^ 2 / (2 * T ^ 2) * 2 = ‖w‖ ^ 2 / T ^ 2 := by field_simp
    nlinarith
  rw [le_div_iff₀ (pow_pos hT 2), ← mul_pow] at h3
  have := (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg w) two_ne_zero).1 h3
  have e : ε * T = ‖w‖ + ε := by simp only [T]; field_simp
  linarith

end SiteCells

namespace CompleteStructure

open SiteCells

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
  {hΓ : S.Γ ≤ orientationPreserving} {k : ℕ} {m l : Fin k → S.Γ} {g : Fin k → SL(2, ℂ)}
  {a b : Fin k → ℂ}

/-- A parabolic element of the group moves some point less than any bound. -/
theorem exists_dist_lt_of_isParabolicFixedPoint {p : OnePoint ℂ}
    (hp : IsParabolicFixedPoint S.Γ p) :
    ∃ B : SL(2, ℂ), moebius B ∈ S.Γ ∧ moebius B ≠ 1 ∧ moebiusAtInfinity B p = p ∧
      ∀ ε > 0, ∃ x, dist x (moebius B x) < ε := by
  obtain ⟨B, hB, hBp, hfix⟩ := hp
  obtain ⟨h, w, hh, hw, hshift⟩ := exists_eq_shift_of_isParabolic hBp hfix
  refine ⟨B, hB, fun h1 => hw ?_, hfix, fun ε hε => ?_⟩
  · have := hshift (UpperHalfSpace.mk 0 1 one_pos)
    rw [h1] at this
    simpa [UpperHalfSpace.shift] using
      (congrArg UpperHalfSpace.z (smul_left_cancel h this)).symm
  · obtain ⟨q, hq⟩ := exists_forall_dist_lt w hε
    exact ⟨h • q, by rwa [hshift, dist_smul]⟩

/-- A structure whose orbits all meet a compact set has no parabolic fixed point. -/
theorem not_isParabolicFixedPoint_of_cocompact {K : Set UpperHalfSpace} (hK : IsCompact K)
    (hcov : ∀ p, ∃ γ ∈ S.Γ, γ p ∈ K) (p : OnePoint ℂ) : ¬ IsParabolicFixedPoint S.Γ p := by
  intro hp
  obtain ⟨B, hB, hne, -, hsmall⟩ := exists_dist_lt_of_isParabolicFixedPoint hp
  obtain ⟨ε, hε, hle⟩ := S.exists_pos_forall_le_dist_apply hK
  obtain ⟨x, hx⟩ := hsmall ε hε
  obtain ⟨γ, hγ, hmem⟩ := hcov x
  have h := hle _ hmem (γ * moebius B * γ⁻¹) (S.Γ.mul_mem (S.Γ.mul_mem hγ hB) (S.Γ.inv_mem hγ))
    fun h => hne (by simpa using h)
  have e : (γ * moebius B * γ⁻¹) (γ x) = γ (moebius B x) :=
    congrArg (fun y => γ (moebius B y)) (γ.symm_apply_apply x)
  rw [e, γ.dist_eq] at h
  linarith

variable (hΓ g) in
/-- The point at infinity of a vector of the orbit of the horoball vectors. -/
def cuspPoint (v : CuspSite hΓ g) : OnePoint ℂ := nullPoint v.vec

/-- The point of a translate is the translate of the centre. -/
theorem cuspPoint_of {γ : S.Γ} {A : SL(2, ℂ)} (hA : moebius A = γ.1) (i : Fin k) :
    cuspPoint hΓ g (Orbit.of γ i) = moebiusAtInfinity (A * g i) ∞ := by
  have e : S.linearAction hΓ γ = congruence A := congruence_eq_of_moebius_eq
    ((MonoidHom.mem_range.1 (hΓ γ.2)).choose_spec.trans hA.symm)
  show nullPoint (S.linearAction hΓ γ (horoballVector (g i))) = _
  rw [e, ← nullPoint_horoballVector, horoballVector, horoballVector, map_mul,
    Module.End.mul_apply]

variable (h : S.IsCuspCoordinates m l g a b)

include h in
/-- The point of a horoball vector is a parabolic fixed point. -/
theorem isParabolicFixedPoint_cuspPoint (v : CuspSite hΓ g) :
    IsParabolicFixedPoint S.Γ (cuspPoint hΓ g v) := by
  obtain ⟨γ, i, rfl⟩ := v.exists_of_eq
  obtain ⟨A, hA⟩ := MonoidHom.mem_range.1 (hΓ γ.2)
  set G := A * g i
  have ha : a i ≠ 0 := by simpa using (h.linearIndependent i).ne_zero 0
  refine ⟨G * translationMatrix (a i) * G⁻¹, ?_, ?_, ?_⟩
  · have e : moebius (G * translationMatrix (a i) * G⁻¹) =
        γ.1 * (m i).1 * γ.1⁻¹ := by
      rw [eq_conj_translation (h.shift_meridian i), map_mul, map_mul, map_inv, map_mul,
        moebius_translationMatrix, hA]
      group
    rw [e]
    exact S.Γ.mul_mem (S.Γ.mul_mem γ.2 (m i).2) (S.Γ.inv_mem γ.2)
  · rw [show ((G * translationMatrix (a i) * G⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
      (Matrix.SpecialLinearGroup.toGL G).val * (translationMatrix (a i)).1 *
        (Matrix.SpecialLinearGroup.toGL G).val⁻¹ by
        rw [← Matrix.coe_units_inv, ← map_inv]; simp [Matrix.inv_def],
      Matrix.isParabolic_conj_iff, Matrix.isParabolic_iff_of_upperTriangular rfl]
    exact ⟨rfl, ha⟩
  · rw [cuspPoint_of hA, moebiusAtInfinity_mul, ← moebiusAtInfinity_mul G⁻¹, inv_mul_cancel,
      moebiusAtInfinity_one, moebiusAtInfinity_mul]
    classical
    congr 1
    simp [moebiusAtInfinity, smul_infty_eq_ite, translationMatrix,
      Matrix.SpecialLinearGroup.toGL]


include h in
/-- Every parabolic fixed point is the point of a horoball vector. -/
theorem exists_cuspPoint_eq {p : OnePoint ℂ} (hp : IsParabolicFixedPoint S.Γ p) :
    ∃ v : CuspSite hΓ g, cuspPoint hΓ g v = p := by
  obtain ⟨B, hB, hne, hfix, hsmall⟩ := exists_dist_lt_of_isParabolicFixedPoint hp
  obtain ⟨K, hK, hcov⟩ := h.exists_cover
  obtain ⟨K', hK', hcov'⟩ := S.exists_isCompact_forall_exists_mem_mul_dilationMatrix
    h.linearIndependent h.shift_meridian h.shift_longitude hK hcov (fun _ => 2) fun _ => two_pos
  obtain ⟨ε, hε, hle⟩ := S.exists_pos_forall_le_dist_apply hK'
  obtain ⟨x, hx⟩ := hsmall (min ε (Real.log 2)) (lt_min hε (Real.log_pos one_lt_two))
  obtain ⟨γ, hγ, hmem⟩ := hcov' x
  obtain ⟨A, hA⟩ := MonoidHom.mem_range.1 (hΓ hγ)
  set δ := γ * moebius B * γ⁻¹ with hδ
  have hδΓ : δ ∈ S.Γ := S.Γ.mul_mem (S.Γ.mul_mem hγ hB) (S.Γ.inv_mem hγ)
  have hδ1 : δ ≠ 1 := fun h1 => hne (by simpa [hδ] using h1)
  have hδx : δ (γ x) = γ (moebius B x) :=
    congrArg (fun y => γ (moebius B y)) (γ.symm_apply_apply x)
  rcases hmem with hmem | hmem
  · have h' := hle _ hmem δ hδΓ hδ1
    rw [hδx, γ.dist_eq] at h'
    linarith [min_le_left ε (Real.log 2)]
  obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
  rw [horoball_mul_dilationMatrix] at hi
  obtain ⟨q, hq, hqx⟩ := hi
  have hq2 : 2 < q.t := hq
  set q' := (g i)⁻¹ • δ (γ x)
  have hd : dist q q' < Real.log 2 := by
    rw [← dist_smul (g i), smul_inv_smul, show g i • q = γ x from hqx, hδx, γ.dist_eq]
    exact hx.trans_le (min_le_right _ _)
  have hq' : 1 < q'.t := by
    have h1 := UpperHalfSpace.abs_log_t_sub_log_t_le q q'
    have h2 : Real.log 2 < Real.log q.t := Real.log_lt_log two_pos hq2
    rw [← Real.log_pos_iff q'.t_pos.le]
    linarith [le_abs_self (Real.log q.t - Real.log q'.t)]
  obtain ⟨-, hmem'⟩ := h.eq_of_apply_eq hδΓ (i := i) (j := i) (p := q) (q := q')
    (one_lt_two.trans hq2) hq' (by
    rw [show g i • q = γ x from hqx, smul_inv_smul])
  obtain ⟨w, hw⟩ := exists_shift_of_mem_closure (h.shift_meridian i) (h.shift_longitude i) hmem'
  have hw0 : w ≠ 0 := fun h0 => hδ1 (IsometryEquiv.ext fun y => by
    conv_lhs => rw [← smul_inv_smul (g i) y]
    rw [hw, h0]
    show g i • UpperHalfSpace.mk (_ + 0) _ _ = y
    conv_rhs => rw [← smul_inv_smul (g i) y]
    exact congrArg (g i • ·) (UpperHalfSpace.ext (add_zero _) rfl))
  have hM : moebius (A * B * A⁻¹) = δ := by rw [map_mul, map_mul, map_inv, hA]
  have hfix' : moebiusAtInfinity A p = moebiusAtInfinity (g i) ∞ :=
    eq_of_shift_of_moebiusAtInfinity_eq (A := A * B * A⁻¹) hw0 (fun q => hM ▸ hw q) (by
      rw [← moebiusAtInfinity_mul, inv_mul_cancel_right, moebiusAtInfinity_mul, hfix])
  refine ⟨Orbit.of (⟨γ, hγ⟩ : S.Γ)⁻¹ i, ?_⟩
  rw [cuspPoint_of (A := A⁻¹) (by rw [map_inv, hA]; rfl), moebiusAtInfinity_mul, ← hfix',
    ← moebiusAtInfinity_mul, inv_mul_cancel, moebiusAtInfinity_one]


end CompleteStructure

end Hyperbolic

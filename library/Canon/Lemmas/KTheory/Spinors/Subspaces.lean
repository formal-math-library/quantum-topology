/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Spinors.Complex

/-!
# Spinors of subspaces

An isometry of complex vector spaces has exactly one extension to the spinors that respects Clifford
multiplication and the vacuum.  So every subspace has a projection on its spinors, which depends
continuously on the subspace.

## Main definitions

* `KTheory.Spinors.IsSpinorInclusion`: the inclusion of the spinors of a subspace.
* `KTheory.Spinors.IsSpinorProj`: the projection on the spinors of a subspace.

## Main results

* `KTheory.Spinors.exists_isSpinorInclusion`: existence.
* `KTheory.Spinors.continuous_of_isSpinorProj`: continuity of the projections.
-/

noncomputable section

open Matrix
open scoped ComplexOrder

namespace KTheory.Spinors

variable {P d d' : ℕ}

/-- The isometry `i` includes the spinors of `ℂ^d` in those of `ℂ^P`, for the isometry `b` of these
spaces. -/
structure IsSpinorInclusion (b : Matrix (Fin P) (Fin d) ℂ)
    (i : Matrix (Fin (2 ^ (0 + P))) (Fin (2 ^ (0 + d))) ℂ) : Prop where
  isometry : iᴴ * i = 1
  clifford (z : Fin d → ℂ) : i * unitaryClifford d z = unitaryClifford P (b *ᵥ z) * i
  vacuum : i *ᵥ vacuum d = vacuum P

/-- Clifford multiplication is self-adjoint. -/
theorem conjTranspose_unitaryClifford (z : Fin P → ℂ) :
    (unitaryClifford P z)ᴴ = unitaryClifford P z :=
  conjTranspose_complexGamma _ _

/-- Only numbers commute with Clifford multiplication. -/
theorem exists_smul_one_of_commute_unitaryClifford
    {X : Matrix (Fin (2 ^ (0 + P))) (Fin (2 ^ (0 + P))) ℂ}
    (h : ∀ z, Commute X (unitaryClifford P z)) : ∃ r : ℂ, X = r • 1 :=
  exists_smul_one_of_commute_complexGamma fun u => by
    obtain ⟨z, rfl⟩ := (complexCoords P).surjective u
    rw [complexGamma_complexCoords]
    exact h z

/-- A matrix that commutes with Clifford multiplication and fixes the vacuum is the identity. -/
theorem eq_one_of_commute_unitaryClifford
    {X : Matrix (Fin (2 ^ (0 + P))) (Fin (2 ^ (0 + P))) ℂ}
    (h : ∀ z, Commute X (unitaryClifford P z)) (hv : X *ᵥ vacuum P = vacuum P) : X = 1 := by
  obtain ⟨r, rfl⟩ := exists_smul_one_of_commute_unitaryClifford h
  rw [smul_mulVec, one_mulVec] at hv
  rw [smul_left_injective ℂ (vacuum_ne_zero P) (hv.trans (one_smul ℂ _).symm), one_smul]

namespace IsSpinorInclusion

variable {b : Matrix (Fin P) (Fin d) ℂ} {b' : Matrix (Fin d) (Fin d') ℂ}
  {i j : Matrix (Fin (2 ^ (0 + P))) (Fin (2 ^ (0 + d))) ℂ}
  {i' : Matrix (Fin (2 ^ (0 + d))) (Fin (2 ^ (0 + d'))) ℂ}

/-- The adjoint respects Clifford multiplication. -/
theorem clifford_conjTranspose (h : IsSpinorInclusion b i) (z : Fin d → ℂ) :
    unitaryClifford d z * iᴴ = iᴴ * unitaryClifford P (b *ᵥ z) := by
  have h₁ := congrArg conjTranspose (h.clifford z)
  rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_unitaryClifford,
    conjTranspose_unitaryClifford] at h₁

/-- The adjoint maps the vacuum to the vacuum. -/
theorem conjTranspose_vacuum (h : IsSpinorInclusion b i) :
    iᴴ *ᵥ Spinors.vacuum P = Spinors.vacuum d := by
  rw [← h.vacuum, mulVec_mulVec, h.isometry, one_mulVec]

/-- **The inclusion is unique.** -/
theorem unique (h : IsSpinorInclusion b i) (h' : IsSpinorInclusion b j) : i = j := by
  have h₁ : iᴴ * j = 1 := eq_one_of_commute_unitaryClifford (fun z => by
    rw [Commute, SemiconjBy, Matrix.mul_assoc, h'.clifford, ← Matrix.mul_assoc,
      ← h.clifford_conjTranspose, Matrix.mul_assoc])
    (by rw [← mulVec_mulVec, h'.vacuum, h.conjTranspose_vacuum])
  have h₂ : jᴴ * i = 1 := by
    rw [← conjTranspose_conjTranspose i, ← conjTranspose_mul, h₁, conjTranspose_one]
  refine sub_eq_zero.1 (conjTranspose_mul_self_eq_zero.1 ?_)
  rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h₁, h₂, h.isometry,
    h'.isometry, sub_self]

/-- Inclusions may be composed. -/
theorem comp (h : IsSpinorInclusion b i) (h' : IsSpinorInclusion b' i') :
    IsSpinorInclusion (b * b') (i * i') where
  isometry := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc iᴴ, h.isometry, Matrix.one_mul,
      h'.isometry]
  clifford z := by
    rw [Matrix.mul_assoc, h'.clifford, ← Matrix.mul_assoc, h.clifford, mulVec_mulVec,
      Matrix.mul_assoc]
  vacuum := by rw [← mulVec_mulVec, h'.vacuum, h.vacuum]

/-- An inclusion keeps the grading. -/
theorem grading (h : IsSpinorInclusion b i) :
    i * spinorGrading (0 + d) = spinorGrading (0 + P) * i := by
  have hε (n : ℕ) := spinorGrading_mul_self (0 + n)
  have hε' (n : ℕ) := conjTranspose_spinorGrading (0 + n)
  have hc (n : ℕ) (z : Fin n → ℂ) : spinorGrading (0 + n) * unitaryClifford n z =
      -(unitaryClifford n z * spinorGrading (0 + n)) := spinorGrading_mul_complexGamma _ _
  have h₁ : IsSpinorInclusion b (spinorGrading (0 + P) * i * spinorGrading (0 + d)) := by
    refine ⟨?_, fun z => ?_, ?_⟩
    · rw [conjTranspose_mul, conjTranspose_mul, hε', hε']
      calc _ = spinorGrading (0 + d) * (iᴴ * (spinorGrading (0 + P) * spinorGrading (0 + P)) * i) *
            spinorGrading (0 + d) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hε, Matrix.mul_one, h.isometry, Matrix.mul_one, hε]
    · calc _ = -(spinorGrading (0 + P) * (i * unitaryClifford d z) * spinorGrading (0 + d)) := by
            rw [Matrix.mul_assoc _ (spinorGrading (0 + d)), hc, Matrix.mul_neg]
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [h.clifford, ← Matrix.mul_assoc, hc, Matrix.neg_mul, Matrix.neg_mul, neg_neg]
            simp only [Matrix.mul_assoc]
    · rw [← mulVec_mulVec, ← mulVec_mulVec, spinorGrading_mulVec_vacuum, h.vacuum,
        spinorGrading_mulVec_vacuum]
  conv_lhs => rw [h.unique h₁]
  rw [Matrix.mul_assoc, hε, Matrix.mul_one]

end IsSpinorInclusion

/-- The inclusion of the spinors when a last coordinate is added. -/
theorem isSpinorInclusion_succ (P : ℕ) :
    IsSpinorInclusion ((1 : Matrix (Fin (P + 1)) (Fin (P + 1)) ℂ).submatrix id Fin.castSucc)
      ((fromRows (1 : Matrix (Fin (2 ^ (0 + P))) (Fin (2 ^ (0 + P))) ℂ) 0).submatrix
        (doublingEquiv (0 + P)).symm id) := by
  refine ⟨?_, fun z => ?_, ?_⟩
  · rw [conjTranspose_submatrix]
    refine (submatrix_mul_equiv _ _ _ (doublingEquiv (0 + P)).symm _).trans ?_
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
    simp
  · have hz (j : Fin (P + 1)) : ((1 : Matrix (Fin (P + 1)) (Fin (P + 1)) ℂ).submatrix id
        Fin.castSucc *ᵥ z) j = (Fin.snoc z 0 : Fin (P + 1) → ℂ) j := by
      refine Fin.lastCases ?_ (fun j => ?_) j <;>
        simp [mulVec, dotProduct, Matrix.one_apply, Fin.castSucc_inj, (Fin.castSucc_lt_last _).ne']
    have h : unitaryClifford (P + 1) (Fin.snoc z 0) =
        spinorBlock (unitaryClifford P z) 0 0 (unitaryClifford P z) := by
      refine (complexGamma_planeCoords_succ 0 _).trans ?_
      simp
      rfl
    rw [funext hz, h, spinorBlock]
    refine (submatrix_mul_equiv (fromRows 1 0) (unitaryClifford P z) _ (Equiv.refl _) id).trans
      (Eq.trans ?_ (submatrix_mul_equiv _ _ _ (doublingEquiv (0 + P)).symm _).symm)
    simp only [fromRows_mul, fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul,
      Matrix.mul_one, Matrix.mul_zero, add_zero]
  · refine (submatrix_mulVec_equiv _ _ _ (Equiv.refl _)).trans ?_
    rw [fromRows_mulVec]
    simp
    rfl

/-- An isometry that is not surjective extends to one more dimension. -/
theorem exists_isometry_succ {b : Matrix (Fin P) (Fin d) ℂ} (hb : bᴴ * b = 1) (hd : d < P) :
    ∃ b' : Matrix (Fin P) (Fin (d + 1)) ℂ, b'ᴴ * b' = 1 ∧
      b' * (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ).submatrix id Fin.castSucc = b := by
  obtain ⟨u, hu, hu₁⟩ : ∃ u, bᴴ *ᵥ u = 0 ∧ star u ⬝ᵥ u = 1 := by
    have h := LinearMap.ker_ne_bot_of_finrank_lt (f := bᴴ.mulVecLin) (by simpa)
    obtain ⟨u, hu : bᴴ *ᵥ u = 0, hu₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    obtain ⟨h₁, h₂⟩ := Complex.pos_iff.1 (dotProduct_star_self_pos_iff.2 hu₀)
    obtain ⟨r, hr⟩ : ∃ r : ℝ, star u ⬝ᵥ u = r := ⟨_, Complex.ext rfl h₂.symm⟩
    rw [hr, Complex.ofReal_re] at h₁
    refine ⟨(√r)⁻¹ • u, by rw [mulVec_smul, hu, smul_zero], ?_⟩
    rw [star_smul, smul_dotProduct, dotProduct_smul, hr, star_trivial, smul_smul, ← mul_inv,
      Real.mul_self_sqrt h₁.le, Complex.real_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ h₁.ne',
      Complex.ofReal_one]
  refine ⟨of fun i => Fin.snoc (b i) (u i), ?_, ?_⟩
  · ext j k
    have h₁ (j) : ∑ i, star (b i j) * u i = 0 := congrFun hu j
    have h₂ (j) : ∑ i, star (u i) * b i j = 0 := by
      have := congrArg star (h₁ j)
      simpa [mul_comm] using this
    have h₃ (j k) : ∑ i, star (b i j) * b i k = (1 : Matrix (Fin d) (Fin d) ℂ) j k :=
      congrFun (congrFun hb j) k
    rw [mul_apply]
    refine Fin.lastCases ?_ (fun j => ?_) j <;> refine Fin.lastCases ?_ (fun k => ?_) k
    · simpa [dotProduct] using hu₁
    · simpa [Matrix.one_apply, (Fin.castSucc_lt_last _).ne'] using h₂ k
    · simpa [Matrix.one_apply, (Fin.castSucc_lt_last _).ne] using h₁ j
    · simpa [Matrix.one_apply] using h₃ j k
  · ext i j
    simp [mul_apply, Matrix.one_apply]

/-- **Every isometry has an inclusion of the spinors.** -/
theorem exists_isSpinorInclusion {b : Matrix (Fin P) (Fin d) ℂ} (hb : bᴴ * b = 1) :
    ∃ i, IsSpinorInclusion b i := by
  have hd : d ≤ P := by
    have h := rank_mul_le_right bᴴ b
    rw [hb, rank_one, Fintype.card_fin] at h
    exact h.trans (rank_le_height b)
  induction h : P - d generalizing d with
  | zero =>
    obtain rfl : d = P := by omega
    obtain ⟨T, hT⟩ := exists_isVacuumLift (mem_unitaryGroup_iff'.2 hb)
    exact ⟨T, mem_unitaryGroup_iff'.1 hT.mem_unitaryGroup, hT.clifford, hT.vacuum⟩
  | succ k ih =>
    obtain ⟨b', hb', rfl⟩ := exists_isometry_succ hb (by omega)
    obtain ⟨i, hi⟩ := ih hb' (by omega) (by omega)
    exact ⟨_, hi.comp (isSpinorInclusion_succ d)⟩

/-- A self-adjoint idempotent is the projection on the image of an isometry. -/
theorem exists_isometry {p : Matrix (Fin P) (Fin P) ℂ} (hp : pᴴ = p) (hp' : p * p = p) :
    ∃ (d : ℕ) (b : Matrix (Fin P) (Fin d) ℂ), bᴴ * b = 1 ∧ b * bᴴ = p := by
  have h : IsIdempotentElem (toLin' p) := (toLin'_mul p p).symm.trans (congrArg _ hp')
  exact ⟨_, exists_isometry_of_isIdempotentElem hp hp' (N := Module.finrank ℂ (toLin' p).range)
    (by rw [← trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ h).trace])⟩

/-- The matrix `T` is the projection on the spinors of the image of the projection `p`. -/
structure IsSpinorProj (p : Matrix (Fin P) (Fin P) ℂ)
    (T : Matrix (Fin (2 ^ (0 + P))) (Fin (2 ^ (0 + P))) ℂ) : Prop where
  conjTranspose : Tᴴ = T
  mul_self : T * T = T
  clifford (z : Fin P → ℂ) : T * unitaryClifford P (p *ᵥ z) = unitaryClifford P (p *ᵥ z) * T
  vacuum : T *ᵥ vacuum P = vacuum P
  trace_eq : T.trace = 2 ^ p.trace

/-- The projection on the image of an inclusion of spinors. -/
theorem IsSpinorInclusion.isSpinorProj {b : Matrix (Fin P) (Fin d) ℂ} (hb : bᴴ * b = 1)
    {i : Matrix (Fin (2 ^ (0 + P))) (Fin (2 ^ (0 + d))) ℂ} (h : IsSpinorInclusion b i) :
    IsSpinorProj (b * bᴴ) (i * iᴴ) where
  conjTranspose := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  mul_self := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc iᴴ, h.isometry, Matrix.one_mul]
  clifford z := by
    rw [← mulVec_mulVec, Matrix.mul_assoc, ← h.clifford_conjTranspose, ← Matrix.mul_assoc,
      h.clifford, Matrix.mul_assoc]
  vacuum := by rw [← mulVec_mulVec, h.conjTranspose_vacuum, h.vacuum]
  trace_eq := by
    rw [trace_mul_comm, h.isometry, trace_mul_comm, hb, trace_one, trace_one, Fintype.card_fin,
      Fintype.card_fin, zero_add, Complex.cpow_natCast, Nat.cast_pow, Nat.cast_ofNat]

namespace IsSpinorProj

variable {p p' : Matrix (Fin P) (Fin P) ℂ} {T T' : Matrix (Fin (2 ^ (0 + P))) (Fin (2 ^ (0 + P))) ℂ}

/-- The projection is that on the image of an inclusion. -/
theorem eq_mul_conjTranspose {b : Matrix (Fin P) (Fin d) ℂ} (hb : bᴴ * b = 1)
    (h : IsSpinorProj (b * bᴴ) T) {i : Matrix (Fin (2 ^ (0 + P))) (Fin (2 ^ (0 + d))) ℂ}
    (hi : IsSpinorInclusion b i) : T = i * iᴴ := by
  have h₁ : iᴴ * T * i = 1 := eq_one_of_commute_unitaryClifford (fun z => by
    have hz : (b * bᴴ) *ᵥ (b *ᵥ z) = b *ᵥ z := by
      rw [mulVec_mulVec, Matrix.mul_assoc, hb, Matrix.mul_one]
    have h₂ := h.clifford (b *ᵥ z)
    rw [hz] at h₂
    rw [Commute, SemiconjBy, Matrix.mul_assoc, hi.clifford, Matrix.mul_assoc iᴴ,
      ← Matrix.mul_assoc T, h₂, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hi.clifford_conjTranspose,
      Matrix.mul_assoc (unitaryClifford d z), Matrix.mul_assoc (unitaryClifford d z)])
    (by rw [← mulVec_mulVec, ← mulVec_mulVec, hi.vacuum, h.vacuum, hi.conjTranspose_vacuum])
  have h₂ : T * i = i := by
    refine sub_eq_zero.1 (conjTranspose_mul_self_eq_zero.1 ?_)
    rw [conjTranspose_sub, conjTranspose_mul, h.conjTranspose, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.mul_assoc iᴴ T T, h.mul_self, ← Matrix.mul_assoc,
      h₁, hi.isometry, sub_self]
  have h₃ : iᴴ * T = iᴴ := by rw [← h.conjTranspose, ← conjTranspose_mul, h₂]
  refine sub_eq_zero.1 (trace_conjTranspose_mul_self_eq_zero_iff.1 ?_)
  have h₄ := hi.isSpinorProj hb
  rw [conjTranspose_sub, h.conjTranspose, h₄.conjTranspose, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_sub, h.mul_self, h₄.mul_self, ← Matrix.mul_assoc, h₂, Matrix.mul_assoc i, h₃,
    sub_self, sub_zero, trace_sub, h.trace_eq, h₄.trace_eq, sub_self]

/-- **The projection is unique.** -/
theorem unique (hp : pᴴ = p) (hp' : p * p = p) (h : IsSpinorProj p T) (h' : IsSpinorProj p T') :
    T = T' := by
  obtain ⟨d, b, hb, rfl⟩ := exists_isometry hp hp'
  obtain ⟨i, hi⟩ := exists_isSpinorInclusion hb
  rw [h.eq_mul_conjTranspose hb hi, h'.eq_mul_conjTranspose hb hi]

/-- The projection keeps the grading. -/
theorem grading (hp : pᴴ = p) (hp' : p * p = p) (h : IsSpinorProj p T) :
    T * spinorGrading (0 + P) = spinorGrading (0 + P) * T := by
  obtain ⟨d, b, hb, rfl⟩ := exists_isometry hp hp'
  obtain ⟨i, hi⟩ := exists_isSpinorInclusion hb
  have h₁ := congrArg Matrix.conjTranspose hi.grading
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_spinorGrading,
    conjTranspose_spinorGrading] at h₁
  rw [h.eq_mul_conjTranspose hb hi, Matrix.mul_assoc, ← h₁, ← Matrix.mul_assoc, hi.grading,
    Matrix.mul_assoc]

/-- The lift of a unitary matrix that maps one subspace to another one. -/
theorem lift_mul (hp : pᴴ = p) (hp' : p * p = p) (h : IsSpinorProj p T) (h' : IsSpinorProj p' T')
    {U : Matrix.unitaryGroup (Fin P) ℂ} (hU : U.1 * p = p' * U.1) :
    vacuumLift P U * T = T' * vacuumLift P U := by
  obtain ⟨d, b, hb, rfl⟩ := exists_isometry hp hp'
  obtain ⟨i, hi⟩ := exists_isSpinorInclusion hb
  obtain ⟨hS, hS', hS''⟩ := isVacuumLift U
  have h₁ : U.1ᴴ * U.1 = 1 := mem_unitaryGroup_iff'.1 U.2
  have h₁' : U.1 * U.1ᴴ = 1 := mem_unitaryGroup_iff.1 U.2
  have h₂ : (vacuumLift P U)ᴴ * vacuumLift P U = 1 := mem_unitaryGroup_iff'.1 hS
  have h₃ : p' = (U.1 * b) * (U.1 * b)ᴴ := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc b, ← Matrix.mul_assoc, hU,
      Matrix.mul_assoc, h₁', Matrix.mul_one]
  subst h₃
  rw [h.eq_mul_conjTranspose hb hi, h'.eq_mul_conjTranspose (by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ U.1, h₁, Matrix.one_mul, hb])
    (IsSpinorInclusion.comp ⟨h₂, hS', hS''⟩ hi), conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [h₂, Matrix.mul_one]

end IsSpinorProj

/-- **Every subspace has a projection on its spinors.** -/
theorem exists_isSpinorProj {p : Matrix (Fin P) (Fin P) ℂ} (hp : pᴴ = p) (hp' : p * p = p) :
    ∃ T, IsSpinorProj p T := by
  obtain ⟨d, b, hb, rfl⟩ := exists_isometry hp hp'
  obtain ⟨i, hi⟩ := exists_isSpinorInclusion hb
  exact ⟨_, hi.isSpinorProj hb⟩

/-- **The projections depend continuously on the subspace.** -/
theorem continuous_of_isSpinorProj {X : Type*} [TopologicalSpace X]
    {p : X → Matrix (Fin P) (Fin P) ℂ} (hp : Continuous p) (hp₁ : ∀ x, (p x)ᴴ = p x)
    (hp₂ : ∀ x, p x * p x = p x) {T : X → Matrix (Fin (2 ^ (0 + P))) (Fin (2 ^ (0 + P))) ℂ}
    (hT : ∀ x, IsSpinorProj (p x) (T x)) : Continuous T := by
  have := CompactThom.compactSpace_unitaryGroup (Fin (2 ^ (0 + P)))
  let f (x : X) : Matrix.unitaryGroup (Fin (2 ^ (0 + P))) ℂ := ⟨T x + T x - 1, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_sub, conjTranspose_add,
      (hT x).conjTranspose, conjTranspose_one]
    simp only [sub_mul, mul_sub, add_mul, mul_add, (hT x).mul_self, mul_one, one_mul]
    abel⟩
  let S (u : Matrix.unitaryGroup (Fin (2 ^ (0 + P))) ℂ) := (2 : ℂ)⁻¹ • (u.1 + 1)
  have hf (x) : S (f x) = T x := by
    simp only [S, f, sub_add_cancel, ← two_smul ℂ (T x), smul_smul]
    rw [inv_mul_cancel₀ two_ne_zero, one_smul]
  have hS : Continuous S := continuous_matrix fun i j =>
    continuous_const.mul ((continuous_subtype_val.matrix_elem i j).add continuous_const)
  refine (hS.comp (Continuous.of_isClosed_graph (f := f) ?_)).congr hf
  have h₁ : {q : X × Matrix.unitaryGroup (Fin (2 ^ (0 + P))) ℂ | q.2 = f q.1} =
      {q | IsSpinorProj (p q.1) (S q.2)} := by
    refine Set.ext fun q => ⟨fun h => ?_, fun h => Subtype.ext ?_⟩
    · change IsSpinorProj _ _
      rw [show q.2 = f q.1 from h, hf]
      exact hT q.1
    · have h₂ := IsSpinorProj.unique (hp₁ q.1) (hp₂ q.1) h (hT q.1)
      have h₃ : S q.2 + S q.2 - 1 = q.2.1 := by
        simp only [S, ← two_smul ℂ ((2 : ℂ)⁻¹ • (q.2.1 + 1)), smul_smul]
        rw [mul_inv_cancel₀ two_ne_zero, one_smul, add_sub_cancel_right]
      rw [← h₃, h₂]
  have hp₀ : Continuous fun q : X × Matrix.unitaryGroup (Fin (2 ^ (0 + P))) ℂ => p q.1 :=
    hp.comp continuous_fst
  have hS₀ : Continuous fun q : X × Matrix.unitaryGroup (Fin (2 ^ (0 + P))) ℂ => S q.2 :=
    hS.comp continuous_snd
  have hc : Continuous (unitaryClifford P) := LinearMap.continuous_of_finiteDimensional _
  have h₂ : {q : X × Matrix.unitaryGroup (Fin (2 ^ (0 + P))) ℂ | IsSpinorProj (p q.1) (S q.2)} =
      {q | (S q.2)ᴴ = S q.2} ∩ {q | S q.2 * S q.2 = S q.2} ∩
        (⋂ z, {q | S q.2 * unitaryClifford P (p q.1 *ᵥ z) =
          unitaryClifford P (p q.1 *ᵥ z) * S q.2}) ∩ {q | S q.2 *ᵥ vacuum P = vacuum P} ∩
        {q | (S q.2).trace = 2 ^ (p q.1).trace} :=
    Set.ext fun q => ⟨fun h => ⟨⟨⟨⟨h.1, h.2⟩, Set.mem_iInter.2 h.3⟩, h.4⟩, h.5⟩, fun h =>
      ⟨h.1.1.1.1, h.1.1.1.2, Set.mem_iInter.1 h.1.1.2, h.1.2, h.2⟩⟩
  rw [h₁, h₂]
  refine ((((isClosed_eq hS₀.matrix_conjTranspose hS₀).inter (isClosed_eq (hS₀.matrix_mul hS₀)
    hS₀)).inter (isClosed_iInter fun z => ?_)).inter (isClosed_eq
      (hS₀.matrix_mulVec continuous_const) continuous_const)).inter (isClosed_eq hS₀.matrix_trace
        (hp₀.matrix_trace.const_cpow (.inl two_ne_zero)))
  have hz := hc.comp (hp₀.matrix_mulVec (continuous_const (y := z)))
  exact isClosed_eq (hS₀.matrix_mul hz) (hz.matrix_mul hS₀)

end KTheory.Spinors

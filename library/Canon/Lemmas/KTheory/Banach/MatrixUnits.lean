/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.Continuity
import Canon.Lemmas.KTheory.Banach.SuspensionVanishing

/-!
# Lifting invariant systems of matrix units from a limit

Invariant idempotents, invertible elements and vanishing idempotents pass from the limit of a
system of Banach algebras with actions of a compact group to the algebras of the system.  So
does a system of matrix units permuted by the conjugations with a representation: from any lift
of the units the idempotent near the matrix of the units and the idempotent near their diagonal
sum give exact matrix units further on in the system, with no choice of a vector.

## Main results

* `KTheory.AlgAction.IsLimitCone.exists_idempotent_lift`: invariant idempotents lift.
* `KTheory.AlgAction.IsLimitCone.exists_matrixUnits`: invariant matrix units lift.
-/

open Matrix
open scoped Matrix.Norms.Operator

namespace KTheory

/-- An idempotent of norm less than one is zero. -/
theorem eq_zero_of_isIdempotentElem_of_norm_lt_one {R : Type*} [NonUnitalNormedRing R] {d : R}
    (hd : IsIdempotentElem d) (h : ‖d‖ < 1) : d = 0 := by
  by_contra hne
  have h' := norm_mul_le d d
  rw [hd.eq] at h'
  exact absurd h' (not_le.2 (mul_lt_of_lt_one_right (norm_pos_iff.2 hne) h))

section Units

variable {R : Type*} [Ring R] [Algebra ℂ R] {δ : Type*} [Fintype δ] [DecidableEq δ]

/-- The block matrix on pairs of indices with copies of a matrix on the diagonal. -/
def diagonalCopies (M : Matrix δ δ R) : Matrix (δ × δ) (δ × δ) R :=
  Matrix.of fun x y => if x.1 = y.1 then M x.2 y.2 else 0

omit [Algebra ℂ R] in
/-- Copies of an idempotent form an idempotent. -/
theorem isIdempotentElem_diagonalCopies {M : Matrix δ δ R} (hM : IsIdempotentElem M) :
    IsIdempotentElem (diagonalCopies M) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rcases eq_or_ne i k with rfl | h
  · simpa [diagonalCopies, Matrix.mul_apply, Fintype.sum_prod_type] using
      congrFun (congrFun hM.eq j) l
  · simp [diagonalCopies, Matrix.mul_apply, Fintype.sum_prod_type, h]

/-- The column of a matrix, with entries multiplied by `q`. -/
def unitColumn (M : Matrix δ δ R) (q : R) : Matrix (δ × δ) (Fin 1) R :=
  Matrix.of fun x _ => M x.2 x.1 * q

/-- The row of a matrix, with entries multiplied by the size and by `y * q`. -/
def unitRow (M : Matrix δ δ R) (q y : R) : Matrix (Fin 1) (δ × δ) R :=
  Matrix.of fun _ x => (Fintype.card δ : ℂ) • (y * q * M x.1 x.2)

variable {M : Matrix δ δ R} {q y : R}

omit [DecidableEq δ] in
/-- The row times the column. -/
theorem unitRow_mul_unitColumn (hM : IsIdempotentElem M) :
    unitRow M q y * unitColumn M q =
      Matrix.of fun _ _ => y * ((Fintype.card δ : ℂ) • (q * (∑ i, M i i) * q)) := by
  ext a b
  have h : ∀ i, ∑ j, M i j * (M j i * q) = M i i * q := fun i => by
    simp only [← mul_assoc, ← Finset.sum_mul]
    rw [← Matrix.mul_apply, hM.eq]
  simp only [unitRow, unitColumn, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type,
    smul_mul_assoc, mul_assoc, ← Finset.smul_sum, ← Finset.mul_sum, h, mul_smul_comm,
    Finset.sum_mul]

/-- The column times the row lies under the copies of the idempotent, and their difference is
idempotent. -/
theorem isIdempotentElem_diagonalCopies_sub (hM : IsIdempotentElem M) (hq : IsIdempotentElem q)
    (hy : y * ((Fintype.card δ : ℂ) • (q * (∑ i, M i i) * q)) = q) :
    IsIdempotentElem (diagonalCopies M - unitColumn M q * unitRow M q y) := by
  have hleft : diagonalCopies M * unitColumn M q = unitColumn M q := by
    ext ⟨i, j⟩ a
    simp only [diagonalCopies, unitColumn, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type,
      ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, ← mul_assoc, ← Finset.sum_mul]
    rw [← Matrix.mul_apply, hM.eq]
  have hright : unitRow M q y * diagonalCopies M = unitRow M q y := by
    ext a ⟨k, l⟩
    simp only [diagonalCopies, unitRow, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type,
      mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, smul_mul_assoc, mul_assoc (y * q), ← Finset.smul_sum,
      ← Finset.mul_sum]
    rw [← Matrix.mul_apply, hM.eq]
  have hq' : unitColumn M q * (Matrix.of fun _ _ => q : Matrix (Fin 1) (Fin 1) R) =
      unitColumn M q := by
    ext x a
    simp [unitColumn, Matrix.mul_apply, mul_assoc, hq.eq]
  set u := unitColumn M q
  set v := unitRow M q y
  have hvu : v * u = Matrix.of fun _ _ => q := by rw [unitRow_mul_unitColumn hM, hy]
  have h₁ : diagonalCopies M * (u * v) = u * v := by rw [← Matrix.mul_assoc, hleft]
  have h₂ : u * v * diagonalCopies M = u * v := by rw [Matrix.mul_assoc, hright]
  have h₃ : u * v * (u * v) = u * v := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc v, hvu, ← Matrix.mul_assoc, hq']
  rw [IsIdempotentElem, sub_mul, mul_sub, mul_sub, (isIdempotentElem_diagonalCopies hM).eq, h₁,
    h₂, h₃]
  abel

/-- The products of the matrix units when the column times the row is the copies. -/
theorem matrixUnits_mul (h : diagonalCopies M = unitColumn M q * unitRow M q y) (a b c d : δ) :
    (Fintype.card δ : ℂ) • (y * q * M a b * q) * ((Fintype.card δ : ℂ) • (y * q * M c d * q)) =
      if b = c then (Fintype.card δ : ℂ) • (y * q * M a d * q) else 0 := by
  have h' := congrFun (congrFun h (b, a)) (c, d)
  simp only [diagonalCopies, unitColumn, unitRow, Matrix.mul_apply, Matrix.of_apply,
    Fin.sum_univ_one] at h'
  calc (Fintype.card δ : ℂ) • (y * q * M a b * q) * ((Fintype.card δ : ℂ) • (y * q * M c d * q))
      = (Fintype.card δ : ℂ) •
          (y * q * (M a b * q * ((Fintype.card δ : ℂ) • (y * q * M c d))) * q) := by
        simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
    _ = _ := by rw [← h']; split_ifs <;> simp

end Units

namespace AlgAction

variable {G : Type*} [Group G] [TopologicalSpace G] {A : Type*}
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A scalar multiple times an element, over the algebra with a unit adjoined. -/
theorem smul_mul_unitization (c : ℂ) (x y : Unitization ℂ A) : c • x * y = c • (x * y) :=
  Algebra.smul_mul_assoc c x y

/-- An element times a scalar multiple, over the algebra with a unit adjoined. -/
theorem mul_smul_unitization (c : ℂ) (x y : Unitization ℂ A) : x * (c • y) = c • (x * y) :=
  Algebra.mul_smul_comm c x y

/-- The diagonal sum of an intertwiner of a representation with itself is invariant. -/
theorem unitAction_sum_diagonal {α : AlgAction G A} {ρ : G →* Matrix κ κ ℂ}
    {M : Matrix κ κ (Unitization ℂ A)} (hM : Intertwines α.unitAction ρ ρ M) (g : G) :
    α.unitAction g (∑ i, M i i) = ∑ i, M i i := by
  set K := (ρ g).map (algebraMap ℂ (Unitization ℂ A))
  set K' := (ρ g⁻¹).map (algebraMap ℂ (Unitization ℂ A))
  have hK : K' * K = 1 := by
    rw [← Matrix.map_mul, ← map_mul, inv_mul_cancel, map_one,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hK' : K * K' = 1 := by
    rw [← Matrix.map_mul, ← map_mul, mul_inv_cancel, map_one,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have h : M.map (α.unitAction g) = K' * (M * K) := by
    rw [← hM g, ← Matrix.mul_assoc, hK, Matrix.one_mul]
  calc α.unitAction g (∑ i, M i i) = ∑ i, (K' * (M * K)) i i := by simp [← h, map_sum]
    _ = ∑ i, ∑ j, (M * K) i j * K' j i := by
      simp only [Matrix.mul_apply (M := K')]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [K', Matrix.map_apply]
      exact Algebra.commutes _ _
    _ = _ := by simp only [← Matrix.mul_apply, Matrix.mul_assoc, hK', Matrix.mul_one]

variable {ι : Type*} [Preorder ι] {Bs : ι → Type*} [∀ i, NonUnitalNormedRing (Bs i)]
  [∀ i, NormedSpace ℂ (Bs i)] [∀ i, IsScalarTower ℂ (Bs i) (Bs i)]
  [∀ i, SMulCommClass ℂ (Bs i) (Bs i)] [∀ i, CompleteSpace (Bs i)]
  {α : AlgAction G A} {βs : ∀ i, AlgAction G (Bs i)}
  {t : ∀ {i j}, i ≤ j → Bs i →ₙₐ[ℂ] Bs j} {s : ∀ i, Bs i →ₙₐ[ℂ] A}

namespace IsLimitCone

variable (hL : IsLimitCone Bs α βs t s)

include hL

/-- An intertwiner with scalar part zero and idempotent image is near an idempotent intertwiner
with the same image. -/
theorem exists_idempotent_lift {ρ : G →* Matrix κ κ ℂ} {i : ι}
    {M : Matrix κ κ (Unitization ℂ (Bs i))} (hM : Intertwines (βs i).unitAction ρ ρ M)
    (h0 : ∀ k l, (M k l).fst = 0) (he : IsIdempotentElem (M.map (unitMap (s i)))) :
    ∃ j, ∃ _ : i ≤ j, ∃ N : Matrix κ κ (Unitization ℂ (Bs j)), IsIdempotentElem N ∧
      Intertwines (βs j).unitAction ρ ρ N ∧ (∀ k l, (N k l).fst = 0) ∧
      N.map (unitMap (s j)) = M.map (unitMap (s i)) := by
  have h0' : ∀ k l, ((M * M - M) k l).fst = 0 := fun k l => by
    simp [Matrix.mul_apply, h0, fst_finsetSum, sub_eq_add_neg]
  have him : (M * M - M).map (unitMap (s i)) = 0 := by
    rw [Matrix.map_sub _ (map_sub (unitMap (s i))), Matrix.map_mul, he.eq, sub_self]
  obtain ⟨j, hij, hj⟩ := hL.exists_norm_toL1_lt h0' (ε := 1 / 4) (by norm_num)
    (by rw [him, map_zero, norm_zero]; norm_num)
  have : CompleteSpace (Matrix κ κ (WithLp 1 (Unitization ℂ (Bs j)))) :=
    inferInstanceAs (CompleteSpace (κ → κ → WithLp 1 (Unitization ℂ (Bs j))))
  set T := toL1 (M.map (unitMap (t hij))) with hT
  have hq : IsAlmostIdempotent T := by
    refine isAlmostIdempotent_of_norm_pow_lt one_ne_zero ?_
    rw [pow_one, pow_one, hT, ← map_mul, ← map_sub, ← Matrix.map_mul,
      ← Matrix.map_sub _ (map_sub (unitMap (t hij)))]
    linarith
  refine ⟨j, hij, toL1.symm (spectralIdempotent T), hq.isIdempotentElem.map toL1.symm,
    intertwines_spectralIdempotent (hM.map_algHom _ (hL.equivariant_map hij).unitMap) hq,
    fun k l => ?_, ?_⟩
  · have hf : Continuous (0 : Bs j →ₙₐ[ℂ] Bs j) := continuous_const
    have hz : (M.map (unitMap (t hij))).map (unitMap (0 : Bs j →ₙₐ[ℂ] Bs j)) = 0 := by
      ext a b <;> simp [h0]
    have h : l1Map (κ := κ) (0 : Bs j →ₙₐ[ℂ] Bs j) (toL1 (toL1.symm (spectralIdempotent T))) =
        0 := by
      rw [AlgEquiv.apply_symm_apply, map_spectralIdempotent hq _ (continuous_l1Map hf), hT,
        l1Map_toL1, hz, map_zero]
      exact spectralIdempotent_of_isIdempotentElem IsIdempotentElem.zero
    rw [l1Map_toL1, map_eq_zero_iff _ toL1.injective] at h
    simpa using congrArg (Unitization.fstHom ℂ (Bs j)) (congrFun (congrFun h k) l)
  · have hj' : (M.map (unitMap (t hij))).map (unitMap (s j)) = M.map (unitMap (s i)) := by
      ext a b <;> simp [hL.cone_map]
    have h := map_spectralIdempotent hq (l1Map (κ := κ) (s j))
      (continuous_l1Map (hL.continuous_cone j))
    rw [← AlgEquiv.apply_symm_apply toL1 (spectralIdempotent T), l1Map_toL1, hT, l1Map_toL1, hj',
      spectralIdempotent_of_isIdempotentElem (he.map toL1)] at h
    exact toL1.injective h

/-- An intertwiner whose image is the identity becomes invertible. -/
theorem exists_inverse_lift {ρ : G →* Matrix κ κ ℂ} {i : ι}
    {M : Matrix κ κ (Unitization ℂ (Bs i))} (hM : Intertwines (βs i).unitAction ρ ρ M)
    (h0 : ∀ k l, ((M - 1) k l).fst = 0) (h1 : M.map (unitMap (s i)) = 1) :
    ∃ j, ∃ hij : i ≤ j, ∃ N : Matrix κ κ (Unitization ℂ (Bs j)),
      Intertwines (βs j).unitAction ρ ρ N ∧ N * M.map (unitMap (t hij)) = 1 ∧
      M.map (unitMap (t hij)) * N = 1 ∧ N.map (unitMap (s j)) = 1 := by
  obtain ⟨j, hij, hj⟩ := hL.exists_norm_toL1_lt h0 one_pos (by
    rw [Matrix.map_sub _ (map_sub (unitMap (s i))), h1,
      Matrix.map_one _ (map_zero _) (map_one _), sub_self, map_zero, norm_zero]
    exact one_pos)
  have : CompleteSpace (Matrix κ κ (WithLp 1 (Unitization ℂ (Bs j)))) :=
    inferInstanceAs (CompleteSpace (κ → κ → WithLp 1 (Unitization ℂ (Bs j))))
  set T := M.map (unitMap (t hij))
  obtain ⟨U, hU⟩ : IsUnit (toL1 T) := by
    rw [Matrix.map_sub _ (map_sub (unitMap (t hij))), Matrix.map_one _ (map_zero _) (map_one _),
      map_sub, map_one, ← norm_neg, neg_sub] at hj
    simpa using (Units.oneSub _ hj).isUnit
  have h₁ : toL1.symm (↑U⁻¹ : Matrix κ κ (WithLp 1 (Unitization ℂ (Bs j)))) * T = 1 :=
    toL1.injective (by simp [← hU])
  have h₂ : T * toL1.symm (↑U⁻¹ : Matrix κ κ (WithLp 1 (Unitization ℂ (Bs j)))) = 1 :=
    toL1.injective (by simp [← hU])
  refine ⟨j, hij, _, (hM.map_algHom _ (hL.equivariant_map hij).unitMap).of_inverse h₁ h₂, h₁, h₂,
    ?_⟩
  have hTs : T.map (unitMap (s j)) = 1 := by
    rw [← h1]
    ext a b <;> simp [T, hL.cone_map]
  have h := congrArg (fun N : Matrix κ κ _ => N.map (unitMap (s j))) h₁
  simp only [Matrix.map_mul, hTs, Matrix.mul_one, Matrix.map_one _ (map_zero _) (map_one _)] at h
  exact h

omit [∀ i, CompleteSpace (Bs i)] in
/-- An idempotent with image zero becomes zero. -/
theorem exists_map_eq_zero {i : ι} {D : Matrix κ κ (Unitization ℂ (Bs i))}
    (hD : IsIdempotentElem D) (h0 : ∀ k l, (D k l).fst = 0) (h1 : D.map (unitMap (s i)) = 0) :
    ∃ j, ∃ hij : i ≤ j, D.map (unitMap (t hij)) = 0 := by
  obtain ⟨j, hij, hj⟩ := hL.exists_norm_toL1_lt h0 one_pos
    (by rw [h1, map_zero, norm_zero]; exact one_pos)
  exact ⟨j, hij, (map_eq_zero_iff _ toL1.injective).1 (eq_zero_of_isIdempotentElem_of_norm_lt_one
    ((isIdempotentElem_map_algHom hD _).map toL1) hj)⟩

variable {δ : Type*} [Fintype δ] [DecidableEq δ] [Nonempty δ] [IsTopologicalGroup G]
  [CompactSpace G] [CompleteSpace A]

/-- **Invariant matrix units in the limit lift to the system.** -/
theorem exists_matrixUnits {i₀ : ι} (hs : Function.Surjective (s i₀)) {ρ : G →* Matrix δ δ ℂ}
    (hρ : Continuous ρ) {e : Matrix δ δ A}
    (he : Intertwines α.unitAction ρ ρ (e.map fun a => (a : Unitization ℂ A)))
    (hmul : ∀ a b c d, e a b * e c d = if b = c then e a d else 0) :
    ∃ j, ∃ _ : i₀ ≤ j, ∃ f : Matrix δ δ (Bs j),
      Intertwines (βs j).unitAction ρ ρ (f.map fun x => (x : Unitization ℂ (Bs j))) ∧
      (∀ a b c d, f a b * f c d = if b = c then f a d else 0) ∧ f.map (s j) = e := by
  set n : ℂ := (Fintype.card δ : ℂ) with hn
  have hn0 : n ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  set eu : Matrix δ δ (Unitization ℂ A) := e.map fun a => (a : Unitization ℂ A) with heu
  have hmul' : ∀ a b c d, eu a b * eu c d = if b = c then eu a d else 0 := fun a b c d => by
    simp only [eu, Matrix.map_apply, ← Unitization.inr_mul, hmul]
    split_ifs <;> simp
  set z : Unitization ℂ A := ∑ a, eu a a with hz
  have hzl : ∀ a b, z * eu a b = eu a b := fun a b => by simp [z, Finset.sum_mul, hmul']
  have hzr : ∀ a b, eu a b * z = eu a b := fun a b => by simp [z, Finset.mul_sum, hmul']
  have hzz : z * z = z := by
    conv_lhs => arg 2; rw [hz]
    rw [Finset.mul_sum]
    simp only [hzl, ← hz]
  borelize G
  obtain ⟨U, hU, hUs⟩ := exists_intertwiner_map_eq (hL.equivariant_cone i₀)
    (hL.continuous_cone i₀) hρ hρ he fun a b => by simpa using hs _
  have hU0 : ∀ a b, (U a b).fst = 0 := fun a b => by
    simpa [eu] using congrArg (Unitization.fstHom ℂ A) (congrFun (congrFun hUs a) b)
  -- the idempotent near the diagonal sum
  set Z : Matrix (Fin 1) (Fin 1) (Unitization ℂ (Bs i₀)) := Matrix.of fun _ _ => ∑ a, U a a
  have hZs : Z.map (unitMap (s i₀)) = Matrix.of fun _ _ => z := by
    ext1 a b
    show unitMap (s i₀) (∑ c, U c c) = z
    rw [map_sum, hz]
    exact Finset.sum_congr rfl fun c _ => congrFun (congrFun hUs c) c
  have hZi : Intertwines (βs i₀).unitAction (1 : G →* Matrix (Fin 1) (Fin 1) ℂ)
      (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) Z := fun g => by
    simp only [MonoidHom.one_apply, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul,
      Matrix.mul_one]
    ext1 a b
    exact unitAction_sum_diagonal hU g
  obtain ⟨i₁, h₁, Q, hQ, hQi, hQ0, hQs⟩ := hL.exists_idempotent_lift hZi
    (fun a b => by simp [Z, fst_finsetSum, hU0])
    (by rw [hZs]; ext1 a b; simp [Matrix.mul_apply, hzz])
  -- the idempotent near the matrix of the units
  set M : Matrix δ δ (Unitization ℂ (Bs i₁)) := n⁻¹ • U.map (unitMap (t h₁))
  have hMs : M.map (unitMap (s i₁)) = n⁻¹ • eu := by
    ext1 a b
    simp only [M, Matrix.map_apply, Matrix.smul_apply, map_smul, ← hUs]
    congr 1
    ext <;> simp [hL.cone_map]
  obtain ⟨i₂, h₂, P, hP, hPi, hP0, hPs⟩ := hL.exists_idempotent_lift (ρ := ρ) (M := M) (i := i₁)
    ((hU.map_algHom _ (hL.equivariant_map h₁).unitMap).smul _)
    (fun a b => by simp [M, hU0])
    (by
      rw [hMs, IsIdempotentElem]
      ext1 a b
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_mul_unitization, mul_smul_unitization,
        hmul', if_true, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
        smul_smul, ← hn, mul_inv_cancel_left₀ hn0])
  rw [hMs] at hPs
  set φ := unitMap (t h₂)
  set Q₂ := Q.map φ with hQ₂
  set q := Q₂ 0 0
  have hQ₂i : Intertwines (βs i₂).unitAction _ _ Q₂ :=
    hQi.map_algHom φ (hL.equivariant_map h₂).unitMap
  have hqq : IsIdempotentElem q := by
    have := congrFun (congrFun (isIdempotentElem_map_algHom hQ φ).eq 0) 0
    rwa [Matrix.mul_apply, Fin.sum_univ_one] at this
  have hq0 : q.fst = 0 := by simp [q, Q₂, φ, hQ0]
  have hqs : unitMap (s i₂) q = z := by
    have := congrFun (congrFun (hQs.trans hZs) 0) 0
    simp only [Matrix.map_apply, Matrix.of_apply] at this
    rw [← this]
    ext <;> simp [q, Q₂, φ, hL.cone_map]
  -- the inverse of the normalising element
  set T : Matrix (Fin 1) (Fin 1) (Unitization ℂ (Bs i₂)) :=
    Matrix.of fun _ _ => ∑ a, P a a with hT
  have hTi : Intertwines (βs i₂).unitAction (1 : G →* Matrix (Fin 1) (Fin 1) ℂ)
      (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) T := fun g => by
    simp only [MonoidHom.one_apply, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul,
      Matrix.mul_one]
    ext1 a b
    exact unitAction_sum_diagonal hPi g
  set X : Matrix (Fin 1) (Fin 1) (Unitization ℂ (Bs i₂)) := 1 - Q₂ + n • (Q₂ * T * Q₂) with hX
  have hX00 : X 0 0 = 1 - q + n • (q * (∑ a, P a a) * q) := by
    simp [X, T, q, Matrix.mul_apply]
  have hPsum : n • unitMap (s i₂) (∑ a, P a a) = z := by
    have h : ∀ a, unitMap (s i₂) (P a a) = n⁻¹ • eu a a := fun a =>
      congrFun (congrFun hPs a) a
    simp only [map_sum, h, ← Finset.smul_sum, smul_smul, mul_inv_cancel₀ hn0, one_smul, ← hz]
  have hX1 : X.map (unitMap (s i₂)) = 1 := by
    refine Matrix.ext fun a b => ?_
    fin_cases a; fin_cases b
    simp only [Matrix.map_apply, Fin.zero_eta, hX00, map_add, map_sub, map_one, map_smul, map_mul,
      hqs, Matrix.one_apply_eq]
    have h : n • (z * unitMap (s i₂) (∑ a, P a a) * z) =
        z * (n • unitMap (s i₂) (∑ a, P a a)) * z := by
      rw [mul_smul_unitization, smul_mul_unitization]
    rw [h, hPsum, hzz, hzz, sub_add_cancel]
  obtain ⟨i₃, h₃, Y, hYi, hYX, hXY, hYs⟩ := hL.exists_inverse_lift
    (hQ₂i.one_sub.add (((hQ₂i.mul hTi).mul hQ₂i).smul n))
    (fun a b => by
      fin_cases a; fin_cases b
      simp [T, Q₂, φ, Matrix.mul_apply, hQ0, fst_finsetSum, hP0, sub_eq_add_neg]) hX1
  set ψ := unitMap (t h₃)
  set P₃ := P.map ψ with hP₃
  set r := ψ q
  set y := Y 0 0
  have hrr : IsIdempotentElem r := hqq.map ψ
  have hP₃i : IsIdempotentElem P₃ := isIdempotentElem_map_algHom hP _
  have hrs : unitMap (s i₃) r = z := by
    rw [← hqs]
    ext <;> simp [r, ψ, hL.cone_map]
  have hP₃s : ∀ a b, unitMap (s i₃) (P₃ a b) = n⁻¹ • eu a b := fun a b => by
    refine Eq.trans ?_ (congrFun (congrFun hPs a) b)
    ext <;> simp [P₃, ψ, hL.cone_map]
  have hys : unitMap (s i₃) y = 1 := by simpa [y] using congrFun (congrFun hYs 0) 0
  have hyx : y * (1 - r + n • (r * (∑ a, P₃ a a) * r)) = 1 := by
    have := congrFun (congrFun hYX 0) 0
    simp only [Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_one, Matrix.one_apply_eq,
      ← hX] at this
    rw [hX00] at this
    simpa [r, P₃, y, map_sum] using this
  have hyr : y * (n • (r * (∑ a, P₃ a a) * r)) = r := by
    calc y * (n • (r * (∑ a, P₃ a a) * r))
        = y * (1 - r + n • (r * (∑ a, P₃ a a) * r)) * r := by
          simp only [mul_assoc, add_mul, sub_mul, one_mul, smul_mul_unitization, hrr.eq, sub_self,
            zero_add]
      _ = r := by rw [hyx, one_mul]
  -- the copies of the idempotent are the column times the row further on
  set D := diagonalCopies P₃ - unitColumn P₃ r * unitRow P₃ r y
  have hr0 : r.fst = 0 := by simp [r, ψ, hq0]
  obtain ⟨i₄, h₄, hD₄⟩ := hL.exists_map_eq_zero (D := D)
    (isIdempotentElem_diagonalCopies_sub hP₃i hrr hyr)
    (fun x x' => by
      simp [D, diagonalCopies, unitColumn, unitRow, Matrix.mul_apply, P₃, ψ, hP0, hr0, apply_ite,
        sub_eq_add_neg])
    (by
      ext1 ⟨b, a⟩ ⟨c, d⟩
      simp only [D, Matrix.map_apply, Matrix.sub_apply, Matrix.zero_apply, map_sub, diagonalCopies,
        unitColumn, unitRow, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_one, map_mul,
        map_smul, hrs, hys, one_mul, apply_ite (unitMap (s i₃)), map_zero, hP₃s,
        smul_mul_unitization, mul_smul_unitization, smul_smul, hzl, hzr, hmul', ← hn]
      split_ifs <;> simp [hn0])
  set χ := unitMap (t h₄)
  have hD' : diagonalCopies (P₃.map χ) =
      unitColumn (P₃.map χ) (χ r) * unitRow (P₃.map χ) (χ r) (χ y) := by
    have hd : (diagonalCopies P₃).map χ = diagonalCopies (P₃.map χ) := by
      ext1 a b
      simp [diagonalCopies, apply_ite χ]
    have hu : (unitColumn P₃ r).map χ = unitColumn (P₃.map χ) (χ r) := by
      ext1 a b
      simp [unitColumn]
    have hv : (unitRow P₃ r y).map χ = unitRow (P₃.map χ) (χ r) (χ y) := by
      ext1 a b
      simp [unitRow]
    rw [← hd, ← hu, ← hv, ← Matrix.map_mul, ← sub_eq_zero, ← Matrix.map_sub _ (map_sub χ), hD₄]
  set F : Matrix δ δ (Unitization ℂ (Bs i₄)) :=
    Matrix.of fun a b => n • (χ y * χ r * P₃.map χ a b * χ r) with hF
  have hF0 : ∀ a b, ((F a b).snd : Unitization ℂ (Bs i₄)) = F a b := fun a b => by
    refine Unitization.ext ?_ (by simp)
    simp [F, χ, hr0]
  refine ⟨i₄, h₁.trans (h₂.trans (h₃.trans h₄)), Matrix.of fun a b => (F a b).snd, ?_,
    fun a b c d => ?_, ?_⟩
  · have hFeq : ((Matrix.of fun a b => (F a b).snd).map fun x =>
        (x : Unitization ℂ (Bs i₄))) = F := Matrix.ext hF0
    rw [hFeq]
    intro g
    have hinv : ∀ w : Unitization ℂ (Bs i₃),
        (βs i₃).unitAction g w = w → (βs i₄).unitAction g (χ w) = χ w := fun w hw => by
      rw [← (hL.equivariant_map h₄).unitMap, hw]
    have hy' : (βs i₃).unitAction g y = y := by
      simpa [y, Matrix.map_one _ (map_zero _) (map_one _)] using congrFun (congrFun (hYi g) 0) 0
    have hr' : (βs i₃).unitAction g r = r := by
      have : (βs i₂).unitAction g q = q := by
        simpa [q, Matrix.map_one _ (map_zero _) (map_one _)] using
          congrFun (congrFun (hQ₂i g) 0) 0
      rw [← (hL.equivariant_map h₃).unitMap, this]
    have hPg := (hPi.map_algHom _ (hL.equivariant_map h₃).unitMap).map_algHom χ
      (hL.equivariant_map h₄).unitMap g
    ext1 a b
    have h := congrFun (congrFun hPg a) b
    simp only [Matrix.mul_apply, Matrix.map_apply] at h ⊢
    simp only [F, Matrix.of_apply, Matrix.map_apply, map_smul, map_mul, hinv y hy', hinv r hr']
    calc ∑ x, algebraMap ℂ (Unitization ℂ (Bs i₄)) (ρ g a x) *
          (n • (χ y * χ r * (βs i₄).unitAction g (χ (P₃ x b)) * χ r))
        = n • (χ y * χ r * (∑ x, algebraMap ℂ (Unitization ℂ (Bs i₄)) (ρ g a x) *
            (βs i₄).unitAction g (χ (P₃ x b))) * χ r) := by
          simp only [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, Algebra.algebraMap_eq_smul_one,
            one_mul, smul_mul_unitization, mul_smul_unitization, smul_smul, mul_comm n]
      _ = n • (χ y * χ r * (∑ x, χ (P₃ a x) *
            algebraMap ℂ (Unitization ℂ (Bs i₄)) (ρ g x b)) * χ r) :=
          congrArg (fun w => n • (χ y * χ r * w * χ r)) h
      _ = _ := by
          simp only [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, Algebra.algebraMap_eq_smul_one,
            mul_one, smul_mul_unitization, mul_smul_unitization, smul_smul, mul_comm n]
  · refine Unitization.inr_injective (R := ℂ) ?_
    simp only [Matrix.of_apply, Unitization.inr_mul, hF0, apply_ite (Unitization.inr (R := ℂ)),
      Unitization.inr_zero]
    exact matrixUnits_mul hD' a b c d
  · ext1 a b
    refine Unitization.inr_injective (R := ℂ) ?_
    have h : (s i₄ (F a b).snd : Unitization ℂ A) = unitMap (s i₄) (F a b) := by
      conv_rhs => rw [← hF0 a b]
      ext <;> simp
    simp only [Matrix.map_apply, Matrix.of_apply, h]
    have hχ : ∀ w, unitMap (s i₄) (χ w) = unitMap (s i₃) w := fun w => by
      ext <;> simp [χ, hL.cone_map]
    simp only [F, Matrix.of_apply, map_smul, map_mul, Matrix.map_apply, hχ, hrs, hys, hP₃s,
      one_mul, smul_mul_unitization, mul_smul_unitization, hzl, hzr, smul_smul, hn0,
      mul_inv_cancel₀, ne_eq, not_false_iff, one_smul]
    rfl

end IsLimitCone

end AlgAction

end KTheory

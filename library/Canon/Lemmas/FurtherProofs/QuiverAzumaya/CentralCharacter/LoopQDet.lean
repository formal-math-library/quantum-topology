/-
The quantum determinant of the moment matrix of a loop.
-/
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.LoopEdge
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.MomentCrossing
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.CentralCharacter.PointIdentity
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.CentralCharacter.TriangularQDet

/-!
# The quantum determinant of the moment matrix of a loop

A loop gives an edge by the triangular factors of its second matrix, and the moment matrices of the
edge have the same product of quantum determinants as the moment matrix of the loop.

* `FurtherProofs.QuiverAzumaya.HasEdgeQDet.loop`: the determinant of a loop from that of an edge.
-/

noncomputable section

namespace FurtherProofs.QuiverAzumaya

open Matrix QuantumGroup QuantumGroup.QuiverFrobenius FurtherTheory.QuiverAzumaya

/-- A product of commuting elements that are cancelled by factors of another product. -/
theorem prod_ofFn_mul_prod_ofFn {B : Type*} [Ring B] {n : ℕ} {u u' v : Fin n → B}
    (h : ∀ i, u i * u' i = 1) (hu : ∀ i j, Commute (u i) (u' j)) (hv : ∀ i j, Commute (u i) (v j)) :
    (List.ofFn u).prod * (List.ofFn fun i => u' i * v i).prod = (List.ofFn v).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc : Commute (List.ofFn fun i : Fin n => u i.succ).prod (u' 0 * v 0) :=
      Commute.list_prod_left _ _ fun b hb => by
        obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hb
        exact (hu _ _).mul_right (hv _ _)
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      List.prod_cons, mul_assoc, ← mul_assoc _ (u' 0 * v 0), hc.eq, mul_assoc, ← mul_assoc (u 0),
      ← mul_assoc (u 0), h, one_mul,
      ih (fun i => h i.succ) (fun i j => hu i.succ j.succ) fun i j => hv i.succ j.succ]

section Loop

variable {k : Type*} [Field k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B] {N : ℕ}
  {A D A' D' U U' L L' V V' W W' : Matrix (Fin N) (Fin N) B}

/-- The diagonals of the upper factors of the moment matrix and of the second matrix of a loop
commute. -/
theorem commute_diagonal_loop (h : IsLoopPair q A D) (hA : A * A' = 1) (hA' : A' * A = 1)
    (hD : D * D' = 1) (hD' : D' * D = 1) (hUL : IsUpperLower D U U' L L')
    (hVW : IsUpperLower (D * A' * D' * A) V V' W W') (i j : Fin N) : Commute (V i i) (U j j) := by
  refine commute_diagonal_of_cross (q := q) hUL (diagonal_cross_of_conj hVW ?_ i) j
  have e := (crosses_loopCommutator (V := Unit) (d := fun _ => N) (v := ()) ⟨A, A', hA, hA'⟩
    ⟨D, D', hD, hD'⟩ h).2
  simp only [Crosses, Braiding.conj, Braiding.symm, stdBraiding_hom_self, stdBraiding_inv_self] at e
  rw [inv_inv, rMat21_eq_flip_conj, rMat21_eq_flip_conj, legTwo_eq_flip_conj]
  simpa only [Units.val_mul, Units.inv_mk, Matrix.mul_assoc, flipMat_mul_cancel] using e

/-- **The quantum determinant of the moment matrix of a loop** is the product of those of the moment
matrices of an edge. -/
theorem exists_isEdgePair_reflectionQDet {s : ℕ} (hq : q ^ (2 * s + 1) = 1)
    (hc : (q : k) - ↑q⁻¹ ≠ 0) (h : IsLoopPair q A D) (hA : A * A' = 1) (hA' : A' * A = 1)
    (hD : D * D' = 1) (hD' : D' * D = 1) (hUL : IsUpperLower D U U' L L')
    (hVW : IsUpperLower (D * A' * D' * A) V V' W W') :
    ∃ X Y, IsEdgePair q X Y ∧ 1 + ((q : k) - ↑q⁻¹) • (X * Y) = D' ∧
      reflectionQDet q D * reflectionQDet q (1 + ((q : k) - ↑q⁻¹) • (Y * X)) =
        reflectionQDet q (D * A' * D' * A) := by
  obtain ⟨X, Y, hXY, e₁, e₂⟩ := exists_isEdgePair_of_loop hUL hq hc h hA hA' hD hD'
  refine ⟨X, Y, hXY, e₁, ?_⟩
  have hT := hXY.coFactor_reflection
  rw [e₂] at hT ⊢
  obtain ⟨d, d'⟩ := lowerFactor_mul_inv hUL s
  set P := Matrix.diagonal fun i => U i i ^ s
  set P' := Matrix.diagonal fun i => U' i i ^ s
  have conj : ∀ Z Z' : Matrix (Fin N) (Fin N) B, P' * Z * P * (P' * Z' * P) = P' * (Z * Z') * P :=
    fun Z Z' => by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P P', d, Matrix.one_mul]
  have inv : ∀ {Z Z' T T' : Matrix (Fin N) (Fin N) B}, Z * Z' = 1 → T * T' = 1 →
      P' * (T * Z) * P * (P' * (Z' * T') * P) = 1 := fun {Z Z' T T'} hZ hT => by
    rw [conj, Matrix.mul_assoc T, ← Matrix.mul_assoc Z, hZ, Matrix.one_mul, hT, Matrix.mul_one, d']
  have diag : ∀ (Z : Matrix (Fin N) (Fin N) B) i,
      (P' * Z * P) i i = U' i i ^ s * Z i i * U i i ^ s := fun Z i => by
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hP : ∀ i, U' i i ^ s * U i i ^ s = 1 := fun i => by
    simpa [P, P'] using congrFun (congrFun d' i) i
  have hT' : IsUpperLower (P' * U' * (D * A' * D' * A) * lowerFactor U L' s)
      (P' * (U' * V) * P) (P' * (V' * U) * P) (P' * (W * L') * P) (P' * (L * W') * P) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun i => ?_, ?_, ?_, ?_, ?_⟩
    · rw [conj, hVW.eq_mul]
      simp only [lowerFactor, Matrix.mul_assoc, P]
    · exact ((Matrix.blockTriangular_diagonal _).mul (hUL.upper'.mul hVW.upper)).mul
        (Matrix.blockTriangular_diagonal _)
    · exact ((Matrix.blockTriangular_diagonal _).mul (hVW.upper'.mul hUL.upper)).mul
        (Matrix.blockTriangular_diagonal _)
    · exact ((Matrix.blockTriangular_diagonal _).mul (hVW.lower.mul hUL.lower')).mul
        (Matrix.blockTriangular_diagonal _)
    · exact ((Matrix.blockTriangular_diagonal _).mul (hUL.lower.mul hVW.lower')).mul
        (Matrix.blockTriangular_diagonal _)
    · rw [diag, mul_apply_self_of_lower hVW.lower hUL.lower', hVW.apply_self, hUL.apply_self',
        mul_one, mul_one, hP]
    · exact inv hVW.mul_upper' hUL.upper'_mul
    · exact inv hUL.mul_upper' hVW.upper'_mul
    · exact inv hUL.lower'_mul hVW.mul_lower'
    · exact inv hVW.lower'_mul hUL.mul_lower'
  have e : ∀ i, U i i * U' i i = 1 := fun i => by
    rw [← mul_apply_self_of_upper hUL.upper hUL.upper', hUL.mul_upper', Matrix.one_apply_eq]
  have e' : ∀ i, U' i i * U i i = 1 := fun i => by
    rw [← mul_apply_self_of_upper hUL.upper' hUL.upper, hUL.upper'_mul, Matrix.one_apply_eq]
  have hUU : ∀ i j, Commute (U i i) (U' j j) := fun i j =>
    (commute_diagonal_self hUL h.dd i j).units_inv_right (u := ⟨U j j, U' j j, e j, e' j⟩)
  have hUV : ∀ i j, Commute (U i i) (V j j) := fun i j =>
    (commute_diagonal_loop h hA hA' hD hD' hUL hVW j i).symm
  rw [reflectionQDet_eq_prod hUL hq h.dd, reflectionQDet_eq_prod hT' hq hT,
    reflectionQDet_eq_prod hVW hq
      (isReflection_loopCommutator ⟨A, A', hA, hA'⟩ ⟨D, D', hD, hD'⟩ h),
    ← prod_ofFn_mul_prod_ofFn e hUU hUV]
  congr 3
  funext i
  rw [diag, mul_apply_self_of_upper hUL.upper' hVW.upper, mul_assoc,
    ← (((hUU i i).mul_right (hUV i i)).pow_left s).eq, ← mul_assoc, hP, one_mul]

end Loop

/-- The quantum determinant of the moment matrix of a loop. -/
theorem HasEdgeQDet.loop {q : ℂˣ} {ℓ N : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (hq : IsPrimitiveRoot (q : ℂ) ℓ) (h : HasEdgeQDet q N N) : HasLoopQDet q N := by
  refine hasLoopQDet_of_forall_hasCorners hℓ hℓ1 hq fun r _ A D A' D' hAD hA hA' hD hD' hD₀ hμ => ?_
  obtain ⟨s, rfl⟩ := hℓ
  obtain ⟨U, U', L, L', hUL⟩ := hD₀.exists_isUpperLower
  obtain ⟨V, V', W, W', hVW⟩ := hμ.exists_isUpperLower
  have hq' : q ^ (2 * s + 1) = 1 := Units.ext hq.pow_eq_one
  have hc : (q : ℂ) - ↑q⁻¹ ≠ 0 := sub_ne_zero.2 fun h => by
    have e : (q : ℂ) ^ 2 = 1 := (sq (q : ℂ)).trans ((congrArg _ h).trans q.mul_inv)
    have := Nat.le_of_dvd two_pos ((hq.pow_eq_one_iff_dvd 2).1 e)
    omega
  obtain ⟨X, Y, hXY, e, e'⟩ :=
    exists_isEdgePair_reflectionQDet hq' hc hAD hA hA' hD hD' hUL hVW
  rw [← e']
  exact h _ X Y D hXY (by rw [e, hD']) (by rw [e, hD])

end FurtherProofs.QuiverAzumaya

end

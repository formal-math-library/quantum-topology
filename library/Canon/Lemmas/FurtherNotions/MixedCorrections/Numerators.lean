/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.MixedCorrections.Polynomials
import Canon.OblomkovRozansky.ReducedSpace
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Regular functions of the reduced space at one matrix `X`

At the points `(E₁₁, u, Y)` of the reduced space for three strands the regular functions are
polynomials in the entries of `u` and `Y` over powers of the determinant of `u`.  The unipotent
subgroups that fix `E₁₁` act on the numerators by derivations.
-/

noncomputable section

open MatrixFactorization FurtherTheory MvPolynomial

namespace FurtherNotions.MixedCorrections

/-- The point `(E₁₁, u, Y)` for the matrix `Y` with the entries `y 0`, `y 1`, `y 2` above the
diagonal. -/
def point (v : GL (Fin 3) ℂ) (w : Fin 3 → ℂ) : ReducedPoint 3 :=
  ReducedPoint.mk (Matrix.single 1 1 1) v !![0, w 0, w 1; 0, 0, w 2; 0, 0, 0]
    (fun i j h => by fin_cases i <;> fin_cases j <;> simp_all [Matrix.single])
    (fun i j h => by fin_cases i <;> fin_cases j <;> simp_all)

theorem point_X (v : GL (Fin 3) ℂ) (w : Fin 3 → ℂ) : (point v w).X = Matrix.single 1 1 1 :=
  rfl

theorem point_g (v : GL (Fin 3) ℂ) (w : Fin 3 → ℂ) : (point v w).g = v :=
  rfl

theorem point_Y (v : GL (Fin 3) ℂ) (w : Fin 3 → ℂ) :
    (point v w).Y = !![0, w 0, w 1; 0, 0, w 2; 0, 0, 0] :=
  rfl

/-- The values of the variables. -/
def coords (v : Matrix (Fin 3) (Fin 3) ℂ) (w : Fin 3 → ℂ) : Fin 3 × Fin 3 ⊕ Fin 3 → ℂ :=
  Sum.elim (fun p => v p.1 p.2) w

theorem eval_det (v : Matrix (Fin 3) (Fin 3) ℂ) (w : Fin 3 → ℂ) :
    eval (coords v w) det = v.det := by
  rw [det, RingHom.map_det]
  congr 1
  ext i j
  simp [coords]

/-- A polynomial is a numerator of a function over a power of the determinant. -/
def IsNumerator (f : ReducedPoint 3 → ℂ) (N : ℕ) (P : Poly) : Prop :=
  ∀ v w, f (point v w) * v.val.det ^ N = eval (coords v.val w) P

theorem IsNumerator.mul_det {f : ReducedPoint 3 → ℂ} {N : ℕ} {P : Poly}
    (h : IsNumerator f N P) (k : ℕ) : IsNumerator f (N + k) (P * det ^ k) := fun v w => by
  rw [pow_add, ← mul_assoc, h, map_mul, map_pow, eval_det]

/-- A polynomial that vanishes at all invertible matrices is zero. -/
theorem eq_zero_of_eval {P : Poly} (h : ∀ (v : GL (Fin 3) ℂ) w, eval (coords v.val w) P = 0) :
    P = 0 := by
  have h1 : P * det = 0 := MvPolynomial.funext fun x => by
    let v : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => x (Sum.inl (i, j))
    have hx : x = coords v (x ∘ Sum.inr) := by
      funext i
      rcases i with i | i <;> rfl
    rw [map_mul, map_zero, hx, eval_det]
    by_cases hv : v.det = 0
    · rw [hv, mul_zero]
    · have h2 := h (Matrix.GeneralLinearGroup.mkOfDetNeZero v hv) (x ∘ Sum.inr)
      exact mul_eq_zero_of_left h2 _
  refine (mul_eq_zero.1 h1).resolve_right fun h2 => ?_
  have h3 := eval_det 1 0
  rw [h2] at h3
  simp at h3

theorem exists_isNumerator {f : ReducedPoint 3 → ℂ} (hf : f ∈ reducedRing 3) :
    ∃ N P, IsNumerator f N P := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨q, rfl⟩ | ⟨q, rfl⟩) | rfl) | ⟨q, rfl⟩
    · exact ⟨0, C (Matrix.single 1 1 1 q.1 q.2), fun v w => by simp [point_X]⟩
    · exact ⟨0, X (Sum.inl q), fun v w => by simp [point_g, coords]⟩
    · refine ⟨1, 1, fun v w => ?_⟩
      have : v.val.det ≠ 0 := v.det.ne_zero
      simp [point_g, this]
    · refine ⟨0, !![0, y 0, y 1; 0, 0, y 2; 0, 0, 0] q.1 q.2, fun v w => ?_⟩
      obtain ⟨i, j⟩ := q
      fin_cases i <;> fin_cases j <;> simp [point_Y, coords]
  | algebraMap c => exact ⟨0, C c, fun v w => by simp [Pi.algebraMap_apply]⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, P, hP⟩ := hx
    obtain ⟨M, Q, hQ⟩ := hy
    refine ⟨N + M, P * det ^ M + Q * det ^ N, fun v w => ?_⟩
    rw [Pi.add_apply, add_mul, hP.mul_det M v w, map_add, add_comm N M, hQ.mul_det N v w]
  | mul x y _ _ hx hy =>
    obtain ⟨N, P, hP⟩ := hx
    obtain ⟨M, Q, hQ⟩ := hy
    refine ⟨N + M, P * Q, fun v w => ?_⟩
    rw [Pi.mul_apply, pow_add, mul_mul_mul_comm, hP, hQ, map_mul]

/-- The derivative of a polynomial along a derivation. -/
theorem hasDerivAt_eval (D : Derivation ℂ Poly Poly) (c : Fin 3 × Fin 3 ⊕ Fin 3 → ℂ) (P : Poly) :
    HasDerivAt (fun t : ℂ => eval (fun i => c i + t * eval c (D (X i))) P) (eval c (D P)) 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (0 : ℂ) a
  | add P Q hP hQ => simpa using hP.fun_add hQ
  | mul_X P i hP =>
    have hi : HasDerivAt (fun t : ℂ => c i + t * eval c (D (X i))) (eval c (D (X i))) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (eval c (D (X i)))).const_add (c i)
    have h := hP.fun_mul hi
    simp only [zero_mul, add_zero] at h
    simpa [add_comm, mul_comm] using h

/-- The points `(E₁₁, u, Y)` move along a root by a derivation of the coordinates. -/
def IsFlow (r : Root 3 2) (D : Derivation ℂ Poly Poly) : Prop :=
  ∀ t v w, ∃ v' w', (rootSubgroup r t : EquivGroup Unit 3 2)⁻¹ • point v w = point v' w' ∧
    v'.val.det = v.val.det ∧
      coords v'.val w' = fun i => coords v.val w i + t * eval (coords v.val w) (D (X i))

/-- The derivative of a regular function along a root has the derivative of the numerator. -/
theorem IsFlow.lie {r : Root 3 2} {D : Derivation ℂ Poly Poly} (hr : IsFlow r D)
    {f : ReducedPoint 3 → ℂ} (hf : f ∈ reducedRing 3) {N : ℕ} {P : Poly}
    (h : IsNumerator f N P) :
    IsNumerator ((reducedSpace 3).lie (1 : Representation ℂ (EquivGroup Unit 3 2) ℂ) r f) N
      (D P) := fun v w => by
  have h1 := hasDerivAt_curveDeriv (BorelSpace.curve_mem (S := reducedSpace 3)
    (ρ := (1 : Representation ℂ (EquivGroup Unit 3 2) ℂ)) (fun v => const_mem_regularMaps v) r
    (regularMaps_complex.2 hf)) (LinearMap.proj (point v w))
  have h2 : HasDerivAt (fun t : ℂ => f ((rootSubgroup r t)⁻¹ • point v w) * v.val.det ^ N)
      ((reducedSpace 3).lie (1 : Representation ℂ (EquivGroup Unit 3 2) ℂ) r f (point v w) *
        v.val.det ^ N) 0 := h1.mul_const _
  have e : (fun t : ℂ => f ((rootSubgroup r t : EquivGroup Unit 3 2)⁻¹ • point v w) *
      v.val.det ^ N) = fun t : ℂ =>
      eval (fun i => coords v.val w i + t * eval (coords v.val w) (D (X i))) P := by
    funext t
    obtain ⟨v', w', e, hdet, hc⟩ := hr t v w
    rw [e, ← hdet, h, hc]
  rw [e] at h2
  exact h2.unique (hasDerivAt_eval D _ P)

/-- The root `0 2` of the first copy. -/
abbrev leftRoot : Root 3 2 := ⟨0, 0, 2, by decide⟩

/-- The root `0 1` of the second copy. -/
abbrev firstRoot : Root 3 2 := ⟨1, 0, 1, by decide⟩

/-- The root `1 2` of the second copy. -/
abbrev secondRoot : Root 3 2 := ⟨1, 1, 2, by decide⟩

theorem coe_borelTransvection_inv {i j : Fin 3} (h : i < j) (t : ℂ) :
    ((borelTransvection i j h t : GL (Fin 3) ℂ)⁻¹).val = Matrix.transvection i j (-t) :=
  rfl

theorem isFlow_leftTop : IsFlow leftRoot leftTop := fun t v w => by
  refine ⟨(borelTransvection (0 : Fin 3) 2 (by decide) (-t) : GL (Fin 3) ℂ) * v, w, ?_, ?_, ?_⟩
  · rw [rootSubgroup_inv]
    refine ReducedPoint.ext ?_ ?_ ?_
    · have h1 : (rootSubgroup leftRoot (-t) : EquivGroup Unit 3 2).2.1 0 =
          borelTransvection (0 : Fin 3) 2 (by decide) (-t) := by simp [rootSubgroup]
      rw [ReducedPoint.smul_X, h1, coe_borelTransvection_inv, point_X, point_X]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [rootSubgroup, Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_three]
    · rw [ReducedPoint.smul_g]
      simp [rootSubgroup, point_g]
    · rw [ReducedPoint.smul_Y]
      simp [rootSubgroup, point_Y]
  · simp
  · funext i
    rcases i with ⟨i, j⟩ | i
    · fin_cases i <;> simp [coords, leftTop]
    · simp [coords, leftTop]

theorem borelTransvection_neg_inv {i j : Fin 3} (h : i < j) (t : ℂ) :
    (borelTransvection i j h (-t) : GL (Fin 3) ℂ)⁻¹ = borelTransvection i j h t :=
  Units.ext (by rw [coe_borelTransvection_inv, neg_neg, coe_borelTransvection])

theorem isFlow_rightFirst : IsFlow firstRoot rightFirst := fun t v w => by
  refine ⟨v * borelTransvection (0 : Fin 3) 1 (by decide) t,
    ![w 0, w 1 - t * w 2, w 2], ?_, ?_, ?_⟩
  · rw [rootSubgroup_inv]
    have h1 : (rootSubgroup firstRoot (-t) : EquivGroup Unit 3 2).2.1 1 =
        borelTransvection (0 : Fin 3) 1 (by decide) (-t) := by simp [rootSubgroup]
    refine ReducedPoint.ext ?_ ?_ ?_
    · rw [ReducedPoint.smul_X]
      simp [rootSubgroup, point_X]
    · rw [ReducedPoint.smul_g, h1, borelTransvection_neg_inv]
      simp [rootSubgroup, point_g]
    · rw [ReducedPoint.smul_Y, h1, coe_borelTransvection_inv, point_Y, point_Y]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [rootSubgroup, Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_three,
          sub_eq_add_neg]
  · simp
  · funext i
    rcases i with ⟨i, j⟩ | i
    · fin_cases j <;> simp [coords, rightFirst]
    · fin_cases i <;> simp [coords, rightFirst, sub_eq_add_neg]

theorem isFlow_rightSecond : IsFlow secondRoot rightSecond := fun t v w => by
  refine ⟨v * borelTransvection (1 : Fin 3) 2 (by decide) t,
    ![w 0, w 1 + t * w 0, w 2], ?_, ?_, ?_⟩
  · rw [rootSubgroup_inv]
    have h1 : (rootSubgroup secondRoot (-t) : EquivGroup Unit 3 2).2.1 1 =
        borelTransvection (1 : Fin 3) 2 (by decide) (-t) := by simp [rootSubgroup]
    refine ReducedPoint.ext ?_ ?_ ?_
    · rw [ReducedPoint.smul_X]
      simp [rootSubgroup, point_X]
    · rw [ReducedPoint.smul_g, h1, borelTransvection_neg_inv]
      simp [rootSubgroup, point_g]
    · rw [ReducedPoint.smul_Y, h1, coe_borelTransvection_inv, point_Y, point_Y]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [rootSubgroup, Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_three, mul_comm,
          add_comm]
  · simp
  · funext i
    rcases i with ⟨i, j⟩ | i
    · fin_cases j <;> simp [coords, rightSecond]
    · fin_cases i <;> simp [coords, rightSecond]

end FurtherNotions.MixedCorrections

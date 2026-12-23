/-
The Blanchfield values of lifted dual curves of a Seifert surface.
-/
import Canon.Lemmas.Knot.Blanchfield.IndexCount
import Canon.Lemmas.Knot.Blanchfield.PairingValue
import Canon.Lemmas.Knot.Blanchfield.SheetIndex
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The Blanchfield values of lifted dual curves

Let closed curves `β l` and `α i` of the covering, `α i` homologous to `β i` and off all its
translates, and 2-chains `c j` with boundaries `∑ₗ Pₗⱼ β l` for `P = T S - Sᵀ` meet as the
lifted chains of a Seifert surface do.  Then the classes of the `β l` satisfy the relations of
the columns of `P`, and the fraction of the classes of `β i` and `β k` is `(1 - T) (P⁻¹)ₖᵢ`.

## Main results

* `Knot.invert_adjugate_mul_det`: conjugation of the adjugate of `T S - Sᵀ`.
* `Knot.exists_values_of_lifted_chains`: the relations and the values.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology LaurentPolynomial Metric
open scoped Manifold

noncomputable section

namespace Knot

/-- With `P = T S - Sᵀ` one has `(1 - T⁻¹) conj (adj P)ᵢₖ det P = (1 - T) (adj P)ₖᵢ conj (det P)`,
as `conj P = -T⁻¹ Pᵀ`. -/
theorem invert_adjugate_mul_det {r : ℕ} (S : Matrix (Fin r) (Fin r) ℤ) (i k : Fin r) :
    let P : Matrix (Fin r) (Fin r) ℤ[T;T⁻¹] := (T 1 : ℤ[T;T⁻¹]) • S.map C - S.transpose.map C
    (1 - T (-1)) * invert (P.adjugate i k) * P.det =
      (1 - T 1) * P.adjugate k i * invert P.det := by
  intro P
  let f : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹] := (invert (R := ℤ)).toRingEquiv.toRingHom
  have hP : P.map f = (-T (-1) : ℤ[T;T⁻¹]) • P.transpose := by
    refine Matrix.ext fun a b => ?_
    show invert (P a b) = _
    simp only [P, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply,
      smul_eq_mul, map_sub, map_mul, invert_C, invert_T]
    rw [show (-T (-1) : ℤ[T;T⁻¹]) * (T 1 * C (S b a) - C (S a b)) =
      -(T (-1) * T 1) * C (S b a) + T (-1) * C (S a b) by ring, ← T_add, neg_add_cancel, T_zero]
    ring
  have hadj : invert (P.adjugate i k) = (-T (-1) : ℤ[T;T⁻¹]) ^ (r - 1) * P.adjugate k i := by
    have h := congrFun (congrFun (f.map_adjugate P) i) k
    rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hP, Matrix.adjugate_smul,
      ← Matrix.adjugate_transpose, Fintype.card_fin] at h
    exact h
  have hdet : invert P.det = (-T (-1) : ℤ[T;T⁻¹]) ^ r * P.det := by
    have h := f.map_det P
    rw [RingHom.mapMatrix_apply, hP, Matrix.det_smul, Matrix.det_transpose, Fintype.card_fin] at h
    exact h
  rw [hadj, hdet]
  have hr : (-T (-1) : ℤ[T;T⁻¹]) ^ r = (-T (-1)) ^ (r - 1) * -T (-1) := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_of_lt i.isLt)]
  have h1 : (T 1 : ℤ[T;T⁻¹]) * T (-1) = 1 := by rw [← T_add, add_neg_cancel, T_zero]
  rw [hr]
  linear_combination (-((-T (-1) : ℤ[T;T⁻¹]) ^ (r - 1) * P.adjugate k i * P.det)) * h1

variable {E : Type} [TopologicalSpace E] {t : E ≃ₜ E}
  {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {p : E → K.complement}

/-- Translation by a sum of polynomials. -/
theorem polynomialTranslate_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ[T;T⁻¹]) {n : ℕ}
    (c : singularChain E n) :
    polynomialTranslate t (∑ i ∈ s, f i) c = ∑ i ∈ s, polynomialTranslate t (f i) c :=
  map_sum (AddMonoidHom.mk' (fun g => polynomialTranslate t g c)
    fun a b => polynomialTranslate_add t a b c) f s

/-- Translation of a sum of chains. -/
theorem polynomialTranslate_sum_right {ι : Type*} (s : Finset ι) (f : ℤ[T;T⁻¹]) {n : ℕ}
    (c : ι → singularChain E n) :
    polynomialTranslate t f (∑ i ∈ s, c i) = ∑ i ∈ s, polynomialTranslate t f (c i) :=
  map_sum (AddMonoidHom.mk' (fun d => polynomialTranslate t f d)
    fun a b => polynomialTranslate_add_right f a b) c s

/-- The class of a boundary is zero. -/
theorem chainClass_boundary (w : singularChain E 2) :
    chainClass t (singularChainBoundary E 2 w) = 0 := by
  rw [chainClass, singularChainLinearEquivFinsupp_symm_singularChainBoundary]
  exact cycleClass_d ℤ 1 _

/-- The class of a sum of cycles. -/
theorem chainClass_sum {ι : Type*} (s : Finset ι) (z : ι → singularChain E 1)
    (hz : ∀ i ∈ s, singularChainBoundary E 1 (z i) = 0) :
    chainClass t (∑ i ∈ s, z i) = ∑ i ∈ s, chainClass t (z i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using chainClass_boundary (t := t) (0 : singularChain E 2)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, chainClass_add
      (hz a (Finset.mem_insert_self a s)) (by
        rw [map_sum]; exact Finset.sum_eq_zero fun i hi => hz i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hz i (Finset.mem_insert_of_mem hi)]

/-- **The relations and the values.** -/
theorem exists_values_of_lifted_chains (hp : IsInfiniteCyclicCovering p t) {r : ℕ}
    (S : Matrix (Fin r) (Fin r) ℤ)
    (hdet : ((T 1 : ℤ[T;T⁻¹]) • S.map C - S.transpose.map C).det ≠ 0)
    (α β : Fin r → C(Circle, E)) (c : Fin r → singularChain E 2) (M : Matrix (Fin r) (Fin r) ℤ)
    (hαβ : ∀ i, ∃ w, singularChainBoundary E 2 w = loopChain (α i) - loopChain (β i))
    (hoff : ∀ i l z z', p (α i z) ≠ p (β l z'))
    (hc : ∀ j, singularChainBoundary E 2 (c j) = ∑ l, polynomialTranslate t
      (((T 1 : ℤ[T;T⁻¹]) • S.map C - S.transpose.map C) l j) (loopChain (β l)))
    (hI : ∀ i j (n : ℤ), translateIndex hp n (loopChain (α i)) (c j) =
      (if n = 0 then (if i = j then 1 else 0) - ∑ l, S j l * M i l else 0) -
        (if n = -1 then (if i = j then 1 else 0) - ∑ l, S l j * M i l else 0)) :
    let P : Matrix (Fin r) (Fin r) ℤ[T;T⁻¹] := (T 1 : ℤ[T;T⁻¹]) • S.map C - S.transpose.map C
    (∀ j, ∑ l, P l j • chainClass t (loopChain (β l)) = 0) ∧
      ∀ i k, chainClass t (loopChain (α i)) = chainClass t (loopChain (β i)) ∧
        Avoids t (loopChain (α i)) (loopChain (β k)) ∧
        ∃ (Δ : ℤ[T;T⁻¹]) (d : singularChain E 2), Δ ≠ 0 ∧
          singularChainBoundary E 2 d = polynomialTranslate t Δ (loopChain (β k)) ∧
          pairingFraction (equivariantIndex hp (loopChain (α i)) d) Δ = Submodule.Quotient.mk
            (((1 - algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (T 1)) •
              (P.map (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])))⁻¹) k i) := by
  intro P
  have hβ : ∀ l, singularChainBoundary E 1 (loopChain (β l)) = 0 := fun l =>
    singularChainBoundary_loopChain _
  refine ⟨fun j => ?_, fun i k => ?_⟩
  · have h := chainClass_boundary (t := t) (c j)
    rw [hc, chainClass_sum _ _ fun l _ => (chainClass_polynomialTranslate _ (hβ l)).1] at h
    rwa [Finset.sum_congr rfl fun l _ =>
      (chainClass_polynomialTranslate (t := t) _ (hβ l)).2] at h
  have hav : ∀ l, Avoids t (loopChain (α i)) (loopChain (β l)) := fun l =>
    Avoids.of_disjoint_image hp fun σ hσ ρ hρ => Set.disjoint_left.2 (by
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩ ⟨_, ⟨y, rfl⟩, hxy⟩
      obtain ⟨z, hz⟩ := (mem_singularChainsIn_iff _).1 (loopChain_mem_range (α i)) σ hσ x
      obtain ⟨z', hz'⟩ := (mem_singularChainsIn_iff _).1 (loopChain_mem_range (β l)) ρ hρ y
      exact hoff i l z z' ((congrArg p hz).trans (hxy.symm.trans (congrArg p hz').symm)))
  have hadm : ∀ j, IsAdmissible t (loopChain (α i)) (c j) := fun j =>
    IsAdmissible.of_cycle (singularChainBoundary_loopChain _) (by
      rw [hc]
      exact Finset.sum_induction _ (Avoids t _) (fun _ _ => Avoids.add_right)
        Avoids.zero_left.symm fun l _ => (hav l).polynomialTranslate_right _)
  obtain ⟨w, hw⟩ := hαβ i
  refine ⟨?_, hav k, P.det, ∑ j, polynomialTranslate t (P.adjugate j k) (c j), hdet, ?_, ?_⟩
  · have hw' : singularChainBoundary E 2 w + loopChain (β i) = loopChain (α i) := by
      rw [hw, sub_add_cancel]
    rw [← hw', chainClass_add (Manifold.singularChainBoundary_boundary_eq_zero w) (hβ i),
      chainClass_boundary, zero_add]
  · have h : ∀ l, (∑ j, P.adjugate j k * P l j) = if l = k then P.det else 0 := fun l => by
      have := congrFun (congrFun P.mul_adjugate l) k
      simpa [Matrix.mul_apply, Matrix.one_apply, mul_comm] using this
    simp only [map_sum, singularChainBoundary_polynomialTranslate, hc,
      polynomialTranslate_sum_right, ← polynomialTranslate_mul]
    rw [Finset.sum_comm]
    simp only [← polynomialTranslate_sum]
    rw [Finset.sum_eq_single k]
    · rw [h, if_pos rfl]
    · intro l _ hl
      rw [h, if_neg hl]
      simp [polynomialTranslate]
    · simp
  · have hsum := equivariantIndex_sum_right hp Finset.univ
      (fun j => polynomialTranslate t (P.adjugate j k) (c j))
      fun j _ => (equivariantIndex_polynomialTranslate_right hp (hadm j) _).1
    have hIj : ∀ j, equivariantIndex hp (loopChain (α i)) (c j) =
        (1 - T (-1)) * (if i = j then 1 else 0) + ∑ l, C (M i l) * invert (P l j) := fun j => by
      have h1 : equivariantIndex hp (loopChain (α i)) (c j) =
          C ((if i = j then 1 else 0) - ∑ l, S j l * M i l) -
            C ((if i = j then 1 else 0) - ∑ l, S l j * M i l) * T (-1) := LaurentPolynomial.ext
        fun n => by
          have hco : ∀ A B : ℤ, (C A - C B * T (-1) : ℤ[T;T⁻¹]).coeff n =
              (if n = 0 then A else 0) - if n = -1 then B else 0 := fun A B => by
            rw [← single_eq_C_mul_T, ← single_eq_C]
            simp only [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_single, Finsupp.sub_apply,
              Finsupp.single_apply, eq_comm (a := n)]
          rw [coeff_equivariantIndex, hI, hco]
      rw [h1]
      simp only [P, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.transpose_apply,
        smul_eq_mul, map_sub, map_mul, map_sum, invert_C, invert_T, apply_ite C, map_one, map_zero,
        mul_sub, Finset.sum_sub_distrib, sub_mul, one_mul]
      rw [Finset.sum_mul]
      simp only [mul_comm, mul_left_comm]
      ring
    have hadj : ∀ l, (∑ j, P l j * P.adjugate j k) = if l = k then P.det else 0 := fun l => by
      have := congrFun (congrFun P.mul_adjugate l) k
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    have htot : equivariantIndex hp (loopChain (α i))
        (∑ j, polynomialTranslate t (P.adjugate j k) (c j)) =
          (1 - T (-1)) * invert (P.adjugate i k) + invert P.det * C (M i k) := by
      rw [hsum.2]
      simp only [fun j => (equivariantIndex_polynomialTranslate_right hp (hadm j)
        (P.adjugate j k)).2, hIj, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · simp [mul_comm]
      · rw [Finset.sum_comm]
        have : ∀ l, ∑ j, invert (P.adjugate j k) * (C (M i l) * invert (P l j)) =
            C (M i l) * invert (∑ j, P l j * P.adjugate j k) := fun l => by
          rw [map_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [map_mul]; ring
        simp only [this, hadj, apply_ite invert, map_zero, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [mul_comm]
    rw [htot, pairingFraction_add_mul hdet, pairingFraction]
    refine congrArg _ ?_
    set a := algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])
    have ha : a P.det ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hdet
    have ha' : a (invert P.det) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2
      ((map_ne_zero_iff _ invert.injective).2 hdet)
    have hd : (P.map a).det = a P.det := (RingHom.map_det a P).symm
    have hA : (P.map a).adjugate = P.adjugate.map a := (RingHom.map_adjugate a P).symm
    rw [Matrix.inv_def, hd, hA, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply,
      Ring.inverse_eq_inv, smul_eq_mul, smul_eq_mul, ← map_one a, ← map_sub, ← mul_assoc,
      mul_comm (a (1 - T 1)), mul_assoc, ← map_mul, inv_mul_eq_div, div_eq_div_iff ha' ha,
      ← map_mul, ← map_mul, invert_adjugate_mul_det]

end Knot

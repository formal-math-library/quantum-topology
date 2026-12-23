import Canon.Lemmas.FurtherProofs.SeidelSmith.Cluster.Core
import Canon.Lemmas.FurtherProofs.SeidelSmith.Volume.Remainder
import Mathlib.Algebra.Polynomial.OfFn

/-!
# Determinants of divisions of polynomials

Division with remainder by a monic polynomial, of the vectors of the slices by linear polynomials of
matrices and of the vectors of the bases by quadratic ones, changes determinants by a constant.
-/

open Matrix Module Polynomial SymplecticKhovanov

noncomputable section

namespace FurtherProofs.SeidelSmith

/-- Products with different monic polynomials of the same degree differ by terms of lower degree,
also after a translation. -/
theorem degree_taylor_mul_sub_lt {d k : ℕ} {q v r : ℂ[X]} (hq : q.Monic) (hd : q.natDegree = d)
    (hr : r.degree < d) (h : (v * X ^ d + r).degree < ((k + 1 : ℕ) : WithBot ℕ)) (s : ℂ) :
    v.degree + d < ((k + 1 : ℕ) : WithBot ℕ) ∧
      (taylor s v * q - v * X ^ d).degree < (k : WithBot ℕ) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have h1 : (v * X ^ d).degree = v.degree + d := by rw [degree_mul, degree_X_pow]
  have h2 : r.degree < (v * X ^ d).degree := hr.trans_le (by
    rw [h1, degree_eq_natDegree hv]
    norm_cast
    omega)
  rw [degree_add_eq_left_of_degree_lt h2, h1] at h
  have h3 : (taylor s v * q).degree = v.degree + d := by
    rw [degree_mul, degree_taylor, degree_eq_natDegree hq.ne_zero, hd]
  refine ⟨h, (degree_sub_lt_left (h3.trans h1.symm) ?_ ?_).trans_le ?_⟩
  · exact mul_ne_zero ((taylor_eq_zero s v).not.2 hv) hq.ne_zero
  · rw [leadingCoeff_mul, leadingCoeff_mul, hq, leadingCoeff_taylor, leadingCoeff_X_pow]
  · rw [h3]
    rw [degree_eq_natDegree hv] at h ⊢
    norm_cast at h ⊢
    omega

/-- Quotient and remainder are determined. -/
theorem eq_zero_of_mul_X_pow_add {d : ℕ} (hd : 0 < d) {v r : ℂ[X]} (hr : r.degree < d)
    (h : v * X ^ d + r = 0) : v = 0 ∧ r = 0 := by
  have h1 := (degree_taylor_mul_sub_lt (k := 0) (monic_X_pow d) (natDegree_X_pow d) hr
    (by rw [h]; simp) 0).1
  obtain rfl : v = 0 := by
    by_contra h
    rw [degree_eq_natDegree h] at h1
    norm_cast at h1
    omega
  exact ⟨rfl, by rwa [zero_mul, zero_add] at h⟩

/-- Quotient and remainder of a division by the quadratic polynomial `q` give a vector. -/
def quadraticDivision (N : ℕ) (s : ℂ) (q : ℂ[X]) :
    (Fin N → ℂ) × (Fin 2 → ℂ) →ₗ[ℂ] Fin (N + 2) → ℂ :=
  toFn (N + 2) ∘ₗ (LinearMap.mulRight ℂ q ∘ₗ taylor s ∘ₗ ofFn N).coprod (ofFn 2)

theorem quadraticDivision_apply (N : ℕ) (s : ℂ) (q : ℂ[X]) (z : (Fin N → ℂ) × (Fin 2 → ℂ)) :
    quadraticDivision N s q z = toFn (N + 2) (taylor s (ofFn N z.1) * q + ofFn 2 z.2) :=
  rfl

theorem ofFn_quadraticDivision {N : ℕ} {s : ℂ} {q : ℂ[X]} (hd : q.natDegree = 2)
    (z : (Fin N → ℂ) × (Fin 2 → ℂ)) : ofFn (N + 2) (quadraticDivision N s q z) =
      taylor s (ofFn N z.1) * q + ofFn 2 z.2 := by
  refine ofFn_comp_toFn_eq_id_of_natDegree_lt
    (p := taylor s (ofFn N z.1) * q + ofFn 2 z.2) ?_
  have h1 := ofFn_natDegree_lt one_le_two z.2
  refine (natDegree_add_le _ _).trans_lt (max_lt ?_ (by omega))
  rcases N with _ | N
  · simp
  · have h2 := ofFn_natDegree_lt (n := N + 1) (by omega) z.1
    refine natDegree_mul_le.trans_lt ?_
    rw [natDegree_taylor, hd]
    omega

/-- **Divisions by quadratic polynomials** are bijective and have the same determinants. -/
theorem bijective_quadraticDivision {N : ℕ} {q : ℂ[X]} (hq : q.Monic) (hd : q.natDegree = 2)
    (s : ℂ) : Function.Bijective (quadraticDivision N s q) ∧
      ∀ z : Fin N ⊕ Fin 2 → (Fin N → ℂ) × (Fin 2 → ℂ),
        ((Pi.basisFun ℂ (Fin (N + 2))).reindex finSumFinEquiv.symm).det
          (quadraticDivision N s q ∘ z) =
        ((Pi.basisFun ℂ (Fin (N + 2))).reindex finSumFinEquiv.symm).det
          (quadraticDivision N 0 (X ^ 2) ∘ z) := by
  have hX : (X ^ 2 : ℂ[X]).natDegree = 2 := natDegree_X_pow 2
  have h0 : ∀ z, ofFn (N + 2) (quadraticDivision N 0 (X ^ 2) z) = ofFn N z.1 * X ^ 2 + ofFn 2 z.2 :=
    fun z => by rw [ofFn_quadraticDivision hX, taylor_zero]
  have hr : ∀ r : Fin 2 → ℂ, (ofFn 2 r).degree < (2 : ℕ) := ofFn_degree_lt
  refine bijective_and_det_comp_eq (N := N + 2) (κ := Unit)
    ((Pi.basisFun ℂ (Fin (N + 2))).reindex finSumFinEquiv.symm)
    (j := LinearMap.pi fun _ => ofFn (N + 2)) (fun v w h => injective_ofFn _ (congrFun h ()))
    (fun v _ => ofFn_degree_lt v) ?_ fun k z h _ => ?_
  · have h1 : Function.Injective (quadraticDivision N 0 (X ^ 2)) := by
      refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
      have h2 := h0 z
      rw [hz, map_zero] at h2
      obtain ⟨h3, h4⟩ := eq_zero_of_mul_X_pow_add two_pos (hr z.2) h2.symm
      exact Prod.ext (injective_ofFn _ (h3.trans (map_zero _).symm))
        (injective_ofFn _ (h4.trans (map_zero _).symm))
    refine ⟨h1, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 h1⟩
    simp
  · change degree (ofFn (N + 2) _ - ofFn (N + 2) _) < _
    have h1 : (ofFn (N + 2) (quadraticDivision N 0 (X ^ 2) z)).degree < ((k + 1 : ℕ) : WithBot ℕ) :=
      h ()
    rw [h0] at h1 ⊢
    rw [ofFn_quadraticDivision hd, add_sub_add_right_eq_sub]
    exact (degree_taylor_mul_sub_lt hq hd (hr _) h1 s).2

/-- The determinant of the division by `x ^ 2`. -/
def quadraticDet (N : ℕ) : ℂ :=
  ((Pi.basisFun ℂ (Fin (N + 2))).reindex finSumFinEquiv.symm).det
    (quadraticDivision N 0 (X ^ 2) ∘ (Pi.basisFun ℂ (Fin N)).prod (Pi.basisFun ℂ (Fin 2)))

/-- **The determinant of multiples of a quadratic polynomial** and two others. -/
theorem det_append_quadraticDivision {N : ℕ} {q : ℂ[X]} (hq : q.Monic) (hd : q.natDegree = 2)
    {s : ℂ} {ρ : (Fin (N + 2) → ℂ) →ₗ[ℂ] Fin 2 → ℂ} (hρ : ∀ z, ρ (quadraticDivision N s q z) = z.2)
    (δ : Fin N → Fin N → ℂ) (g : Fin 2 → Fin (N + 2) → ℂ) :
    (Pi.basisFun ℂ _).det (Fin.append (fun i => quadraticDivision N s q (δ i, 0)) g) =
      quadraticDet N * (Pi.basisFun ℂ _).det δ * (Pi.basisFun ℂ _).det (ρ ∘ g) := by
  let b := (Pi.basisFun ℂ (Fin (N + 2))).reindex finSumFinEquiv.symm
  let E := Pi.basisFun ℂ (Fin 2)
  let Φ : (Fin N → ℂ) × (Fin 2 → ℂ) →ₗ[ℂ] Fin (N + 2) → ℂ :=
    (quadraticDivision N s q ∘ₗ .inl ℂ _ _).coprod (E.constr ℂ g)
  let z : Fin N ⊕ Fin 2 → (Fin N → ℂ) × (Fin 2 → ℂ) :=
    Sum.elim (fun i => (δ i, 0)) fun i => (0, E i)
  obtain ⟨h1, h2⟩ := bijective_quadraticDivision (N := N) hq hd s
  have h3 := det_comp_eq_det_mul b h1 hρ (Φ := Φ) (fun v => by simp [Φ]) z
  have h4 : b.det (Φ ∘ z) = (Pi.basisFun ℂ (Fin (N + 2))).det
      (Fin.append (fun i => quadraticDivision N s q (δ i, 0)) g) := by
    rw [Basis.det_reindex]
    refine congrArg _ (funext fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i)
    · simp [Φ, z]
    · simp [Φ, z, E, show quadraticDivision N s q (0, 0) = 0 from map_zero _]
  have h5 : b.det (quadraticDivision N 0 (X ^ 2) ∘ z) =
      quadraticDet N * (Pi.basisFun ℂ (Fin N)).det δ := by
    have h6 := prod_det_sumElim (Pi.basisFun ℂ (Fin N)) E δ 0 E
    rw [E.det_self, mul_one] at h6
    rw [← h6]
    exact congrArg (fun f : AlternatingMap _ _ _ _ => f z)
      ((b.det.compLinearMap (quadraticDivision N 0 (X ^ 2))).eq_smul_basis_det _)
  have h6 : LinearMap.det (ρ ∘ₗ Φ ∘ₗ .inr ℂ _ _) = E.det (ρ ∘ g) := by
    have h7 := E.det_comp (ρ ∘ₗ Φ ∘ₗ .inr ℂ _ _) E
    rw [E.det_self, mul_one] at h7
    rw [← h7]
    exact congrArg _ (funext fun i => by simp [Φ, E])
  rw [← h4, h3, h2, h5, h6]
  ring

section Slice

variable {n : ℕ}

/-- The vector of the slice with the given polynomial, less the multiple of `(x - e) ^ n` that makes
the trace vanish. -/
def sliceVector (n : ℕ) (e : ℂ) : Matrix (Fin 2) (Fin 2) ℂ[X] →ₗ[ℂ] Slice (n + 1) where
  toFun F := -slicePoint n e F
  map_add' F G := Subtype.ext (PiLp.ext fun p => by
    change -((if _ then ((F + G).trace.coeff n / 2) * _ else 0) - ((F + G) _ _).coeff _) =
      -((if _ then (F.trace.coeff n / 2) * _ else 0) - (F _ _).coeff _) +
        -((if _ then (G.trace.coeff n / 2) * _ else 0) - (G _ _).coeff _)
    rw [Matrix.trace_add, Matrix.add_apply, coeff_add, coeff_add]
    split_ifs <;> ring)
  map_smul' a F := Subtype.ext (PiLp.ext fun p => by
    change -((if _ then ((a • F).trace.coeff n / 2) * _ else 0) - ((a • F) _ _).coeff _) =
      a * -((if _ then (F.trace.coeff n / 2) * _ else 0) - (F _ _).coeff _)
    rw [Matrix.trace_smul, Matrix.smul_apply, coeff_smul, coeff_smul, smul_eq_mul, smul_eq_mul]
    split_ifs <;> ring)

theorem tail_sliceVector {e : ℂ} {F : Matrix (Fin 2) (Fin 2) ℂ[X]}
    (hF : ∀ a b, (F a b).degree < ((n + 1 : ℕ) : WithBot ℕ)) (h : F.trace.coeff n = 0) :
    tail (sliceVector n e F) = F := by
  ext a b k
  rcases lt_or_ge k (n + 1) with hk | hk
  · have h1 := coeff_tail (sliceVector n e F) a b ⟨n - k, by omega⟩
    rw [show n + 1 - 1 - (n - k) = k by omega] at h1
    rw [h1]
    change -((if a = b then (F.trace.coeff n / 2) * _ else 0) - (F a b).coeff (n - (n - k))) = _
    rw [h, zero_div, zero_mul, ite_self, zero_sub, neg_neg, show n - (n - k) = k by omega]
  · rw [coeff_eq_zero_of_degree_lt ((degree_tail_lt _ a b).trans_le (Nat.cast_le.2 hk)),
      coeff_eq_zero_of_degree_lt ((hF a b).trans_le (Nat.cast_le.2 hk))]

/-- The vectors of the slice in the variable `x + s`. -/
def shiftedTail (s : ℂ) : Slice n →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ[X] :=
  (taylor s).mapMatrix ∘ₗ tail

theorem degree_shiftedTail_lt (s : ℂ) (v : Slice n) (a b : Fin 2) :
    (shiftedTail s v a b).degree < (n : WithBot ℕ) :=
  (degree_taylor _ _).trans_lt (degree_tail_lt v a b)

theorem coeff_trace_shiftedTail (s : ℂ) (v : Slice n) :
    (shiftedTail s v).trace.coeff (n - 1) = 0 := by
  rcases n with _ | k
  · rw [show v = 0 from Subtype.ext (Subsingleton.elim _ _), map_zero, Matrix.trace_zero,
      coeff_zero]
  have h : ∀ a, (shiftedTail s v a a).coeff k = v.1 (0, a, a) := fun a => by
    rw [← coeff_tail v a a 0]
    exact coeff_taylor_of_natDegree_le (natDegree_le_iff_coeff_eq_zero.2 fun j hj =>
      (degree_lt_iff_coeff_zero _ _).1 (degree_tail_lt v a a) j hj)
  rw [Matrix.trace_fin_two, coeff_add, Nat.add_sub_cancel, h, h]
  exact v.2 0 rfl

/-- Quotient and remainder of a division by `x - e - μ` give a vector of the next slice. -/
def linearDivision (n : ℕ) (e : ℂ) (μ : Matrix (Fin 2) (Fin 2) ℂ) :
    Slice n × Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Slice (n + 1) where
  toFun z := sliceVector n e
    (shiftedTail (e / n) z.1 * ((X - C e) • 1 - C.mapMatrix μ) + C.mapMatrix z.2)
  map_add' z z' := by
    rw [← map_add (sliceVector n e), Prod.fst_add, Prod.snd_add, map_add (shiftedTail (e / n)),
      map_add C.mapMatrix, add_mul, add_add_add_comm]
  map_smul' a z := by
    have h : C.mapMatrix (a • z.2) = a • C.mapMatrix z.2 := by
      ext1 i j
      exact C_mul.trans (smul_eq_C_mul a).symm
    rw [RingHom.id_apply, ← map_smul, Prod.smul_fst, Prod.smul_snd, map_smul, h, smul_add,
      Matrix.smul_mul]

theorem tail_linearDivision (hn : 1 ≤ n) (e : ℂ) (μ : Matrix (Fin 2) (Fin 2) ℂ)
    (z : Slice n × Matrix (Fin 2) (Fin 2) ℂ) : tail (linearDivision n e μ z) =
      shiftedTail (e / n) z.1 * ((X - C e) • 1 - C.mapMatrix μ) + C.mapMatrix z.2 := by
  have h1 : ∀ a b, (shiftedTail (e / n) z.1 * ((X - C e) • 1 - C.mapMatrix μ) +
      C.mapMatrix z.2 : Matrix (Fin 2) (Fin 2) ℂ[X]) a b = (X - C e) * shiftedTail (e / n) z.1 a b -
        (shiftedTail (e / n) z.1 * C.mapMatrix μ) a b + C (z.2 a b) := fun a b => by
    rw [mul_sub, Matrix.mul_smul, mul_one]
    rfl
  have h2 := degree_shiftedTail_lt (e / n) z.1
  have h3 := degree_mul_mapMatrix_C_lt (N := μ) h2
  refine tail_sliceVector (F := shiftedTail (e / n) z.1 * ((X - C e) • 1 - C.mapMatrix μ) +
    C.mapMatrix z.2) (fun a b => ?_) ?_
  · rw [h1]
    refine (degree_add_le _ _).trans_lt (max_lt ((degree_sub_le _ _).trans_lt (max_lt ?_ ?_)) ?_)
    · rw [degree_mul, degree_X_sub_C, add_comm, Nat.cast_add, Nat.cast_one]
      exact WithBot.add_lt_add_right WithBot.one_ne_bot (h2 a b)
    · exact (h3 a b).trans (by norm_cast; omega)
    · exact degree_C_le.trans_lt (by norm_cast; omega)
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h4 := coeff_trace_shiftedTail (e / (k + 1 : ℕ)) z.1
    rw [Matrix.trace_fin_two, coeff_add, Nat.add_sub_cancel] at h4
    rw [Matrix.trace_fin_two, h1, h1]
    simp only [coeff_add, coeff_sub, sub_mul, coeff_X_mul, coeff_C_mul, coeff_C_succ,
      coeff_eq_zero_of_degree_lt (h2 _ _), coeff_eq_zero_of_degree_lt (h3 _ _)]
    linear_combination h4

theorem tail_linearDivision_apply (hn : 1 ≤ n) (e : ℂ) (μ : Matrix (Fin 2) (Fin 2) ℂ)
    (z : Slice n × Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin 2) : tail (linearDivision n e μ z) a b =
      taylor (e / n) (tail z.1 a b) * (X - C e) - (shiftedTail (e / n) z.1 * C.mapMatrix μ) a b +
        C (z.2 a b) := by
  rw [tail_linearDivision hn, mul_sub, Matrix.mul_smul, mul_one, mul_comm]
  rfl

/-- **Divisions by linear polynomials of matrices** are bijective and have the same determinants. -/
theorem bijective_linearDivision (hn : 1 ≤ n) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℂ (Slice (n + 1))) (e : ℂ) (μ : Matrix (Fin 2) (Fin 2) ℂ) :
    Function.Bijective (linearDivision n e μ) ∧
      ∀ z : ι → Slice n × Matrix (Fin 2) (Fin 2) ℂ,
        b.det (linearDivision n e μ ∘ z) = b.det (linearDivision n 0 0 ∘ z) := by
  have h0 : ∀ z a b, tail (linearDivision n 0 0 z) a b = tail z.1 a b * X ^ 1 + C (z.2 a b) :=
    fun z a b => by
      rw [tail_linearDivision_apply hn, map_zero C.mapMatrix, Matrix.mul_zero, zero_div,
        taylor_zero, Matrix.zero_apply, C_0, sub_zero, sub_zero, pow_one]
  have hr : ∀ r : ℂ, (C r).degree < (1 : ℕ) := fun r => degree_C_le.trans_lt (by simp)
  refine bijective_and_det_comp_eq (N := n + 1) (κ := Fin 2 × Fin 2) b
    (j := LinearMap.pi fun p => Matrix.entryLinearMap ℂ ℂ[X] p.1 p.2 ∘ₗ tail) (fun v w h => ?_)
    (fun v p => degree_tail_lt v p.1 p.2) ?_ fun k z h p => ?_
  · refine Subtype.ext (PiLp.ext fun p => ?_)
    rw [← coeff_tail v p.2.1 p.2.2 p.1, ← coeff_tail w p.2.1 p.2.2 p.1]
    exact congrArg (fun q : ℂ[X] => q.coeff (n + 1 - 1 - p.1)) (congrFun h p.2)
  · have h1 : Function.Injective (linearDivision n 0 0) := by
      refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
      have h2 : ∀ a b, _ := fun a b => eq_zero_of_mul_X_pow_add one_pos (hr (z.2 a b)) (by
        rw [← h0, hz, map_zero, Matrix.zero_apply])
      refine Prod.ext (blockPolynomial_injective ?_) (Matrix.ext fun a b => C_injective ?_)
      · rw [blockPolynomial, blockPolynomial]
        exact congrArg (_ - ·) (Matrix.ext fun a b => (h2 a b).1.trans (by simp))
      · rw [(h2 a b).2]
        simp
    refine ⟨h1, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 h1⟩
    rw [finrank_prod, finrank_slice, finrank_slice, finrank_matrix]
    simp
    omega
  · have h1 : ∀ a b, _ := fun a b => degree_taylor_mul_sub_lt (k := k) (monic_X_sub_C e)
      (natDegree_X_sub_C e) (hr (z.2 a b)) (by
        rw [← h0]
        exact h (a, b)) (e / n)
    change degree
      (tail (linearDivision n e μ z) p.1 p.2 - tail (linearDivision n 0 0 z) p.1 p.2) < _
    rw [h0, tail_linearDivision_apply hn, add_sub_add_right_eq_sub, sub_right_comm]
    refine (degree_sub_le _ _).trans_lt (max_lt ?_ (degree_mul_mapMatrix_C_lt (fun a b => ?_) _ _))
    · exact (h1 p.1 p.2).2
    · have h2 := (h1 a b).1
      rw [shiftedTail]
      change degree (taylor _ (tail z.1 a b)) < _
      rw [degree_taylor]
      rcases eq_or_ne (tail z.1 a b) 0 with h3 | h3
      · rw [h3, degree_zero]
        exact WithBot.bot_lt_coe k
      · rw [degree_eq_natDegree h3] at h2 ⊢
        norm_cast at h2 ⊢
        omega

end Slice

end FurtherProofs.SeidelSmith

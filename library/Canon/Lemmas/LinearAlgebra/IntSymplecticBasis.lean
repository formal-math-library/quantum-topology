/-
Symplectic bases of unimodular alternating forms over the integers.
-/
import Canon.Lemmas.LinearAlgebra.SymplecticBasis
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Symplectic bases over the integers

A unimodular alternating form on a free abelian group of finite rank has a basis in which it is
the standard form of consecutive pairs. So two skew integer matrices of unit determinant and the
same size are congruent over `ℤ`.

## Main results

* `LinearMap.exists_symplectic_basis_int`: existence of a symplectic basis.
* `Matrix.exists_transpose_mul_mul_eq_pairsMatrix_int`: the statement for matrices.
* `Matrix.exists_transpose_mul_mul_eq_of_skew_unimodular`: congruence of two such matrices.
-/

open Module Matrix Function

namespace LinearMap

/-- A bijective alternating form on a free abelian group of finite rank has a symplectic
basis. -/
theorem exists_symplectic_basis_int (n : ℕ) :
    ∀ {M : Type} [AddCommGroup M], Basis (Fin n) ℤ M → ∀ (ω : M →ₗ[ℤ] M →ₗ[ℤ] ℤ),
      (∀ v, ω v v = 0) → Bijective ω →
        Even n ∧ ∃ b : Basis (Fin n) ℤ M, ∀ i j, ω (b i) (b j) = pairsMatrix ℤ n i j := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro M _ b ω halt hbij
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨Even.zero, b, fun i => i.elim0⟩
    have hanti : ∀ x y, ω x y = -ω y x := fun x y => by
      have h := halt (x + y)
      simp only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] at h
      exact eq_neg_of_add_eq_zero_right h
    set e := b ⟨0, hn⟩
    obtain ⟨f, hf⟩ := hbij.2 (-b.coord ⟨0, hn⟩)
    have hef : ω e f = 1 := by simp [hanti e f, hf, e]
    have hfe : ω f e = -1 := by rw [hanti, hef]
    set W : Submodule ℤ M := LinearMap.ker (ω e) ⊓ LinearMap.ker (ω f) with hW
    have hmem : ∀ {x}, x ∈ W ↔ ω e x = 0 ∧ ω f x = 0 := by simp [hW]
    -- the projection to the orthogonal of the pair
    set q : M →ₗ[ℤ] M := LinearMap.id - (ω.flip f).smulRight e - (ω e).smulRight f with hq
    have hq' : ∀ x, q x = x - ω x f • e - ω e x • f := fun x => by simp [hq]
    have hqmem : ∀ x, q x ∈ W := fun x => hmem.2
      ⟨by simp [hq', -zsmul_eq_mul, hef, halt], by
        simp [hq', -zsmul_eq_mul, hfe, halt, hanti f x]⟩
    set p : M →ₗ[ℤ] W := q.codRestrict W hqmem
    have hωq : ∀ {w}, w ∈ W → ∀ x, ω w (q x) = ω w x := fun {w} hw x => by
      simp [hq', -zsmul_eq_mul, hanti w e, hanti w f, (hmem.1 hw).1, (hmem.1 hw).2]
    obtain ⟨m, c⟩ := Submodule.basisOfPid b W
    have hspan : ∀ x, x ∈ Submodule.span ℤ
        (Set.range (Fin.cons e (Fin.cons f fun i => (c i : M)) : Fin (m + 2) → M)) := fun x => by
      have h : (p x : M) = ∑ i, c.repr (p x) i • (c i : M) := by
        simpa [-zsmul_eq_mul, -Basis.sum_repr] using
          (congrArg W.subtype (c.sum_repr (p x))).symm
      have hx : x = ω x f • e + ω e x • f + ∑ i, c.repr (p x) i • (c i : M) := by
        rw [← h, show (p x : M) = q x from rfl, hq']
        abel
      rw [hx]
      refine add_mem (add_mem ?_ ?_) (Submodule.sum_mem _ fun i _ => ?_) <;>
        refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨i.succ.succ, rfl⟩
    have hli : LinearIndependent ℤ
        (Fin.cons e (Fin.cons f fun i => (c i : M)) : Fin (m + 2) → M) := by
      rw [Fintype.linearIndependent_iff]
      intro a ha
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at ha
      have h1 : a (Fin.succ 0) = 0 := by
        have h := congrArg (ω e) ha
        simpa [-zsmul_eq_mul, halt, hef, fun i => (hmem.1 (c i).2).1] using h
      have h0 : a 0 = 0 := by
        have h := congrArg (ω f) ha
        simpa [-zsmul_eq_mul, halt, hfe, fun i => (hmem.1 (c i).2).2] using h
      rw [h0, h1, zero_smul, zero_smul, zero_add, zero_add] at ha
      have h2 := Fintype.linearIndependent_iff.1 c.linearIndependent (fun i => a i.succ.succ)
        (Subtype.ext (by simpa [-zsmul_eq_mul] using ha))
      exact fun i => Fin.cases h0 (fun k => Fin.cases h1 h2 k) i
    have hn2 : n = m + 2 := by
      simpa using Fintype.card_congr
        (b.indexEquiv (Basis.mk hli fun x _ => hspan x))
    subst hn2
    -- the form on the orthogonal
    have hbijW : Bijective (ω.compl₁₂ W.subtype W.subtype) := by
      refine ⟨(injective_iff_map_eq_zero _).2 fun w hw => ?_, fun φ => ?_⟩
      · refine Subtype.ext (hbij.1 ?_)
        rw [ZeroMemClass.coe_zero, map_zero]
        ext x
        rw [← hωq w.2, LinearMap.zero_apply]
        exact LinearMap.congr_fun hw (p x)
      · obtain ⟨y, hy⟩ := hbij.2 (φ.comp p)
        refine ⟨p y, LinearMap.ext fun w => ?_⟩
        have hw : p (w : M) = w := Subtype.ext (by
          show q (w : M) = w
          simp [hq', -zsmul_eq_mul, hanti (w : M) f, (hmem.1 w.2).1, (hmem.1 w.2).2])
        show ω (q y) w = φ w
        rw [hanti, hωq w.2, ← hanti, hy, LinearMap.comp_apply, hw]
    obtain ⟨hev, d, hd⟩ := ih m (by omega) c (ω.compl₁₂ W.subtype W.subtype)
      (fun w => halt w) hbijW
    have hd' : ∀ i j, ω (d i) (d j) = pairsMatrix ℤ m i j := hd
    have hed : ∀ i, ω e (d i) = 0 := fun i => (hmem.1 (d i).2).1
    have hfd : ∀ i, ω f (d i) = 0 := fun i => (hmem.1 (d i).2).2
    have hspan' : ∀ x, x ∈ Submodule.span ℤ
        (Set.range (Fin.cons e (Fin.cons f fun i => (d i : M)) : Fin (m + 2) → M)) := fun x => by
      refine Submodule.span_le.2 ?_ (hspan x)
      rintro _ ⟨i, rfl⟩
      refine Fin.cases (Submodule.subset_span ⟨0, rfl⟩) (fun k => Fin.cases
        (Submodule.subset_span ⟨1, rfl⟩) (fun l => ?_) k) i
      have h : (c l : M) = ∑ j, d.repr (c l) j • (d j : M) := by
        simpa [-zsmul_eq_mul, -Basis.sum_repr] using
          (congrArg W.subtype (d.sum_repr (c l))).symm
      simp only [Fin.cons_succ, SetLike.mem_coe]
      rw [h]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.succ.succ, rfl⟩)
    have hli' : LinearIndependent ℤ
        (Fin.cons e (Fin.cons f fun i => (d i : M)) : Fin (m + 2) → M) := by
      rw [Fintype.linearIndependent_iff]
      intro a ha
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at ha
      have h1 : a (Fin.succ 0) = 0 := by
        have h := congrArg (ω e) ha
        simpa [-zsmul_eq_mul, halt, hef, hed] using h
      have h0 : a 0 = 0 := by
        have h := congrArg (ω f) ha
        simpa [-zsmul_eq_mul, halt, hfe, hfd] using h
      rw [h0, h1, zero_smul, zero_smul, zero_add, zero_add] at ha
      have h2 := Fintype.linearIndependent_iff.1 d.linearIndependent (fun i => a i.succ.succ)
        (Subtype.ext (by simpa [-zsmul_eq_mul] using ha))
      exact fun i => Fin.cases h0 (fun k => Fin.cases h1 h2 k) i
    refine ⟨Nat.even_add.2 (iff_of_true hev even_two), Basis.mk hli' fun x _ => hspan' x, ?_⟩
    intro i j
    simp only [Basis.coe_mk]
    refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun l => ?_) k) i <;>
      refine Fin.cases ?_ (fun k' => Fin.cases ?_ (fun l' => ?_) k') j <;>
      simp [pairsMatrix_apply, hef, hfe, halt, hed, hfd, hd', hanti _ e, hanti _ f]
    all_goals split_ifs <;> first | rfl | omega

end LinearMap

namespace Matrix

variable {n : ℕ}

/-- A skew integer matrix of unit determinant is congruent to the matrix of consecutive pairs. -/
theorem exists_transpose_mul_mul_eq_pairsMatrix_int (A : Matrix (Fin n) (Fin n) ℤ) (hA : Aᵀ = -A)
    (hdet : IsUnit A.det) :
    Even n ∧ ∃ P : Matrix (Fin n) (Fin n) ℤ, IsUnit P.det ∧ Pᵀ * A * P = pairsMatrix ℤ n := by
  let ω : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ) →ₗ[ℤ] ℤ := toLinearMap₂' ℤ A
  have hω : ∀ v w, ω v w = v ᵥ* A ⬝ᵥ w := fun v w => by
    rw [← dotProduct_mulVec]; exact toLinearMap₂'_apply' A v w
  obtain ⟨hev, b, hb⟩ := LinearMap.exists_symplectic_basis_int n (Pi.basisFun ℤ (Fin n)) ω
    (fun v => by
      have h : v ᵥ* Aᵀ ⬝ᵥ v = v ᵥ* A ⬝ᵥ v := by
        rw [vecMul_transpose, dotProduct_comm, dotProduct_mulVec]
      rw [hA, vecMul_neg, neg_dotProduct] at h
      rw [hω]
      omega)
    ⟨(injective_iff_map_eq_zero _).2 fun v hv => by
      have h : v ᵥ* A = 0 := funext fun i => by
        have := LinearMap.congr_fun hv (Pi.single i 1)
        simpa [hω] using this
      simpa [vecMul_vecMul, mul_nonsing_inv _ hdet] using congrArg (· ᵥ* A⁻¹) h,
    fun φ => ⟨(fun i => φ (Pi.single i 1)) ᵥ* A⁻¹, (Pi.basisFun ℤ (Fin n)).ext fun i => by
      simp [hω, vecMul_vecMul, nonsing_inv_mul _ hdet]⟩⟩
  refine ⟨hev, (Pi.basisFun ℤ (Fin n)).toMatrix b, ?_, ?_⟩
  · exact isUnit_det_of_right_inverse ((Pi.basisFun ℤ (Fin n)).toMatrix_mul_toMatrix_flip b)
  · ext i j
    rw [← hb i j, hω, ← dotProduct_mulVec]
    simp only [mul_apply, dotProduct, mulVec, transpose_apply, Basis.toMatrix_apply,
      Pi.basisFun_repr, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring

/-- Two skew integer matrices of unit determinant and the same size are congruent over `ℤ`. -/
theorem exists_transpose_mul_mul_eq_of_skew_unimodular {S S' : Matrix (Fin n) (Fin n) ℤ}
    (hS : Sᵀ = -S) (hS' : S'ᵀ = -S') (hdet : IsUnit S.det) (hdet' : IsUnit S'.det) :
    ∃ P : Matrix (Fin n) (Fin n) ℤ, IsUnit P.det ∧ Pᵀ * S * P = S' := by
  obtain ⟨-, P, hP, hPS⟩ := exists_transpose_mul_mul_eq_pairsMatrix_int S hS hdet
  obtain ⟨-, Q, hQ, hQS⟩ := exists_transpose_mul_mul_eq_pairsMatrix_int S' hS' hdet'
  refine ⟨P * Q⁻¹, by rw [det_mul]; exact hP.mul (isUnit_nonsing_inv_det _ hQ), ?_⟩
  have hQt : IsUnit Qᵀ.det := by rwa [det_transpose]
  calc (P * Q⁻¹)ᵀ * S * (P * Q⁻¹) = Qᵀ⁻¹ * (Pᵀ * S * P) * Q⁻¹ := by
        simp only [transpose_mul, transpose_nonsing_inv, Matrix.mul_assoc]
    _ = Qᵀ⁻¹ * (Qᵀ * S' * Q) * Q⁻¹ := by rw [hPS, hQS]
    _ = S' := by
        simp only [Matrix.mul_assoc, mul_nonsing_inv _ hQ, Matrix.mul_one]
        rw [← Matrix.mul_assoc, nonsing_inv_mul _ hQt, Matrix.one_mul]

end Matrix

import Canon.Lemmas.KLR.Examples
import Canon.Lemmas.KLR.TensorProductAlgebra

/-!
# One red strand of weight two and two black strands with the same label

For one red strand with `λ^i = 2` and two black strands with label `i`, Webster's tensor product
algebra `T^λ` acts on `k²` through the nilHecke algebra: the representation `KLRAlgebra.nilRep`
of `R(2i)` on the coinvariants of two variables kills the cyclotomic relation `x₁² = 0`. The
crossing of the two black strands acts by the matrix unit `E₁₂` and the dots by `± E₂₁`, so the
representation is homogeneous when `E₁₂` has the degree `-(i · i)` of the crossing and `E₂₁` the
degree `2 * d i` of a dot, for `i · i = 2 * d i`.
-/

universe u v

namespace KLR

open KLRAlgebra (Seq lo hi)

variable {I : Type u}

namespace TensorProductAlgebra

section NilHecke

variable {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) (lam : Fin 1 → I → ℕ)
  (i : I)

/-- Every entry of a sequence with the labels `i`, `i` is `i`. -/
theorem seq_pair_apply (s : Seq ({i, i} : Multiset I))
    (a : Fin (Multiset.card ({i, i} : Multiset I))) : s a = i := by
  have h := s.mem a
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, or_self] at h
  exact h

/-- For one red strand with `λ^i = 2` and two black strands with label `i`, the homomorphism
from `T^λ` to the matrices of size two given by the representation of the nilHecke algebra on
the coinvariants of two variables. -/
noncomputable def nilHeckeRep (hlam : lam 0 i = 2) :
    TensorProductAlgebra Q lam ({i, i} : Multiset I) →ₐ[k] Matrix (Fin 2) (Fin 2) k :=
  cycloRep Q lam (KLRAlgebra.nilRep Q i) (fun a s ha => by
    rw [map_mul, map_pow, KLRAlgebra.nilRep_dot, KLRAlgebra.nilRep_idem, seq_pair_apply, hlam,
      mul_one, if_pos ha, pow_two, KLRAlgebra.nilX_mul_nilX])

variable (hlam : lam 0 i = 2)

/-- The nilHecke representation sends the idempotent of a triple with the red strand on the left
of both black strands to `1`. -/
theorem nilHeckeRep_idem {s : StendhalTriple lam ({i, i} : Multiset I)} (hs : s.kappa 0 = 0) :
    nilHeckeRep Q lam i hlam (idem Q lam s) = 1 := by
  rw [nilHeckeRep, cycloRep_idem _ _ _ _ hs, KLRAlgebra.nilRep_idem]

/-- The nilHecke representation sends the crossing of the two black strands on the right of the
red strand to the matrix unit `E₁₂`. -/
theorem nilHeckeRep_cross (a : Fin (Multiset.card ({i, i} : Multiset I) - 1))
    {s : StendhalTriple lam ({i, i} : Multiset I)} (h : s.Adjacent a) (hs : s.kappa 0 = 0) :
    nilHeckeRep Q lam i hlam (mk Q lam (StendhalAlgebra.cross Q lam a s h)) = KLRAlgebra.nilT := by
  rw [nilHeckeRep, cycloRep_cross _ _ _ _ _ h hs, KLRAlgebra.nilRep_cross]

/-- The nilHecke representation sends a dot on a black strand on the right of the red strand to
the matrix unit `E₂₁` for the first strand and to `-E₂₁` for the second. -/
theorem nilHeckeRep_dot (a : Fin (Multiset.card ({i, i} : Multiset I)))
    {s : StendhalTriple lam ({i, i} : Multiset I)} (hs : s.kappa 0 = 0) :
    nilHeckeRep Q lam i hlam (mk Q lam (StendhalAlgebra.dot Q lam a s)) =
      if a.1 = 0 then KLRAlgebra.nilX else -KLRAlgebra.nilX := by
  rw [nilHeckeRep, cycloRep_dot _ _ _ _ _ hs, KLRAlgebra.nilRep_dot]

/-- The matrices of size two that are homogeneous of degree `n` when `E₁₂` has degree `-e` and
`E₂₁` has degree `e`: the diagonal entries vanish unless `n = 0`, the entry `(1, 2)` vanishes
unless `n = -e` and the entry `(2, 1)` vanishes unless `n = e`. -/
def nilGrading (k : Type v) [CommRing k] (e n : ℤ) : Submodule k (Matrix (Fin 2) (Fin 2) k) where
  carrier := {M | (n ≠ 0 → M 0 0 = 0 ∧ M 1 1 = 0) ∧ (n ≠ -e → M 0 1 = 0) ∧ (n ≠ e → M 1 0 = 0)}
  add_mem' := by
    rintro M N ⟨hM1, hM2, hM3⟩ ⟨hN1, hN2, hN3⟩
    refine ⟨fun h => ⟨?_, ?_⟩, fun h => ?_, fun h => ?_⟩
    · rw [Matrix.add_apply, (hM1 h).1, (hN1 h).1, add_zero]
    · rw [Matrix.add_apply, (hM1 h).2, (hN1 h).2, add_zero]
    · rw [Matrix.add_apply, hM2 h, hN2 h, add_zero]
    · rw [Matrix.add_apply, hM3 h, hN3 h, add_zero]
  zero_mem' := ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => rfl⟩
  smul_mem' := by
    rintro r M ⟨hM1, hM2, hM3⟩
    refine ⟨fun h => ⟨?_, ?_⟩, fun h => ?_, fun h => ?_⟩
    · rw [Matrix.smul_apply, (hM1 h).1, smul_zero]
    · rw [Matrix.smul_apply, (hM1 h).2, smul_zero]
    · rw [Matrix.smul_apply, hM2 h, smul_zero]
    · rw [Matrix.smul_apply, hM3 h, smul_zero]

/-- The unit matrix has degree `0`. -/
theorem one_mem_nilGrading (e : ℤ) : (1 : Matrix (Fin 2) (Fin 2) k) ∈ nilGrading k e 0 :=
  ⟨fun h => absurd rfl h, fun _ => Matrix.one_apply_ne (by decide),
    fun _ => Matrix.one_apply_ne (by decide)⟩

/-- Degrees of matrices add under multiplication. -/
theorem mul_mem_nilGrading (e m n : ℤ) (M N : Matrix (Fin 2) (Fin 2) k)
    (hM : M ∈ nilGrading k e m) (hN : N ∈ nilGrading k e n) : M * N ∈ nilGrading k e (m + n) := by
  obtain ⟨hM1, hM2, hM3⟩ := hM
  obtain ⟨hN1, hN2, hN3⟩ := hN
  have key : ∀ (a b c : Fin 2) (x y z : ℤ), (m ≠ x → M a b = 0) → (n ≠ y → N b c = 0) →
      m + n ≠ z → x + y = z → M a b * N b c = 0 := by
    intro a b c x y z h1 h2 h3 h4
    by_cases hm : m = x
    · rw [h2 (fun hn => h3 (by rw [hm, hn, h4])), mul_zero]
    · rw [h1 hm, zero_mul]
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ?_, fun h => ?_⟩
  · rw [Matrix.mul_apply, Fin.sum_univ_two,
      key 0 0 0 0 0 0 (fun h' => (hM1 h').1) (fun h' => (hN1 h').1) h (add_zero 0),
      key 0 1 0 (-e) e 0 hM2 hN3 h (neg_add_cancel e), add_zero]
  · rw [Matrix.mul_apply, Fin.sum_univ_two,
      key 1 0 1 e (-e) 0 hM3 hN2 h (add_neg_cancel e),
      key 1 1 1 0 0 0 (fun h' => (hM1 h').2) (fun h' => (hN1 h').2) h (add_zero 0), add_zero]
  · rw [Matrix.mul_apply, Fin.sum_univ_two,
      key 0 0 1 0 (-e) (-e) (fun h' => (hM1 h').1) hN2 h (zero_add _),
      key 0 1 1 (-e) 0 (-e) hM2 (fun h' => (hN1 h').2) h (add_zero _), add_zero]
  · rw [Matrix.mul_apply, Fin.sum_univ_two,
      key 1 0 0 e 0 e hM3 (fun h' => (hN1 h').1) h (add_zero _),
      key 1 1 0 0 e e (fun h' => (hM1 h').2) hN3 h (zero_add _), add_zero]

/-- The matrix unit `E₁₂` has degree `-e`. -/
theorem nilT_mem_nilGrading (e : ℤ) :
    (KLRAlgebra.nilT : Matrix (Fin 2) (Fin 2) k) ∈ nilGrading k e (-e) :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h, fun _ => rfl⟩

/-- The matrix unit `E₂₁` has degree `e`. -/
theorem nilX_mem_nilGrading (e : ℤ) :
    (KLRAlgebra.nilX : Matrix (Fin 2) (Fin 2) k) ∈ nilGrading k e e :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun h => absurd rfl h⟩

/-- The nilHecke representation is homogeneous when the matrix unit `E₂₁` has the degree
`2 * d i` of a dot and `E₁₂` the degree `-(i · i)` of the crossing, for `i · i = 2 * d i`. -/
theorem nilHeckeRep_mem_nilGrading (c : I → I → ℤ) (d : I → ℤ) (hd : c i i = 2 * d i) {n : ℤ}
    {x : TensorProductAlgebra Q lam ({i, i} : Multiset I)}
    (hx : x ∈ grading c d Q lam ({i, i} : Multiset I) n) :
    nilHeckeRep Q lam i hlam x ∈ nilGrading k (2 * d i) n := by
  refine map_mem_of_mem_grading Q lam c d (nilHeckeRep Q lam i hlam) (nilGrading k (2 * d i))
    (one_mem_nilGrading _) (mul_mem_nilGrading _) ?_ hx
  rintro (s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩)
  · show nilHeckeRep Q lam i hlam (idem Q lam s) ∈ nilGrading k (2 * d i) 0
    by_cases hs : s.kappa 0 = 0
    · rw [nilHeckeRep_idem Q lam i hlam hs]
      exact one_mem_nilGrading _
    · rw [nilHeckeRep, cycloRep_idem_of_ne _ _ _ _ hs]
      exact Submodule.zero_mem _
  · show nilHeckeRep Q lam i hlam (mk Q lam (StendhalAlgebra.dot Q lam a s)) ∈
      nilGrading k (2 * d i) (2 * d (s.seq a))
    rw [seq_pair_apply]
    by_cases hs : s.kappa 0 = 0
    · rw [nilHeckeRep_dot Q lam i hlam a hs]
      split_ifs
      · exact nilX_mem_nilGrading _
      · exact Submodule.neg_mem _ (nilX_mem_nilGrading _)
    · rw [nilHeckeRep, cycloRep_dot_of_ne _ _ _ _ _ hs]
      exact Submodule.zero_mem _
  · show nilHeckeRep Q lam i hlam (mk Q lam (StendhalAlgebra.cross Q lam a s h)) ∈
      nilGrading k (2 * d i) (-c (s.seq (lo a)) (s.seq (hi a)))
    rw [seq_pair_apply, seq_pair_apply, hd]
    by_cases hs : s.kappa 0 = 0
    · rw [nilHeckeRep_cross Q lam i hlam a h hs]
      exact nilT_mem_nilGrading _
    · rw [nilHeckeRep, cycloRep_cross_of_ne _ _ _ _ _ h hs]
      exact Submodule.zero_mem _
  · obtain rfl : m = 0 := Subsingleton.elim m 0
    show nilHeckeRep Q lam i hlam (mk Q lam (StendhalAlgebra.up Q lam h)) ∈ _
    rw [nilHeckeRep, cycloRep_up]
    exact Submodule.zero_mem _
  · obtain rfl : m = 0 := Subsingleton.elim m 0
    show nilHeckeRep Q lam i hlam (mk Q lam (StendhalAlgebra.down Q lam h)) ∈ _
    rw [nilHeckeRep, cycloRep_down]
    exact Submodule.zero_mem _

end NilHecke

end TensorProductAlgebra

end KLR

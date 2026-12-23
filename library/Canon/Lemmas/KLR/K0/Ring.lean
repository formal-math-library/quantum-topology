import Canon.KLR.GrothendieckRing

/-!
# The ring `K₀(R)` of the Khovanov–Lauda–Rouquier algebras: products, unit and scalars

The product of two summands of `K₀(R) = ⨁_ν K₀(R(ν))` is the class of the induced module, the
unit is the class of `R(0)` and the scalars of `ℤ[q, q⁻¹]` are its multiples; the classes of the
modules `R(ν) 1_s` of sequences multiply by concatenation; values of the shift `⟨i⟩` and of the
content of a divided power sequence.
-/

namespace KLRAlgebra.K0

universe u v

open scoped TensorProduct DirectSum

open KTheory.GradedK0 IdemModule LaurentPolynomial

section Ring

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)] [DecidableEq I]

/-- Value. The product of `x ∈ K₀(R(ν))` and `y ∈ K₀(R(ν'))` is the class `[Ind] (x ⊗ y)` in
`K₀(R(ν + ν'))`. -/
theorem of_mul_of {ν ν' : Multiset I} (x : K₀ c Q ν) (y : K₀ c Q ν') :
    DirectSum.of (K₀ c Q) ν x * DirectSum.of (K₀ c Q) ν' y =
      DirectSum.of (K₀ c Q) (ν + ν') (K0.ind c Q ν ν' x y) :=
  DirectSum.of_mul_of x y

/-- Value. The unit of the ring is the class of `R(0)`. -/
theorem one_eq : (1 : ⨁ ν, K₀ c Q ν) = DirectSum.of (K₀ c Q) 0 (K0.one c Q) :=
  rfl

/-- Value. `[P_i{a}] [P_j{b}] = [P_{ij}{a + b}]` for sequences `i` and `j`, where
`P_i = R(ν) 1_i` is cut out by the matrix of size one with entry the idempotent `1_i`, of
degree `0`. -/
theorem idem_mul_idem {ν ν' : Multiset I} (s : Seq ν) (s' : Seq ν') (a b : ℤ) :
    DirectSum.of (K₀ c Q) ν
          (ofMatrix (fun _ : Unit => a) (Matrix.of fun _ _ : Unit => idem Q s)
            (single_mul_single (KLRAlgebra.idem_mul_idem Q s))
            (IsHomog.single (idem_mem_grading c Q ν s) a)) *
        DirectSum.of (K₀ c Q) ν'
          (ofMatrix (fun _ : Unit => b) (Matrix.of fun _ _ : Unit => idem Q s')
            (single_mul_single (KLRAlgebra.idem_mul_idem Q s'))
            (IsHomog.single (idem_mem_grading c Q ν' s') b)) =
      DirectSum.of (K₀ c Q) (ν + ν')
        (ofMatrix (fun _ : Unit => a + b) (Matrix.of fun _ _ : Unit => idem Q (s.append s'))
          (single_mul_single (KLRAlgebra.idem_mul_idem Q (s.append s')))
          (IsHomog.single (idem_mem_grading c Q (ν + ν') (s.append s')) (a + b))) := by
  have h : juxt Q ν ν' (idem Q s ⊗ₜ[k] idem Q s') = idem Q (s.append s') :=
    juxt_idem_tmul_idem Q s s'
  refine (of_mul_of c Q (ν := ν) (ν' := ν') _ _).trans (congrArg _ ?_)
  have h₁ := single_mul_single (KLRAlgebra.idem_mul_idem Q (s.append s'))
  have h₂ := IsHomog.single (idem_mem_grading c Q (ν + ν') (s.append s')) (a + b)
  rw [← h] at h₁ h₂
  refine (K0.ind_ofMatrix_unit c Q a b (idem Q s) (idem Q s') _ _ _ _ h₁ h₂).trans ?_
  exact ofMatrix_congr rfl (by rw [h]) _ _ _ _

end Ring

section Sequence

variable {I : Type u}

/-- Value. `⟨i^(2)⟩ = 1`. -/
theorem divShift_two (i : I) : divShift [(i, 2)] = 1 := by
  simp [divShift]

/-- Value. The content of the sequence of a single vertex `i` is `i`. -/
theorem divContent_single (i : I) : divContent [(i, 1)] = {i} := by
  simp [divContent]

end Sequence

end KLRAlgebra.K0

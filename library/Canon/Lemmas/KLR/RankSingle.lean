import Canon.Lemmas.KLR.WeightGrading
import Mathlib.Algebra.Algebra.Bilinear

/-!
# The graded rank on `K₀(R(i))`

Whatever the matrix `Q`, the algebra `R(i)` of one strand has the augmentation that sends the
dot to `0`, and the graded trace of the augmentation is a linear functional on
`K₀(R(i))`. It separates the multiples `q ^ a [R(i)]`, also in the tensor square of `K₀(R)`.

## Main results

* `KLRAlgebra.K0.tmul_single_ne_zero_smul`: two multiples `q ^ a` and `q ^ b` of
  `[R(i)] ⊗ [R(j)]` are different for `a ≠ b`.
-/

universe u

open scoped TensorProduct DirectSum

open LaurentPolynomial IdemModule KTheory KTheory.GradedK0

namespace KLRAlgebra.K0

/-- The powers of the unit `q` of `ℤ[q, q⁻¹]` are the monomials. -/
theorem coe_unit_T_one_zpow (n : ℤ) :
    (((isUnit_T 1).unit ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T n := by
  induction n with
  | zero => simp
  | succ n ih => rw [zpow_add, zpow_one, Units.val_mul, ih, IsUnit.unit_spec, ← T_add]
  | pred n ih =>
    have h : ((((isUnit_T 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) :=
      Units.inv_eq_of_mul_eq_one_right (by rw [IsUnit.unit_spec, ← T_add]; simp)
    rw [zpow_sub, zpow_one, Units.val_mul, ih, h, ← T_add]
    rfl

variable {I : Type u} [DecidableEq I] (c : I → I → ℤ) {Q : I → I → MvPolynomial (Fin 2) ℚ}
  [Fact (IsHomogeneous c Q)]

/-- The class `[R(i)]` of the regular module, in `K₀(R)`, over `ℚ`. -/
noncomputable def singleClass (i : I) :
    ⨁ ν, K₀ c Q ν :=
  DirectSum.of (fun ν => K₀ c Q ν) {i}
    (ofMatrix (fun _ : Unit => (0 : ℤ))
      (Matrix.of fun _ _ : Unit => idem Q
        (Classical.choice (Seq.nonempty ({i} : Multiset I))))
      (single_mul_single (idem_mul_idem _ _))
      (IsHomog.single (idem_mem_grading c _ _ _) 0))

/-- The class `[R(i)]` lies in the summand of `ℕ[I]`-degree `i`. -/
theorem singleClass_mem (i : I) :
    singleClass c i ∈ LinearMap.range (DirectSum.lof ℤ[T;T⁻¹] (Multiset I)
      (fun ν => K₀ c Q ν)
      (Finsupp.toMultiset (Finsupp.single i 1))) := by
  rw [singleClass, ← DirectSum.lof_eq_of ℤ[T;T⁻¹]]
  exact lof_mem_range c _ (by simp) _

/-- The graded rank of the summand `K₀(R(i))`, extended by zero to `K₀(R)`, as an additive map
that is semilinear for `ℤ[q, q⁻¹] → ℚ[q, q⁻¹]` and is `1` on `[R(i)]`. -/
theorem exists_singleRank (i : I) :
    ∃ L : (⨁ ν, K₀ c Q ν) →+ ℚ[T;T⁻¹],
      (∀ r x, L (r • x) = AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) r * L x) ∧
        L (singleClass c (Q := Q) i) = 1 := by
  classical
  let s : Seq ({i} : Multiset I) := Classical.choice (Seq.nonempty _)
  have hn : ({i} : Multiset I).Nodup := Multiset.nodup_singleton i
  have hs : ∀ e, (Q (s (lo e)) (s (hi e))).coeff 0 = 0 := fun e =>
    (Nat.not_lt_zero _ (lt_of_lt_of_eq e.isLt (by simp))).elim
  let tr : K₀ c Q {i} →+ ℚ[T;T⁻¹] :=
    gradedTrace (augment Q hn s hs : KLRAlgebra Q {i} →+* ℚ)
      (augment_eq_zero_of_mem_grading c Q hn s hs)
  let φ : ℤ[T;T⁻¹] →+* ℚ[T;T⁻¹] := AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)
  have hφ : ∀ n : ℤ, φ (T n) = T n := fun n => by
    simp only [φ, T, AddMonoidAlgebra.mapRingHom_single, map_one]
  have htr : ∀ (r : ℤ[T;T⁻¹]) (x : K₀ c Q {i}), tr (r • x) = φ r * tr x := by
    intro r x
    induction r using LaurentPolynomial.induction_on' with
    | add p p' hp hp' => rw [add_smul, map_add, hp, hp', map_add, add_mul]
    | C_mul_T n m =>
      rw [show (C m : ℤ[T;T⁻¹]) = (m : ℤ[T;T⁻¹]) from map_intCast (C (R := ℤ)) m, map_mul,
        map_intCast, hφ, mul_smul, Int.cast_smul_eq_zsmul, map_zsmul, zsmul_eq_mul, mul_assoc]
      congr 1
      exact gradedTrace_T_smul _ _ n x
  let L : (⨁ ν, K₀ c Q ν) →+ ℚ[T;T⁻¹] :=
    tr.comp (DirectSum.component ℤ[T;T⁻¹] (Multiset I) (fun ν => K₀ c Q ν) {i}).toAddMonoidHom
  have hL : ∀ (r : ℤ[T;T⁻¹]) (x : ⨁ ν, K₀ c Q ν), L (r • x) = φ r * L x := fun r x => by
    simp only [L, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, map_smul, htr]
  have h1 : L (singleClass c (Q := Q) i) = 1 := by
    simp only [L, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe]
    refine (congrArg tr (DirectSum.of_eq_same _ _)).trans ?_
    exact (gradedTrace_augment_ofMatrix_idem c Q hn s hs s 0).trans (by simp)
  exact ⟨L, hL, h1⟩

/-- Two different powers of `q` give different multiples of `[R(i)] ⊗ [R(j)]`. -/
theorem tmul_single_ne_zero_smul (i j : I) {a b : ℤ} (hab : a ≠ b) :
    (T a : ℤ[T;T⁻¹]) • (singleClass c (Q := Q) i ⊗ₜ[ℤ[T;T⁻¹]] singleClass c (Q := Q) j) ≠
      (T b : ℤ[T;T⁻¹]) • (singleClass c (Q := Q) i ⊗ₜ[ℤ[T;T⁻¹]] singleClass c (Q := Q) j) := by
  obtain ⟨L, hL, hi⟩ := exists_singleRank c (Q := Q) i
  obtain ⟨L', hL', hj⟩ := exists_singleRank c (Q := Q) j
  let M : ((⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]]
      ⨁ ν, K₀ c Q ν) →+ ℚ[T;T⁻¹] :=
    TensorProduct.liftAddHom ((AddMonoidHom.mul.comp L).compl₂ L') fun r x y => by
      simp only [AddMonoidHom.compl₂_apply, AddMonoidHom.comp_apply, AddMonoidHom.mul_apply, hL,
        hL']
      ring
  have hM : ∀ n : ℤ,
      M ((T n : ℤ[T;T⁻¹]) • (singleClass c (Q := Q) i ⊗ₜ[ℤ[T;T⁻¹]] singleClass c (Q := Q) j)) = T n := by
    intro n
    rw [TensorProduct.smul_tmul']
    simp only [M, TensorProduct.liftAddHom_tmul, AddMonoidHom.compl₂_apply,
      AddMonoidHom.comp_apply, AddMonoidHom.mul_apply, hL, hi, hj, mul_one]
    simp only [T, AddMonoidAlgebra.mapRingHom_single, map_one]
  intro h
  have h2 := congrArg LaurentPolynomial.degree ((hM a).symm.trans ((congrArg M h).trans (hM b)))
  rw [degree_T, degree_T] at h2
  exact hab (WithBot.coe_injective h2)

end KLRAlgebra.K0

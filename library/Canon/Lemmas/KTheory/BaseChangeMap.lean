/-
The comparison map from a based chain complex to its base change.
-/
import Canon.Algebra.Homology.WhiteheadTorsion

/-!
# The comparison map of a base change is a chain map

For a ring homomorphism `f : S → R` and a based chain complex `C` over `S`, the comparison maps
`BasedChainComplex.baseChangeUnit f C n : C_n → (C ⊗_S R)_n`, `x ↦ x ⊗ 1`, send the basis of `C_n`
to the standard basis (`baseChangeUnit_basis`) and commute with the differentials
(`baseChangeUnit_d`).
-/

universe u v

namespace BasedChainComplex

variable {S : Type v} [Ring S] {R : Type u} [Ring R] (f : S →+* R) (C : BasedChainComplex S)

/-- The coordinates of the image of `x` under the comparison map: `f` applied to the coordinates
of `x` in the basis of `C_n`. -/
theorem baseChangeUnit_apply (n : ℤ) (x : C.complex.X n) (i : Fin (C.rank n)) :
    baseChangeUnit f C n x i = RingHom.op f ((C.basis n).repr x i) :=
  rfl

/-- The comparison map sends the `i`-th basis vector of `C_n` to the `i`-th standard basis
vector. -/
theorem baseChangeUnit_basis (n : ℤ) (i : Fin (C.rank n)) :
    baseChangeUnit f C n (C.basis n i) = Pi.single i 1 := by
  funext j
  rw [baseChangeUnit_apply, Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply]
  split_ifs with h1 h2 h2
  · exact map_one _
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · exact map_zero _

/-- The differential of the base change, in coordinates: the `j`-th coordinate of `∂ v` is
`∑ᵢ vᵢ * f (aⱼᵢ)`, where `a` is the matrix of the differential of `C`. -/
theorem baseChange_d_apply (n : ℤ) (v : (C.baseChange f).complex.X (n + 1))
    (j : Fin (C.rank n)) :
    ((C.baseChange f).complex.d (n + 1) n).hom v j =
      ∑ i, v i * RingHom.op f ((C.basis n).repr ((C.complex.d (n + 1) n).hom (C.basis (n + 1) i))
        j) := by
  have hd : (C.baseChange f).complex.d (n + 1) n = ModuleCat.ofHom
      ((Matrix.transpose ((BasedModule.toMatrix (C.basis (n + 1)) (C.basis n)
        (C.complex.d (n + 1) n).hom).map f)).map MulOpposite.op).vecMulLinear :=
    ChainComplex.of_d (fun n => ModuleCat.of Rᵐᵒᵖ (Fin (C.rank n) → Rᵐᵒᵖ))
      (fun n => ModuleCat.ofHom ((Matrix.transpose ((BasedModule.toMatrix (C.basis (n + 1))
        (C.basis n) (C.complex.d (n + 1) n).hom).map f)).map MulOpposite.op).vecMulLinear) n
  rw [hd]
  rfl

/-- The comparison maps commute with the differentials: `∂ (x ⊗ 1) = (∂ x) ⊗ 1`. -/
theorem baseChangeUnit_d (n : ℤ) (x : C.complex.X (n + 1)) :
    ((C.baseChange f).complex.d (n + 1) n).hom (baseChangeUnit f C (n + 1) x) =
      baseChangeUnit f C n ((C.complex.d (n + 1) n).hom x) := by
  funext j
  rw [baseChange_d_apply, baseChangeUnit_apply]
  conv_rhs => rw [← (C.basis (n + 1)).sum_repr x]
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    smul_eq_mul, map_mul, baseChangeUnit_apply]

end BasedChainComplex

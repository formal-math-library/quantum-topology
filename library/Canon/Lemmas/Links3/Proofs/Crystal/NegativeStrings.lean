import Canon.Lemmas.Links3.Proofs.Crystal.KashiwaraHalf
import Canon.Published3.CrystalBase.StringDecomposition

/-!
# The string decomposition of the negative half

The negative half `f` of a quantum group is the direct sum of the spaces `θ_i^(n) Ker e'_i`.  The
isomorphism `QuantumGroup.LusztigAlgebraB.ofOther` of the two forms of `f` carries the
decomposition `Canon.NegativeHalf.dividedPowerEquiv` to `Published3.CrystalBase.negStringMap`.

## Main results

* `Published3.Links.NegativeStrings.negStringMap_stringsEquiv`: the two decompositions agree.
* `Published3.Links.NegativeStrings.bijective_negStringMap`: the second one is an isomorphism.
-/

noncomputable section

open QuantumGroup

namespace Published3.Links.NegativeStrings

variable {I : Type*} (C : CartanDatum I) (i : I)

/-- The isomorphism of the two forms of the negative half takes the kernel of the skew derivation
`e'_i` onto the kernel of `e'_i`. -/
def kerEquiv : LinearMap.ker (Canon.NegativeHalf.skewDerivation (D := C.toOther) i) ≃ₗ[RatFunc ℚ]
    LinearMap.ker (LusztigAlgebraB.der C i) :=
  (LusztigAlgebraB.ofOther C).toLinearEquiv.ofSubmodules _ _ <| by
    ext y
    obtain ⟨x, rfl⟩ := (LusztigAlgebraB.ofOther C).surjective y
    refine ((LusztigAlgebraB.ofOther C).injective.mem_set_image).trans ?_
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.mem_ker,
      ← KashiwaraHalf.ofOther_skewDerivation,
      map_eq_zero_iff _ (LusztigAlgebraB.ofOther C).injective]

/-- The families of vectors `u_n`, `n ≥ 0`, killed by `e'_i`, in the two forms of the negative
half. -/
def stringsEquiv :
    (ℕ →₀ LinearMap.ker (Canon.NegativeHalf.skewDerivation (D := C.toOther) i)) ≃ₗ[RatFunc ℚ]
      DirectSum ℕ fun _ => LinearMap.ker (LusztigAlgebraB.der C i) :=
  Finsupp.mapRange.linearEquiv (kerEquiv C i) ≪≫ₗ finsuppLEquivDirectSum _ _ _

/-- **String decompositions.**  The isomorphism of the two forms of the negative half takes
`∑ n, θ_i^(n) u_n` to `∑ n, θ_i^(n) u_n`. -/
theorem negStringMap_stringsEquiv
    (u : ℕ →₀ LinearMap.ker (Canon.NegativeHalf.skewDerivation (D := C.toOther) i)) :
    Published3.CrystalBase.negStringMap C i (stringsEquiv C i u) =
      LusztigAlgebraB.ofOther C (Canon.NegativeHalf.dividedPowerEquiv C.toOther i u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
  | single n u =>
    have h : stringsEquiv C i (Finsupp.single n u) =
        DirectSum.lof (RatFunc ℚ) ℕ (fun _ => LinearMap.ker (LusztigAlgebraB.der C i)) n
          (kerEquiv C i u) := by
      simp [stringsEquiv]
    rw [h, Published3.CrystalBase.negStringMap, DirectSum.toModule_lof]
    simp [Canon.NegativeHalf.dividedPowerEquiv, LusztigAlgebraB.ofOther_dividedPower]
    rfl

/-- The string decomposition of the negative half is an isomorphism. -/
theorem bijective_negStringMap : Function.Bijective (Published3.CrystalBase.negStringMap C i) := by
  have h : (Published3.CrystalBase.negStringMap C i : _ → _) = fun u => LusztigAlgebraB.ofOther C
      (Canon.NegativeHalf.dividedPowerEquiv C.toOther i ((stringsEquiv C i).symm u)) :=
    funext fun u => by rw [← negStringMap_stringsEquiv, LinearEquiv.apply_symm_apply]
  rw [h]
  exact (LusztigAlgebraB.ofOther C).bijective.comp
    ((Canon.NegativeHalf.dividedPowerEquiv C.toOther i).bijective.comp
      (stringsEquiv C i).symm.bijective)

end Published3.Links.NegativeStrings

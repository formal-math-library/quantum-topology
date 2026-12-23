/-
A second positive eigenvalue in the Grothendieck ring of a Fibonacci category.
-/
import Canon.Lemmas.Grothendieck.FusionRuleValues
import Canon.Lemmas.Grothendieck.Multiplicity

/-!
# A second positive eigenvalue in a Fibonacci category

In a Fibonacci category (`FSymbol.Fibonacci.Fib d`) the class `t` of the object `τ` satisfies
`t * t = 1 + t` in the Grothendieck ring.  Left multiplication by the class of `τ ⊗ τ` on
`ℝ ⊗ Gr` has the two eigenvalues `φ + 1` and `2 - φ`, for the golden ratio `φ`, and both are
positive.

* `TensorCat.GrothendieckRing.mk_fib_one_mul_self`: the relation `t * t = 1 + t`.
* `TensorCat.GrothendieckRing.hasEigenvalue_mk_fib_tensor_self`: `2 - φ` is an eigenvalue of
  left multiplication by the class of `τ ⊗ τ`.
-/

namespace TensorCat

namespace GrothendieckRing

open CategoryTheory CategoryTheory.Limits MonoidalCategory FSymbol FSymbol.Fibonacci Module
open scoped TensorProduct

universe v

variable {k : Type v} [Field k] (d : Datum k)

/-- In the Grothendieck ring of a Fibonacci category the class `t` of the object `τ` satisfies
`t * t = 1 + t`. -/
theorem mk_fib_one_mul_self :
    (mk (Fib.obj d 1) : GrothendieckRing (Fib d)) * mk (Fib.obj d 1) = 1 + mk (Fib.obj d 1) := by
  have := Fib.isFusion d
  have := IsLocallyFinite.hasFiniteBiproducts k (Fib d)
  have h := (Fib.realization d).map_tensor_eq_sum (fun X => (mk X : GrothendieckRing (Fib d)))
    (fun _ hT => mk_shortExact hT) 1 1
  have hf0 : fusion 1 1 0 := Or.inl ⟨rfl, rfl⟩
  have hf1 : fusion 1 1 1 := Or.inl ⟨rfl, rfl⟩
  rw [Fin.sum_univ_two, if_pos hf0, if_pos hf1] at h
  simp only [Fib.realization_X] at h
  rw [mk_tensor] at h
  rw [h]
  exact congrArg (· + mk (Fib.obj d 1)) (mk_unit (C := Fib d))

/-- In a Fibonacci category there is no morphism but zero from the unit object to `τ`. -/
theorem fib_hom_unit_one_eq_zero (f : 𝟙_ (Fib d) ⟶ Fib.obj d 1) : f = 0 := by
  have := Fib.isFusion d
  have := IsLocallyFinite.hasKernels k (Fib d)
  by_contra hf
  have h0 : Simple (Fib.obj d 0) := by
    have := (Fib.realization d).simple (Fib.realization_generates d) 0
    rwa [Fib.realization_X] at this
  have h1 : Simple (Fib.obj d 1) := by
    have := (Fib.realization d).simple (Fib.realization_generates d) 1
    rwa [Fib.realization_X] at this
  have hiso : IsIso (show Fib.obj d 0 ⟶ Fib.obj d 1 from f) := isIso_of_hom_simple hf
  have e : Nonempty ((Fib.realization d).X 0 ≅ (Fib.realization d).X 1) := by
    rw [Fib.realization_X, Fib.realization_X]
    exact ⟨asIso (show Fib.obj d 0 ⟶ Fib.obj d 1 from f)⟩
  exact absurd ((Fib.realization d).eq_of_nonempty_iso e) (by decide)

/-- In a Fibonacci category left multiplication by the class of `τ ⊗ τ` on the Grothendieck
ring tensored with `ℝ` has the eigenvalue `2 - φ`, for the golden ratio `φ`: an eigenvector is
`1 ⊗ 1 + ψ ⊗ t`, where `t` is the class of `τ` and `ψ = 1 - φ`. -/
theorem hasEigenvalue_mk_fib_tensor_self :
    Module.End.HasEigenvalue
      ((LinearMap.mul ℤ (GrothendieckRing (Fib d))
        (mk (Fib.obj d 1 ⊗ Fib.obj d 1))).baseChange ℝ) (2 - Real.goldenRatio) := by
  have := Fib.isFusion d
  set t : GrothendieckRing (Fib d) := mk (Fib.obj d 1) with ht
  have htt : t * t = 1 + t := mk_fib_one_mul_self d
  have h1 : (1 + t) * t = 1 + (t + t) := by
    rw [add_mul, one_mul, htt]
    abel
  have e1 : (2 - Real.goldenRatio) * 1 = 1 + Real.goldenConj := by
    have := Real.goldenRatio_add_goldenConj
    linarith
  have e2 : (2 - Real.goldenRatio) * Real.goldenConj =
      Real.goldenConj + (Real.goldenConj + 1) := by
    have h3 := Real.goldenConj_sq
    have h4 := Real.goldenRatio_add_goldenConj
    have h5 : Real.goldenRatio = 1 - Real.goldenConj := by linarith
    rw [h5]
    linarith
  have hv : ((LinearMap.mul ℤ (GrothendieckRing (Fib d))
      (mk (Fib.obj d 1 ⊗ Fib.obj d 1))).baseChange ℝ)
      ((1 : ℝ) ⊗ₜ[ℤ] (1 : GrothendieckRing (Fib d)) + Real.goldenConj ⊗ₜ[ℤ] t) =
      (2 - Real.goldenRatio) •
        ((1 : ℝ) ⊗ₜ[ℤ] (1 : GrothendieckRing (Fib d)) + Real.goldenConj ⊗ₜ[ℤ] t) := by
    rw [mk_tensor, ← ht, htt, map_add, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
      LinearMap.mul_apply', LinearMap.mul_apply', mul_one, h1, smul_add,
      TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, e1, e2,
      TensorProduct.tmul_add, TensorProduct.tmul_add, TensorProduct.tmul_add,
      TensorProduct.add_tmul, TensorProduct.add_tmul, TensorProduct.add_tmul]
    abel
  have hv0 : (1 : ℝ) ⊗ₜ[ℤ] (1 : GrothendieckRing (Fib d)) + Real.goldenConj ⊗ₜ[ℤ] t ≠ 0 := by
    obtain ⟨m, hm⟩ := exists_addMonoidHom_finrank_hom k (𝟙_ (Fib d))
    have hfin : Module.Finite k (𝟙_ (Fib d) ⟶ 𝟙_ (Fib d)) := IsLocallyFinite.finite_hom _ _
    have hm1 : 0 < m 1 := by
      rw [← mk_unit (C := Fib d), hm]
      have hs : Simple (𝟙_ (Fib d)) := by
        have := (Fib.realization d).simple (Fib.realization_generates d) 0
        rwa [Fib.realization_X] at this
      exact_mod_cast Module.finrank_pos_iff_exists_ne_zero.2 ⟨𝟙 (𝟙_ (Fib d)), id_nonzero _⟩
    have hmt : m t = 0 := by
      have hsub : Subsingleton (𝟙_ (Fib d) ⟶ Fib.obj d 1) :=
        ⟨fun f g => (fib_hom_unit_one_eq_zero d f).trans (fib_hom_unit_one_eq_zero d g).symm⟩
      rw [ht, hm, Module.finrank_zero_of_subsingleton, Nat.cast_zero]
    intro h0
    have h2 := congrArg (TensorProduct.lift
      ((LinearMap.lsmul ℤ ℝ).flip.compl₂ m.toIntLinearMap)) h0
    rw [map_add, TensorProduct.lift.tmul, TensorProduct.lift.tmul, map_zero] at h2
    simp only [LinearMap.compl₂_apply, LinearMap.flip_apply, LinearMap.lsmul_apply,
      AddMonoidHom.coe_toIntLinearMap, hmt, zero_smul, add_zero, zsmul_eq_mul, mul_one] at h2
    exact absurd (by exact_mod_cast h2 : m 1 = 0) hm1.ne'
  exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 hv, hv0⟩

end GrothendieckRing

end TensorCat

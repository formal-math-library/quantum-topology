/-
Endomorphisms of a finite tensor product of finite free modules.
-/
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Endomorphisms of a finite tensor product

The endomorphisms of a tensor product of finitely many finite free modules are combinations of
tensor products of endomorphisms, and it is enough to take these from spanning families.

## Main results

* `PiTensorProduct.piTensorHomMap_surjective`: tensor products of maps span all maps.
* `PiTensorProduct.span_range_map_eq_top`: so do those of spanning families of endomorphisms.
-/

open Module TensorProduct

noncomputable section

namespace PiTensorProduct

variable {ι R : Type*} [Finite ι] [CommRing R] {M : ι → Type*} [∀ i, AddCommGroup (M i)]
  [∀ i, Module R (M i)] [∀ i, Module.Free R (M i)] [∀ i, Module.Finite R (M i)]

variable (R M) in
/-- Every endomorphism of a finite tensor product of finite free modules comes from the tensor
product of the modules of endomorphisms. -/
theorem piTensorHomMap_surjective :
    Function.Surjective (piTensorHomMap (R := R) (s := M) (t := M)) := by
  classical
  have := Fintype.ofFinite ι
  let b i := Module.Free.chooseBasis R (M i)
  let B := Basis.piTensorProduct b
  let unit := fun (p q : ∀ i, Module.Free.ChooseBasisIndex R (M i)) (i : ι) =>
    ((b i).coord (q i)).smulRight (b i (p i))
  intro T
  refine ⟨∑ p, ∑ q, B.repr (T (B q)) p • tprod R (unit p q), B.ext fun r => ?_⟩
  have hunit : ∀ p q, piTensorHomMap (tprod R (unit p q)) (B r) = if q = r then B p else 0 := by
    intro p q
    rw [Basis.piTensorProduct_apply, piTensorHomMap_tprod_tprod]
    split_ifs with h
    · subst h
      simp [unit, B]
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      refine MultilinearMap.map_coord_zero _ i ?_
      simp [unit, Ne.symm hi]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hunit, smul_ite,
    smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact B.sum_repr _

variable {γ : ι → Type*}

/-- If for each factor the endomorphisms `g i` span all of them, their tensor products span the
endomorphisms of the tensor product. -/
theorem span_range_map_eq_top {g : ⦃i : ι⦄ → γ i → M i →ₗ[R] M i}
    (hg : ∀ i, Submodule.span R (Set.range (@g i)) = ⊤) :
    Submodule.span R (Set.range fun j : ∀ i, γ i => map fun i => g (j i)) = ⊤ := by
  have h : (fun j : ∀ i, γ i => map fun i => g (j i)) =
      piTensorHomMap (R := R) ∘ fun j : ∀ i, γ i => tprod R fun i => g (j i) :=
    funext fun j => (piTensorHomMap_tprod_eq_map _).symm
  rw [h, Set.range_comp, ← Submodule.map_span, submodule_span_eq_top hg, Submodule.map_top,
    LinearMap.range_eq_top.2 (piTensorHomMap_surjective R M)]

end PiTensorProduct

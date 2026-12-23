import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.PiTensorProduct.Finsupp
import Mathlib.LinearAlgebra.PiTensorProduct.Generators

/-!
# Multilinear maps on free modules

A function of finite families of basis elements extends to a multilinear map of the free modules.

## Main definitions

* `MultilinearMap.ofBasis`: the multilinear map with given values on the families of basis elements.
-/

noncomputable section

namespace MultilinearMap

open Function

variable {R : Type*} [CommRing R] {ι : Type*} [Finite ι] {κ : ι → Type*} {N : Type*}
  [AddCommGroup N] [Module R N]

variable (R) in
/-- The multilinear extension of a function of families of basis elements to the free modules. -/
def ofBasis (f : (∀ i, κ i) → N) : MultilinearMap R (fun i => κ i →₀ R) N := by
  classical
  exact
    haveI := Fintype.ofFinite ι
    (Finsupp.linearCombination R f ∘ₗ
      (PiTensorProduct.ofFinsuppEquiv' (κ := κ)).toLinearMap).compMultilinearMap
        (PiTensorProduct.tprod R)

/-- The value on a family of basis elements. -/
@[simp]
theorem ofBasis_single (f : (∀ i, κ i) → N) (g : ∀ i, κ i) :
    ofBasis R f (fun i => .single (g i) 1) = f g := by
  classical
  let := Fintype.ofFinite ι
  refine (congrArg (Finsupp.linearCombination R f)
    (PiTensorProduct.ofFinsuppEquiv'_tprod_single g fun _ => 1)).trans ?_
  simp

variable [DecidableEq ι]

/-- The value on a family of which all members but one are basis elements. -/
theorem ofBasis_update (f : (∀ i, κ i) → N) (g : ∀ i, κ i) (i : ι) (r : κ i →₀ R) :
    ofBasis R f (update (fun j => .single (g j) 1) i r) =
      Finsupp.linearCombination R (fun k => f (update g i k)) r := by
  refine DFunLike.congr_fun (f := (ofBasis R f).toLinearMap (fun j => .single (g j) 1) i)
    (Finsupp.lhom_ext' fun k => LinearMap.ext_ring ?_) r
  have h : update (fun j => (.single (g j) 1 : κ j →₀ R)) i (.single k 1) =
      fun j => .single (update g i k j) 1 := by
    funext j
    obtain rfl | hj := eq_or_ne j i
    · rw [update_self, update_self]
    · rw [update_of_ne hj, update_of_ne hj]
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, toLinearMap_apply,
    Finsupp.linearCombination_single, one_smul]
  rw [h, ofBasis_single]

/-- The multilinear extension vanishes if one argument lies in a submodule whose elements are sent
to zero for every choice of basis elements in the other places. -/
theorem ofBasis_eq_zero (f : (∀ i, κ i) → N) (i : ι) (S : Submodule R (κ i →₀ R))
    (h : ∀ g : ∀ i, κ i, S ≤ LinearMap.ker
      (Finsupp.linearCombination R fun k => f (update g i k)))
    (x : ∀ i, κ i →₀ R) (hx : x i ∈ S) : ofBasis R f x = 0 := by
  obtain hi | ⟨⟨k⟩⟩ := isEmpty_or_nonempty (κ i)
  · exact (ofBasis R f).map_coord_zero i (Subsingleton.elim _ _)
  let c : (κ i →₀ R) →ₗ[R] κ i →₀ R :=
    (Finsupp.linearCombination R fun _ => (1 : R)).smulRight (x i)
  let E := update (fun j => (LinearMap.id : (κ j →₀ R) →ₗ[R] κ j →₀ R)) i c
  have hE : ∀ (y : ∀ j, κ j →₀ R), (∀ k, y i = .single k 1 →
      (fun j => E j (y j)) = update y i (x i)) := by
    intro y k hy
    funext j
    obtain rfl | hj := eq_or_ne j i
    · simp [E, c, hy]
    · simp [E, update_of_ne hj]
  have hG : (ofBasis R f).compLinearMap E = 0 := by
    refine MultilinearMap.ext_of_span_eq_top (g := fun j (k : κ j) => .single k 1)
      (fun j => ?_) fun g => ?_
    · refine Submodule.eq_top_iff'.2 fun r => ?_
      rw [← r.sum_single]
      refine Submodule.sum_mem _ fun k _ => ?_
      rw [← Finsupp.smul_single_one]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    · rw [compLinearMap_apply, hE _ (g i) rfl, ofBasis_update]
      exact h g hx
  have h₁ := DFunLike.congr_fun hG (update x i (.single k 1))
  rwa [compLinearMap_apply, hE _ k (update_self ..), update_idem, update_eq_self] at h₁

end MultilinearMap

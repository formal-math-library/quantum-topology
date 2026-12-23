import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Labelled sums

For sets of generators `α i` indexed by labels, the space spanned by `Σ i, α i` is the direct sum
of the spaces spanned by the `α i`.  A family of maps gives the map `sum` on it, and if every map
of the family is injective, or surjective with a bound, on homology, then so is the sum
(`mem_range_of_sum`, `exists_cycle_of_sum`).
-/

namespace FurtherProofs.DInvariant.FloerAnalysis.LabelledSum

open Finsupp

variable {ι : Type*} {α β : ι → Type*}

/-- The inclusion of the copy with the label `i`. -/
noncomputable def incl (α : ι → Type*) (i : ι) :
    (α i →₀ ZMod 2) →ₗ[ZMod 2] ((Σ j, α j) →₀ ZMod 2) :=
  lmapDomain (ZMod 2) (ZMod 2) (Sigma.mk i)

/-- The component with the label `i`. -/
noncomputable def proj (α : ι → Type*) (i : ι) :
    ((Σ j, α j) →₀ ZMod 2) →ₗ[ZMod 2] (α i →₀ ZMod 2) :=
  Finsupp.lcomapDomain (Sigma.mk i) sigma_mk_injective

/-- The map on the sum given by a family of maps. -/
noncomputable def sum (φ : ∀ i, (α i →₀ ZMod 2) →ₗ[ZMod 2] (β i →₀ ZMod 2)) :
    ((Σ i, α i) →₀ ZMod 2) →ₗ[ZMod 2] ((Σ i, β i) →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun p => incl β p.1 (φ p.1 (Finsupp.single p.2 1))

/-- The component of an element. -/
theorem proj_apply (i : ι) (v : (Σ j, α j) →₀ ZMod 2) (x : α i) : proj α i v x = v ⟨i, x⟩ :=
  rfl

/-- The value of an included element at its label. -/
theorem incl_apply (i : ι) (u : α i →₀ ZMod 2) (x : α i) : incl α i u ⟨i, x⟩ = u x :=
  Finsupp.mapDomain_apply (f := Sigma.mk i) sigma_mk_injective u x

/-- An included element has its component. -/
theorem proj_incl (i : ι) (u : α i →₀ ZMod 2) : proj α i (incl α i u) = u :=
  Finsupp.ext fun x => Finsupp.mapDomain_apply (f := Sigma.mk i) sigma_mk_injective u x

/-- An included element vanishes at the other labels. -/
theorem incl_apply_of_ne {i j : ι} (h : j ≠ i) (u : α i →₀ ZMod 2) (x : α j) :
    incl α i u ⟨j, x⟩ = 0 :=
  Finsupp.mapDomain_of_notMem_range (f := Sigma.mk i) u ⟨j, x⟩
    (by rintro ⟨y, hy⟩; exact h (congrArg Sigma.fst hy).symm)

/-- An included element has zero components at the other labels. -/
theorem proj_incl_of_ne {i j : ι} (h : j ≠ i) (u : α i →₀ ZMod 2) :
    proj α j (incl α i u) = 0 :=
  Finsupp.ext fun x => incl_apply_of_ne h u x

/-- An element is the sum of its components. -/
theorem eq_sum_incl (v : (Σ j, α j) →₀ ZMod 2) (s : Finset ι) (hs : ∀ p ∈ v.support, p.1 ∈ s) :
    v = ∑ i ∈ s, incl α i (proj α i v) := by
  classical
  refine Finsupp.ext fun ⟨j, x⟩ => ?_
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single j]
  · exact (Finsupp.mapDomain_apply (f := Sigma.mk j) sigma_mk_injective (proj α j v) x).symm
  · exact fun i _ hij => incl_apply_of_ne hij.symm _ x
  · intro hj
    have hv : v ⟨j, x⟩ = 0 := Finsupp.notMem_support_iff.1 fun h => hj (hs _ h)
    exact (Finsupp.mapDomain_apply (f := Sigma.mk j) sigma_mk_injective (proj α j v) x).trans hv

/-- The sum on an included element. -/
theorem sum_incl (φ : ∀ i, (α i →₀ ZMod 2) →ₗ[ZMod 2] (β i →₀ ZMod 2)) (i : ι)
    (u : α i →₀ ZMod 2) : sum φ (incl α i u) = incl β i (φ i u) := by
  suffices h : sum φ ∘ₗ incl α i = incl β i ∘ₗ φ i from LinearMap.congr_fun h u
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  simp [sum, incl]

/-- The components of a sum of maps. -/
theorem proj_sum (φ : ∀ i, (α i →₀ ZMod 2) →ₗ[ZMod 2] (β i →₀ ZMod 2)) (i : ι)
    (v : (Σ j, α j) →₀ ZMod 2) : proj β i (sum φ v) = φ i (proj α i v) := by
  classical
  set s := v.support.image Sigma.fst
  have hv := eq_sum_incl v s fun p hp => Finset.mem_image_of_mem _ hp
  conv_lhs => rw [hv]
  simp only [map_sum, sum_incl]
  by_cases hi : i ∈ s
  · rw [Finset.sum_eq_single i (fun j _ hji => proj_incl_of_ne hji.symm _)
      (fun h => absurd hi h), proj_incl]
  · have h0 : proj α i v = 0 := Finsupp.ext fun x => by
      rw [proj_apply, Finsupp.zero_apply, ← Finsupp.notMem_support_iff]
      exact fun h => hi (Finset.mem_image_of_mem Sigma.fst h)
    rw [h0, map_zero]
    exact Finset.sum_eq_zero fun j hj => proj_incl_of_ne (fun (h : i = j) => hi (h.symm ▸ hj)) _

end FurtherProofs.DInvariant.FloerAnalysis.LabelledSum

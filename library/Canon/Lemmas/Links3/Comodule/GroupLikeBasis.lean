/-
The comodule of a coalgebra with a finite basis of group-like elements.
-/
import Canon.Comodule.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Comodules with a basis of group-like elements

The functions on a finite set `ι` with values in a field `k` form a coalgebra with a basis of
group-like elements, the elements of `ι`, and a comodule over it.

* `Published3.groupLikeComodule k ι`: this comodule.
* `Published3.groupLikeComodule.point i`: its basis, with `coact (point i) = point i ⊗ i`.
* `Published3.groupLikeComodule.coact_mem_span_point`: each element of the basis spans a
  subcomodule.
-/

open scoped TensorProduct

universe u

namespace Published3

variable (k : Type u) [Field k] (ι : Type) [Finite ι]

/-- The coalgebra with a finite basis of group-like elements, as a comodule over itself. -/
noncomputable def groupLikeComodule : FDComod k (ι →₀ k) where
  carrier := ι →₀ k
  coact := Coalgebra.comul
  coassoc := Coalgebra.coassoc
  counit := Coalgebra.lTensor_counit_comp_comul

namespace groupLikeComodule

variable {ι}

/-- The elements of the basis. -/
noncomputable def point (i : ι) : groupLikeComodule k ι :=
  (Finsupp.single i 1 : ι →₀ k)

/-- The coaction of an element of the basis. -/
theorem coact_point (i : ι) : (groupLikeComodule k ι).coact (point k i) =
    point k i ⊗ₜ[k] (Finsupp.single i 1 : ι →₀ k) :=
  Finsupp.comul_single k ι k i 1

/-- The coaction sends the line of an element of the basis into its tensor product with the
coalgebra. -/
theorem coact_mem_span_point (i : ι) : ∀ w ∈ Submodule.span k {point k i},
    (groupLikeComodule k ι).coact w ∈
      LinearMap.range ((Submodule.span k {point k i}).subtype.rTensor (ι →₀ k)) := by
  intro w hw
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  rw [map_smul, coact_point]
  exact Submodule.smul_mem _ _
    ⟨⟨_, Submodule.mem_span_singleton_self _⟩ ⊗ₜ Finsupp.single i 1, rfl⟩

/-- An element of the basis spans a line. -/
theorem finrank_span_point (i : ι) : Module.finrank k (Submodule.span k {point k i}) = 1 :=
  finrank_span_singleton (Finsupp.single_ne_zero.2 one_ne_zero : Finsupp.single i (1 : k) ≠ 0)

/-- The dimension is the number of elements of the basis. -/
theorem finrank_eq [Fintype ι] : Module.finrank k (groupLikeComodule k ι) = Fintype.card ι :=
  Module.finrank_finsupp_self k

end groupLikeComodule

end Published3

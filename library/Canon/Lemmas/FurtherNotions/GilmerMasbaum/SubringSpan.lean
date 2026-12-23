/-
Bases of a module over a subring of a field are bases of the modules over larger rings.
-/
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.RingTheory.Localization.Module

/-!
# Extension of the scalars from a subring of a field

In a vector space over a field `k`, vectors which are independent over a subring `O` of `k` are
independent over the field of fractions of `O` in `k`.  If vectors `W` are multiples of vectors `U`
among them, over a ring in `k` which contains `O`, then vectors which span the same `O`-module as
`U` span the same module over the larger ring as `W`.

## Main results

* `FurtherNotions.GilmerMasbaum.linearIndependent_closure`.
* `FurtherNotions.GilmerMasbaum.exists_basis_span` and
  `FurtherNotions.GilmerMasbaum.exists_basis_span_closure`.
-/

open Module Set

namespace FurtherNotions.GilmerMasbaum

/-- Vectors which span the same module over a ring as others span over a larger ring a module which
all multiples of the others span, if these are among the multiples. -/
theorem span_range_eq {O R V ι : Type*} [CommRing O] [CommRing R] [Algebra O R] [AddCommGroup V]
    [Module O V] [Module R V] [IsScalarTower O R V] {v : ι → V} {U W : Set V}
    (hU : Submodule.span O (range v) = Submodule.span O U) (hUW : U ⊆ W)
    (hW : ∀ w ∈ W, ∃ r : R, ∃ u ∈ U, r • u = w) :
    Submodule.span R (range v) = Submodule.span R W := by
  refine le_antisymm (Submodule.span_le.2 fun x hx => ?_) (Submodule.span_le.2 fun w hw => ?_)
  · exact Submodule.span_mono hUW (Submodule.span_le_restrictScalars O R U
      (hU ▸ Submodule.subset_span hx))
  · obtain ⟨r, u, hu, rfl⟩ := hW w hw
    exact Submodule.smul_mem _ r (Submodule.span_le_restrictScalars O R (range v)
      (hU ▸ Submodule.subset_span hu))

variable {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V] {O : Subring k} {v : ι → V}

/-- Vectors independent over a subring of a field are independent over its field of fractions. -/
theorem linearIndependent_closure (hv : LinearIndependent O v) :
    LinearIndependent (Subfield.closure (O : Set k)) v := by
  set K := Subfield.closure (O : Set k) with hK
  have hle : O ≤ K.toSubring := fun x hx => Subfield.subset_closure hx
  let : Algebra O K := (Subring.inclusion hle).toAlgebra
  have : IsScalarTower O K V := ⟨fun x y z => mul_smul (x : k) (y : k) z⟩
  have : FaithfulSMul O K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (Subring.inclusion_injective hle)
  have : IsFractionRing O K := .of_field _ _ fun z => by
    obtain ⟨x, hx, y, hy, h⟩ := Subfield.mem_closure_iff.1 z.2
    rw [Subring.closure_eq] at hx hy
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩, Subtype.ext h.symm⟩
  exact (LinearIndependent.iff_fractionRing _ _).1 hv

variable {U W : Set V} (hU : Submodule.span O (range v) = Submodule.span O U) (hUW : U ⊆ W)
include hU hUW

/-- A basis of a module over a subring of a field is a basis over the field of fractions of the span
of multiples of its elements. -/
theorem exists_basis_span_closure (hv : LinearIndependent O v)
    (hW : ∀ w ∈ W, ∃ r ∈ Subfield.closure (O : Set k), ∃ u ∈ U, r • u = w) :
    ∃ b : Basis ι (Subfield.closure (O : Set k)) (Submodule.span (Subfield.closure (O : Set k)) W),
      ∀ i, (b i : V) = v i := by
  have hv := linearIndependent_closure hv
  set K := Subfield.closure (O : Set k) with hK
  have hle : O ≤ K.toSubring := fun x hx => Subfield.subset_closure hx
  let : Algebra O K := (Subring.inclusion hle).toAlgebra
  have : IsScalarTower O K V := ⟨fun x y z => mul_smul (x : k) (y : k) z⟩
  rw [← span_range_eq (R := K) hU hUW fun w hw => by
    obtain ⟨r, hr, u, hu, h⟩ := hW w hw
    exact ⟨⟨r, hr⟩, u, hu, h⟩]
  exact ⟨Basis.span hv, fun i => congrArg Subtype.val (Basis.span_apply _ i)⟩

/-- A basis of a module over a subring of a field is a basis over a larger subring `R` of the span
of multiples of its elements, if it is independent over the field. -/
theorem exists_basis_span (hv : LinearIndependent k v) {R : Subring k} (hOR : O ≤ R)
    (hW : ∀ w ∈ W, ∃ r ∈ R, ∃ u ∈ U, r • u = w) :
    ∃ b : Basis ι R (Submodule.span R W), ∀ i, (b i : V) = v i := by
  let : Algebra O R := (Subring.inclusion hOR).toAlgebra
  have : IsScalarTower O R V := ⟨fun x y z => mul_smul (x : k) (y : k) z⟩
  rw [← span_range_eq (R := R) hU hUW fun w hw => by
    obtain ⟨r, hr, u, hu, h⟩ := hW w hw
    exact ⟨⟨r, hr⟩, u, hu, h⟩]
  exact ⟨Basis.span (hv.restrict_scalars' R), fun i => congrArg Subtype.val (Basis.span_apply _ i)⟩

end FurtherNotions.GilmerMasbaum

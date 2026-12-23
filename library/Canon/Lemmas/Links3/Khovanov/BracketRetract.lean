/-
Deformation retracts of Khovanov complexes.
-/
import Canon.Khovanov.Homology
import Canon.Lemmas.Khovanov.Incidence
import Canon.Lemmas.Links3.Khovanov.ChainRetract

/-!
# Deformation retracts of Khovanov complexes

## Main results

* `Published3.Khovanov.isRetract_of_isCompl`: a subcomplex of a Khovanov complex with an acyclic
  complement is a deformation retract.
-/

namespace Published3.Khovanov

open Diagram KhovanovB

universe u

variable {R : Type u} [CommRing R]

/-- The differential squares to zero. -/
theorem differential_differential {D : PD} (z : EnhancedState D → R) :
    differential R D (differential R D z) = 0 :=
  LinearMap.congr_fun (differential_comp_differential R D.isPlanar) z

/-- The differential raises the height. -/
theorem le_height_differential {D : PD} (n : ℤ) (z : EnhancedState D → R)
    (hz : ∀ S, z S ≠ 0 → n ≤ S.height) (S : EnhancedState D) (hS : differential R D z S ≠ 0) :
    n + 1 ≤ S.height := by
  rw [differential_apply] at hS
  obtain ⟨T, -, hT⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
  have h0 : incidence D T S ≠ 0 := fun h0 => hT (by rw [h0, Int.cast_zero, mul_zero])
  have h1 := (incidence_ne_zero D.isPlanar h0).1
  have h2 := hz T (left_ne_zero_of_mul hT)
  omega

/-- A subcomplex of a Khovanov complex with an acyclic complement is a deformation retract. -/
theorem isRetract_of_isCompl {D : PD} {A : Type*} [AddCommGroup A] [Module R A]
    {δ : Module.End R A} {ι : A →ₗ[R] EnhancedState D → R} (hι : Function.Injective ι)
    (comm : ∀ a, differential R D (ι a) = ι (δ a)) {B : Submodule R (EnhancedState D → R)}
    (hc : IsCompl (LinearMap.range ι) B) (hdB : ∀ z ∈ B, differential R D z ∈ B)
    (hB : ∀ v ∈ B, differential R D v = 0 → ∃ w ∈ B, differential R D w = v) :
    IsRetract δ (differential R D) ι :=
  .of_isCompl EnhancedState.height differential_differential le_height_differential hι comm hc.symm
    hdB hB

end Published3.Khovanov

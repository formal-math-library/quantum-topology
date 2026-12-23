/-
The foams with vanishing parameter are the foams modulo the multiples of the parameter.
-/
import Canon.FoamCategories.Sl2.FoamTwoCategory
import Canon.Lemmas.FoamCategories.Sl2.StateSpace

/-!
# Setting the parameter of `sl_2` foams to zero

Lauda, Queffelec and Rose set the parameter of `sl_2` foams, the sphere with three dots, to zero.
This divides the combinations of foams by the multiples of the parameter.

## Main results

* `FoamCat.Sl2.FoamZero.equal_iff_exists_param_mul`: equality of combinations of foams when the
  parameter is zero.
-/

open PresentedBicategory

namespace FoamCat.Sl2

variable {m : ℕ} {x : Option (Labels m)} {u v : List (Rung m)}

/-- **Setting the parameter to zero**: two combinations of foams are equal when the parameter is `0`
exactly if they differ, up to the relations of foams, by a multiple of the parameter, the sphere
with three dots. -/
theorem FoamZero.equal_iff_exists_param_mul
    {ρ ρ' : cells ℤ Rung.act Gen.reg Gen.dom Gen.cod x u v} :
    FoamZero.Equal x u v ρ ρ' ↔ ∃ σ ∈ cells ℤ Rung.act Gen.reg Gen.dom Gen.cod x u v,
      ρ.1 - ρ'.1 - foamCell x u .param [] * σ ∈
        ideal ℤ Rung.act Gen.reg Gen.dom Gen.cod relations x u v := by
  have e : paramAt x u = foamCell x u .param [] := by
    simpa [paramAt] using whisk_foamCell (x := x) u [] [] .param []
  rw [← e]
  refine ⟨fun h => ?_, fun ⟨σ, hσ, h⟩ => ?_⟩
  · obtain ⟨_, ⟨σ, hσ, rfl⟩, i, hi, hsum⟩ := Submodule.mem_sup.1 (mem_paramMultiples_of_mem_ideal h)
    exact ⟨σ, hσ, by rwa [← hsum, LinearMap.mulLeft_apply, add_sub_cancel_left]⟩
  · have h₀ : foamCell x [] .param [] ∈
        ideal ℤ (Rung.act (m := m)) Gen.reg Gen.dom Gen.cod relationsZero x [] [] :=
      param_mem_zeroIdeal
    have hp : paramAt x u ∈ ideal ℤ Rung.act Gen.reg Gen.dom Gen.cod relationsZero x u u := by
      simpa [paramAt] using whisk_mem_ideal (a := x) u [] h₀
    have h' := add_mem (foamIdeal_le_zeroIdeal h) (mul_mem_ideal_of_mem_cells hp hσ)
    rwa [sub_add_cancel] at h'

end FoamCat.Sl2

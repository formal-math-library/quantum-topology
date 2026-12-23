import Canon.Lemmas.FoundationalLemmas.Isocrystal.CocharacterImage
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.RepresentationTheory.Basic

/-!
# The image of a cocharacter can be torsion

For the root datum of `PGL₂`, of roots `±1` and coroots `±2` in `ℤ`, the fundamental group is
`ℤ / 2`: the image of the minuscule cocharacter is not zero, and twice it is.

## Main results

* `FoundationalLemmas.Isocrystal.cocharacterImage_pglTwo`
-/

noncomputable section

namespace FoundationalLemmas.Isocrystal

/-- Multiplication puts `ℤ` in perfect pairing with itself. -/
theorem isPerfPair_mul : (LinearMap.mul ℤ ℤ).IsPerfPair := by
  constructor <;> refine ⟨fun a b h => ?_, fun φ => ⟨φ 1, LinearMap.ext_ring ?_⟩⟩
  · simpa using LinearMap.congr_fun h 1
  · simp
  · simpa using LinearMap.congr_fun h 1
  · simp

/-- The root datum of `PGL₂`: roots `±1` and coroots `±2`. -/
def pglTwo : RootPairing (Fin 2) ℤ ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  isPerfPair_toLinearMap := isPerfPair_mul
  root := ⟨![1, -1], by decide⟩
  coroot := ⟨![2, -2], by decide⟩
  root_coroot_two i := by fin_cases i <;> rfl
  reflectionPerm _ := Equiv.swap 0 1
  reflectionPerm_root i j := by fin_cases i <;> fin_cases j <;> rfl
  reflectionPerm_coroot i j := by fin_cases i <;> fin_cases j <;> rfl

/-- For `PGL₂` with trivial action the cocharacter `1` has non-zero image, killed by `2`. -/
theorem cocharacterImage_pglTwo :
    pglTwo.cocharacterImage (Representation.trivial ℤ Unit ℤ) 1 ≠ 0 ∧
      pglTwo.cocharacterImage (Representation.trivial ℤ Unit ℤ) 2 = 0 := by
  refine ⟨fun h => ?_, cocharacterImage_coroot pglTwo _ 0⟩
  have hle : Submodule.span ℤ (Set.range pglTwo.coroot) ⊔
      Representation.Coinvariants.ker (Representation.trivial ℤ Unit ℤ) ≤
        Submodule.span ℤ {(2 : ℤ)} := by
    refine sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨i, rfl⟩
      refine Submodule.mem_span_singleton.2 ⟨![1, -1] i, ?_⟩
      fin_cases i <;> rfl
    · rintro _ ⟨⟨γ, v⟩, rfl⟩
      simp
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1
    (hle ((Submodule.Quotient.mk_eq_zero _).1 h))
  simp only [smul_eq_mul] at ha
  omega

end FoundationalLemmas.Isocrystal

end

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Semisimple.NestedCells

/-!
# Extensions of the delta module by intersection cohomology outside the cone

A dominant cocharacter below `0` in the dominance order is `0`.  So a dominant `v` that is no sum
of positive coroots is not comparable with `0`, and extensions of `IC_0` by `IC_v` split, at a
level and in the Satake category.

## Main results

* `LanglandsSatake.not_dominanceLE_zero_of_not_mem`: incomparability with zero.
* `LanglandsSatake.exists_retraction_zero_of_not_mem_cone`: extensions at a level.
* `LanglandsSatake.exists_retraction_systems_zero_of_not_mem_cone`: extensions in the category.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedGeometry ClassicalLanglands
  LanglandsStatement

namespace LanglandsSatake

attribute [local instance] MatrixRealisation.smooth_latticeAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- A dominant cocharacter pairs non-negatively with the sum of the positive roots. -/
theorem twoRho_nonneg_of_isDominant {v : X →+ ℤ} (hv : P.IsDominant v) : 0 ≤ v P.twoRho :=
  finsum_mem_induction (fun x => 0 ≤ v x) (map_zero v).ge
    (fun x y hx hy => (map_add v x y).symm ▸ add_nonneg hx hy) hv

include hG

/-- Zero is dominant and below a dominant cocharacter only if that is a sum of positive coroots;
the other comparison happens only for zero. -/
theorem not_dominanceLE_zero_of_not_mem {v : X →+ ℤ} (hv : P.IsDominant v)
    (hvc : v ∉ AddSubmonoid.closure P.positiveCoroots) :
    ¬ P.DominanceLE v 0 ∧ ¬ P.DominanceLE 0 v := by
  refine ⟨fun h => hvc ?_, fun h => hvc ?_⟩
  · have hneg : (0 : X →+ ℤ) - v ∈ AddSubmonoid.closure P.positiveCoroots := h
    obtain ⟨n, hn, hn0⟩ := P.exists_twoRho_eq_two_mul hG hneg
    have hv0 := twoRho_nonneg_of_isDominant P hv
    rw [AddMonoidHom.sub_apply, AddMonoidHom.zero_apply] at hn
    rw [show v = 0 by simpa using hn0 (by omega)]
    exact zero_mem _
  · simpa [HopfAlgebra.BorelTorus.DominanceLE] using h

/-- **Extensions at a level of `IC_0` by `IC_v` split for `v` outside the cone of coroots.** -/
theorem exists_retraction_zero_of_not_mem_cone {N : ℕ} {v : X →+ ℤ} (hv : P.IsDominant v)
    (hvc : v ∉ AddSubmonoid.closure P.positiveCoroots)
    {A M B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    {i : A ⟶ M} {q : M ⟶ B} {w : i ≫ q = 0} (hS : (ShortComplex.mk i q w).ShortExact)
    (hM : isQuasicoherentDModule (ρ.latticeAmbient N k) M)
    (hA : ρ.IsIntersectionCohomology P N v A) (hB : ρ.IsIntersectionCohomology P N 0 B) :
    ∃ r : M ⟶ A, i ≫ r = 𝟙 A :=
  have h := not_dominanceLE_zero_of_not_mem hG P hv hvc
  exists_retraction_of_not_comparable hG P ρ hv (fun _ _ => le_rfl) h.1 h.2 hS hM hA hB

/-- **Extensions in the category of `IC_0` by `IC_v` split for `v` outside the cone.** -/
theorem exists_retraction_systems_zero_of_not_mem_cone
    {A E B : ρ.SatakeCategory P} {i : A ⟶ E} {q : E ⟶ B} {w : i ≫ q = 0}
    (hS : (ShortComplex.mk i q w).ShortExact)
    {v : X →+ ℤ} (hv : P.IsDominant v) (hvc : v ∉ AddSubmonoid.closure P.positiveCoroots)
    (hA : ρ.IsIntersectionCohomologySystem P v A)
    (hB : ρ.IsIntersectionCohomologySystem P 0 B) :
    ∃ r : E ⟶ A, i ≫ r = 𝟙 A :=
  have h := not_dominanceLE_zero_of_not_mem hG P hv hvc
  exists_retraction_systems_of_not_comparable hG P ρ hS hv (fun _ _ => le_rfl) h.1 h.2 hA hB

end LanglandsSatake

end

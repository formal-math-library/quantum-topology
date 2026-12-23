/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.LevelGrading
import Canon.Lemmas.LanglandsSatake.Fibre.WeightFamily
import Canon.Lemmas.LanglandsSatake.Fibre.WeightGermRestrictions

/-!
# The levels of two classes of weights

Where the cohomology of an object lives in degrees of one parity so does that of each of its
members, and two classes of weights `i` and `j` come at all late levels from elements whose tensor
product is of weight `i + j` among those of two levels.

## Main results

* `LanglandsSatake.even_sub_of_part_ne_bot`
* `LanglandsSatake.exists_levels_mem_aboveWeights`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation
open scoped TensorProduct DirectSum

namespace LanglandsSatake

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {P : HopfAlgebra.BorelTorus k H X}
  (ρ : MatrixRealisation k H)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))

include hγ in
/-- **Parity passes to the members**: the degrees of the classes of a member are among those of
cohomology. -/
theorem even_sub_of_part_ne_bot (A : ρ.SatakeCategory P) {r : ℤ}
    (hr : ∀ e, (ρ.cohomologyGrading P γ).part A e ≠ ⊥ → Even (e - r)) {N : ℕ}
    (hN : StableSystem.start ((ρ.IsSatakeSystem P).ι.obj A) ≤ N) {e : ℤ}
    (he : (totalPointPushforwardGrading (ρ.latticeAmbient N k)).part
      (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) N) e ≠ ⊥) : Even (e - r) := by
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot he
  refine hr e fun h0 => hz0 ((bijective_cohomologyLevel P ρ γ hγ A hN).1 ?_)
  rw [map_zero, ← Submodule.mem_bot k, ← h0]
  exact cohomologyLevel_mem_cohomologyGrading ρ γ A hN e hz

variable [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)

include hG hγ in
/-- **Two classes of weights at late levels**: classes of weights `i` and `j` come from elements of
all late levels whose tensor product is of weight `i + j`. -/
theorem exists_levels_mem_aboveWeights (A B : ρ.SatakeCategory P) {i j : X →+ ℤ}
    {x : (ρ.cohomology P γ).obj A} (hx : x ∈ ρ.closureWeightPart P γ A i)
    {y : (ρ.cohomology P γ).obj B} (hy : y ∈ ρ.closureWeightPart P γ B j) :
    ∃ n₀, ∀ a c, n₀ ≤ a → n₀ ≤ c →
      ∀ (ha : StableSystem.start ((ρ.IsSatakeSystem P).ι.obj A) ≤ a)
        (hc : StableSystem.start ((ρ.IsSatakeSystem P).ι.obj B) ≤ c),
        ∃ x₀ y₀, cohomologyLevel γ A ha x₀ = x ∧ cohomologyLevel γ B hc y₀ = y ∧
          x₀ ⊗ₜ[k] y₀ ∈ aboveWeights P (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) a)
            (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj B) c) (i + j) := by
  obtain ⟨a₀, hA⟩ := exists_mem_closureWeightsTotal_of_mem_closureWeightPart hG P ρ γ hγ A hx
  obtain ⟨c₀, hB⟩ := exists_mem_closureWeightsTotal_of_mem_closureWeightPart hG P ρ γ hγ B hy
  refine ⟨max a₀ c₀, fun a c h₁ h₂ ha hc => ?_⟩
  obtain ⟨x₀, hx₀, hxl⟩ := hA a ((le_max_left _ _).trans h₁) ha
  obtain ⟨y₀, hy₀, hyl⟩ := hB c ((le_max_right _ _).trans h₂) hc
  exact ⟨x₀, y₀, hxl, hyl, Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem j
    (Submodule.mem_iSup_of_mem (Or.inl rfl) (Submodule.apply_mem_map₂ _ hx₀ hy₀)))⟩

end LanglandsSatake

end

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.Cone
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Topology.ContinuousMap.CocompactMap

/-!
# The suspension as loops

The functions vanishing at infinity on the line are the paths on the unit interval that vanish
at both ends, by the sigmoid function, and reversing the line reverses the paths.

## Main results

* `KTheory.AlgAction.loopPath`: the path of a function on the line.
* `KTheory.AlgAction.exists_loopPath_eq`: paths vanishing at both ends come from the line.
-/

open scoped ZeroAtInfty Topology
open ZeroAtInftyContinuousMap

namespace KTheory.AlgAction

variable {G : Type*} [Group G] [TopologicalSpace G] {A B : Type*}
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  {α : AlgAction G A}

/-- The sigmoid function is an open embedding of the line in the unit interval. -/
theorem isOpenEmbedding_sigmoid : Topology.IsOpenEmbedding unitInterval.sigmoid :=
  ⟨Topology.isEmbedding_sigmoid, by rw [unitInterval.range_sigmoid]; exact isOpen_Ioo⟩

/-- The start of the interval is no value of the sigmoid function. -/
theorem zero_notMem_range_sigmoid : (0 : unitInterval) ∉ Set.range unitInterval.sigmoid := by
  rw [unitInterval.range_sigmoid]
  exact fun h => lt_irrefl _ h.1

/-- The end of the interval is no value of the sigmoid function. -/
theorem one_notMem_range_sigmoid : (1 : unitInterval) ∉ Set.range unitInterval.sigmoid := by
  rw [unitInterval.range_sigmoid]
  exact fun h => lt_irrefl _ h.2

/-- The path of a function vanishing at infinity on the line. -/
noncomputable def loopPath : C₀(ℝ, A) →ₙₐ[ℂ] C₀(unitInterval, A) :=
  extendByZero isOpenEmbedding_sigmoid

/-- The line reversed, on the functions vanishing at infinity. -/
noncomputable def reverseLine : C₀(ℝ, A) →ₙₐ[ℂ] C₀(ℝ, A) :=
  compNonUnitalAlgHom (R := ℂ) (Homeomorph.neg ℝ).toCocompactMap

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The values of a function on the reversed line. -/
@[simp]
theorem reverseLine_apply (φ : C₀(ℝ, A)) (x : ℝ) : reverseLine φ x = φ (-x) := rfl

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- Reversing twice is the identity. -/
@[simp]
theorem reverseLine_reverseLine (φ : C₀(ℝ, A)) : reverseLine (reverseLine φ) = φ := by
  ext x
  simp

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The reversal commutes with the actions by values. -/
theorem isEquivariant_reverseLine :
    (α.zeroAtInfty ℝ).IsEquivariant (α.zeroAtInfty ℝ) reverseLine := fun _ _ => by
  ext x
  simp [AlgAction.zeroAtInfty]

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The path of a function commutes with the actions by values. -/
theorem isEquivariant_loopPath :
    (α.zeroAtInfty ℝ).IsEquivariant (α.zeroAtInfty unitInterval) loopPath :=
  isEquivariant_extendByZero _

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The path of a function starts at zero. -/
@[simp]
theorem loopPath_zero (φ : C₀(ℝ, A)) : loopPath φ 0 = 0 :=
  extendByZero_eq_zero _ φ zero_notMem_range_sigmoid

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The path of a function ends at zero. -/
@[simp]
theorem loopPath_one (φ : C₀(ℝ, A)) : loopPath φ 1 = 0 :=
  extendByZero_eq_zero _ φ one_notMem_range_sigmoid

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The path on the image of the line. -/
@[simp]
theorem loopPath_sigmoid (φ : C₀(ℝ, A)) (x : ℝ) : loopPath φ (unitInterval.sigmoid x) = φ x :=
  extendByZero_apply _ φ x

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The path of the function on the reversed line is the reversed path. -/
theorem loopPath_reverseLine (φ : C₀(ℝ, A)) (s : unitInterval) :
    loopPath (reverseLine φ) s = loopPath φ (unitInterval.symm s) := by
  by_cases hs : s ∈ Set.range unitInterval.sigmoid
  · obtain ⟨x, rfl⟩ := hs
    rw [loopPath_sigmoid, reverseLine_apply, ← unitInterval.sigmoid_neg, loopPath_sigmoid]
  · have h : unitInterval.symm s ∉ Set.range unitInterval.sigmoid := by
      rintro ⟨x, hx⟩
      exact hs ⟨-x, by rw [unitInterval.sigmoid_neg, hx, unitInterval.symm_symm]⟩
    rw [loopPath, extendByZero_eq_zero _ _ hs, extendByZero_eq_zero _ _ h]

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] in
/-- The path of the image of a function is the image of the path. -/
theorem loopPath_mapValues (f : A →ₙₐ[ℂ] B) (hf : Continuous f) (φ : C₀(ℝ, A))
    (s : unitInterval) : loopPath (mapValues ℝ f hf φ) s = f (loopPath φ s) := by
  by_cases hs : s ∈ Set.range unitInterval.sigmoid
  · obtain ⟨x, rfl⟩ := hs
    simp
  · rw [loopPath, loopPath, extendByZero_eq_zero _ _ hs, extendByZero_eq_zero _ _ hs, map_zero]

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- A path that vanishes at both ends is the path of a function on the line. -/
theorem exists_loopPath_eq {f : C₀(unitInterval, A)} (h₀ : f 0 = 0) (h₁ : f 1 = 0) :
    ∃ φ, loopPath φ = f := by
  refine exists_extendByZero_eq _ fun s hs => ?_
  rw [unitInterval.range_sigmoid, Set.mem_Ioo, not_and_or, not_lt, not_lt] at hs
  rcases hs with h | h
  · rwa [le_antisymm h unitInterval.nonneg']
  · rwa [le_antisymm unitInterval.le_one' h]

end KTheory.AlgAction

/-
Spaces of forms over bifolds, and over orbifolds with ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsLinear

/-!
# Spaces of forms over bifolds

## Main definitions

* `FurtherProofs.Orbifold.Official.oneForms`, `FurtherProofs.Orbifold.Official.selfDualPairs`:
  the spaces of one-forms and of pairs of a section and a self-dual two-form.
* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.readMap`,
  `FurtherProofs.Orbifold.Official.BifoldEnds.Model.readValueMap`: forms over the orbifold with
  ends, as linear maps.
-/

open scoped Manifold ContDiff
open InstantonWeb
open FarTopology.Excision (selfDual)
open GaugeAnalysis (isOneForm_add isOneForm_smul isOneForm_zero)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {R : Set W}
  {A : BifoldAtlas 4 I W R}

/-- The space of one-forms. -/
def oneForms (P : BifoldBundle A) : Submodule ℝ (FrameOneForm A) where
  carrier := {u | P.IsOneForm u}
  add_mem' := isOneForm_add
  zero_mem' := isOneForm_zero
  smul_mem' c _ := isOneForm_smul c

set_option maxSynthPendingDepth 3 in
/-- The space of pairs of a section and a self-dual two-form. -/
def selfDualPairs (g : BifoldMetric A) (P : BifoldBundle A) :
    Submodule ℝ (FrameZeroForm A × FrameTwoForm A) where
  carrier := {v | P.IsZeroForm v.1 ∧ P.IsTwoForm v.2 ∧
    ∀ i, ∀ z ∈ A.domain i, ∀ μ ν, selfDual g v.2 i z μ ν = v.2 i z μ ν}
  add_mem' {v w} hv hw := by
    have h (i z μ ν) := selfDual_add_smul g v.2 w.2 1 i z μ ν
    have h₁ := isZeroForm_add_smul hv.1 hw.1 1
    have h₂ := isTwoForm_add_smul hv.2.1 hw.2.1 1
    simp only [one_smul] at h h₁ h₂
    exact ⟨h₁, h₂, fun i z hz μ ν => (h i z μ ν).trans
      (congrArg₂ (· + ·) (hv.2.2 i z hz μ ν) (hw.2.2 i z hz μ ν))⟩
  zero_mem' := ⟨⟨fun _ => contDiffOn_const, fun _ _ _ => rfl, fun _ _ => by simp,
    fun _ _ _ _ _ _ _ _ => by simp⟩, ⟨fun _ _ _ => contDiffOn_const, fun _ _ _ => rfl,
      fun _ _ _ _ => by simp, fun _ _ _ _ => by simp, fun _ _ _ _ _ _ _ _ _ _ => by simp⟩,
        fun _ _ _ _ _ => by simp [selfDual]⟩
  smul_mem' c v hv := by
    have h (i z μ ν) := selfDual_add_smul g v.2 v.2 (c - 1) i z μ ν
    have h₁ := isZeroForm_add_smul hv.1 hv.1 (c - 1)
    have h₂ := isTwoForm_add_smul hv.2.1 hv.2.1 (c - 1)
    rw [show v.1 + (c - 1) • v.1 = c • v.1 by module] at h₁
    rw [show v.2 + (c - 1) • v.2 = c • v.2 by module] at h₂ h
    refine ⟨h₁, h₂, fun i z hz μ ν => (h i z μ ν).trans ?_⟩
    rw [hv.2.2 i z hz]
    show _ = c • v.2 i z μ ν
    module

namespace BifoldEnds.Model

variable {κ : Type*} {g : BifoldMetric A} {P : BifoldBundle A} {N : κ → BifoldSlice} {ε ρ : κ → ℝ}
  [LindelofSpace W] [T2Space W] {D : BifoldEnds g P N ε ρ}
  {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)}
  {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ} (m : D.Model ho hA S δ)

/-- One-forms over the orbifold, as a linear map. -/
def readMap : FrameOneForm A →ₗ[ℝ] Bifold A → FormSpace where
  toFun := m.read
  map_add' b b' := by simpa using m.read_add_smul b b' 1
  map_smul' c b := funext fun x => by simp [read, toForm_smul]

/-- Sections and two-forms over the orbifold, as a linear map. -/
def readValueMap : FrameZeroForm A × FrameTwoForm A →ₗ[ℝ] Bifold A → FormSpace where
  toFun := m.readValue
  map_add' := m.readValue_add
  map_smul' := m.readValue_smul

end BifoldEnds.Model

end FurtherProofs.Orbifold.Official

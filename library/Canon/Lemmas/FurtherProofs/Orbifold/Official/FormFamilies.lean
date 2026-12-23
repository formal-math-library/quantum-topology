/-
Families of forms over bifolds with ends, with their components.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndTranslates
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FamilyNorms
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FormSpaces
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ValueComponents

/-!
# Families of forms over bifolds with ends

The one-forms and the pairs of a section and a self-dual two-form over a bifold of dimension four
with cylindrical ends are families of sections over the orbifold with its ends, with their
components in the charts.  The values at a point only depend on the components there.

## Main results

* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.isFamily_read`,
  `FurtherProofs.Orbifold.Official.BifoldEnds.Model.isFamily_readValue`: **the families.**
* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.exists_read_eq_zero`,
  `FurtherProofs.Orbifold.Official.BifoldEnds.Model.exists_readValue_eq_zero`: the values at a
  point.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonWeb
open FarTopology.Excision.ParallelFrame (spinCLM)
open FurtherProofs.InstantonKnot.Official (formValue formValue_apply)
open FurtherProofs.Orbifold.OrbifoldSpace
open FurtherProofs.PropertyP (rotated)

noncomputable section

namespace FurtherProofs.Orbifold.Official

namespace BifoldEnds.Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {R : Set W}
  {A : BifoldAtlas 4 I W R} {κ : Type*} {g : BifoldMetric A} {P : BifoldBundle A}
  {N : κ → BifoldSlice} {ε ρ : κ → ℝ} [LindelofSpace W] [T2Space W] {D : BifoldEnds g P N ε ρ}
  {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)}
  {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ} (m : D.Model ho hA S δ)

/-- **One-forms** with their components. -/
theorem isFamily_read (hδ : 0 ≤ δ) :
    m.IsFamily m.bundle.forms (fun u : oneForms P => m.read u) fun i u => u.1 i where
  isSmooth u := (m.isConnection_read u.2).1
  isReadAt hz := m.isReadAt_read hz
  exists_translate e r u hr := by
    obtain ⟨b, hb, h⟩ := m.exists_read_translate hδ e hr u.2
    exact ⟨⟨b, hb⟩, h⟩

/-- **Sections and self-dual two-forms** with their components. -/
theorem isFamily_readValue (hδ : 0 ≤ δ) :
    m.IsFamily m.bundle.values (fun v : selfDualPairs g P => m.readValue v)
      fun i v z => (v.1.1 i z, v.1.2 i z) where
  isSmooth v := m.isSmooth_readValue v
  isReadAt hz := m.isReadAt_readValue hz
  exists_translate e r v hr := by
    obtain ⟨w, h1, h2⟩ := m.exists_readValue_translate hδ e hr v
    exact ⟨w, fun i x hx t ht => Prod.ext (h1 i x hx t ht).1 (h1 i x hx t ht).2, h2⟩

/-- The value of a one-form at a point only depends on the components there. -/
theorem exists_read_eq_zero (x : Bifold A) : ∃ i z, A.chart i z = x ∧
    ∀ u : FrameOneForm A, u i z = 0 → m.read u x = 0 := by
  let y : Over A := lift x
  refine ⟨y.index, y.coord, (chart_coord y).trans (proj_lift x), fun u h => ?_⟩
  have h1 (v : TangentSpace 𝓘(ℝ, Coord 4) y) : formValue (overForm u) y.index y v = 0 :=
    (formValue_apply (overForm u) y.index y v).trans <| Finset.sum_eq_zero fun μ _ =>
      (congrArg (_ • ·) ((congrArg (fun z => u y.index z μ) (inv_index y)).trans
        (congrFun h μ))).trans (smul_zero (M := ℝ) (A := End3) _)
  have h2 : toForm g hA u x = 0 := PiLp.ext fun j => (toForm_over g hA (overForm u) y j).trans
    ((congrArg spinCLM (h1 _)).trans (map_zero _))
  exact (congrArg _ h2).trans (map_zero _)

/-- The values of a section and a two-form at a point only depend on the components there. -/
theorem exists_readValue_eq_zero (x : Bifold A) : ∃ i z, A.chart i z = x ∧
    ∀ v : FrameZeroForm A × FrameTwoForm A, v.1 i z = 0 → v.2 i z = 0 → m.readValue v x = 0 := by
  let y : Over A := lift x
  refine ⟨y.index, y.coord, (chart_coord y).trans (proj_lift x), fun v h h' => ?_⟩
  refine PiLp.ext (Fin.cases ?_ fun a => ?_)
  · have h1 : toSection v.1 x = 0 := (congrArg spinCLM h).trans (map_zero _)
    rw [m.readValue_apply_zero, h1, map_zero, neg_zero]
    rfl
  · have h1 (j k : Fin 4) : toTwoForm g hA v.2 j k x = 0 := by
      rw [toTwoForm_eq]
      refine (congrArg (fun β => spinCLM (rotated _ β j k)) h').trans ?_
      simp [rotated]
    rw [m.readValue_apply_succ]
    simp [h1, PropertyP.selfDual]

end BifoldEnds.Model

end FurtherProofs.Orbifold.Official

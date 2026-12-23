/-
Identifications of orbifolds carry functions and forms with their connections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ParallelIdentification
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderForms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderValues
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FormAlgebra
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FormsParallel
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationForms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationProd
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationValues
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Trivial

/-!
# Identifications of orbifolds and functions and forms

An identification of Riemannian orbifolds carries functions and one-forms, or functions and
self-dual two-forms, together with their connections.  On a cylinder functions and self-dual
two-forms are functions and one-forms of the slice.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsLift.of_isParallel`: parallel isometries of the fibres
  carry identified bundles to identified bundles.
* `FurtherProofs.Orbifold.MetricFrame.IsIdentification.formAlgebra_isIdentification`,
  `FurtherProofs.Orbifold.MetricFrame.IsIdentification.selfDualAlgebra_isIdentification`
* `FurtherProofs.Orbifold.MetricFrame.isIdentification_selfDualAlgebra_cylinder`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter
open Quaternion (linearIsometryEquivTuple)

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open InstantonKnot (consForm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {j : OpenPartialHomeomorph X' X}

namespace MetricBundle

variable {n : ℕ} {T : MetricFrame I X n} {T' : MetricFrame I' X' n} {x : X'}
  {e : OpenPartialHomeomorph (Cover I' X') (Cover I X)}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {F' : MetricBundle T' V} {F : MetricBundle T V} {G' : MetricBundle T' W} {G : MetricBundle T W}
  {L : V ≃ₗᵢ[ℝ] W}

/-- **Parallel isometries and identifications.** -/
theorem IsLift.of_isParallel (h : F'.IsLift F j x e)
    (hL' : IsParallel F' G' L.toLinearEquiv.toLinearMap)
    (hL : IsParallel F G L.toLinearEquiv.toLinearMap) : G'.IsLift G j x e where
  toFrameLift := h.toFrameLift
  isIdentification := h.isIdentification.of_isParallel hL' hL
  exists_transition_index := by
    obtain ⟨A, hA, hA'⟩ := h.exists_transition_index
    let Φ := L.toContinuousLinearEquiv.arrowCongr L.toContinuousLinearEquiv
    refine ⟨fun y => Φ (A y), hA.mono fun y hy => Φ.contDiff.contMDiff.contMDiffAt.comp y hy, ?_⟩
    filter_upwards [hA', mem_nhdsWithin_of_mem_nhds (h.tendsto_lift.eventually
      ((T.cover.isOpen_source _).mem_nhds (T.cover.mem_source_index _))),
      mem_nhdsWithin_of_mem_nhds ((T'.cover.isOpen_source _).mem_nhds
        (T'.cover.mem_source_index _))] with y hy h1 h2
    rw [InstantonKnot.MetricBundle.transition_of_isParallel hL' hL h1 h2, hy]

/-- Parallel maps of bundles over the slice are parallel over the cylinder. -/
theorem isParallel_cylinder {G : MetricBundle T W} {L : V →ₗ[ℝ] W} (hL : IsParallel F G L) :
    IsParallel F.cylinder G.cylinder L where
  turn hk p := hL.turn hk p
  form {k y} hk i p := by
    refine Fin.cases ?_ (fun i => hL.form hk i p) i
    exact (map_zero L).symm

end MetricBundle

namespace MetricFrame

theorem isParallel_formAlgebra (T : MetricFrame I X 3) :
    IsParallel ((MetricBundle.trivial T ℝ).prod (MetricBundle.trivial T ℝ).forms)
      T.formAlgebra.toMetricBundle
      ((consForm 3 ℝ).trans linearIsometryEquivTuple.symm).toLinearEquiv.toLinearMap :=
  InstantonKnot.MetricBundle.isParallel_mapFibre _ _

theorem isParallel_selfDualAlgebra (T : MetricFrame I X 4) :
    IsParallel (MetricBundle.trivial T ℝ).values T.selfDualAlgebra.toMetricBundle
      linearIsometryEquivTuple.symm.toLinearEquiv.toLinearMap :=
  InstantonKnot.MetricBundle.isParallel_mapFibre _ _

/-- Where frames are carried to frames, so are functions and one-forms with their connection. -/
theorem IsIdentification.formAlgebra_isIdentification
    {T : MetricFrame I X 3} {T' : MetricFrame I' X' 3} (h : T'.IsIdentification T j) :
    T'.formAlgebra.toMetricBundle.IsIdentification T.formAlgebra.toMetricBundle j := fun x hx =>
  (h.trivial (V := ℝ) x hx).imp fun _ he =>
    (he.prod he.forms).of_isParallel T'.isParallel_formAlgebra T.isParallel_formAlgebra

/-- Where frames are carried to frames, so are functions and self-dual two-forms with their
connection. -/
theorem IsIdentification.selfDualAlgebra_isIdentification
    {T : MetricFrame I X 4} {T' : MetricFrame I' X' 4} (h : T'.IsIdentification T j) :
    T'.selfDualAlgebra.toMetricBundle.IsIdentification T.selfDualAlgebra.toMetricBundle j :=
  fun x hx => (h.trivial (V := ℝ) x hx).imp fun _ he =>
    he.values.of_isParallel T'.isParallel_selfDualAlgebra T.isParallel_selfDualAlgebra

/-- **On a cylinder the functions and self-dual two-forms** are the functions and one-forms of the
slice, with the same connection. -/
theorem isIdentification_selfDualAlgebra_cylinder [I.Boundaryless] (T : MetricFrame I X 3) :
    T.formAlgebra.cylinder.toMetricBundle.IsIdentification T.cylinder.selfDualAlgebra.toMetricBundle
      (.refl (ℝ × X)) := fun x hx => by
  have h1 : IsParallel ((MetricBundle.trivial T ℝ).prod (MetricBundle.trivial T ℝ).forms).cylinder
      (MetricBundle.trivial T.cylinder ℝ).values (consForm 3 ℝ).toLinearEquiv.toLinearMap := by
    rw [← MetricBundle.cylinder_trivial, MetricBundle.cylinder_values]
    exact MetricBundle.isParallel_consForm _
  exact ((MetricBundle.isIdentification_refl _) x hx).imp fun _ he =>
    he.of_isParallel (MetricBundle.isParallel_cylinder T.isParallel_formAlgebra)
      (IsParallel.comp T.cylinder.isParallel_selfDualAlgebra h1)

end MetricFrame

end FurtherProofs.Orbifold

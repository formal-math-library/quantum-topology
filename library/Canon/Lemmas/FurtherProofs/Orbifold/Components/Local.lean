/-
Perturbations which do not mix the components of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Term
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceTransform
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationCurvature

/-!
# Local perturbations

A perturbation of the Chern-Simons function is local if its gradient over a closed and open part of
the orbifold depends on the connection over this part only.  Then the critical connections restrict
to critical connections over the part.

## Main definition

* `FurtherProofs.Orbifold.SliceTerm.IsLocal`: local perturbations.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.IsLocal.eqOn_deriv`: the derivative of the gradient.
* `FurtherProofs.Orbifold.MetricBundle.IsClopenPart.isCritical_comp`: critical connections.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]
  {T : MetricFrame I X 3} {F : QuaternionBundle T} {S : SliceTerm F}

/-- The perturbation does not mix the components: over a closed and open set its gradient depends
on the connection over this set only. -/
def SliceTerm.IsLocal (S : SliceTerm F) : Prop :=
  ∀ ⦃C : Set X⦄, IsClopen C → ∀ ⦃A B⦄, F.IsConnection A → F.IsConnection B → EqOn A B C →
    EqOn (S.toFun A) (S.toFun B) C

/-- The derivative of the gradient of a local perturbation. -/
theorem SliceTerm.IsLocal.eqOn_deriv [I.Boundaryless] (hS : S.IsLocal) {C : Set X} (hC : IsClopen C)
    {A B a b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F.IsConnection A) (hB : F.IsConnection B)
    (ha : F.IsConnection a) (hb : F.IsConnection b) (h : EqOn A B C) (h' : EqOn a b C) :
    EqOn (S.deriv A a) (S.deriv B b) C := fun x hx => by
  refine (S.hasDerivAt_line hA ha x).unique
    ((S.hasDerivAt_line hB hb x).congr_of_eventuallyEq (.of_forall fun s => ?_))
  refine hS hC ((hA.line ha).isConnection s) ((hB.line hb).isConnection s) (fun y hy => ?_) hx
  simp only [Pi.add_apply, Pi.smul_apply, h hy, h' hy]

namespace MetricBundle.IsClopenPart

section Range

variable {n : ℕ} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {j : OpenPartialHomeomorph X' X}
  {T : MetricFrame I X n} {T' : MetricFrame I' X' n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {F : MetricBundle T V} {G : MetricBundle T' V} (h : F.IsClopenPart G j)
include h

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X] in
theorem isClopen_range : IsClopen (range j) :=
  ⟨h.range_eq ▸ h.isClosed_target, h.isOpenEmbedding.isOpen_range⟩

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X] in
/-- The extension of a restriction. -/
theorem eqOn_extend_comp {W : Type*} [Zero W] (f : X → W) :
    EqOn (Function.extend j (f ∘ j) 0) f (range j) := by
  rintro _ ⟨y, rfl⟩
  exact h.injective.extend_apply _ _ y

end Range

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {j : OpenPartialHomeomorph X' X}
  [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace X'] [BorelSpace X'] [I.Boundaryless]
  [I'.Boundaryless] {T' : MetricFrame I' X' 3} {G : QuaternionBundle T'}
  (h : F.toMetricBundle.IsClopenPart G.toMetricBundle j) (hS : S.IsLocal)
  {A a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
include hS

/-- The gradient over the part. -/
theorem restrictTerm_toFun (hA : F.IsConnection A) :
    (h.restrictTerm S).toFun (A ∘ j) = S.toFun A ∘ j := funext fun y =>
  hS h.isClopen_range (h.isConnection_extend (h.isConnection_comp hA)) hA (h.eqOn_extend_comp A)
    ⟨y, rfl⟩

/-- The derivative of the gradient over the part. -/
theorem restrictTerm_deriv (hA : F.IsConnection A) (ha : F.IsConnection a) :
    (h.restrictTerm S).deriv (A ∘ j) (a ∘ j) = S.deriv A a ∘ j := funext fun y =>
  hS.eqOn_deriv h.isClopen_range (h.isConnection_extend (h.isConnection_comp hA)) hA
    (h.isConnection_extend (h.isConnection_comp ha)) ha (h.eqOn_extend_comp A)
    (h.eqOn_extend_comp a) ⟨y, rfl⟩

/-- The equation of critical connections over the part. -/
theorem isCritical_comp_iff (hA : F.IsConnection A) : (h.restrictTerm S).IsCritical (A ∘ j) ↔
    ∀ i y, F.curvature A (i + 1) (i + 2) (j y) + S.toFun A (j y) i = 0 := by
  refine (and_iff_right (h.isConnection_comp hA)).trans (forall₂_congr fun i y => ?_)
  rw [h.restrictTerm_toFun hS hA, QuaternionBundle.curvature_comp h.isIdentification
    (h.mem_source y) (hA.1.isDiffAt _)]
  rfl

/-- **Critical connections** restrict to critical connections over the part. -/
theorem isCritical_comp (hA : S.IsCritical A) : (h.restrictTerm S).IsCritical (A ∘ j) :=
  (h.isCritical_comp_iff hS hA.1).2 fun i y => hA.2 i (j y)

end MetricBundle.IsClopenPart

end FurtherProofs.Orbifold

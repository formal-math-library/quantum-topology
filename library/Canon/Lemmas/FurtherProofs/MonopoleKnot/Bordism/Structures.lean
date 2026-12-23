/-
Spin-c structures on four-manifolds with data of monopole Floer homology at the ends.
-/
import Canon.Lemmas.FurtherProofs.AdmissibleFloer.Matrices
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Regauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Stretch
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.Datum

/-!
# Bordisms with spin-c structures

The data of monopole Floer homology of a framed three-manifold are a spin-c structure, given by a
vector field, and a regular perturbation.  The chains of a family of data are combinations of the
families of classes of critical points, with the differential of the tensor product.

A spin-c structure on a bordism is given together with such data at the ends, whose spin-c
structures are isomorphic to its restrictions.

## Main definitions

* `FurtherProofs.MonopoleKnot.FramedSlice.FloerData`: the data.
* `FurtherProofs.MonopoleKnot.Chains N`, `FurtherProofs.MonopoleKnot.boundary N`: the complex of
  a family of data.
* `FurtherProofs.MonopoleKnot.SpincStructure T`: spin-c structures for the metric `T`.
* `FurtherProofs.MonopoleKnot.SpincBundle.AgreesAlong`: one spin-c structure for two metrics.
* `FurtherProofs.MonopoleKnot.SpincBundle.HasField S c v`: the spin-c structure of a vector field.
* `FurtherProofs.MonopoleKnot.Bordism.Structure X N N'`: spin-c structures on `X` with the data
  `N i` and `N' i` at the ends.
* `FurtherProofs.MonopoleKnot.Bordism.Structure.IsComposedOf`: a structure restricts to given ones
  on two parts.
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer
open FurtherProofs.AdmissibleFloer (familyCount mapOfMatrix)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

namespace FramedSlice

/-- A spin-c structure of a framed slice, given by a vector field, and a perturbation. -/
structure Datum (Y : FramedSlice) where
  /-- The vector field. -/
  field : (y : Y.Slice) → TangentSpace (𝓡 3) y
  contMDiff_field : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    fun y => (⟨y, field y⟩ : TangentBundle (𝓡 3) Y.Slice)
  field_ne_zero (y : Y.Slice) : field y ≠ 0
  /-- The perturbation of the gradient. -/
  perturbation : MonopoleFloer.Field Y.Slice → MonopoleFloer.Field Y.Slice
  isTame : letI : MeasurableSpace Y.Slice := borel Y.Slice
    haveI : BorelSpace Y.Slice := ⟨rfl⟩
    IsTame Y.isLocalFrameOn field perturbation

/-- The datum with its slice. -/
def Datum.toSliceDatum {Y : FramedSlice} (N : Y.Datum) : SliceDatum where
  Slice := Y.Slice
  frame := Y.frame
  isLocalFrameOn := Y.isLocalFrameOn
  field := N.field
  contMDiff_field := N.contMDiff_field
  field_ne_zero := N.field_ne_zero
  perturbation := N.perturbation
  isTame := N.isTame

/-- Data of monopole Floer homology without reducible critical points. -/
structure FloerData (Y : FramedSlice) extends Y.Datum where
  isAdmissiblePerturbation : IsAdmissiblePerturbation toDatum.toSliceDatum.isLocalFrameOn
    toDatum.toSliceDatum.field toDatum.toSliceDatum.perturbation
  isIrreducible : IsIrreducible toDatum.toSliceDatum.isLocalFrameOn toDatum.toSliceDatum.field
    toDatum.toSliceDatum.perturbation
  /-- Representatives and orientations of the critical classes. -/
  orientation : toDatum.toSliceDatum.OrientationData

namespace FloerData

variable {Y : FramedSlice} (N : Y.FloerData)

theorem isRegular : N.toSliceDatum.IsRegular :=
  SliceDatum.isRegular_of_isIrreducible N.isAdmissiblePerturbation N.isIrreducible rfl

/-- The classes of monopoles. -/
abbrev CriticalClass : Type := N.toSliceDatum.CriticalClass

/-- All critical points lie over monopoles. -/
def classEquiv : N.CriticalClass ≃ MonopoleFloer.CriticalClass N.toSliceDatum.isLocalFrameOn
    N.toSliceDatum.field N.toSliceDatum.perturbation :=
  Equiv.subtypeUnivEquiv fun a =>
    (exists_isMonopole N.isIrreducible a).imp fun _ h => ⟨trivial, h.2⟩

/-- The degrees of the critical classes modulo two. -/
def parity (a : N.CriticalClass) : ZMod 2 :=
  ((N.orientation.framing a).n + (N.orientation.framing a).m : ℕ)

/-- The signed number of trajectories. -/
def count (a b : N.CriticalClass) : ℤ := integralRigid N.orientation a b

end FloerData

end FramedSlice

variable {l m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice}
  {N : ∀ i, (Y i).FloerData} {N' : ∀ i, (Y' i).FloerData}

/-- The chains of a family of data. -/
abbrev Chains (N : ∀ i, (Y i).FloerData) : Type := (∀ i, (N i).CriticalClass) →₀ ℤ

/-- The differential of the chains of a family. -/
def boundary (N : ∀ i, (Y i).FloerData) : Module.End ℤ (Chains N) :=
  mapOfMatrix (familyCount (fun i => (N i).parity) fun i => (N i).count)

section Agrees

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H' M'] [IsManifold I' ∞ M'] {T' : MetricFrame I' M' 4}

/-- A spin-c structure for the metric `T`.  It has gauges of its own, as spinors need not be trivial
over the domains of those of `T`. -/
structure SpincStructure (T : MetricFrame I M 4) where
  /-- The metric with the gauges. -/
  frame : MetricFrame I M 4
  isIdentification : frame.IsIdentification T (.refl M)
  /-- The spin-c structure. -/
  bundle : SpincBundle frame

omit [CompleteSpace E'] in
/-- Identifications do not depend on the gauges. -/
theorem SpincStructure.isIdentification_frame (S : SpincStructure T)
    {j : OpenPartialHomeomorph M' M} (h : T'.IsIdentification T j) :
    T'.IsIdentification S.frame j where
  contMDiffOn := h.contMDiffOn
  contMDiffOn_symm := h.contMDiffOn_symm
  mfderiv_frame i x hx := by
    have h1 : mfderiv I I id (j x) (S.frame.frame i (j x)) = T.frame i (j x) :=
      S.isIdentification.mfderiv_frame i (j x) (mem_univ _)
    rw [mfderiv_id] at h1
    exact (h.mfderiv_frame i x hx).trans h1.symm

/-- The spin-c structure `S` for another metric is isomorphic to `S'`. -/
def SpincBundle.AgreesAlong (S' : SpincBundle T') (S : SpincBundle T)
    (j : OpenPartialHomeomorph M' M) : Prop :=
  ∃ (G : T.Stretch) (A : SpinTurn M) (g : M' → ℂ), (∀ x, (G.toFun x).PosDef) ∧
    S'.IsIso ((S.stretch G).regauge A) j g

/-- On the piece `c` of the cylinder over `Y` the spin-c structure `S` is isomorphic to that of the
vector field `v`. -/
def SpincBundle.HasField (S : SpincBundle T) {Y : FramedSlice}
    (c : OpenPartialHomeomorph (ℝ × Y.Slice) M) (v : (y : Y.Slice) → TangentSpace (𝓡 3) y) : Prop :=
  ∃ (hv : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun y => (⟨y, v y⟩ : TangentBundle (𝓡 3) Y.Slice)) (h0 : ∀ y, v y ≠ 0) (g : ℝ × Y.Slice → ℂ),
    (cylinderSpinors Y.isLocalFrameOn hv h0).IsIso S c g

end Agrees

namespace Bordism

/-- A spin-c structure on the bordism `X` which is that of the data `N i` at the incoming and that
of `N' i` at the outgoing ends, up to isomorphisms. -/
structure Structure (X : Bordism Y Y') (N : ∀ i, (Y i).FloerData) (N' : ∀ i, (Y' i).FloerData)
    extends SpincStructure X.frame where
  incoming (i : Fin m) : bundle.HasField (X.incoming i).map (N i).field
  outgoing (i : Fin n) : bundle.HasField (X.outgoing i).map (N' i).field

namespace Structure

variable {X : Bordism Y Y'}

/-- The spin-c structures are isomorphic. -/
def IsEquiv (S S' : X.Structure N N') : Prop := ∃ g, S.bundle.IsIso S'.bundle (.refl X.Space) g

/-- The restrictions of `S` to two parts are isomorphic to `S₁` and `S₂`. -/
def IsComposedOf {l' m' n' k' : ℕ} {Y₁ : Fin l' → FramedSlice} {Y₁' : Fin m' → FramedSlice}
    {Y₂ : Fin n' → FramedSlice} {Y₂' : Fin k' → FramedSlice} {L : Bordism Y₁ Y₁'}
    {R : Bordism Y₂ Y₂'} {N₁ : ∀ i, (Y₁ i).FloerData} {N₁' : ∀ i, (Y₁' i).FloerData}
    {N₂ : ∀ i, (Y₂ i).FloerData} {N₂' : ∀ i, (Y₂' i).FloerData} (S : X.Structure N N')
    (S₁ : L.Structure N₁ N₁') (S₂ : R.Structure N₂ N₂')
    (j : OpenPartialHomeomorph L.Space X.Space) (j' : OpenPartialHomeomorph R.Space X.Space) :
    Prop :=
  (∃ g, S₁.bundle.IsIso S.bundle j g) ∧ ∃ g, S₂.bundle.IsIso S.bundle j' g

end Structure

end Bordism

end FurtherProofs.MonopoleKnot

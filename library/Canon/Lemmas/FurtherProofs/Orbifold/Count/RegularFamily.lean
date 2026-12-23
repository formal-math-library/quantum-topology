/-
Families of equations whose solutions can be counted, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Breaks
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Condition
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cylindrical
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Regular
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.HessianBound

/-!
# Regular families over orbifolds

The solutions on a four-orbifold with ends can be counted if the critical connections and the
trajectories over the slices of the ends are regular, and if the solutions of small dimension are.

## Main definitions

* `FurtherProofs.Orbifold.SliceDatum.IsMorse N`: regular slices.
* `FurtherProofs.Orbifold.Family.IsRegularOver P W c U k`: families which are regular over an
  open set `U` of parameters.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}

/-- There are finitely many critical classes, and they are regular.  So are the trajectories of
dimension zero, and there are none of negative dimension. -/
structure SliceDatum.IsMorse [J.Boundaryless] (N : SliceDatum J) : Prop where
  connectedSpace : ConnectedSpace N.Slice
  finite : Finite N.CriticalClass
  isRegular : N.term.IsRegular
  isRegularTo (s t : N.CriticalClass) : ((N.family Unit).problem fun _ _ => ()).IsRegularTo
    {z | z.2 ∈ N.cylinder.between (fun _ => s) fun _ => t} 0

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ Φ κ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- The solutions with the condition `c` and with parameters in `U` are regular up to the dimension
`k`, and without the condition there are none of negative dimension.  The parameters of solutions of
dimension zero do not come near the boundary of `U`. -/
structure Family.IsRegularOver [I.Boundaryless] [J.Boundaryless] (P : Family F Λ) (W : F.Ends N ε)
    (c : Λ → (M → FormSpace) → Φ) (U : Set Λ) (k : ℤ) : Prop where
  isCylindrical : P.IsCylindrical W
  isCondition : F.theory.IsCondition c
  isOpen : IsOpen U
  isCompact_closure : IsCompact (closure U)
  isRegularTo (x : ∀ k, (N k).CriticalClass) :
    (P.problem c).IsRegularTo {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ closure U} k
  isRegularTo_neg (x : ∀ k, (N k).CriticalClass) :
    (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ closure U} (-1)
  notMem_frontier (x : ∀ k, (N k).CriticalClass) :
    ∀ z ∈ (P.problem c).solutions (W.ofDimension (P.problem c) x 0), z.1 ∉ frontier U

end FurtherProofs.Orbifold

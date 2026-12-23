/-
Four-orbifolds with incoming and outgoing ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Family
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderEnds
import Canon.Lemmas.FurtherProofs.Orbifold.NearlyDouble

/-!
# Cobordisms of orbifolds

A four-orbifold with a bundle and with cylindrical ends is a cobordism from the slices of its
incoming ends to those of its outgoing ends.  The numbers of the solutions with given limits at the
incoming and at the outgoing ends are the matrix of a linear map.

## Main definitions

* `FurtherProofs.Orbifold.SliceDatum J`: closed three-orbifolds with a metric, a bundle and a
  perturbation.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends F N ε`: the ends of a four-orbifold, with
  slices `N k`.
* `FurtherProofs.Orbifold.QuaternionBundle.Cobordism F N N'`: cobordisms from the family `N`
  of such data to the family `N'`.
* `FurtherProofs.Orbifold.QuaternionBundle.Cobordism.between x y`: the connections from `x`
  to `y`.
* `FurtherProofs.Orbifold.SliceDatum.cylinder`: the cylinder over a datum.
* `FurtherProofs.Orbifold.Family.problem C`: the problem of a family with the conditions `C`.
* `FurtherProofs.Orbifold.Family.IsAdapted P W`: far out the perturbations of the family are
  those of the slices.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']

/-- A closed three-orbifold, the singular set of which may have vertices, with a Riemannian metric,
a bundle and a perturbation of the Chern-Simons function. -/
structure SliceDatum (J : ModelWithCorners ℝ E' H') where
  /-- The orbifold. -/
  Slice : Type
  [topologicalSpace : TopologicalSpace Slice]
  [orbifoldSpace : OrbifoldSpace J Slice]
  [compactSpace : CompactSpace Slice]
  [isNearlyDouble : IsNearlyDouble J Slice]
  [t2Space : T2Space Slice]
  /-- The metric. -/
  frame : MetricFrame J Slice 3
  /-- The bundle. -/
  bundle : QuaternionBundle frame
  /-- The perturbation. -/
  term : letI := borel Slice; haveI : BorelSpace Slice := ⟨rfl⟩; SliceTerm bundle

variable {J : ModelWithCorners ℝ E' H'}

namespace SliceDatum

variable (N : SliceDatum J)

instance : TopologicalSpace N.Slice := N.topologicalSpace

instance : OrbifoldSpace J N.Slice := N.orbifoldSpace

instance : CompactSpace N.Slice := N.compactSpace

instance : IsNearlyDouble J N.Slice := N.isNearlyDouble

instance : T2Space N.Slice := N.t2Space

instance : MeasurableSpace N.Slice := borel _

instance : BorelSpace N.Slice := ⟨rfl⟩

/-- Bubbles on the cylinder lose an even index. -/
theorem hasIndexStep : HasIndexStep 2 J N.Slice := ⟨by norm_num, IsNearlyDouble.hasOrder⟩

/-- The classes of critical connections. -/
abbrev CriticalClass [J.Boundaryless] : Type _ := N.term.CriticalClass

end SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- An end with the given slice, whose times have the sign `ε`. -/
structure QuaternionBundle.EndAt (F : QuaternionBundle T) (N : SliceDatum J) (ε : ℝ) where
  /-- The identification of one half of the cylinder with the end. -/
  map : OpenPartialHomeomorph (ℝ × N.Slice) M
  mem_source_map (p : ℝ × N.Slice) : p ∈ map.source ↔ 0 < ε * p.1
  isIdentification : N.bundle.toMetricBundle.cylinder.IsIdentification F.toMetricBundle map

/-- An end with its slice. -/
@[simps]
def QuaternionBundle.EndAt.toEnd {N : SliceDatum J} {ε : ℝ} (e : F.EndAt N ε) (hε : ε * ε = 1) :
    F.End J where
  toEnd :=
    { Slice := N.Slice
      frame := N.frame
      sign := ε
      sign_mul_self := hε
      map := e.map
      mem_source_map := e.mem_source_map
      isIdentification := e.isIdentification.toIsIdentification }
  bundle := N.bundle
  isIdentification := e.isIdentification
  term := N.term

omit [MeasurableSpace E'] [BorelSpace E'] in
/-- The ends may be listed in another way. -/
theorem IsEndSystem.comp {τ : M → ℝ} {κ κ' : Type*} {Φ : κ → T.End J} (h : IsEndSystem τ Φ)
    {b : κ' → κ} (hb : Function.Bijective b) : IsEndSystem τ fun k => Φ (b k) where
  contMDiff := h.contMDiff
  isCompact_le := h.isCompact_le
  apply_map k := h.apply_map (b k)
  iUnion_target := (hb.2.iUnion_comp fun k => (Φ k).map.target).trans h.iUnion_target
  disjoint := h.disjoint.comp_of_injective hb.1

namespace QuaternionBundle

/-- The ends of a four-orbifold with a bundle, with slices `N k` and signs `ε k` of the times. -/
structure Ends (F : QuaternionBundle T) {κ : Type*} (N : κ → SliceDatum J) (ε : κ → ℝ) where
  /-- The ends. -/
  endAt (k : κ) : F.EndAt (N k) (ε k)
  sign_mul_self (k : κ) : ε k * ε k = 1
  /-- The time on the ends, up to the sign, extended to the orbifold. -/
  time : M → ℝ
  isEndSystem : IsEndSystem time fun k => ((endAt k).toEnd (sign_mul_self k)).toEnd

namespace Ends

variable {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε)

/-- The ends with their slices. -/
def toEnd (k : κ) : F.End J := (W.endAt k).toEnd (W.sign_mul_self k)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- The connections with the limits `x`. -/
def withLimits [J.Boundaryless] (x : ∀ k, (N k).CriticalClass) : Set (M → FormSpace) :=
  Orbifold.withLimits W.toEnd x

end Ends

/-- The four-orbifold is a cobordism from the slices `N i` to the slices `N' i`. -/
abbrev Cobordism (F : QuaternionBundle T) {m n : ℕ} (N : Fin m → SliceDatum J)
    (N' : Fin n → SliceDatum J) : Type _ :=
  F.Ends (Sum.elim N N') (Sum.elim (fun _ => -1) fun _ => 1)

/-- The connections with the limits `x` at the incoming and `y` at the outgoing ends. -/
def Cobordism.between [J.Boundaryless] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace M] [BorelSpace M] {m n : ℕ} {N : Fin m → SliceDatum J}
    {N' : Fin n → SliceDatum J} (W : F.Cobordism N N') (x : ∀ i, (N i).CriticalClass)
    (y : ∀ i, (N' i).CriticalClass) : Set (M → FormSpace) :=
  Ends.withLimits W fun
    | .inl i => x i
    | .inr i => y i

end QuaternionBundle

namespace SliceDatum

variable (N : SliceDatum J)

/-- The times of the sign `ε` as an end of the cylinder. -/
def cylinderEnd (ε : ℝ) (hε : ε * ε = 1) : N.bundle.cylinder.EndAt N ε where
  map := (N.frame.cylinderEnd ε hε).map
  mem_source_map := (N.frame.cylinderEnd ε hε).mem_source_map
  isIdentification := (N.bundle.toMetricBundle.isIdentification_translate ε).restrOpen
    (isOpen_lt continuous_const (continuous_const.mul continuous_fst))

/-- The cylinder over a datum. -/
def cylinder : N.bundle.cylinder.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N where
  endAt
    | .inl _ => N.cylinderEnd (-1) (by norm_num)
    | .inr _ => N.cylinderEnd 1 (by norm_num)
  sign_mul_self k := by rcases k with k | k <;> norm_num
  time := N.frame.exists_isEndSystem_cylinder.choose
  isEndSystem := by
    have hb : Function.Bijective (Sum.isRight : Fin 1 ⊕ Fin 1 → Bool) :=
      ⟨fun i j h => by
        rcases i with i | i <;> rcases j with j | j <;>
          simp_all [Subsingleton.elim i j], fun b => by
        cases b
        exacts [⟨.inl 0, rfl⟩, ⟨.inr 0, rfl⟩]⟩
    convert N.frame.exists_isEndSystem_cylinder.choose_spec.comp hb using 2 with k
    rcases k with k | k <;> rfl

end SliceDatum

namespace Family

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (P : Family F Λ)

/-- The problem of a family of perturbations with the conditions `C`. -/
@[simps]
def problem [I.Boundaryless] (C : Λ → (M → FormSpace) → Φ) : Problem F.theory Λ Φ where
  metric := P.metric
  term := P.term
  condition := C

/-- Far out the perturbations of the family are those of the slices. -/
def IsAdapted {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε) : Prop :=
  ∃ R, ∀ k, (W.toEnd k).IsSliceTermAfter P.fixedTerm.toFun R

end Family

end FurtherProofs.Orbifold

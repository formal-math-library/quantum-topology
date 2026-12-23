/-
The ends of four-manifolds with spin-c structures.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Cobordism
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Family
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Limits

/-!
# Ends and cobordisms with spin-c structures

A four-manifold with cylindrical ends carries many spin-c structures which are given on the ends.
With one of them it is a cobordism from the data on its incoming ends to those on its outgoing ends.

## Main definitions

* `FurtherProofs.MonopoleKnot.Ends T N ε`: the ends of a Riemannian four-manifold, over the slices
  of the data `N k`.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends S N ε`: such ends on which the spin-c structure `S`
  is that of the data.
* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism S N N'`: cobordisms from the data `N i` to the
  data `N' i`.
* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.between x y`: the fields from `x` to `y`.
* `FurtherProofs.MonopoleKnot.SliceDatum.cylinder`: the cylinder over a datum.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {κ : Type*} {N : κ → SliceDatum} {ε : κ → ℝ}

/-- The ends of a Riemannian four-manifold: half cylinders over the slices of the data `N k`, whose
times have the signs `ε k`. -/
structure Ends (T : MetricFrame I M 4) (N : κ → SliceDatum) (ε : κ → ℝ) where
  sign_mul_self (k : κ) : ε k * ε k = 1
  /-- The identifications of half cylinders with the ends. -/
  map (k : κ) : OpenPartialHomeomorph (ℝ × (N k).Slice) M
  mem_source_map (k : κ) (p : ℝ × (N k).Slice) : p ∈ (map k).source ↔ 0 < ε k * p.1
  isIdentification (k : κ) : (N k).metric.cylinder.IsIdentification T (map k)
  /-- The time on the ends, up to the sign, extended to the manifold. -/
  time : M → ℝ
  isEndSystem : IsEndSystem time fun k =>
    { Slice := (N k).Slice
      frame := (N k).metric
      sign := ε k
      sign_mul_self := sign_mul_self k
      map := map k
      mem_source_map := mem_source_map k
      isIdentification := isIdentification k : T.End (𝓡 3) }

variable [CompleteSpace E]

/-- Ends on which the spin-c structure `S` is that of the data. -/
structure SpincBundle.Ends (S : SpincBundle T) (N : κ → SliceDatum) (ε : κ → ℝ) extends
    MonopoleKnot.Ends T N ε where
  isIdentification_plus (k : κ) : (N k).spinc.plus.IsIdentification S.plus (map k)
  isIdentification_minus (k : κ) : (N k).spinc.minus.IsIdentification S.minus (map k)

variable {S : SpincBundle T}

/-- The ends with their data. -/
@[simps]
def SpincBundle.Ends.toEnd (W : S.Ends N ε) (k : κ) : S.End where
  datum := N k
  times := {t | 0 < ε k * t}
  map := W.map k
  source_map := ext fun p => (W.mem_source_map k p).trans (and_iff_left (mem_univ p.2)).symm
  isIdentification_plus := W.isIdentification_plus k
  isIdentification_minus := W.isIdentification_minus k
  sign := ε k
  sign_mul_self := W.sign_mul_self k
  mem_times _ := Iff.rfl

/-- The four-manifold is a cobordism from the data `N i` to the data `N' i`. -/
abbrev SpincBundle.Cobordism (S : SpincBundle T) {ι κ : Type*} (N : ι → SliceDatum)
    (N' : κ → SliceDatum) : Type _ :=
  S.Ends (Sum.elim N N') (Sum.elim (fun _ => -1) fun _ => 1)

/-- The fields with the limits `x` at the incoming and `y` at the outgoing ends. -/
def SpincBundle.Cobordism.between [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace M] [BorelSpace M] {ι κ : Type*} {N : ι → SliceDatum} {N' : κ → SliceDatum}
    (W : S.Cobordism N N') (x : ∀ i, (N i).CriticalClass) (y : ∀ i, (N' i).CriticalClass) :
    Set (M → PairSpace) :=
  withLimits (SpincBundle.Ends.toEnd W) fun
    | .inl i => x i
    | .inr i => y i

namespace SliceDatum

variable (N : SliceDatum)

/-- The cylinder over a datum. -/
def cylinder : N.spinc.Cobordism (fun _ : Unit => N) fun _ : Unit => N where
  sign_mul_self k := by rcases k with k | k <;> norm_num
  map
    | .inl _ => (N.metric.cylinderEnd (-1) (by norm_num)).map
    | .inr _ => (N.metric.cylinderEnd 1 (by norm_num)).map
  mem_source_map
    | .inl _ => (N.metric.cylinderEnd (-1) (by norm_num)).mem_source_map
    | .inr _ => (N.metric.cylinderEnd 1 (by norm_num)).mem_source_map
  isIdentification
    | .inl _ => (N.metric.cylinderEnd (-1) (by norm_num)).isIdentification
    | .inr _ => (N.metric.cylinderEnd 1 (by norm_num)).isIdentification
  time := N.metric.exists_isEndSystem_cylinder.choose
  isEndSystem := by
    have hb : Function.Bijective (Sum.isRight : Unit ⊕ Unit → Bool) :=
      ⟨fun i j h => by
        rcases i with i | i <;> rcases j with j | j <;> simp_all, fun b => by
        cases b
        exacts [⟨.inl (), rfl⟩, ⟨.inr (), rfl⟩]⟩
    convert N.metric.exists_isEndSystem_cylinder.choose_spec.comp hb using 2 with k
    rcases k with k | k <;> rfl
  isIdentification_plus
    | .inl _ | .inr _ => ((sliceSpinors N.isLocalFrameOn N.contMDiff_field
        N.field_ne_zero).toMetricBundle.isIdentification_translate _).restrOpen
          (isOpen_lt continuous_const (continuous_const.mul continuous_fst))
  isIdentification_minus
    | .inl _ | .inr _ => ((sliceSpinors N.isLocalFrameOn N.contMDiff_field
        N.field_ne_zero).toMetricBundle.isIdentification_translate _).restrOpen
          (isOpen_lt continuous_const (continuous_const.mul continuous_fst))

end SliceDatum

end FurtherProofs.MonopoleKnot

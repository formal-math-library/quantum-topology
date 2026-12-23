/-
Numbers of monopoles on four-manifolds whose ends carry data of monopole Floer homology.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Model
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.RegularFamily
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.Ends

/-!
# Matrices of bordisms

The monopoles on a four-manifold with given critical classes as limits are counted with coherent
signs.  These numbers are the matrix of a map of chains.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.IsIndicator f Z`: functions which tell the critical
  classes apart.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsCount o n`: the numbers of trajectories.
* `FurtherProofs.MonopoleKnot.FramedSlice.FloerData.IsOfficial N o`: with the signs `o` the
  trajectories are counted as in the complex of `N`.
* `FurtherProofs.MonopoleKnot.Bordism.limits x y`: generators as limits at the ends.
* `FurtherProofs.MonopoleKnot.Bordism.entries`: the numbers of monopoles for all limits.
* `FurtherProofs.MonopoleKnot.Bordism.IsCoherent`: signs which fit to those on the cylinders.
-/

open scoped Manifold ContDiff
open Set Filter Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

namespace SliceDatum

variable (N : SliceDatum)

/-- The function `f` is one near the classes in `Z` and zero near all others. -/
def IsIndicator (f : MonopoleFloer.Field N.Slice → ℝ) (Z : Set N.CriticalClass) : Prop :=
  ∃ δ > 0, ∀ x, MonopoleFloer.IsSmoothField x → ∀ s, N.IsNear δ x s → f x = Z.indicator 1 s

/-- The trajectories from `s` to `t` at which the function `f` vanishes are regular, and their
number is `n`. -/
def HasNumber (o : N.Signs) (s t : N.CriticalClass) (f : (ℝ × N.Slice → PairSpace) → ℝ) (n : ℤ) :
    Prop :=
  let P := (N.family Unit).problem fun _ u => f u
  let K := {z : Unit × (ℝ × N.Slice → PairSpace) | z.2 ∈ withLimits N.cylinder.toEnd (limits s t)}
  P.IsRegularTo K 0 ∧ P.number K (o (limits s t)).sgn = n

/-- With the signs `o` there are `n s t` trajectories from `s` to `t`.  A trajectory may be moved in
time.  It is counted when its clock shows `c`.  This is near the time `R` at which it leaves or
enters `Z`, as the window is large and `c` is near its size `ρ`. -/
structure IsCount (o : N.Signs) (n : N.CriticalClass → N.CriticalClass → ℤ) : Prop where
  outgoing {f} {Z : Set N.CriticalClass} : N.IsInvariantFunction f → N.IsIndicator f Z →
    ∀ᶠ ρ : ℝ in atTop, ∀ c ∈ Icc (ρ - 1) (ρ + 1), ∀ R > ρ, ∀ s t, N.HasNumber o s t
      (fun u => N.cylinder.clock (k := .inr ()) f ρ R u - c)
        ((Z.indicator 1 s - Z.indicator 1 t) * n s t)
  incoming {f} {Z : Set N.CriticalClass} : N.IsInvariantFunction f → N.IsIndicator f Z →
    ∀ᶠ ρ : ℝ in atTop, ∀ c ∈ Icc (ρ - 1) (ρ + 1), ∀ R > ρ, ∀ s t, N.HasNumber o s t
      (fun u => N.cylinder.clock (k := .inl ()) f ρ R u - c)
        ((Z.indicator 1 s - Z.indicator 1 t) * n s t)

end SliceDatum

/-- With the coherent signs `o` the trajectories are counted as in the complex of `N`. -/
structure FramedSlice.FloerData.IsOfficial {Y : FramedSlice} (N : Y.FloerData)
    (o : N.toSliceDatum.Signs) : Prop extends N.toSliceDatum.IsCount o N.count where
  isCoherent : SliceDatum.IsCoherent N.parity o

namespace Bordism

variable {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice}
  {N : ∀ i, (Y i).FloerData} {N' : ∀ i, (Y' i).FloerData}

/-- The data at the incoming and at the outgoing ends. -/
abbrev slices (N : ∀ i, (Y i).FloerData) (N' : ∀ i, (Y' i).FloerData) :
    Fin m ⊕ Fin n → SliceDatum :=
  Sum.elim (fun i => (N i).toSliceDatum) fun i => (N' i).toSliceDatum

/-- The generators `x` and `y` as limits at the ends. -/
def limits (x : ∀ i, (N i).CriticalClass) (y : ∀ i, (N' i).CriticalClass) :
    ∀ k, (slices N N' k).CriticalClass
  | .inl i => x i
  | .inr i => y i

/-- The degrees of the generators. -/
def degree : ∀ k, (slices N N' k).CriticalClass → ZMod 2
  | .inl i => (N i).parity
  | .inr i => (N' i).parity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {W : S.Cobordism (fun i => (N i).toSliceDatum) fun i => (N' i).toSliceDatum} {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ]

/-- The numbers of the monopoles with parameters in `U`, for all limits. -/
def entries {P : S.Family Λ} (o : ∀ x, P.Signs (withLimits W.toEnd x)) (Q : Problem S.theory Λ Φ)
    (U : Set Λ) (x : ∀ i, (N i).CriticalClass) (y : ∀ i, (N' i).CriticalClass) : ℤ :=
  Q.number {z | z.2 ∈ withLimits W.toEnd (limits x y) ∧ z.1 ∈ U} (o (limits x y)).sgn

/-- The signs of the linearised equations are coherent with the signs `o₀` on the cylinders. -/
def IsCoherent [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
    (o₀ : ∀ {Y : FramedSlice} (N : Y.FloerData), N.toSliceDatum.Signs) (P : S.Family Λ)
    (o : ∀ x, P.Signs (withLimits W.toEnd x)) : Prop :=
  SpincBundle.Ends.IsCoherent W (Sum.elim Fin.val Fin.val) degree
    (fun | .inl i => o₀ (N i) | .inr i => o₀ (N' i)) P o

end Bordism

end FurtherProofs.MonopoleKnot

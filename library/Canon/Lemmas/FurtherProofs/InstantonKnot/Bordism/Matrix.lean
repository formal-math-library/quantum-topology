/-
The matrix of a bordism.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Model
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Numbers
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.RegularFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.SlicedFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Ends

/-!
# Matrices of bordisms

The solutions on a four-manifold with given generators as limits are counted with coherent signs.
For regular data on a bordism these numbers are its matrix, up to a factor.

## Main definitions

* `FurtherProofs.InstantonKnot.SliceDatum.IsIndicator S Z`: functions which tell the critical
  classes apart.
* `FurtherProofs.InstantonKnot.SliceDatum.IsCount o n`: the numbers of trajectories.
* `FurtherProofs.InstantonKnot.FloerSlice.IsOfficial N o`: with the signs `o` the trajectories are
  counted as in the complex of `N`.
* `FurtherProofs.InstantonKnot.Bordism.limits x y`: generators as limits at the ends.
* `FurtherProofs.InstantonKnot.Bordism.entries`: the numbers of solutions for all limits.
* `FurtherProofs.InstantonKnot.Bordism.IsCount o₀ X r r' c`: the entries of `c` are the numbers of
  solutions on the bordism `X`.
* `FurtherProofs.InstantonKnot.Bordism.IsMatrix o₀ X r r' c`: the function `c` is the matrix of
  the bordism `X`.
-/

open scoped Manifold ContDiff Quaternion
open Set Function Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : SliceDatum J}

namespace SliceDatum

/-- The function of the slice term `S` is one near the classes in `Z` and zero near all others. -/
def IsIndicator (S : SliceTerm N.bundle) (Z : Set N.CriticalClass) : Prop :=
  ∃ δ > 0, ∀ A, N.bundle.IsConnection A → ∀ s, N.IsNear δ A s → S.function A = Z.indicator 1 s

theorem IsClock.isIndicator {S : SliceTerm N.bundle} {t : N.CriticalClass} (h : N.IsClock S t) :
    IsIndicator S {t}ᶜ := by
  obtain ⟨δ, hδ, h⟩ := h
  refine ⟨δ, hδ, fun A hA s hs => ?_⟩
  by_cases hst : s = t
  · exact ((h A hA).1 (hst ▸ hs)).trans (indicator_of_notMem (s := {t}ᶜ) (not_not.2 hst) 1).symm
  · exact ((h A hA).2 s hst hs).trans (indicator_of_mem (s := {t}ᶜ) hst 1).symm

/-- The trajectories from `s` to `t` at which the function `f` vanishes are regular, and their
number is `n`. -/
def HasNumber [J.Boundaryless] (o : N.Signs) (s t : N.CriticalClass)
    (f : (ℝ × N.Slice → FormSpace) → ℝ) (n : ℂ) : Prop :=
  let P := (N.family Unit).problem fun _ A => f A
  let K := {z : Unit × (ℝ × N.Slice → FormSpace) | z.2 ∈ N.cylinder.withLimits (limits s t)}
  P.IsRegularTo K 0 ∧ (P.number K (o (limits s t)).sgn : ℂ) = n

/-- With the signs `o` the number of trajectories from `s` to `t` is `n s t`.  A trajectory may be
moved in time.  It is counted when its clock shows `c`.  This is near the time `R` at which it
leaves or enters `Z`, as the window is large and `c` is near its size `ρ`. -/
structure IsCount [J.Boundaryless] (o : N.Signs) (n : N.CriticalClass → N.CriticalClass → ℂ) :
    Prop where
  outgoing {S : SliceTerm N.bundle} {Z : Set N.CriticalClass} : IsIndicator S Z →
    ∀ᶠ ρ : ℝ in atTop, ∀ c ∈ Icc (ρ - 1) (ρ + 1), ∀ R > ρ, ∀ s t,
      HasNumber o s t (fun A => N.cylinder.clock (k := .inr 0) S ρ R A - c)
        ((Z.indicator 1 s - Z.indicator 1 t) * n s t)
  incoming {S : SliceTerm N.bundle} {Z : Set N.CriticalClass} : IsIndicator S Z →
    ∀ᶠ ρ : ℝ in atTop, ∀ c ∈ Icc (ρ - 1) (ρ + 1), ∀ R > ρ, ∀ s t,
      HasNumber o s t (fun A => N.cylinder.clock (k := .inl 0) S ρ R A - c)
        ((Z.indicator 1 s - Z.indicator 1 t) * n s t)

end SliceDatum

end Slice

namespace FloerSlice

variable (N : FloerSlice)

/-- The degrees of the critical classes. -/
def degree (s : N.datum.CriticalClass) : ZMod 2 := N.parity (N.classEquiv s)

/-- With the signs `o` the trajectories are counted as in the complex of `N`. -/
structure IsOfficial (o : N.datum.Signs) : Prop extends SliceDatum.IsCount (N := N.datum) o
    fun s t => N.differential (N.classEquiv s) (N.classEquiv t) where
  isCoherent : SliceDatum.IsCoherent (N := N.datum) N.degree o

end FloerSlice

namespace Bordism

variable {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice}

/-- The generators `x` and `y` as limits at the ends. -/
def limits (x : ∀ i, (N i).Generator) (y : ∀ k, (N' k).Generator) :
    ∀ e, (slice N N' e).CriticalClass
  | .inl i => (N i).classEquiv.symm (x i)
  | .inr k => (N' k).classEquiv.symm (y k)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {W : F.Ends (slice N N') (endSign ι κ)} {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ]

/-- The numbers of the solutions with parameters in `U`, for all limits. -/
def entries {P : Family F Λ} (o : ∀ x, P.Signs (W.withLimits x)) (Q : Problem F.theory Λ Φ)
    (U : Set Λ) : Entries N N' := fun x y =>
  (Q.number {z | z.2 ∈ W.withLimits (limits x y) ∧ z.1 ∈ U} (o (limits x y)).sgn : ℤ)

/-- The signs of the linearised equations on a bordism are coherent with the signs `o₀` on the
cylinders.  The incoming ends have the order `r`, the outgoing ones the order `r'`. -/
def IsCoherent [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
    (o₀ : ∀ N : FloerSlice, N.datum.Signs) (r : ι → ℕ) (r' : κ → ℕ) (P : Family F Λ)
    (o : ∀ x, P.Signs (W.withLimits x)) : Prop :=
  W.IsCoherent (Sum.elim r r') (fun e => (Sum.elim N N' e).degree) (fun e => o₀ (Sum.elim N N' e))
    P o

instance (X : Bordism N N') : MeasurableSpace X.Space := borel _

instance (X : Bordism N N') : BorelSpace X.Space := ⟨rfl⟩

/-- The entries of `c` are the numbers of solutions on the bordism `X` for regular data. -/
def IsCount (o₀ : ∀ N : FloerSlice, N.datum.Signs) (X : Bordism N N') (r : ι → ℕ) (r' : κ → ℕ)
    (c : Entries N N') : Prop :=
  Injective r ∧ Injective r' ∧ ∃ (m : X.Model) (P : Family m.bundle Unit)
    (o : ∀ x, P.Signs (m.ends.withLimits x)), P.metric () = 1 ∧
      (∃ R > 0, P.IsSlicedAfter m.ends 0 R) ∧ P.IsRegularOver m.ends (fun _ _ => ()) univ 0 ∧
        IsCoherent o₀ r r' P o ∧ c = entries o (P.problem fun _ _ => ()) univ

/-- The function `c` is the matrix of the bordism `X`, up to a factor. -/
def IsMatrix (o₀ : ∀ N : FloerSlice, N.datum.Signs) (X : Bordism N N') (r : ι → ℕ) (r' : κ → ℕ)
    (c : Entries N N') : Prop :=
  ∃ a : ℂ, a ≠ 0 ∧ ∃ c₀, IsCount o₀ X r r' c₀ ∧ c = a • c₀

end Bordism

end FurtherProofs.InstantonKnot

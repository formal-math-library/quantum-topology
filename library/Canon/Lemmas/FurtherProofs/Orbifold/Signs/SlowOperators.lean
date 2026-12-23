/-
Operators of paths of connections over an orbifold on slow paths.
-/
import Canon.TopologicalTheories.Excision.TwistedComplex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ShiftedBorders
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SlidingHessians
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SlowTransport
import Canon.Lemmas.FurtherProofs.SingularSigns.PairLines
import Canon.Lemmas.FurtherProofs.SingularSigns.WeightedTerms

/-!
# Operators on slow paths over an orbifold

The operators which orient critical connections and trajectories over a closed three-orbifold act on
slow paths of smooth pairs.  A framing of such an operator frames an operator over the cylinder for
each small exponential weight.  So signs of operators over the cylinder are signs of framings.

## Main definitions

* `FurtherProofs.Orbifold.SlowOperators`: the operators on a space of slow paths.
* `FurtherProofs.Orbifold.SlowOperators.HasSign`: the sign of a framing for small weights.
* `FurtherProofs.Orbifold.SlowOperators.IsTrajectorySign`: the sign of a trajectory.
-/

open Filter MeasureTheory
open FarTopology.Excision (IsPositiveFraming)
open FarTopology.Excision.TwistedFloerData (slideTime)
open SingularInstanton (Border TransportSign)
open SpectralFlow (SolvableOperator)
open scoped BoundedContinuousFunction Manifold Quaternion

noncomputable section

namespace FurtherProofs.Orbifold

set_option maxSynthPendingDepth 3

open InstantonKnot (AreLocalForms IsPathOperator IsSlowSpace IsTimeShift WeakSpaces fasterPart
  orderSize)

variable {N : SliceDatum (𝓡 3)} {v : N.UnitForm}

/-- Operators `d/dt + D` for paths of connections over the slice, which are moved to their complex
linear parts, on a space `X` in which some elements are the slow paths of smooth pairs. -/
structure SlowOperators (hv : v.IsSmooth) (X : Type*) [AddCommGroup X] [Module ℝ X] where
  /-- The slow paths. -/
  space : Submodule ℝ X
  /-- The elements as paths of smooth pairs. -/
  path : space →ₗ[ℝ] ℝ → SmoothSection N.bundle.imaginaryPairs
  /-- The evaluations. -/
  forms : Set (X → ℝ)
  /-- The translations in time. -/
  shift : ℝ → X → X
  /-- The complex structure. -/
  product : X → X
  /-- The operator of a path of connections, deformed by a function of the time. -/
  operator : (ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) → (ℝ → ℝ) → X → X
  isSlowSpace (hT : SolvableOperator (-N.bundle.hessian N.bundle.isConnection_zero.1)) :
    IsSlowSpace hT path 0
  isPathOperator {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : ∀ t, N.bundle.IsConnection (a t)) (s : ℝ → ℝ) :
    IsPathOperator (-N.bundle.hessian N.bundle.isConnection_zero.1)
      (fun t => complexHomotopy hv.isComplexField.sections.toLinearMap (N.term.hessian (ha t))
        (s t) - N.bundle.hessian N.bundle.isConnection_zero.1) path (operator a s)
  isTimeShift : IsTimeShift shift
  operator_shift (a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (s : ℝ → ℝ) (c : ℝ) (u : X) :
    operator a s (shift c u) = shift c (operator (fun t => a (t + c)) (fun t => s (t + c)) u)
  eq_shift {u w : space} {c : ℝ} : (∀ t, path u t = path w (t - c)) → (u : X) = shift c w
  eq_product {u w : space} :
    (∀ t, path u t = hv.isComplexField.sections (path w t)) → (u : X) = product w
  exists_areLocalForms (hT : SolvableOperator (-N.bundle.hessian N.bundle.isConnection_zero.1)) :
    ∃ m, AreLocalForms path (orderSize hT m) forms
  isLinearMap {q : X → ℝ} : q ∈ forms → IsLinearMap ℝ q
  eq_zero {u : X} : u ∈ space → (∀ q ∈ forms, q u = 0) → u = 0
  smul_mem (c : ℝ) {q : X → ℝ} : q ∈ forms → c • q ∈ forms
  comp_shift_mem (c : ℝ) {q : X → ℝ} : q ∈ forms → (fun u => q (shift c u)) ∈ forms
  neg_comp_product_mem {q : X → ℝ} : q ∈ forms → (fun u => -q (product u)) ∈ forms

/-- The extended Hessian of the reference connection has a resolvent. -/
theorem SliceDatum.solvableOperator (N : SliceDatum (𝓡 3)) :
    SolvableOperator (-N.bundle.hessian N.bundle.isConnection_zero.1) :=
  let ⟨_, _, h⟩ := QuaternionBundle.exists_isDirac_hessian N.bundle.isConnection_zero.1
  (InstantonKnot.isDirac_neg h).solvableOperator

namespace SlowOperators

variable {hv : v.IsSmooth} {X : Type*} [AddCommGroup X] [Module ℝ X] (𝒮 : SlowOperators hv X)

/-- The slow paths which decay faster than `exp (-δ t)`, as square integrable pairs over the
cylinder after the weight `exp (δ t)`. -/
def fasterSpaces {δ : ℝ} (hδ : 0 < δ) :
    WeakSpaces (fasterPart N.solvableOperator 𝒮.path δ) N.bundle.imaginaryPairs.cylinder.jets
      (Lp (InstantonKnot.pairsIn InstantonKnot.imaginary
        (InstantonKnot.valuesIn 3 InstantonKnot.imaginary)) 2 N.frame.cylinder.volume) :=
  IsSlowSpace.fasterSpaces (𝒮.isSlowSpace N.solvableOperator) hδ

/-- The framing `b` of the operator with the terms `c` has the sign `s` for the small weights
`exp (δ t)`, where `l` is an ultrafilter of small positive numbers. -/
def HasSign (l : Ultrafilter ℝ) (c : ℝ →ᵇ N.ZeroTerm) (σ : N.WeightSigns) (b : Border X X) (s : ℤ) :
    Prop :=
  ∀ᶠ δ in (l : Filter ℝ), ∃ hδ : 0 < δ, (𝒮.fasterSpaces hδ).HasSign
    (N.pairLine (c - .const ℝ (δ • .id ℝ _))) ((σ δ).carried N.bundle.toPairJets (toPairs N.frame))
      b s

/-- The operator which orients a critical connection. -/
def endOperator (A : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : X → X :=
  𝒮.operator (fun _ => A) fun t => Real.smoothTransition (-t)

/-- The trajectory `a` with the velocity `w` compares the framings `b` and `b'` of its limits with
the sign `τ`. -/
def IsTrajectorySign (a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (w : X) (b b' : Border X X)
    (τ : ℤ) : Prop :=
  ∃ e c : Border X X, IsPositiveFraming e (𝒮.operator a fun _ => 0) 𝒮.space 𝒮.forms w ∧
    c.IsComplexFraming (𝒮.operator a fun _ => 1) 𝒮.product 𝒮.product 𝒮.space 𝒮.space 𝒮.forms ∧
      ∃ T₀ : ℝ, ∀ T ≥ T₀, TransportSign
        (fun r => 𝒮.operator (fun t => a (slideTime T r t))
          fun t => Real.smoothTransition (-slideTime (-T) r t))
        𝒮.space 𝒮.space 𝒮.forms
        ((e.transport (𝒮.shift T) (𝒮.shift (-T))).append
          (b.transport (𝒮.shift (-T)) (𝒮.shift T)))
        ((c.transport (𝒮.shift (-T)) (𝒮.shift T)).append
          (b'.transport (𝒮.shift T) (𝒮.shift (-T)))) τ

end SlowOperators

end FurtherProofs.Orbifold

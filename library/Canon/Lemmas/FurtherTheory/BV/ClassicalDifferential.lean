/-
The differential of the classical observables of a classical theory.
-/
import Canon.Lemmas.FurtherTheory.BV.InteractionDifferential

/-!
# The differential of classical observables

The interaction of a classical theory is local, so it has smooth first derivatives, and on a
functional with compact support the antibracket with it is that with the interaction cut off by a
function that is one near the support.  Coefficient by coefficient `Q + {I, -}` is therefore the
bracket with the cut-off action, it keeps the observables on an open and is a derivation of their
product, and the master equation makes its square zero.  This is the case of the interaction of the
theory of what `BVTheory.ClassicalTheory.IsClassicalInteraction` proves for all interactions.

## Main definitions

* `BVTheory.ClassicalTheory.observableDifferential`: the map `O ↦ Q O + {I, O}`.

## Main results

* `BVTheory.ClassicalTheory.observableDifferential_eq_poissonBracket`: the Hamiltonian form.
* `BVTheory.ClassicalTheory.observableDifferential_observableDifferential`: it squares to zero.
* `BVTheory.ClassicalTheory.classicalObservables_isCommDGAlgebraOn`: the algebra on an open.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter
open TopologicalSpace (Opens)

noncomputable section

universe u

namespace BVTheory.ClassicalTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] (T : ClassicalTheory n M)

/-- The map `O ↦ Q O + {I, O}`, zero on arrays that are not smooth. -/
abbrev observableDifferential (O : Jet T.bundle) : Jet T.bundle :=
  T.differentialWith T.interaction O

/-- It is the differential of observables. -/
theorem isObservableDifferential_observableDifferential (O : Jet T.bundle) :
    T.IsObservableDifferential O (T.observableDifferential O) :=
  fun _ _ hw => T.differentialWith_apply T.interaction O hw.1

variable [T2Space M] [IsManifold (𝓡 n) ∞ M] [BorelSpace M] {T}
  {ψ : M → ℝ} {U : Set M} {p q : ℤ} {O A B : Jet T.bundle} {C : Set M} {k l m : ℕ}
  (hψ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ) (hψc : HasCompactSupport ψ)

include hψ hψc

omit [BorelSpace M] in
/-- The cut-off interaction is an observable of degree zero. -/
theorem isClassicalObservable_cutInteraction {U : Set M} (hU : tsupport ψ ⊆ U) :
    IsClassicalObservable U 0 (cutJet ψ T.interaction) :=
  T.isClassicalInteraction.isClassicalObservable_cutJet hψ hψc hU

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] [BorelSpace M] in
/-- It is local. -/
theorem isLocalFunctional_cutInteraction (k : ℕ) :
    IsLocalFunctional T.density (cutJet ψ T.interaction k) :=
  T.isClassicalInteraction.isLocalFunctional_cutJet hψ hψc k

/-- **The cut-off interaction has smooth first derivatives.** -/
theorem hasSmoothFirstDerivative_cutInteraction :
    HasSmoothFirstDerivative T.density (cutJet ψ T.interaction) :=
  T.isClassicalInteraction.hasSmoothFirstDerivative_cutJet hψ hψc

/-- Where the cut-off is one the derivative is that of the interaction. -/
theorem firstDerivative_cutInteraction {x : M} (hx : ψ =ᶠ[𝓝 x] 1) (k : ℕ) :
    firstDerivative T.density (cutJet ψ T.interaction (1 + k)) x =
      firstDerivative T.density (T.interaction (1 + k)) x :=
  T.isClassicalInteraction.firstDerivative_cutJet hψ hψc hx k

omit hψ hψc in
/-- **The arrays of the interaction are smooth.** -/
theorem isSmoothKernel_bracketArray_interaction (π : Equiv.Perm (Fin (k + l)))
    {w : Kernel T.bundle (k + l)} (hw : IsSmoothKernel w) :
    IsSmoothKernel (bracketArray T.density T.coevaluation (T.interaction (1 + k)) π w) :=
  T.isClassicalInteraction.isSmoothKernel_bracketArray π hw

/-- A coefficient of the differential through the linear part and the cut-off interaction. -/
theorem observableDifferential_eq (hO : IsClassicalObservable U p O)
    (h1 : ∀ x ∈ C, ψ =ᶠ[𝓝 x] 1) (hC : ∀ j ≤ m + 1, distSupport (O j) ⊆ univ.pi fun _ => C) :
    T.observableDifferential O m = T.linearTheory.ceDifferential O m +
      T.linearTheory.poissonBracket (cutJet ψ T.interaction) O m :=
  T.isClassicalInteraction.differentialWith_eq hψ hψc hO h1 hC

/-- **The differential is Hamiltonian**: coefficient by coefficient it is the bracket with the
action cut off near the supports. -/
theorem observableDifferential_eq_poissonBracket (hO : IsClassicalObservable U p O)
    (h1 : ∀ x ∈ C, ψ =ᶠ[𝓝 x] 1) (hC : ∀ j ≤ m + 1, distSupport (O j) ⊆ univ.pi fun _ => C) :
    T.observableDifferential O m = T.linearTheory.poissonBracket
      (T.linearTheory.cutoffPairing ψ + cutJet ψ T.interaction) O m :=
  T.isClassicalInteraction.differentialWith_eq_poissonBracket hψ hψc hO h1 hC

omit hψ hψc in
/-- **The differential keeps the observables on an open.** -/
theorem observableDifferential_mem {W : Set M} (hW : IsOpen W)
    (hO : IsClassicalObservable W p O) :
    IsClassicalObservable W (p + 1) (T.observableDifferential O) :=
  T.isClassicalInteraction.differentialWith_mem hW hO

omit [BorelSpace M] in
/-- A local functional of a cut-off does not see it on arrays that meet the diagonal only where
it is one. -/
theorem cutInteraction_apply_eq {s : Kernel T.bundle k} (hs : IsTestKernel s)
    (h : ∀ x, ¬ψ =ᶠ[𝓝 x] 1 → s =ᶠ[𝓝 fun _ => x] 0) :
    cutJet ψ T.interaction k s = T.interaction k s :=
  T.isClassicalInteraction.cutJet_apply_eq hψ hψc hs h

/-- **The master equation for the cut-off interaction**, where the cut-off is one. -/
theorem cutInteraction_master_equation {u : Kernel T.bundle m} (hu : IsTestKernel u)
    (h : ∀ x : M, ¬ψ =ᶠ[𝓝 x] 1 → u =ᶠ[𝓝 fun _ => x] 0) :
    (T.linearTheory.ceDifferential (cutJet ψ T.interaction) +
      (1 / 2 : ℝ) • T.linearTheory.poissonBracket (cutJet ψ T.interaction)
        (cutJet ψ T.interaction)) m u = 0 :=
  T.isClassicalInteraction.cutJet_master_equation hψ hψc hu h

omit hψ hψc in
/-- **The differential squares to zero**: this is what the master equation says. -/
theorem observableDifferential_observableDifferential (hW : IsOpen U)
    (hO : IsClassicalObservable U p O) :
    T.observableDifferential (T.observableDifferential O) = 0 :=
  T.isClassicalInteraction.differentialWith_differentialWith hW hO

omit hψ hψc in
/-- **The classical observables on an open form a commutative differential graded algebra**. -/
theorem classicalObservables_isCommDGAlgebraOn (U : Opens M) :
    IsCommDGAlgebraOn ℝ (fun d => {O | IsClassicalObservable (U : Set M) d O})
      (observableOne T.bundle) observableMul T.observableDifferential :=
  T.isClassicalInteraction.isCommDGAlgebraOn U

end BVTheory.ClassicalTheory

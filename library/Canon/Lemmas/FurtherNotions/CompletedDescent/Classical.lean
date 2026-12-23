/-
The filtration of classical observables by polynomial degree.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.Descent
import Canon.Lemmas.FurtherNotions.CompletedDescent.Elements
import Canon.Lemmas.FurtherNotions.CompletedDescent.Filtration
import Canon.StatementNotions.ClassicalObservablesAlgebra

/-!
# Classical observables are complete for their polynomial degree

The product adds lowest degrees and the differential does not lower them, since the interaction is
at least cubic and there is no bracket without arguments.  The conditions on observables are asked
of each Taylor coefficient, so limits of observables are observables.

* `FurtherNotions.PrefactorizationAlgebra.isCompleteFiltration_classicalObservables`: for every
  differential that looks, in each degree, at the coefficients of at most that degree.
-/

open scoped Manifold ContDiff
open MeasureTheory TopologicalSpace BVTheory

noncomputable section

universe u

namespace FurtherNotions.PrefactorizationAlgebra

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

section Jets

variable {E : FieldBundle n M}

/-- A product of functionals with a zero first factor vanishes. -/
theorem shuffleProduct_zero_left {k l : ℕ} (G : Functional E l) :
    shuffleProduct (0 : Functional E k) G = 0 := by
  funext s
  simp [shuffleProduct, tensor]

/-- A product of functionals with a zero second factor vanishes. -/
theorem shuffleProduct_zero_right {k l : ℕ} {F : Functional E k} (hF : IsDistribution F) :
    shuffleProduct F (0 : Functional E l) = 0 := by
  funext s
  simp only [shuffleProduct, tensor, Pi.zero_apply]
  exact Finset.sum_eq_zero fun π _ => hF.map_zero

/-- The lowest degrees of two Taylor sequences add up in their product. -/
theorem observableMul_eq_zero {A B : Jet E} (hA : ∀ i, IsDistribution (A i)) {j k m : ℕ}
    (hj : ∀ i < j, A i = 0) (hk : ∀ i < k, B i = 0) (hm : m < j + k) :
    observableMul A B m = 0 := by
  have h : jetMul A B m = 0 := Finset.sum_eq_zero fun p _ => by
    have hp := Finset.mem_antidiagonal.mp p.2
    rcases lt_or_ge p.1.1 j with h | h
    · rw [hj _ h, shuffleProduct_zero_left]
      rfl
    · rw [hk _ (by omega), shuffleProduct_zero_right (hA _)]
      rfl
  funext s
  by_cases hs : IsSmoothKernel s
  · simp [observableMul, onSmooth, h]
  · simp [observableMul, onSmooth, hs]

variable {F : PrefactorizationAlgebra.{u} ℝ M} {e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet E}
  {S : Opens M → ℤ → Set (Jet E)} {d : Jet E → Jet E}

/-- **Observables are complete for their polynomial degree** when the differential does not lower
it and the conditions on observables are asked of each coefficient. -/
theorem isCompleteFiltration_jets (hF : F.IsAlgebraOfElements e S (observableOne E) observableMul d)
    (hS : ∀ U p, ∀ O ∈ S U p, ∀ k, IsDistribution (O k))
    (hd : ∀ U p, ∀ O ∈ S U p, ∀ k, (∀ j < k, O j = 0) → ∀ j < k, d O j = 0)
    (hlim : ∀ U p (O : ℕ → Jet E), (∀ k, O k ∈ S U p) → (fun k => O (k + 1) k) ∈ S U p) :
    IsCompleteFiltration F fun k U p => {a | ∀ j < k, e U p a j = 0} :=
  isCompleteFiltration_of_elements (P := fun k => Functional E k) (wt := fun j => j) hF
    (fun k r O hO j hj => by
      rw [Pi.smul_apply, hO j hj, smul_zero])
    hd
    (fun U V _ p q A hA B _ j k hj hk m hm => observableMul_eq_zero (hS U p A hA) hj hk hm)
    fun U p O hO _ => hlim U p O hO

/-- A sequence of Taylor coefficients, each that of an observable, is an observable. -/
theorem isClassicalObservable_limit {U : Set M} {p : ℤ} {O : ℕ → Jet E}
    (h : ∀ k, IsClassicalObservable U p (O k)) :
    IsClassicalObservable U p fun k => O (k + 1) k :=
  ⟨fun k => (h (k + 1)).isDistribution k, fun k => (h (k + 1)).isSymmetric k,
    fun k => (h (k + 1)).isOfDegree k, fun k => (h (k + 1)).hasCompactSupportIn k⟩

variable [IsManifold (𝓡 n) ∞ M] [T2Space M]
  (hF : F.IsAlgebraOfElements e
    (fun (U : Opens M) p => {O | IsClassicalObservable (U : Set M) p O}) (observableOne E)
    observableMul d)
  (hd : ∀ (U : Opens M) (p : ℤ) (O O' : Jet E), IsClassicalObservable (U : Set M) p O →
    IsClassicalObservable (U : Set M) p O' → ∀ k, (∀ j ≤ k, O j = O' j) → d O k = d O' k)
include hF hd

/-- A differential that looks, in each degree, at the coefficients of at most that degree does not
lower the polynomial degree. -/
theorem classicalDifferential_eq_zero {U : Opens M} {p : ℤ} {O : Jet E}
    (hO : IsClassicalObservable (U : Set M) p O) {k : ℕ} (h : ∀ j < k, O j = 0) {j : ℕ}
    (hj : j < k) : d O j = 0 := by
  have h0 : IsClassicalObservable (U : Set M) p (0 : Jet E) :=
    isClassicalObservable_of_coeff fun _ => Submodule.zero_mem _
  rw [hd U p O 0 hO h0 j fun i hi => h i (hi.trans_lt hj)]
  simpa using congrFun (hF.d_add h0 h0) j

/-- The filtration of the classical observables is complete for such a differential. -/
theorem isCompleteFiltration_classicalObservables :
    IsCompleteFiltration F fun k U p => {a | ∀ j < k, e U p a j = 0} :=
  isCompleteFiltration_jets hF (fun _ _ _ hO => hO.isDistribution)
    (fun _ _ _ hO _ h _ hj => classicalDifferential_eq_zero hF hd hO h hj)
    fun _ _ _ hO => isClassicalObservable_limit hO

end Jets

end FurtherNotions.PrefactorizationAlgebra

/-
Families of quantum observables satisfy descent for Weiss covers.
-/
import Canon.Lemmas.FieldTheory.BV.LocalOrder.Quantisation
import Canon.Lemmas.FurtherNotions.CompletedDescent.FamilyQuantum

/-!
# Descent for families of quantum observables

The families of quantum observables with values in a space of functions that bounded linear maps
keep satisfy descent for Weiss covers.  The bounded functions are such a space, and so are the
smooth functions with support in a compact set of a manifold.

## Main results

* `FurtherNotions.PrefactorizationAlgebra.isQuasiIsoOn_families_quantumObservables`: descent for
  families.
* `FurtherNotions.PrefactorizationAlgebra.isQuasiIsoOn_boundedFamilies_quantumObservables`: descent for
  bounded families.
-/

open scoped Manifold ContDiff
open MeasureTheory Set TopologicalSpace BVTheory BVTheory.QuantisationOf
  FurtherTheory.QuantumObservables

noncomputable section

universe u

namespace FurtherNotions.PrefactorizationAlgebra

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {T : ClassicalTheory n M} {G : GaugeFixing T} {S₀ : Jet T.bundle} {I : QuantisationOf G S₀}
  {F : PrefactorizationAlgebra.{u} (PowerSeries ℝ) M}
  {e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G}
  {mul : QuantumSeries G → QuantumSeries G → QuantumSeries G}
  {d : QuantumSeries G → QuantumSeries G}
  (hF : F.IsAlgebraOfElements e (fun (U : Opens M) p => {O | I.IsObservable U p O.family})
    (QuantumSeries.one G) mul d)
include hF

/-- A family of elements has values in `K` under the bornological dual when its series have values
in `K` on probes, if bounded linear maps keep such families. -/
theorem mem_familyObservables_iff {β : Type*} {K : Submodule ℝ (β → ℝ)}
    (hK : FamilyClass.IsStable.{u} K) (U : Opens M) (p : ℤ) (b : β → (F.obj U).X p) :
    (fun a t => e U p (b t) a) ∈ familyObservables I K U p ↔
      ∀ φ ∈ {φ | ∃ ψ ∈ I.observablesDual (U : Set M) p, φ = fun a => ψ (e U p a)},
        (fun t => φ (b t)) ∈ K := by
  have hb (t : β) : I.IsObservable U p (e U p (b t)).family := (hF.range_eq U p).subset ⟨b t, rfl⟩
  have hconv := I.isConvenientOn_eval (p := p) exists_isPropagatorDifference (exists_within G)
    U.isOpen
  refine ⟨?_, fun h => ⟨hb, fun q => h _ ⟨q.eval, I.observableProbe_eval_mem_dual
    exists_isPropagatorDifference (exists_within G) U.isOpen q, rfl⟩⟩⟩
  rintro h _ ⟨ψ, hψ, rfl⟩
  refine hK.2 _ _ _ _ hconv ψ (fun r x hx y hy => ?_) (fun B hB hBb => ?_) (fun t => e U p (b t)) hb
    h.2
  · rw [hψ.1 _ (hconv.smul_mem r x hx) y hy, hψ.2.1 r x hx]
  · exact hψ.2.2 B hB ((I.isScalarlyBounded_eval_iff_isBoundedObservables
      exists_isPropagatorDifference (exists_within G) U.isOpen hB).1 hBb)

variable (hd : ∀ (U : Opens M) (p : ℤ) (O : QuantumSeries G), I.IsObservable U p O.family →
    I.IsObservableDifferential O.family (d O).family)
  (hS : T.IsClassicalInteraction S₀)
  (hmul : ∀ U U' : Opens M, Disjoint U U' → ∀ p q (O : QuantumSeries G),
    I.IsObservable U p O.family → ∀ O' : QuantumSeries G, I.IsObservable U' q O'.family →
      I.IsObservableProduct O.family O'.family (mul O O').family)
include hd hS hmul

/-- **Families of quantum observables satisfy descent for Weiss covers**, for every space of values
that bounded linear maps keep. -/
theorem isQuasiIsoOn_families_quantumObservables {β : Type*} {K : Submodule ℝ (β → ℝ)}
    (hK : FamilyClass.IsStable.{u} K) {U : Opens M} {ι : Type u} {V : ι → Opens M}
    (hV : U.IsWeissCover V) (k : ℕ) :
    IsQuasiIsoOn
      (cechFamilies F (fun k U p => {x | ∀ a : ℕ × ℕ, 2 * a.1 + a.2 < k → e U p x a = 0})
        (fun U p => {φ | ∃ ψ ∈ I.observablesDual (U : Set M) p, φ = fun a => ψ (e U p a)})
        (K : Set (β → ℝ)) V k)
      (fun m c t => cechDifferential F
        (fun k U p => {x | ∀ a : ℕ × ℕ, 2 * a.1 + a.2 < k → e U p x a = 0}) V m (c t))
      (openFamilies F (fun k U p => {x | ∀ a : ℕ × ℕ, 2 * a.1 + a.2 < k → e U p x a = 0})
        (fun U p => {φ | ∃ ψ ∈ I.observablesDual (U : Set M) p, φ = fun a => ψ (e U p a)})
        (K : Set (β → ℝ)) U k)
      (fun _ b t q => (F.obj U).d (q - 1) q (b t (q - 1)))
      fun c t => cechAugmentation F
        (fun k U p => {x | ∀ a : ℕ × ℕ, 2 * a.1 + a.2 < k → e U p x a = 0}) V hV.1 (c t) := by
  let : Module (PowerSeries ℝ) (∀ a : ℕ × ℕ, Parametrix G → Functional T.bundle a.2) :=
    inferInstanceAs (Module (PowerSeries ℝ) (QuantumSeries G))
  refine isQuasiIsoOn_families_of_elements
    (P := fun a : ℕ × ℕ => Parametrix G → Functional T.bundle a.2) (wt := fun a => 2 * a.1 + a.2)
    K.zero_mem ?_ (isCompleteFiltration_quantumObservables hF hd hmul) hF
    (fun k => (Finset.range k ×ˢ Finset.range k).finite_toSet.subset fun a ha => ?_)
    (mem_familyObservables_iff hF hK) (fun U p x hx => hx.1) (descent hF hd hS)
    (satisfiesSeriesDescent_familyObservables hK hF hd hS k) hV
  · rintro U p _ ⟨ψ, hψ, rfl⟩
    have h0 := (I.isConvenientOn_eval (p := p) exists_isPropagatorDifference (exists_within G)
      U.isOpen).zero_mem
    have h1 := hψ.2.1 0 0 h0
    rw [zero_smul, zero_mul] at h1
    exact (congrArg ψ (map_zero (e U p))).trans h1
  · have ha : 2 * a.1 + a.2 < k := ha
    exact Finset.mem_coe.2 (Finset.mem_product.2
      ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩)

/-- **Bounded families of quantum observables satisfy descent for Weiss covers.** -/
theorem isQuasiIsoOn_boundedFamilies_quantumObservables (β : Type*) {U : Opens M} {ι : Type u}
    {V : ι → Opens M} (hV : U.IsWeissCover V) (k : ℕ) :
    IsQuasiIsoOn
      (cechFamilies F (fun k U p => {x | ∀ a : ℕ × ℕ, 2 * a.1 + a.2 < k → e U p x a = 0})
        (fun U p => {φ | ∃ ψ ∈ I.observablesDual (U : Set M) p, φ = fun a => ψ (e U p a)})
        (FamilyClass.bounded β : Set (β → ℝ)) V k)
      (fun m c t => cechDifferential F
        (fun k U p => {x | ∀ a : ℕ × ℕ, 2 * a.1 + a.2 < k → e U p x a = 0}) V m (c t))
      (openFamilies F (fun k U p => {x | ∀ a : ℕ × ℕ, 2 * a.1 + a.2 < k → e U p x a = 0})
        (fun U p => {φ | ∃ ψ ∈ I.observablesDual (U : Set M) p, φ = fun a => ψ (e U p a)})
        (FamilyClass.bounded β : Set (β → ℝ)) U k)
      (fun _ b t q => (F.obj U).d (q - 1) q (b t (q - 1)))
      fun c t => cechAugmentation F
        (fun k U p => {x | ∀ a : ℕ × ℕ, 2 * a.1 + a.2 < k → e U p x a = 0}) V hV.1 (c t) :=
  isQuasiIsoOn_families_quantumObservables hF hd hS hmul FamilyClass.isStable_bounded hV k

end FurtherNotions.PrefactorizationAlgebra

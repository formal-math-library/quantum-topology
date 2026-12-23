/-
Families of classical observables lift to families of quantum observables.
-/
import Canon.Lemmas.FieldTheory.BV.LocalOrder.Quantisation
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.LinearLift
import Canon.Lemmas.FurtherNotions.CompletedDescent.FamilyClassical

/-!
# Lifts of families of classical observables

In each degree the members of a bounded family of classical observables have their supports in one
compact set.  The classical observables with supports in these sets form a convenient vector space,
from which the lift to quantum observables is linear and bounded.  So a family with values in a
space of functions that bounded linear maps keep has a lift with values in it.

## Main results

* `IsConvenientOn.of_limits`: subspaces that contain their limits are convenient.
* `BVTheory.QuantisationOf.exists_family_lift`: lifts of families.
-/

open scoped Manifold ContDiff Topology
open Filter Set
open TopologicalSpace (Opens)

noncomputable section

universe u

/-- **Subspaces of a convenient vector space that contain their limits are convenient.** -/
theorem IsConvenientOn.of_limits {V ι : Type*} [AddCommGroup V] [Module ℝ V] {φ : ι → V → ℝ}
    {S S' : Set V} (h : IsConvenientOn φ S) (hS : S' ⊆ S) (hzero : 0 ∈ S')
    (hadd : ∀ x ∈ S', ∀ y ∈ S', x + y ∈ S') (hsmul : ∀ (c : ℝ), ∀ x ∈ S', c • x ∈ S')
    (hlim : ∀ (x : ℕ → V), (∀ j, x j ∈ S') → ∀ a ∈ S,
      (∀ i, Tendsto (fun j => φ i (x j)) atTop (𝓝 (φ i a))) → a ∈ S') : IsConvenientOn φ S' where
  zero_mem := hzero
  add_mem := hadd
  smul_mem := hsmul
  map_add i x hx y hy := h.map_add i x (hS hx) y (hS hy)
  map_smul i c x hx := h.map_smul i c x (hS hx)
  eq_zero x hx := h.eq_zero x (hS hx)
  exists_tendsto x t B hx hB hb ht hd := by
    obtain ⟨a, ha, hxa⟩ := h.exists_tendsto x t B (fun j => hS (hx j)) (hB.trans hS) hb ht hd
    exact ⟨a, hlim x hx a ha hxa, hxa⟩

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] [SecondCountableTopology M]

/-- The classical observables with supports in given compact sets form a convenient vector space. -/
theorem isConvenientOn_supported {E : FieldBundle n M} {U : Set M} (hU : IsOpen U) (p : ℤ)
    {C : ℕ → Set M} (hC : ∀ k, IsCompact (C k)) :
    IsConvenientOn (observableValue U) {O : Jet E | IsClassicalObservable U p O ∧
      ∀ k, distSupport (O k) ⊆ univ.pi fun _ => C k} := by
  have h := isConvenientOn_observableValue (E := E) hU p
  have hmem {O : Jet E} (hO : IsClassicalObservable U p O ∧
      ∀ k, distSupport (O k) ⊆ univ.pi fun _ => C k) (k) : O k ∈ observableTerms E k (C k) p :=
    hO.1.coeff_of_subset (hC k) (hO.2 k)
  refine h.of_limits (fun _ hO => hO.1)
    ⟨h.zero_mem, fun k => (zero_mem (observableTerms E k (C k) p)).2.1.distSupport_subset⟩
    (fun O hO O' hO' => ⟨h.add_mem O hO.1 O' hO'.1, fun k =>
      (add_mem (hmem hO k) (hmem hO' k)).2.1.distSupport_subset⟩)
    (fun c O hO => ⟨h.smul_mem c O hO.1, fun k =>
      (Submodule.smul_mem _ c (hmem hO k)).2.1.distSupport_subset⟩)
    fun x hx O hO hlim => ⟨hO, fun k y hy => ?_⟩
  · by_contra hyC
    refine notMem_distSupport (isCompact_univ_pi fun _ : Fin k => hC k).isClosed.isOpen_compl hyC
      (fun s hs hsC => ?_) hy
    rw [← observableValue_smooth hU hO hs.1]
    refine tendsto_nhds_unique (hlim ⟨k, s, hs.1.contMDiffOn⟩)
      (tendsto_const_nhds.congr fun j => ?_)
    rw [observableValue_smooth hU (hx j).1 hs.1]
    exact (((hx j).1.isDistribution k).apply_eq_zero_of_disjoint
      ((disjoint_left.2 fun z hz hz' => hsC hz hz').mono_right ((hx j).2 k))).symm

namespace QuantisationOf

variable [MeasurableSpace M] [BorelSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T}
  {S₀ : Jet T.bundle} (I : QuantisationOf G S₀) {β : Type*} {K : Submodule ℝ (β → ℝ)}
  (hK : FamilyClass.IsStable.{u} K)
  (hwithin : ∀ W : Set (Fin 2 → M), IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W)
include hK hwithin

/-- **Families of classical observables lift**: a family with values in a space of functions that
bounded linear maps keep is the family of classical limits of one with values in it, and the lifts
have no coefficients of a weight below all degrees of the coefficients. -/
theorem exists_family_lift (U : Opens M) (p : ℤ) {o : β → Jet T.bundle}
    (ho : ∀ t, IsClassicalObservable (U : Set M) p (o t))
    (hoK : ∀ a : SectionOver T.bundle (U : Set M),
      (fun t => observableValue (U : Set M) a (o t)) ∈ K) :
    ∃ O : β → QuantumSeries G, (∀ t, I.IsObservable U p (O t).family ∧ I.limitOf (O t) = o t ∧
        ∀ a : ℕ × ℕ, (∀ k ≤ 2 * a.1 + a.2, o t k = 0) → O t a = 0) ∧
      ∀ q : ObservableProbe G (U : Set M), (fun t => q.eval (O t)) ∈ K := by
  choose C hCU hC hs using exists_common_support U.isOpen (forall_mem_range.2 ho)
    (hK.isScalarlyBounded hoK)
  obtain ⟨L, hL, hLb⟩ := I.exists_linear_lift hwithin U p hC hCU
  have ho' (t) := hL (o t) (ho t) fun k => hs k _ ⟨t, rfl⟩
  have hconv := I.isConvenientOn_eval (p := p) exists_isPropagatorDifference hwithin U.isOpen
  refine ⟨fun t => L (o t), ho', hK.map (isConvenientOn_supported U.isOpen p hC)
    (fun q r x hx y hy => ?_) hLb (fun t => ⟨ho t, fun k => hs k _ ⟨t, rfl⟩⟩) hoK⟩
  have hx' := (hL x hx.1 hx.2).1
  rw [map_add, map_smul, hconv.map_add q _ (hconv.smul_mem r _ hx') _ (hL y hy.1 hy.2).1,
    hconv.map_smul q r _ hx']

end QuantisationOf

end BVTheory

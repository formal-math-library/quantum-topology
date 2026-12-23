/-
The map of a cobordism of webs is the sum over the marked bundles.
-/
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Compatible
import Canon.Lemmas.FurtherProofs.Webs.EntrySums
import Canon.Lemmas.FurtherProofs.Webs.OnBundle

/-!
# The map of chains as a sum over marked bundles

* `InstantonWeb.CylinderCobordism.chainMap_eq_sum`: the map of chains of a cobordism is the sum of
  its parts on single marked bundles.
* `InstantonWeb.CylinderCobordism.finite_moduliSpace`: the number of instantons of index zero is
  finite if it is so on each marked bundle.
* `LinearMap.sum_comp_eq_comp_sum`: sums of maps of chains.
-/

open scoped Manifold ContDiff
open Set InstantonWeb
open GaugeAnalysis.BifoldConnection

noncomputable section

/-- Sums of maps of chains are maps of chains. -/
theorem LinearMap.sum_comp_eq_comp_sum {R M N ι : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] {d : M →ₗ[R] M} {d' : N →ₗ[R] N} {s : Finset ι}
    {f : ι → M →ₗ[R] N} (h : ∀ i ∈ s, f i ∘ₗ d = d' ∘ₗ f i) :
    (∑ i ∈ s, f i) ∘ₗ d = d' ∘ₗ ∑ i ∈ s, f i := by
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i hi => LinearMap.congr_fun (h i hi) v

namespace InstantonWeb.CylinderCobordism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w S' U' w' : Set M} {a : FloerData I S U w} {b : FloerData I S' U' w'}
  {S₄ U₄ w₄ : Set (ℝ × M)}
  (X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄)

/-- **The map of chains** is the sum of its parts, if only finitely many marked bundles carry
instantons of index zero. -/
theorem chainMap_eq_sum [Finite b.CriticalClass] {κ : Type*} {s : Finset κ}
    {c : κ → MarkedConnection X.atlas U₄ w₄}
    (hs : ∀ I, X.IsInstanton I → X.HasIndex I 0 → ∃! i, i ∈ s ∧ X.IsOn (c i) I)
    (hf : ∀ i ∈ s, ∀ x y,
      Finite {q : X.ModuliSpace x y // ∃ I, Quot.mk _ I = q ∧ X.IsOn (c i) I.1}) :
    X.chainMap = ∑ i ∈ s, X.chainMapOn (c i) := by
  refine Finsupp.linearCombination_eq_sum fun x y => ?_
  refine Nat.card_eq_sum_of_existsUnique (fun q => ?_) fun i hi => hf i hi x y
  have hr : Equivalence fun T T' : X.ZeroInstanton x y => ∃ τ, T.1.1.IsIso T'.1.1 τ :=
    ⟨fun _ => ⟨_, isIso_refl _⟩, fun ⟨_, h⟩ => ⟨_, isIso_symm h⟩,
      fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, isIso_trans h h'⟩⟩
  obtain ⟨T, rfl⟩ := Quot.exists_rep q
  obtain ⟨i, ⟨hi, hT⟩, hu⟩ := hs T.1 T.2.1 T.2.2.1
  refine ⟨i, ⟨hi, T, rfl, hT⟩, fun i' ⟨hi', T', h, _, hτ, hτ'⟩ => hu i' ⟨hi', ?_⟩⟩
  obtain ⟨_, h⟩ := hr.eqvGen_iff.1 (Quot.eqvGen_exact h)
  exact ⟨_, isBundleIso_trans hτ h.1, isCompatible_trans h.1 subset_rfl hτ' h.2.2⟩

/-- **Finitely many instantons of index zero** on each of finitely many marked bundles. -/
theorem finite_moduliSpace {κ : Type*} {s : Finset κ} {c : κ → MarkedConnection X.atlas U₄ w₄}
    (hs : ∀ I, X.IsInstanton I → X.HasIndex I 0 → ∃ i ∈ s, X.IsOn (c i) I) {x : a.CriticalClass}
    {y : b.CriticalClass} (hf : ∀ i ∈ s,
      Finite {q : X.ModuliSpace x y // ∃ I, Quot.mk _ I = q ∧ X.IsOn (c i) I.1}) :
    Finite (X.ModuliSpace x y) := by
  have (i : s) := hf i i.2
  refine .of_surjective (fun p : Σ i : s,
    {q : X.ModuliSpace x y // ∃ I, Quot.mk _ I = q ∧ X.IsOn (c i) I.1} => p.2.1) fun q => ?_
  obtain ⟨T, rfl⟩ := Quot.exists_rep q
  obtain ⟨i, hi, hiT⟩ := hs T.1 T.2.1 T.2.2.1
  exact ⟨⟨⟨i, hi⟩, _, T, rfl, hiT⟩, rfl⟩

end InstantonWeb.CylinderCobordism

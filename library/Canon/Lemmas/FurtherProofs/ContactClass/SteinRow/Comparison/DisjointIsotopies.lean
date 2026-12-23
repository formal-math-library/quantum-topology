/-
Isotopies with disjoint supports.
-/
import Canon.Manifold.CompactIsotopy
import Mathlib.Topology.Separation.Hausdorff

/-!
# Isotopies in disjoint sets

Finitely many compactly supported isotopies that move points of disjoint sets only are run together.

## Main results

* `Manifold.IsCompactlySupportedIsotopy.exists_of_disjoint`.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Isotopies in disjoint sets** are run together. -/
theorem IsCompactlySupportedIsotopy.exists_of_disjoint {ι : Type*} [Finite ι] {N : ι → Set M}
    (hN : Pairwise fun i j => Disjoint (N i) (N j)) {ψ : ι → ℝ → M ≃ₘ⟮I, I⟯ M}
    (hψ : ∀ i, IsCompactlySupportedIsotopy I (ψ i)) (hψN : ∀ i t, ∀ x ∉ N i, ψ i t x = x) :
    ∃ Ψ : ℝ → M ≃ₘ⟮I, I⟯ M, IsCompactlySupportedIsotopy I Ψ ∧
      (∀ i t, ∀ x ∈ N i, Ψ t x = ψ i t x) ∧ ∀ t x, (∀ i, x ∉ N i) → Ψ t x = x := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι, ∃ Ψ : ℝ → M ≃ₘ⟮I, I⟯ M, IsCompactlySupportedIsotopy I Ψ ∧
      (∀ i ∈ s, ∀ t, ∀ x ∈ N i, Ψ t x = ψ i t x) ∧ ∀ t x, (∀ i ∈ s, x ∉ N i) → Ψ t x = x by
    obtain ⟨Ψ, h1, h2, h3⟩ := h Finset.univ
    exact ⟨Ψ, h1, fun i => h2 i (Finset.mem_univ i), fun t x hx => h3 t x fun i _ => hx i⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => Diffeomorph.refl I M ∞, ⟨contMDiff_snd, rfl, ∅, isCompact_empty,
      fun _ _ _ => rfl⟩, fun k hk => by simp at hk, fun _ _ _ => rfl⟩
  | insert i s his ih =>
    obtain ⟨Ψ, ⟨h1, h10, K, hK, hΨK⟩, h2, h3⟩ := ih
    obtain ⟨h4, h40, K', hK', hψK⟩ := hψ i
    refine ⟨fun t => (Ψ t).trans (ψ i t), ⟨h4.comp (contMDiff_fst.prodMk h1), ?_, K ∪ K',
      hK.union hK', fun t x hx => ?_⟩, fun k hk t x hx => ?_, fun t x hx => ?_⟩
    · show (Ψ 0).trans (ψ i 0) = _
      rw [h10, h40]
      rfl
    · show ψ i t (Ψ t x) = x
      rw [hΨK t x fun h => hx (Or.inl h), hψK t x fun h => hx (Or.inr h)]
    · show ψ i t (Ψ t x) = ψ k t x
      rcases Finset.mem_insert.1 hk with rfl | hks
      · rw [h3 t x fun l hl h => disjoint_left.1 (hN (ne_of_mem_of_not_mem hl his)) h hx]
      · rw [h2 k hks t x hx]
        refine hψN i t _ fun h => ?_
        by_cases hk' : ψ k t x ∈ N k
        · exact disjoint_left.1 (hN (ne_of_mem_of_not_mem hks his)) hk' h
        · have e : ψ k t x = x := (ψ k t).injective (hψN k t _ hk')
          exact hk' (by rwa [e])
    · show ψ i t (Ψ t x) = x
      rw [h3 t x fun l hl => hx l (Finset.mem_insert_of_mem hl),
        hψN i t x (hx i (Finset.mem_insert_self i s))]

end Manifold

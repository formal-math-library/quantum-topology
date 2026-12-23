/-
Links in a compact manifold with the same image.
-/
import Canon.Lemmas.Knot.OrientedImage
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Links in a compact manifold with the same image

In a compact manifold, possibly with boundary, an unoriented link is its image.  The manifold is
embedded in a Euclidean space, where the change of parameter between two curves with one image is
known; it is a change of parameter in the manifold too.

## Main result

* `Knot.Link.unorientedEquivalent_of_carrier_eq_of_compactSpace`.
-/

open Module
open scoped Manifold ContDiff

noncomputable section

namespace Knot.Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] {n : ℕ}

/-- Two links of a compact manifold with the same image are equivalent as unoriented links: they
differ by a relabelling, reversals of components and changes of parameter. -/
theorem unorientedEquivalent_of_carrier_eq_of_compactSpace (L L' : Link I M n)
    (h : L.carrier = L'.carrier) : L.UnorientedEquivalent L' := by
  obtain ⟨N, e, he, hemb, hed⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  obtain ⟨σ, hσ⟩ := exists_perm_range_subset_of_carrier_eq L L' h
  have hrange : ∀ i, Set.range ((L'.map e he hemb.injective hed) i) ⊆
      Set.range (((L.reindex σ).map e he hemb.injective hed) i) := by
    rintro i _ ⟨t, rfl⟩
    obtain ⟨s, hs⟩ := hσ i ⟨t, rfl⟩
    exact ⟨s, congrArg e hs⟩
  set k := (L.reindex σ).map e he hemb.injective hed with hk
  set k' := L'.map e he hemb.injective hed with hk'
  have hex : ∀ i, ∃ t c : ℝ, k' i 0 = k i t ∧ c ≠ 0 ∧ deriv (k' i) 0 = c • deriv (k i) t :=
    fun i => exists_ne_zero_smul_deriv_of_range_subset (k.contDiff i) (k.periodic i)
      (k.deriv_ne_zero i) (fun _ _ h => (k.injective h).2) (k'.contDiff i) (hrange i)
      (k'.deriv_ne_zero i 0)
  choose τ c hval hc hd using hex
  set ε : Fin n → Bool := fun i => decide (c i < 0) with hε
  have hφ : ∀ i, ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
      (∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) ∧
        ∀ t, k' i t = (k.reorient ε) i (φ t) := fun i => by
    refine exists_reparam_of_range_subset ((k.reorient ε).contDiff i) ((k.reorient ε).periodic i)
      ((k.reorient ε).deriv_ne_zero i) (fun _ _ h => ((k.reorient ε).injective h).2)
      (k'.contDiff i) (k'.periodic i) (k'.deriv_ne_zero i) (fun _ _ h => (k'.injective h).2)
      ?_ ?_
    · rintro _ ⟨t, rfl⟩
      obtain ⟨s, hs⟩ := hrange i ⟨t, rfl⟩
      exact ⟨flip (ε i) s, by rw [reorient_apply, flip_flip]; exact hs⟩
    · by_cases hneg : c i < 0
      · have hfun : (k.reorient ε) i = fun t => k i (-t) := by
          funext t
          simp [hε, flip, hneg]
        refine ⟨0, -τ i, ?_, -c i, by linarith, ?_⟩
        · rw [hfun]
          simp only [neg_neg]
          exact hval i
        · rw [hfun, deriv_comp_neg, neg_neg, smul_neg, neg_smul, neg_neg, hd]
      · have hfun : (k.reorient ε) i = k i := by
          funext t
          simp [hε, flip, hneg]
        refine ⟨0, τ i, ?_, c i, lt_of_le_of_ne (not_lt.1 hneg) (hc i).symm, ?_⟩
        · rw [hfun, hval]
        · rw [hfun, hd]
  choose φ hφ hpos hper hφk using hφ
  exact ⟨σ, ε, isotopic_of_reparam φ hφ hpos hper fun i t => hemb.injective (hφk i t)⟩

end Knot.Link

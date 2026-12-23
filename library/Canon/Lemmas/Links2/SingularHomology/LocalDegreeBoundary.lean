/-
The local degree of a chain depends only on its boundary, and it is one on a positive simplex.
-/
import Canon.Lemmas.Duality.ConvexChart
import Canon.Lemmas.Links2.SingularHomology.ChartDegree
import Canon.Lemmas.Links2.SingularHomology.LocalDegree
import Canon.Lemmas.Manifold.Orientation.SimplexClass

/-!
# Computing local degrees

The local degree of a chain of `ℝⁿ` depends only on its class relative to the complement of the
point.  For `n > 0` it depends only on the boundary of the chain.

## Main results

* `Published2.SingularHomology.localDegree_eq_of_homologousRel`
* `Published2.SingularHomology.localDegree_eq_of_boundary_eq`
* `Published2.SingularHomology.IsPositiveSimplex.localDegree_single`: the local degree of a multiple
  of a positive simplex.
-/

noncomputable section

namespace Published2.SingularHomology

open CategoryTheory AlgebraicTopology

variable {n : ℕ}

/-- The local degree depends only on the class of the chain. -/
theorem localDegree_eq_of_homologousRel {a : EuclideanSpace ℝ (Fin n)}
    {c c' : singularChain (EuclideanSpace ℝ (Fin n)) n} (hc : c ∈ relativeCycles ℤ {a}ᶜ n)
    (hc' : c' ∈ relativeCycles ℤ {a}ᶜ n) (h : HomologousRel {a}ᶜ c c') :
    localDegree a ⟨c, hc⟩ = localDegree a ⟨c', hc'⟩ := by
  rw [← sub_eq_zero, ← map_sub, localDegree_eq_iff, zero_smul, sub_zero]
  exact sub_mem_relativeBoundaries_int.2 h

/-- A multiple of a positively oriented simplex around the point has this multiple as degree. -/
theorem IsPositiveSimplex.localDegree_single {a : EuclideanSpace ℝ (Fin n)}
    {τ : C(stdSimplex ℝ (Fin (n + 1)), EuclideanSpace ℝ (Fin n))}
    (h : IsPositiveSimplex (OpenPartialHomeomorph.refl _) a τ) (k : ℤ) :
    ∃ hk : Finsupp.single (SingularSimplex.ofMap τ) k ∈ relativeCycles ℤ {a}ᶜ n,
      localDegree a ⟨_, hk⟩ = k := by
  obtain ⟨v, hv, t, b, -, ht, hvt, hb, -, e⟩ := h.exists_affineSimplexOn
  have hk : Finsupp.single (SingularSimplex.ofMap τ) k ∈ relativeCycles ℤ {a}ᶜ n := by
    rw [e]
    exact mem_relativeCycles_int.2 (singularChainBoundary_single_affineSimplexOn_mem_compl
      (hg := (OpenPartialHomeomorph.refl _).continuousOn_symm) (Set.injOn_id _) v hv b hb k
      (Set.singleton_subset_iff.2 ⟨_, affine_mem_openSimplex v ht, hvt⟩))
  refine ⟨hk, (localDegree_eq_iff_homologousRel h.isOrientationCycleAt).2 ?_⟩
  rw [Finsupp.smul_single_one]
  exact HomologousRel.refl _ _

/-- A chain without boundary bounds. -/
theorem exists_boundary_eq_of_boundary_eq_zero
    {c : singularChain (EuclideanSpace ℝ (Fin (n + 1))) (n + 1)}
    (hc : singularChainBoundary _ (n + 1) c = 0) :
    ∃ w, singularChainBoundary (EuclideanSpace ℝ (Fin (n + 1))) (n + 2) w = c := by
  have : ContractibleSpace (Set.univ : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    (Homeomorph.Set.univ _).contractibleSpace
  obtain ⟨w, -, hw⟩ := exists_boundary_eq_of_contractibleSpace
    (S := (Set.univ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    ((mem_singularChainsIn_iff c).2 fun _ _ _ => trivial) hc
  exact ⟨w, hw⟩

/-- The local degree depends only on the boundary of the chain. -/
theorem localDegree_eq_of_boundary_eq {a : EuclideanSpace ℝ (Fin (n + 1))}
    {c c' : relativeCycles ℤ ({a}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1)}
    (h : singularChainBoundary (EuclideanSpace ℝ (Fin (n + 1))) (n + 1) c.1 =
      singularChainBoundary _ (n + 1) c'.1) : localDegree a c = localDegree a c' := by
  obtain ⟨w, hw⟩ := exists_boundary_eq_of_boundary_eq_zero
    (c := (c - c').1) ((map_sub (singularChainBoundary _ (n + 1)) _ _).trans (sub_eq_zero.2 h))
  rw [← sub_eq_zero, ← map_sub, localDegree_eq_iff, zero_smul, sub_zero]
  refine Submodule.mem_sup_left ⟨w, ?_⟩
  rw [← hw, ← d_int]
  rfl

end Published2.SingularHomology

end

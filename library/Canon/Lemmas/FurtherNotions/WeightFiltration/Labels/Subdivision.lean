/-
Subdivision of total cycles.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Labels.Duality
import Canon.Lemmas.SingularHomology.SmallChainMap

/-!
# Subdivision of total cycles

A total cycle of the levels of an augmented semi-simplicial space can be subdivided until its
simplices are small, without a change of the value of a cocycle on its image.
-/

open AlgebraicTopology CategoryTheory Finsupp Simplicial SingularSubdivision Topology

noncomputable section

namespace FurtherNotions.WeightFiltration

section

variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T] {n : ℕ}

/-- The `k`-th subdivision of singular chains. -/
def subdivide (S : Type) [TopologicalSpace S] (k q : ℕ) :
    singularChain S q →ₗ[ℤ] singularChain S q :=
  (chainEquiv (TopCat.of S) q).symm.toLinearMap ∘ₗ
    ((Sd S q) ^ k : Module.End ℤ (SChain S q)) ∘ₗ (chainEquiv (TopCat.of S) q).toLinearMap

/-- The subdivision as a chain of continuous maps. -/
theorem chainEquiv_subdivide (k q : ℕ) (c : singularChain S q) :
    chainEquiv (TopCat.of S) q (subdivide S k q c) =
      (Sd S q)^[k] (chainEquiv (TopCat.of S) q c) := by
  rw [← Module.End.pow_apply]
  exact LinearEquiv.apply_symm_apply _ _

/-- The boundary of a chain of continuous maps. -/
theorem chainEquiv_simplexSum (q : ℕ) (c : singularChain S (q + 1)) :
    chainEquiv (TopCat.of S) q (simplexSum S q c) =
      sbdry S q (chainEquiv (TopCat.of S) (q + 1) c) :=
  chainEquiv_intBoundary (TopCat.of S) q c

/-- Subdivision commutes with the boundary. -/
theorem simplexSum_subdivide (k q : ℕ) (c : singularChain S (q + 1)) :
    simplexSum S q (subdivide S k (q + 1) c) = subdivide S k q (simplexSum S q c) := by
  refine (chainEquiv (TopCat.of S) q).injective ?_
  rw [chainEquiv_simplexSum, chainEquiv_subdivide, chainEquiv_subdivide, chainEquiv_simplexSum,
    sbdry_Sd_iterate]

/-- The alternating sum of the images of a chain of continuous maps. -/
theorem chainEquiv_alternatingSum (e : Fin n → C(S, T)) (q : ℕ) (c : singularChain S q) :
    chainEquiv (TopCat.of T) q (alternatingSum (fun j => singularSimplexMap q (e j)) c) =
      ∑ j : Fin n, (-1 : ℤ) ^ (j : ℕ) • push (e j) q (chainEquiv (TopCat.of S) q c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv, smul_add, Finset.sum_add_distrib]
  | single σ m =>
    rw [← smul_single_one σ m]
    simp only [map_smul, alternatingSum_single, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_comm, chainEquiv_single, chainEquiv_single, push_single]
    rfl

/-- Subdivision commutes with alternating sums of images. -/
theorem alternatingSum_subdivide (e : Fin n → C(S, T)) (k q : ℕ) (c : singularChain S q) :
    alternatingSum (fun j => singularSimplexMap q (e j)) (subdivide S k q c) =
      subdivide T k q (alternatingSum (fun j => singularSimplexMap q (e j)) c) := by
  refine (chainEquiv (TopCat.of T) q).injective ?_
  rw [chainEquiv_alternatingSum, chainEquiv_subdivide, chainEquiv_subdivide,
    chainEquiv_alternatingSum, ← Module.End.pow_apply (Sd T q), map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Module.End.pow_apply]
  exact congrArg _ (Function.Semiconj.iterate_right (f := push (e j) q)
    (fun c => push_Sd (e j) c) k _)

/-- The boundary of an alternating sum of images. -/
theorem simplexSum_alternatingSum (e : Fin n → C(S, T)) {q : ℕ} (c : singularChain S (q + 1)) :
    simplexSum T q (alternatingSum (fun j => singularSimplexMap (q + 1) (e j)) c) =
      alternatingSum (fun j => singularSimplexMap q (e j)) (simplexSum S q c) := by
  refine alternatingSum_comm ?_ c
  exact fun i j σ => δ_singularSimplexMap q (e j) i σ

/-- A cocycle has the same value on a cycle and on its subdivision. -/
theorem linearCombination_subdivide {i : ℕ} {a : singularCochain S ℚ i}
    (ha : singularCoboundary ℚ S ℚ i a = 0) (k : ℕ) {c : singularChain S i}
    (hc : singularChainBoundary S i c = 0) :
    linearCombination ℤ a (subdivide S k i c) = linearCombination ℤ a c := by
  have h : simplexSum S i ((chainEquiv (TopCat.of S) (i + 1)).symm
      (Dsum S i k (chainEquiv (TopCat.of S) i c))) = c - subdivide S k i c := by
    refine (chainEquiv (TopCat.of S) i).injective ?_
    rw [chainEquiv_simplexSum, LinearEquiv.apply_symm_apply, map_sub, chainEquiv_subdivide]
    cases i with
    | zero => exact sbdry_Dsum_zero k _
    | succ i =>
      rw [← sbdry_Dsum, ← chainEquiv_simplexSum, show simplexSum S i c = 0 from hc, map_zero,
        map_zero, add_zero]
  have h2 := congrArg (linearCombination ℤ a) h
  rw [← linearCombination_singularCoboundary, ha, map_sub, linearCombination_zero] at h2
  exact (sub_eq_zero.1 h2.symm).symm

/-- The simplices of the subdivisions of a chain get small. -/
theorem eventually_subdivide {N : S → Set S} (hN : ∀ x, N x ∈ 𝓝 x) {q : ℕ} (c : singularChain S q) :
    ∀ᶠ k in Filter.atTop, ∀ σ ∈ (subdivide S k q c).support, ∃ x, ∀ t,
      SingularSimplex.toMap σ t ∈ N x := by
  have hc : ⋃ V ∈ Set.range N, interior V = Set.univ := Set.eq_univ_of_forall fun x =>
    Set.mem_biUnion ⟨x, rfl⟩ (mem_interior_iff_mem_nhds.2 (hN x))
  set c' := chainEquiv (TopCat.of S) q c with hc'
  filter_upwards [Filter.eventually_ge_atTop
    (c'.support.sup (SingularSubdivision.depth (Set.range N)))] with k hk σ hσ
  have h : SmallSupp (Set.range N) ((Sd S q)^[k] c') := by
    rw [← Finsupp.sum_single c', Finsupp.sum, ← Module.End.pow_apply, map_sum]
    refine smallSupp_sum _ _ fun τ hτ => ?_
    rw [← smul_single_one, map_smul, Module.End.pow_apply]
    exact (smallSupp_Sd_iterate hc τ ((Finset.le_sup hτ).trans hk)).zsmul _
  rw [mem_support_chainEquiv, chainEquiv_subdivide] at hσ
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := h _ hσ
  exact ⟨x, fun t => hx ⟨t, rfl⟩⟩

end

variable {Y : ℕ → Type} [∀ p, TopologicalSpace (Y p)] {d : ∀ p, Fin (p + 1) → C(Y (p + 1), Y p)}

/-- **Small total cycles.**  A total cycle can be replaced by one whose simplices are small, without
a change of the value of a cocycle on its image. -/
theorem exists_isTotalCycle_small
    (hd : ∀ (p : ℕ) (i j : Fin (p + 1)), i ≤ j → ∀ x,
      d p i (d (p + 1) j.succ x) = d p j (d (p + 1) i.castSucc x))
    {w : ∀ p q, singularChain (Y (p + 1)) q} (hw : IsTotalCycle d w) {r i : ℕ}
    (hr : ∀ p q, w p q ≠ 0 → p < r ∧ p + q = i) {a : singularCochain (Y 0) ℚ i}
    (ha : singularCoboundary ℚ _ ℚ i a = 0) {N : ∀ p, Y (p + 1) → Set (Y (p + 1))}
    (hN : ∀ p x, N p x ∈ 𝓝 x) :
    ∃ w', IsTotalCycle d w' ∧ (∀ p q, w' p q ≠ 0 → p < r ∧ p + q = i) ∧
      (∀ p q, ∀ σ ∈ (w' p q).support, ∃ x, ∀ t, SingularSimplex.toMap σ t ∈ N p x) ∧
        linearCombination ℤ a (faceSum d 0 i (w' 0 i)) =
          linearCombination ℤ a (faceSum d 0 i (w 0 i)) := by
  have h : ∀ᶠ k in Filter.atTop, ∀ p ∈ Finset.range r, ∀ σ ∈ (subdivide (Y (p + 1)) k (i - p)
      (w p (i - p))).support, ∃ x, ∀ t, SingularSimplex.toMap σ t ∈ N p x :=
    (Filter.eventually_all_finset _).2 fun p _ => eventually_subdivide (hN p) _
  obtain ⟨k, hk⟩ := h.exists
  refine ⟨fun p q => subdivide (Y (p + 1)) k q (w p q), fun p q => ?_, fun p q h => ?_,
    fun p q σ hσ => ?_, ?_⟩
  · rw [simplexSum_subdivide, hw, alternatingSum_subdivide]
  · exact hr p q fun h' => h ((congrArg _ h').trans (map_zero _))
  · by_cases h' : w p q = 0
    · simp [h'] at hσ
    · obtain ⟨h1, h2⟩ := hr p q h'
      obtain rfl : q = i - p := by omega
      exact hk p (Finset.mem_range.2 h1) σ hσ
  · rw [alternatingSum_subdivide]
    refine linearCombination_subdivide ha k ?_
    cases i with
    | zero => rfl
    | succ i =>
      change simplexSum _ i (faceSum d 0 (i + 1) _) = 0
      rw [simplexSum_alternatingSum, hw]
      refine alternatingSum_alternatingSum (fun j l h σ => ?_) _
      exact SingularSimplex.ext_toMap fun _ => hd 0 j l h _

end FurtherNotions.WeightFiltration

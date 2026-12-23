import Canon.Lemmas.Links2.LocalCoefficients.Acyclic
import Canon.Lemmas.Links2.LocalCoefficients.Map

/-!
# Acyclic pairs of subspaces in terms of chains of the whole space

Let `V` and `S` be subsets of a space `X` with a system `L` of local coefficients. Whether the pair
of the subspace `V` and its part in `S` is acyclic for the restriction of `L` can be seen on the
singular chains of `X` that lie in `V`.

## Main results

* `Published2.LocalCoefficients.range_map_inclusion`: the chains of the subspace `V` are the chains
  of `X` that lie in `V`.
* `Published2.LocalCoefficients.isAcyclicPair_inclusion_iff`: acyclic pairs.
-/

universe u v w

open CategoryTheory

namespace Published2.LocalCoefficients

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X] (L : LocalSystem.{u, v, w} R X)
  (V : Set X)

/-- The inclusion of a subspace. -/
abbrev inclusion : C(V, X) := ⟨Subtype.val, continuous_subtype_val⟩

variable {V}

/-- The chain map of the inclusion keeps the coefficients. -/
theorem map_inclusion_apply {n : ℕ} (c : Chain (pullback (inclusion V) L) n)
    (σ : C(stdSimplex ℝ (Fin (n + 1)), V)) :
    map (inclusion V) (𝟙 (pullback (inclusion V) L)) n c ((inclusion V).comp σ) = c σ := by
  classical
  induction c using DFinsupp.induction with
  | h0 =>
    rw [map_zero]
    rfl
  | ha τ a c _ _ ih =>
    rw [map_add, DFinsupp.add_apply, DFinsupp.add_apply, ih]
    refine congrArg (· + c σ) ?_
    refine (congrArg (fun d : Chain L n => d ((inclusion V).comp σ)) (map_single _ _ τ a)).trans ?_
    by_cases h : σ = τ
    · subst h
      have e : (DFinsupp.single σ a : Chain (pullback (inclusion V) L) n) σ = a :=
        DFinsupp.single_eq_same
      exact DFinsupp.single_eq_same.trans e.symm
    · have h' : (inclusion V).comp σ ≠ (inclusion V).comp τ := fun h' =>
        h (ContinuousMap.ext fun t => Subtype.ext (DFunLike.congr_fun h' t))
      have e : (DFinsupp.single τ a : Chain (pullback (inclusion V) L) n) σ = 0 :=
        DFinsupp.single_eq_of_ne h
      exact (DFinsupp.single_eq_of_ne h').trans e.symm

/-- The chains of the subspace `V` are the chains of `X` that lie in `V`. -/
theorem range_map_inclusion (n : ℕ) :
    LinearMap.range (map (inclusion V) (𝟙 (pullback (inclusion V) L)) n) = chainsIn L V n := by
  classical
  refine le_antisymm ?_ fun c hc => ?_
  · rintro _ ⟨c, rfl⟩
    exact map_mem_chainsIn (A := Set.univ) _ (fun x _ => x.2) fun σ _ => Set.subset_univ _
  · rw [← DFinsupp.sum_single (f := c)]
    refine Submodule.sum_mem _ fun σ hσ => ?_
    have h := hc σ (DFinsupp.mem_support_iff.1 hσ)
    let τ : C(stdSimplex ℝ (Fin (n + 1)), V) :=
      ⟨fun t => ⟨σ t, h ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩
    exact ⟨DFinsupp.single τ (c σ), map_single _ _ τ _⟩

/-- A chain of the subspace `V` lies in `S` when it does so in `X`. -/
theorem map_inclusion_mem_chainsIn_iff {S : Set X} {n : ℕ}
    (c : Chain (pullback (inclusion V) L) n) :
    map (inclusion V) (𝟙 (pullback (inclusion V) L)) n c ∈ chainsIn L S n ↔
      c ∈ chainsIn (pullback (inclusion V) L) ((↑) ⁻¹' S) n := by
  refine ⟨fun h σ hσ => ?_, fun h => map_mem_chainsIn _ (Set.mapsTo_preimage _ _) h⟩
  have := h ((inclusion V).comp σ) (by rwa [map_inclusion_apply])
  rintro _ ⟨x, rfl⟩
  exact this ⟨x, rfl⟩

/-- The pair of a subspace `V` and its part in `S` is acyclic exactly if every chain that lies in
`V` and has its boundary in `S` differs from the boundary of a chain in `V` by a chain in `S`. -/
theorem isAcyclicPair_inclusion_iff {S : Set X} :
    IsAcyclicPair (pullback (inclusion V) L) ((↑) ⁻¹' S) ↔
      (∀ c ∈ chainsIn L V 0, ∃ b ∈ chainsIn L V 1, c - boundary L 0 b ∈ chainsIn L S 0) ∧
        ∀ n, ∀ c ∈ chainsIn L V (n + 1), boundary L n c ∈ chainsIn L S n →
          ∃ b ∈ chainsIn L V (n + 2), c - boundary L (n + 1) b ∈ chainsIn L S (n + 1) := by
  have h (n : ℕ) (c : Chain L n) : c ∈ chainsIn L V n ↔
      ∃ d, map (inclusion V) (𝟙 (pullback (inclusion V) L)) n d = c := by
    rw [← range_map_inclusion, LinearMap.mem_range]
  have hsub (n : ℕ) (c : Chain L n) (b : Chain L (n + 1)) :
      c - boundary L n b ∈ chainsIn L S n ↔ boundary L n b - c ∈ chainsIn L S n :=
    sub_mem_comm_iff
  simp only [isAcyclicPair_iff, hsub, h, forall_exists_index, forall_apply_eq_imp_iff,
    exists_exists_eq_and, boundary_map, ← map_sub, map_inclusion_mem_chainsIn_iff]

end Published2.LocalCoefficients

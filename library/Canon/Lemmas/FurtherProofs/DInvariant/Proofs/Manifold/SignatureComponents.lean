import Canon.AlgebraicTopology.RelativeSum

/-!
# Additivity of the signature over components

Let a closed oriented 4-manifold `W` be the union of finitely many disjoint open subsets `U i`.
The sum of the images of fundamental cycles of the pieces is a fundamental cycle of `W`, and the
restriction of cocycles to the pieces is surjective; so the intersection form of `W` and the
orthogonal sum of those of the pieces have a common pull-back.
-/

open AlgebraicTopology TopologicalSpace

open scoped Manifold

noncomputable section

namespace FurtherProofs.DInvariant.Manifold

/-- A piece of a finite open partition is open and closed. -/
theorem isClopen_of_pairwise_disjoint {X ι : Type*} [TopologicalSpace X] (U : ι → Opens X)
    (hd : Pairwise fun i j => Disjoint (U i : Set X) (U j)) (hc : ∀ x, ∃ i, x ∈ U i) (i : ι) :
    IsClopen (U i : Set X) := by
  refine ⟨isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun x hx => ?_), (U i).2⟩
  obtain ⟨j, hj⟩ := hc x
  exact ⟨U j, Set.subset_compl_iff_disjoint_right.2 (hd fun h => hx (h ▸ hj)), (U j).2, hj⟩

/-- Relative cocycles on finitely many disjoint open and closed pieces are the restrictions of one
relative cocycle of the whole space. -/
theorem exists_forall_relativeCocycleMap_eq {R : Type*} [CommRing R] {A : Type*} [AddCommGroup A]
    [Module R A] {Y : Type} [TopologicalSpace Y] {ι : Type*} [Fintype ι] {X : ι → Type}
    [∀ i, TopologicalSpace (X i)] {n : ℕ} (f : ∀ i, C(X i, Y))
    (hf : ∀ i, Topology.IsEmbedding (f i)) (hcl : ∀ i, IsClopen (Set.range (f i)))
    (hd : Pairwise fun i j => Disjoint (Set.range (f i)) (Set.range (f j))) {S : ∀ i, Set (X i)}
    {T : Set Y} (hmaps : ∀ i, Set.MapsTo (f i) (S i) T) (hsub : ∀ i, f i ⁻¹' T ⊆ S i)
    (φ : ∀ i, relativeCocycles R (X i) A (S i) n) :
    ∃ ψ : relativeCocycles R Y A T n,
      ∀ i, relativeCocycleMap R A n (f i) (hmaps i) ψ = φ i := by
  classical
  refine ⟨∑ i, relativeCocycleExtend R A n (f i) (hf i) (hcl i) (hsub i) (φ i), fun j => ?_⟩
  rw [map_sum, Finset.sum_eq_single j (fun i _ hij => ?_)
    (fun h => absurd (Finset.mem_univ j) h)]
  · exact Subtype.ext (singularCochainMap_singularCochainExtend (R := R) n (f j) (hf j).injective _)
  refine Subtype.ext (funext fun σ => singularCochainExtend_apply_of_not_exists (R := R) n (f i) _ _
    fun ⟨τ, hτ⟩ => ?_)
  obtain ⟨s₀⟩ : Nonempty (stdSimplex ℝ (Fin (n + 1))) := inferInstance
  have h := congrArg (fun ρ => SingularSimplex.toMap ρ s₀) hτ
  simp only [toMap_toSSet_map] at h
  exact Set.disjoint_left.1 (hd hij) (Set.mem_range_self _) ⟨_, h.symm⟩

end FurtherProofs.DInvariant.Manifold

end

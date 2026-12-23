import Canon.HomologyTheories.Proofs.Model.DisjointUnion
import Canon.Lemmas.FurtherTheory.GluedHomology.DisjointUnion

/-!
# Disjoint covers of a manifold of a class

Embeddings with pairwise disjoint images that cover their target exhibit it as a disjoint union
of their sources in the category of manifolds of a class:
`FurtherTheory.GluedHomology.Mfld.isDisjointUnion_of_cover`.
-/

universe u

open CategoryTheory Set Topology FactorizationHomology InfinityCat HomologyTheories

noncomputable section

namespace FurtherTheory.GluedHomology.Mfld

variable {n : ℕ} {P : ManifoldClass.{u} n}

/-- Embeddings with pairwise disjoint images that cover a manifold of the class exhibit it as a
disjoint union of their sources. -/
theorem isDisjointUnion_of_cover {ι : Type} [Finite ι] {M : ι → Mfld P} {S : Mfld P}
    (k : ∀ i, M i ⟶ S) (hd : Pairwise fun i j => Disjoint (range (k i).1) (range (k j).1))
    (hc : ⋃ i, range (k i).1 = univ) : IsDisjointUnion (forget P) M S k := by
  have hcl : ∀ i, IsClosedEmbedding (k i).1 := fun i => by
    refine ⟨(k i).2, ?_⟩
    have he : range (k i).1 = (⋃ j ∈ {j | j ≠ i}, range (k j).1)ᶜ := by
      ext x
      refine ⟨fun hx hx' => ?_, fun hx => ?_⟩
      · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx'
        exact disjoint_left.1 (hd hj) hxj hx
      · obtain ⟨j, hj⟩ := mem_iUnion.1 (hc.symm ▸ mem_univ x : x ∈ ⋃ j, range (k j).1)
        by_cases hji : j = i
        · exact hji ▸ hj
        · exact absurd (mem_iUnion₂.2 ⟨j, hji, hj⟩) hx
    rw [he]
    exact (isOpen_biUnion fun j _ => (Hom.isOpenEmbedding (k j)).isOpen_range).isClosed_compl
  refine ⟨fun i => (k i).2.injective, hd, hc, fun Z => ?_,
    fun Z f _ hfd => exists_hom_of_cover k hd hc f hfd⟩
  have hφ : Continuous fun (g : S ⟶ Z) (i : ι) => k i ≫ g :=
    continuous_pi fun i => (continuous_comp _ _ _).comp (continuous_const.prodMk continuous_id)
  refine ⟨IsInducing.of_comp hφ (continuous_pi fun i =>
    (continuous_val (M i) Z).comp (continuous_apply i))
    ((isInducing_comp_of_cover (fun i => (k i).1) hcl hc).comp ⟨rfl⟩), fun g g' h => ?_⟩
  refine Hom.ext fun x => ?_
  obtain ⟨i, y, rfl⟩ := mem_iUnion.1 (hc.symm ▸ mem_univ x : x ∈ ⋃ i, range (k i).1)
  exact congrArg (fun u => u.1 y) (congrFun h i)

end FurtherTheory.GluedHomology.Mfld

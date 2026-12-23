import Canon.Lemmas.FurtherTheory.GluedHomology.DisjointUnion

/-!
# Disjoint covers of a manifold of a class

Finitely many embeddings with pairwise disjoint images that cover their target exhibit it as a
disjoint union of their sources in the category of manifolds of a class.

## Main results

* `FurtherNotions.GluedExcision.isDisjointUnion_of_cover`
-/

universe u

open CategoryTheory Set Topology InfinityCat
open FurtherTheory.GluedHomology FurtherTheory.GluedHomology.Mfld

namespace FurtherNotions.GluedExcision

variable {n : ℕ} {P : ManifoldClass.{u} n}

/-- Embeddings with pairwise disjoint images that cover a manifold of the class exhibit it as a
disjoint union of their sources. -/
theorem isDisjointUnion_of_cover {ι : Type} [Finite ι] {M : ι → Mfld P} {S : Mfld P}
    (k : ∀ i, M i ⟶ S) (hd : Pairwise fun i j => Disjoint (range (k i).1) (range (k j).1))
    (hc : ⋃ i, range (k i).1 = univ) : IsDisjointUnion (forget P) M S k := by
  obtain ⟨D, inc, -, -, hd', hc', hemb, hdesc⟩ :=
    exists_isDisjointUnion (U := forget P) continuous_comp (fun _ => True)
      (let ⟨S₀, _, h, hu⟩ := exists_empty P; ⟨S₀, trivial, h, hu⟩)
      (fun A B _ _ => let ⟨S, inl, inr, h⟩ := exists_sum A B; ⟨S, inl, inr, trivial, h⟩)
      ι M fun _ => trivial
  obtain ⟨φ, hφ⟩ := hdesc S k (fun i => (k i).2.injective) hd
  obtain ⟨ψ, hψ⟩ := exists_hom_of_cover k hd hc inc hd'
  have hψφ : ψ ≫ φ = 𝟙 S := Hom.ext fun x => by
    obtain ⟨i, y, rfl⟩ := mem_iUnion.1 (hc.symm ▸ mem_univ x : x ∈ ⋃ i, range (k i).1)
    exact congrArg (fun g : M i ⟶ S => g.1 y) (show k i ≫ ψ ≫ φ = k i by
      rw [← Category.assoc, hψ, hφ])
  refine ⟨fun i => (k i).2.injective, hd, hc, fun Z => ?_,
    fun Z f _ hfd => exists_hom_of_cover k hd hc f hfd⟩
  have hcont : ∀ {A B : Mfld P} (g : A ⟶ B), Continuous fun h : B ⟶ Z => g ≫ h := fun g =>
    (continuous_comp _ _ Z).comp (continuous_const.prodMk continuous_id)
  have hleft : IsEmbedding fun g : S ⟶ Z => φ ≫ g :=
    Function.LeftInverse.isEmbedding (f := fun g : D ⟶ Z => ψ ≫ g)
      (fun g => (Category.assoc ψ φ g).symm.trans (by rw [hψφ, Category.id_comp]))
      (hcont ψ) (hcont φ)
  have hcomp : (fun (g : S ⟶ Z) (i : ι) => k i ≫ g) =
      (fun (g : D ⟶ Z) (i : ι) => inc i ≫ g) ∘ fun g => φ ≫ g :=
    funext₂ fun g i => by rw [← hφ i]; exact Category.assoc _ _ _
  exact hcomp ▸ (hemb Z).comp hleft

end FurtherNotions.GluedExcision

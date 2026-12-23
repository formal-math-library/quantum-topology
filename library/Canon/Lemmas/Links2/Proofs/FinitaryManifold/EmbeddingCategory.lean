/-
The topological category of finitary manifolds of the proofs and the official ones.
-/
import Canon.Geometry.Manifold.Topological.EmbeddingCategory
import Canon.HomologyTheories.Proofs.Model.Category

/-!
# Finitary manifolds and embeddings

`HomologyTheories.MfldCat n` is the category of finitary topological manifolds of dimension `n` and
embeddings, with the compact-open topology on the embeddings.  The official `TopMfld n` has the same
manifolds, of the universe zero, and their open embeddings; by invariance of domain every embedding
is open, so the two are isomorphic, and the spaces of embeddings are homeomorphic.  In every
universe the spaces of embeddings are also the official `FactorizationHomology.Emb`.

## Main definitions and statements

* `Published2.Links.FinitaryManifold.isFinitaryManifold_iff`: the two notions of a finitary manifold
  agree.
* `Published2.Links.FinitaryManifold.topMfldEquiv`: the isomorphism of categories.
* `Published2.Links.FinitaryManifold.homHomeomorph`: it is a homeomorphism on spaces of embeddings.
* `Published2.Links.FinitaryManifold.homHomeomorphEmb`: the comparison in every universe.
-/

open CategoryTheory TopologicalSpace Topology HomologyTheories

namespace Published2.Links.FinitaryManifold

universe u

/-- The definition of a finitary manifold with covers indexed by `Fin m` agrees with the one with
covers indexed by any finite type. -/
theorem isFinitaryManifold_iff {n : ℕ} {X : Type u} [TopologicalSpace X] :
    FactorizationHomology.IsFinitaryManifold n X ↔ TopologicalSpace.IsFinitaryManifold n X := by
  have key : ∀ {ι : Type} (U : ι → Opens X) (s : Finset ι),
      (⋂ i ∈ s, (U i : Set X)) = ((s.inf U : Opens X) : Set X) := fun U s => by
    rw [Opens.coe_finset_inf, Finset.inf_eq_iInf]
    rfl
  constructor
  · rintro ⟨h, m, U, hU, hs⟩
    refine ⟨h, Fin m, inferInstance, U, hU, fun s hs' hne => ?_⟩
    have := hs s hs' (key U s ▸ hne)
    rwa [key] at this
  · rintro ⟨h, ι, _, U, hU, hs⟩
    let e := (Fintype.equivFin ι).symm
    refine ⟨h, _, U ∘ e, e.iSup_comp.trans hU, fun s hs' hne => ?_⟩
    have hk : (⋂ i ∈ s, ((U ∘ e) i : Set X)) =
        (((s.map e.toEmbedding).inf U : Opens X) : Set X) := by
      rw [key, Finset.inf_map]
      rfl
    rw [hk] at hne ⊢
    exact hs _ hs'.map hne

/-- The finitary manifolds and embeddings of the proofs, in the universe zero, form the official
category of finitary manifolds and open embeddings.  The isomorphism keeps the underlying spaces and
maps. -/
@[simps functor_obj_carrier]
def topMfldEquiv (n : ℕ) : MfldCat.{0} n ≌ TopMfld n where
  functor :=
    { obj := fun M => ⟨M, isFinitaryManifold_iff.1 M.2⟩
      map := fun f => ⟨f.1, f.isOpenEmbedding⟩ }
  inverse :=
    { obj := fun M => ⟨TopCat.of M, isFinitaryManifold_iff.2 M.isFinitaryManifold⟩
      map := fun f => ⟨f.1, f.2.isEmbedding⟩ }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- The isomorphism of categories is a homeomorphism from the space of embeddings of one manifold in
another, with the compact-open topology, to the official one. -/
def homHomeomorph {n : ℕ} (M N : MfldCat.{0} n) :
    (M ⟶ N) ≃ₜ ((topMfldEquiv n).functor.obj M ⟶ (topMfldEquiv n).functor.obj N) where
  toFun := (topMfldEquiv n).functor.map
  invFun f := ⟨f.1, f.2.isEmbedding⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (MfldCat.continuous_val M N).subtype_mk _
  continuous_invFun := MfldCat.continuous_iff.2 continuous_subtype_val

/-- In every universe, the morphisms of the category of the proofs from one finitary manifold to
another form the official space of embeddings. -/
def homHomeomorphEmb {n : ℕ} (M N : MfldCat.{u} n) : (M ⟶ N) ≃ₜ FactorizationHomology.Emb M N :=
  Homeomorph.refl _

end Published2.Links.FinitaryManifold

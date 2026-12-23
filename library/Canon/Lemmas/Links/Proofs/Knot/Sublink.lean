import Canon.Lemmas.Links.Proofs.Knot.LinkOperations
import Canon.Other.Proofs.Knot.Link.Sublink
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Sublinks of links in two parametrisations

A sublink `Knot.Link.sublink` is taken along an injection of index sets, which also numbers its
components; a sublink `Canon.Link.sublink` is given by a set of components, which are numbered in
increasing order. Under the bijection `Published.Links.Knot.linkEquiv` of the two kinds of link, the
second is the first along the increasing enumeration of the set, and the first is the second on the
range of the injection, up to the numbering of the components.

## Main results

* `Published.Links.Knot.linkEquiv_sublink`: a set of components, numbered in increasing order, gives
  the same sublink for both kinds of link.
* `Published.Links.Knot.exists_linkEquiv_reindex_sublink`: the sublink along any injection is the
  sublink on its range, after a relabelling of the components.
* `Published.Links.Knot.linkEquiv_sublink_eq_iff`: no relabelling is needed exactly when the
  injection is increasing.
-/

noncomputable section

open scoped Manifold
open Real Finset

namespace Published.Links.Knot

variable {m n : ℕ}

/-- The sublink `Canon.Link.sublink` on a set `C` of components is the sublink `Knot.Link.sublink`
along the increasing enumeration of `C`: the bijection `linkEquiv` of the two kinds of link carries
one to the other. -/
theorem linkEquiv_sublink
    (L : _root_.Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (C : Finset (Fin n)) :
    linkEquiv ⟨C.card, L.sublink (C.orderEmbOfFin rfl).toEmbedding⟩ =
      Canon.Link.sublink (linkEquiv ⟨n, L⟩) C := rfl

/-- The sublink `Knot.Link.sublink` along an increasing injection is the sublink
`Canon.Link.sublink` on its range. -/
theorem linkEquiv_sublink_of_strictMono
    (L : _root_.Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    {f : Fin m ↪ Fin n} (hf : StrictMono f) :
    linkEquiv ⟨m, L.sublink f⟩ = Canon.Link.sublink (linkEquiv ⟨n, L⟩) (univ.map f) := by
  have key (C : Finset (Fin n)) (hm : C.card = m) (hC : ∀ i, f i ∈ C) :
      linkEquiv ⟨m, L.sublink f⟩ =
        linkEquiv ⟨C.card, L.sublink (C.orderEmbOfFin rfl).toEmbedding⟩ := by
    subst hm
    rw [show f = (C.orderEmbOfFin rfl).toEmbedding from
      DFunLike.coe_injective (orderEmbOfFin_unique rfl hC hf)]
  exact key (univ.map f) (by simp) (by simp)

/-- The sublink `Knot.Link.sublink` along an injection is the sublink `Canon.Link.sublink` on its
range, once its components are relabelled in increasing order. -/
theorem exists_linkEquiv_reindex_sublink
    (L : _root_.Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (f : Fin m ↪ Fin n) :
    ∃ σ : Equiv.Perm (Fin m), StrictMono (f ∘ σ) ∧
      linkEquiv ⟨m, (L.sublink f).reindex σ⟩ =
        Canon.Link.sublink (linkEquiv ⟨n, L⟩) (univ.map f) := by
  have hσ : StrictMono (f ∘ Tuple.sort f) :=
    (Tuple.monotone_sort f).strictMono_of_injective (f.injective.comp (Tuple.sort f).injective)
  have hr : univ.map ((Tuple.sort f).toEmbedding.trans f) = univ.map f := by
    rw [← map_map, map_univ_equiv]
  exact ⟨Tuple.sort f, hσ, (linkEquiv_sublink_of_strictMono L hσ).trans
    (congrArg (Canon.Link.sublink (linkEquiv ⟨n, L⟩)) hr)⟩

/-- The sublink `Knot.Link.sublink` along an injection is the sublink `Canon.Link.sublink` on its
range, with the same numbering of the components, exactly when the injection is increasing. -/
theorem linkEquiv_sublink_eq_iff
    (L : _root_.Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (f : Fin m ↪ Fin n) :
    linkEquiv ⟨m, L.sublink f⟩ = Canon.Link.sublink (linkEquiv ⟨n, L⟩) (univ.map f) ↔
      StrictMono f := by
  refine ⟨fun h => ?_, linkEquiv_sublink_of_strictMono L⟩
  obtain ⟨σ, hσ, h'⟩ := exists_linkEquiv_reindex_sublink L f
  have he : L.sublink f = (L.sublink f).reindex σ :=
    eq_of_heq (Sigma.mk.inj (linkEquiv.injective (h.trans h'.symm))).2
  have hf : ⇑f = f ∘ σ := funext fun i =>
    (L.injective (congrArg (fun K => K i 0) he : L (f i) 0 = L (f (σ i)) 0)).1
  rwa [hf]

end Published.Links.Knot

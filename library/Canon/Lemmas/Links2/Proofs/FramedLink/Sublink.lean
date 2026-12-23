/-
Sublinks of framed links given by curves with a vector field and by tubes.
-/
import Canon.Lemmas.SharedLemmasB.Proofs.FramedSublink
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.ComponentMoves

/-!
# Two notions of a sublink

A `FramedLink` is a family of disjoint closed tubes, each with a ribbon in it, and
`FramedLink.sublink` keeps the tubes with labels in a set.  A `Canon.FramedLink` is a family of
closed curves with a vector field; `Canon.FramedLink.sublink` keeps chosen curves and
`Canon.FramedLink.omitComponent` leaves one out.  The tubes follow the curves when the curves are
their cores and the ribbons leave the cores in the direction of the field
(`SharedLemmasB.FollowsFraming`); every framed link of an oriented three-manifold has such tubes.
Some of the tubes follow some of the curves exactly when the same components are kept.

## Main results

* `Published2.Links.FramedLink.followsFraming_sublink_iff`: chosen components.
* `Published2.Links.FramedLink.followsFraming_omitComponent_iff`: all components but one.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.FramedLink

open SharedLemmasB

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {T : _root_.FramedLink M} {K : Canon.FramedLink (𝓡 3) M}
  {ν : Fin K.numComponents ≃ T.ι}

/-- **The two notions of a sublink agree.**  Let the tubes of `T` follow the framed link `K`, with
the component `i` in the tube `ν i`.  The tubes with labels in `S` follow the link of the components
chosen by `e` exactly when `S` is the set of the labels `ν (e j)`. -/
theorem followsFraming_sublink_iff (h : FollowsFraming T K ν) (S : Set T.ι) {k : ℕ}
    (e : Fin k ↪ Fin K.numComponents) :
    (∃ μ, FollowsFraming (T.sublink S) (K.sublink e) μ) ↔ S = range fun j => ν (e j) := by
  rw [exists_followsFraming_sublink_iff h, ← range_comp, eq_comm]
  rfl

/-- **Leaving out one component** is passing to the sublink of the others.  Let the tubes of `T`
follow the framed link `K`, with the component `i` in the tube `ν i`.  The tubes with labels in `S`
follow the link `K` without its component `i` exactly when `S` is the set of all labels but
`ν i`. -/
theorem followsFraming_omitComponent_iff (h : FollowsFraming T K ν) (S : Set T.ι)
    (i : Fin K.numComponents) :
    (∃ μ, FollowsFraming (T.sublink S) (K.omitComponent i) μ) ↔ S = {ν i}ᶜ := by
  let f := (Fintype.equivFin {j : Fin K.numComponents // j ≠ i}).symm
  have key := followsFraming_sublink_iff h S
    (f.toEmbedding.trans (Embedding.subtype fun j => j ≠ i))
  refine key.trans ?_
  have hr : (range fun j => ν ((f.toEmbedding.trans (Embedding.subtype fun j => j ≠ i)) j)) =
      {ν i}ᶜ := by
    ext x
    simp only [mem_range, mem_compl_iff, mem_singleton_iff]
    constructor
    · rintro ⟨j, rfl⟩ hx
      exact (f j).2 (ν.injective hx)
    · intro hx
      obtain ⟨j, rfl⟩ := ν.surjective x
      refine ⟨f.symm ⟨j, fun hj => hx (hj ▸ rfl)⟩, ?_⟩
      show ν (f (f.symm _)).1 = _
      rw [f.apply_symm_apply]
  rw [hr]

end Published2.Links.FramedLink

/-
Piecewise-linear surfaces in a manifold: the notion of the proofs and the official one.
-/
import Canon.Lemmas.Links2.Proofs.PiecewiseLinear.Basic
import Canon.Other.Proofs.Manifold.PL.Surface
import Canon.Published2.Polyhedra.Submanifold

/-!
# Piecewise-linear surfaces in a manifold

The piecewise-linear surfaces of the proofs are the official piecewise-linear submanifolds of
dimension two.

## Main results

* `Published2.Links.PLBasic.isPLSurface_iff`
-/

open Set Topology

namespace Published2.Links.PLBasic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] (I : ModelWithCorners ℝ E H)
  [HasGroupoid M (Canon.plGroupoid I)] [HasGroupoid M (PL.plGroupoid I)]

/-- **The piecewise-linear surfaces agree.**  A subset of a piecewise-linear manifold is a
piecewise-linear surface in the sense of the proofs exactly when it is an official piecewise-linear
submanifold of dimension two.  The two groupoids in the hypotheses are the same for a
finite-dimensional model (`Published2.Links.PLBasic.plPregroupoid_groupoid`). -/
theorem isPLSurface_iff (F : Set M) :
    Canon.IsPLSurface I F ↔ Published2.Polyhedra.IsSubmanifold I 2 F := by
  refine forall₂_congr fun x _ => ?_
  rw [plBall_eq]
  constructor
  · rintro ⟨f, hf, h⟩
    exact ⟨_, (isPLEmbeddingOn_iff I).1 hf, by rwa [range_domRestrict]⟩
  · rintro ⟨g, hg, h⟩
    have he : (Polyhedra.ball 2).domRestrict (Function.extend Subtype.val g fun _ => x) = g :=
      funext fun y => Subtype.val_injective.extend_apply g _ y
    exact ⟨_, (isPLEmbeddingOn_iff I).2 (he.symm ▸ hg), by rwa [← range_domRestrict, he]⟩

end Published2.Links.PLBasic

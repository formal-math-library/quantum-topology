import Canon.Lemmas.Links2.Proofs.ManifoldSpace.Loops

/-!
# The scanning maps of the proofs

The proofs scan long submanifolds of `ℝ^N`, which are bounded in all coordinates but the first,
locally uniformly. The official scanning map takes the submanifolds in `ℝ × (-1, 1)^(N - 1)`. These
are long, and on them the two maps agree, up to the order of the coordinates of the cube.

## Main results

* `Published2.Links.ManifoldSpace.confinedInclusion`: the submanifolds in `ℝ^k × (-1, 1)^(N - k)`
  are confined.
* `Published2.Links.ManifoldSpace.graph_scanHom`: scanning along some of the axes.
* `Published2.Links.ManifoldSpace.graph_closedHom`: scanning along all axes.
-/

open CategoryTheory CobordismProgram CobordismProgram.Stages CobordismProgram.Submanifolds
open Opposite Set
open Published2.ManifoldSpace
open scoped unitInterval

noncomputable section

namespace Published2.Links.ManifoldSpace

variable {N d : ℕ}

/-- The submanifolds in `ℝ^k × (-1, 1)^(N - k)` with structure, as submanifolds that are confined
from the coordinate `k` on in the sense of the proofs. -/
def confinedInclusion (D : FieldKind (EuclideanSpace ℝ (Fin N))) (d k : ℕ) :
    (confined ⊤ d k (planeOf (D := D) (d := d))).toFunctor ⟶
      RepresentingSpace.families (confinedClass D d k) where
  app P := ↾fun W => ⟨fun s => ofGraph (W.1.member s), isFamily_ofGraph W.1.isStructuredFamily,
    fun _ _ => ⟨1, .of_forall fun s e he _ i hi => by
      rw [← fst_image_graph (isFamily_ofGraph W.1.isStructuredFamily) s,
        graph_ofGraph W.1.isStructuredFamily] at he
      obtain ⟨z, hz, rfl⟩ := he
      exact (W.2 s z hz i hi).le⟩⟩

variable {X : Type} [TopologicalSpace X] {θ : C(X, TopCat.infiniteGrassmannian d)}
  {L : SimplexCategoryᵒᵖ}

/-- **Scanning along some of the axes.** On the submanifolds in `ℝ × (-1, 1)^(N - 1)` the scanning
map of the proofs along the axes `1, …, k` is the official scanning map: the loops of a submanifold
with structure have the same members, when the coordinates of the cube are taken in the opposite
order. -/
theorem graph_scanHom {k : ℕ} (h : k < N) (h' : 1 + k ≤ N)
    (W : (confined ⊤ d 1 (planeOf (D := kind θ N) (d := d))).toFunctor.obj
      (SimplexCategory.toTop₀.op.obj L)) (s : SimplexCategory.toTop₀.obj L.unop) (t : Fin k → I) :
    graph d (((scanHom θ k h).app L ((confinedInclusion _ d 1).app _ W)).1 s t) =
      ((scanning ⊤ d h' planeOf).app _ W).family.1.member (s, fun i => t i.rev) := by
  rw [scanning_member]
  simp only [Fin.rev_rev]
  rw [← scanIter_eq_scanFrom]
  rfl

/-- **Scanning along all axes.** On the submanifolds in `ℝ × (-1, 1)^q` the map of the proofs to the
`q`-fold loops of all closed submanifolds of `ℝ^(q + 1)` is the official scanning map, when the
coordinates of the cube are taken in the opposite order. -/
theorem graph_closedHom {q : ℕ} (h' : 1 + q ≤ q + 1)
    (W : (confined ⊤ d 1 (planeOf (D := kind θ (q + 1)) (d := d))).toFunctor.obj
      (SimplexCategory.toTop₀.op.obj L)) (s : SimplexCategory.toTop₀.obj L.unop) (t : Fin q → I) :
    graph d (((closedHom θ q).app L ((confinedInclusion _ d 1).app _ W)).1 s t) =
      ((scanning ⊤ d h' planeOf).app _ W).family.1.member (s, fun i => t i.rev) :=
  graph_scanHom (Nat.lt_succ_self q) h' W s t

end Published2.Links.ManifoldSpace

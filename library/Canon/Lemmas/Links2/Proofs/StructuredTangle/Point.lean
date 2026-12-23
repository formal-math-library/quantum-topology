import Canon.Lemmas.Links2.Proofs.StructuredTangle.Labelled
import Canon.Published2.StructuredTangle.Evaluation
import Canon.TangleGeneral.Labels.Proofs.Point

/-!
# Empty tangles, points and evaluation

The isomorphism of the space of labelled tangles of the proofs with the official space of tangles
with a structure respects the empty tangles and the points. So evaluation of pointed functors at a
labelled point is the official evaluation.

## Main results

* `Published2.Links.StructuredTangle.emptyLabelled_comp_spaceIso`: the empty tangles.
* `Published2.Links.StructuredTangle.spaceIso_labelledPoint`: the points.
* `Published2.Links.StructuredTangle.pointedIso_hom_comp_evLabel`: evaluation at a point.
-/

open CategoryTheory HigherBord HigherCat HigherTangle Opposite Simplicial
open TangleGeneral.Labels Published2.StructuredTangle

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace Published2.Links.StructuredTangle

variable {r e n l : ℕ} {P : Type} [TopologicalSpace P]
  {a : C(P, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))}
  {k : Fin (e + n) → ℕ}

/-- The empty tangle with labels is the empty tangle with its only structure. -/
theorem simplexEquiv_empty (I : ∀ i, IntSimplex (k i) l) :
    simplexEquiv (LabelledSimplex.empty a I) = Simplex.empty a I :=
  rfl

/-- The constant family of points with a label is the one with this label as structure. -/
theorem simplexEquiv_point (p : P) (hp : a p = basePoint r e n) :
    simplexEquiv (LabelledSimplex.point a p hp k l) = Simplex.point p hp k l :=
  rfl

variable (a) in
/-- **Empty tangles.** The inclusions of the empty tangles correspond. -/
theorem emptyLabelled_comp_spaceIso :
    emptyLabelled a ≫ (spaceIso a).hom = Published2.StructuredTangle.empty a :=
  rfl

/-- **Points.** A labelled point is the official point with this structure. -/
theorem spaceIso_labelledPoint (p : P) (hp : a p = basePoint r e n) :
    ((spaceIso a).hom.app _).app _ (labelledPoint a p hp) = point p hp :=
  rfl

/-- An isomorphism of multisimplicial spaces under a third one gives an isomorphism of the spaces of
pointed functors. -/
def pointedIso {N : ℕ} {A₀ A B : NUpleSimplicialSpace.{0} N} {i : A₀ ⟶ A} {j : A₀ ⟶ B} (f : A ≅ B)
    (w : i ≫ f.hom = j) (C : NUpleSimplicialSpace.{0} N) (x : C.Obj) :
    pointedMapSpace j C x ≅ pointedMapSpace i C x where
  hom := pointedMapSpace.map (𝟙 _) f.hom (by rw [w, Category.id_comp]) C x
  inv := pointedMapSpace.map (𝟙 _) f.inv (by rw [Iso.comp_inv_eq, Category.id_comp, w]) C x
  hom_inv_id := by
    simp only [pointedMapSpace.map_comp, Iso.inv_hom_id, Category.comp_id, pointedMapSpace.map_id]
  inv_hom_id := by
    simp only [pointedMapSpace.map_comp, Iso.hom_inv_id, Category.comp_id, pointedMapSpace.map_id]

/-- **Evaluation at a point.** Under the identification of the two spaces of pointed functors,
evaluation at a labelled point is evaluation at the official point with this structure. -/
theorem pointedIso_hom_comp_evLabel {k n : ℕ}
    {a : C(P, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))))} (p : P)
    (hp : a p = basePoint 0 k n) (C : NUpleSimplicialSpace.{0} (k + n)) (x : C.Obj) :
    (pointedIso (spaceIso a) (emptyLabelled_comp_spaceIso a) C x).hom ≫ evLabel a p hp C x =
      evPoint p hp C x := by
  have h : labelledPointMap a p hp ≫ (spaceIso a).hom = representable.desc (point p hp) := by
    ext m L f
    rfl
  refine (pointedMapSpace.map_comp (𝟙 _) (spaceIso a).hom
    (by rw [emptyLabelled_comp_spaceIso, Category.id_comp]) _ _
    (cellBoundary_labelledPointMap p hp) C x).trans ?_
  unfold evPoint
  congr 1

end Published2.Links.StructuredTangle

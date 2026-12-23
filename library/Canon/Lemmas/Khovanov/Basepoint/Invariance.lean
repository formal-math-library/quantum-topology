/-
The Khovanov module of marked points is an invariant of the link.
-/
import Canon.Diagram.NumberedDiagram
import Canon.Lemmas.Diagram.NumberedChain
import Canon.Lemmas.Khovanov.Basepoint.Labelled
import Canon.Lemmas.Khovanov.BatsonSeedSplitting

/-!
# The module of marked points does not depend on the diagram

An isomorphism of total homologies that intertwines the actions of the points is linear over
`R[X_i] / (X_i²)`.  In characteristic two two numbered diagrams of one link, with any point on
each component, therefore have isomorphic modules.

## Main results

* `KhovanovB.exists_module_linearEquiv`: from intertwined points to a linear equivalence.
* `KhovanovB.nonempty_basepointModule_linearEquiv`: the invariance.
* `KhovanovB.exists_isBasepointFamily`, `KhovanovB.exists_numberedDiagram_basepointFamily`: every
  link has such diagrams and points.
-/

open scoped Manifold
open Metric

namespace KhovanovB

open Diagram Diagram.PD MvPolynomial

universe u

variable {R : Type u} [CommRing R] {D D' : PD} {κ : Type*}

/-- **An isomorphism that intertwines the points is linear over their algebra.** -/
theorem exists_module_linearEquiv (Φ : TotalHomology R D ≃ₗ[R] TotalHomology R D')
    (p : κ → D.Edge) (p' : κ → D'.Edge)
    (h : ∀ i z, Φ (basepointAction R D (p i) z) = basepointAction R D' (p' i) (Φ z)) :
    letI := basepointModule R D p
    letI := basepointModule R D' p'
    Nonempty (TotalHomology R D ≃ₗ[BasepointAlgebra R κ] TotalHomology R D') := by
  let := basepointModule R D p
  let := basepointModule R D' p'
  have key : ∀ (f : MvPolynomial κ R) z,
      Φ (basepointHom R D p f z) = basepointHom R D' p' f (Φ z) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a =>
      intro z
      rw [show (C a : MvPolynomial κ R) = algebraMap R _ a from rfl, AlgHom.commutes,
        AlgHom.commutes, Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul]
    | add f g hf hg =>
      intro z
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hf, hg]
    | mul_X f i hf =>
      intro z
      rw [map_mul, map_mul, basepointHom_X, basepointHom_X, Module.End.mul_apply,
        Module.End.mul_apply, hf, h]
  refine ⟨{ Φ.toAddEquiv with map_smul' := fun c z => ?_ }⟩
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective c
  exact key f z

/-- **Labelled codes.**  Arcs on components of one label give one module. -/
theorem exists_module_linearEquiv_of_labelEquiv {ι : Type*} {X Y : LabelledCode ι}
    (h : LabelEquiv R X Y) (p : κ → X.code.Edge) (p' : κ → Y.code.Edge)
    (hp : ∀ i, X.label (X.code.edgeComponent (p i)) = Y.label (Y.code.edgeComponent (p' i))) :
    letI := basepointModule R X.code p
    letI := basepointModule R Y.code p'
    Nonempty (TotalHomology R X.code ≃ₗ[BasepointAlgebra R κ] TotalHomology R Y.code) := by
  obtain ⟨Φ, hΦ⟩ := BasepointEquiv.exists_linearEquiv h
  exact exists_module_linearEquiv Φ p p' fun i z => hΦ _ _ (hp i) z

variable {n : ℕ} {o : D.Orientation} {o' : D'.Orientation} {e : D.Component ≃ Fin n}
  {e' : D'.Component ≃ Fin n}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- **The module of marked points is an invariant of the link**, where `2 = 0`: for two numbered
diagrams and points on components with the same numbers the modules are isomorphic. -/
theorem nonempty_basepointModule_linearEquiv [CharP R 2]
    (hD : D.IsNumberedDiagramOfSphere o L e) (hD' : D'.IsNumberedDiagramOfSphere o' L e')
    (p : κ → D.Edge) (p' : κ → D'.Edge)
    (hp : ∀ i, e (D.edgeComponent (p i)) = e' (D'.edgeComponent (p' i))) :
    letI := basepointModule R D p
    letI := basepointModule R D' p'
    Nonempty (TotalHomology R D ≃ₗ[BasepointAlgebra R κ] TotalHomology R D') :=
  exists_module_linearEquiv_of_labelEquiv
    (labelEquiv_of_trackedChain (trackedChain_of_numbered_markings hD hD')).1 p p' hp

/-- Points can be chosen on all components. -/
theorem exists_isBasepointFamily (e : D.Component ≃ Fin n) :
    ∃ p : Fin n → D.Edge, IsBasepointFamily D e p := by
  choose p hp using fun i => D.isNumbering_edgeComponent.surjective (e.symm i)
  exact ⟨p, fun i => by rw [hp, Equiv.apply_symm_apply]⟩

/-- Every link has a numbered diagram with a point on each component. -/
theorem exists_numberedDiagram_basepointFamily
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ (D : PD) (o : D.Orientation) (e : D.Component ≃ Fin n) (p : Fin n → D.Edge),
      D.IsNumberedDiagramOfSphere o L e ∧ IsBasepointFamily D e p := by
  obtain ⟨D, o, e, h⟩ := exists_isNumberedDiagramOfSphere L
  obtain ⟨p, hp⟩ := exists_isBasepointFamily e
  exact ⟨D, o, e, p, h, hp⟩

end KhovanovB

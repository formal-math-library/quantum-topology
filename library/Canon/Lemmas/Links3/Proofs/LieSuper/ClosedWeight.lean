import Canon.Lemmas.LieSuper.MercedesWeight
import Canon.Lemmas.Links3.Proofs.Jacobi.ClosedDiagram
import Canon.Lemmas.Links3.Proofs.LieSuper.ChordWeight
import Canon.Other.Proofs.FiniteType.LieWeightSystem.Jacobi

/-!
# The weight system of a Lie superalgebra on closed Jacobi diagrams

A metrised Lie superalgebra with a representation of finite dimension gives a linear functional on
the Jacobi diagrams on a circle. The proofs define it by `Canon.FiniteType.closedLieWeightSystem`,
through the contraction of a multilinear form with the tensors of the diagram; the official
functional `LieSuperalgebraB.weightSystem` goes through the universal enveloping superalgebra. The
two functionals are the same.

## Main results

* `Published3.Links.LieSuper.closedLieWeightSystem_eq_weightSystem`: the two functionals agree.
-/

namespace Published3.Links.LieSuper

open Canon.FiniteType Module
open Published3.Links.Jacobi (closedDiagram closedEquiv closedEquiv_mk)

variable {K L V κ ι : Type*} [Field K] [AddCommGroup L] [Module K L] [AddCommGroup V] [Module K V]
  [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] {g : LieSuperalgebra K L}
  {B : LinearMap.BilinForm K L} {G : SuperGrading K V} {e : Basis κ K V} {ε : κ → ZMod 2}

/-- The supertrace of a product in a representation is that of the product of its matrices. -/
theorem supertraceForm_eq [FiniteDimensional K V] (he : ∀ a, e a ∈ G.part (ε a))
    (ρ : g.Representation G) {m : ℕ} (x : Fin m → L) :
    ρ.supertraceForm m x = Matrix.supertrace ε
      (List.ofFn fun i => LinearMap.toMatrix e e (ρ.toLinearMap (x i))).prod := by
  rw [ρ.supertraceForm_apply, ← supertrace_toMatrix he]
  refine congrArg _ ((map_list_prod (LinearMap.toMatrixAlgEquiv e) _).trans ?_)
  rw [List.map_ofFn]
  rfl

/-- The value of a closed graph does not depend on how the number of its legs is written. -/
theorem closedValue_congr {h : LieSuperalgebraB K L} (b : h.HomogeneousBasis ι)
    (ρ : L →ₗ[K] Matrix κ κ K) {n m m' : ℕ} (hm : m = m') {D : Jacobi.Diagram (Fin n) (Fin m)}
    {D' : Jacobi.Diagram (Fin n) (Fin m')}
    (hD : ∀ x, D'.pair (Sum.map id (Fin.cast hm) x) = Sum.map id (Fin.cast hm) (D.pair x)) :
    h.closedValue B b ε ρ D = h.closedValue B b ε ρ D' := by
  subst hm
  have hc : (Sum.map id (Fin.cast rfl) : Jacobi.HalfEdge (Fin n) (Fin m) → _) = id := by
    ext (x | x) <;> rfl
  congr 1
  ext x
  have := hD x
  rw [hc] at this
  exact this.symm

/-- The legs of the official diagram are numbered along the circle. -/
theorem legIndex_closedDiagram (D : JacobiDiagram Skeleton.circle Empty)
    (h : D.HasNoClosedComponent) :
    ∃ hm : D.numPoints (.inl 0) = ((closedDiagram D h).legs ()).length,
      ∀ q, (closedDiagram D h).legIndex (D.pointsEquiv q) = Fin.cast hm q := by
  let f : Fin (D.numPoints (.inl 0)) → (closedDiagram D h).L := D.pointsEquiv
  have hl : (closedDiagram D h).legs () = (List.finRange _).map f := rfl
  have hf (q) : f q = ((List.finRange _).map f)[(q : ℕ)]'(by simp) := by simp
  exact ⟨by rw [hl, List.length_map, List.length_finRange], fun q =>
    (Equiv.eq_symm_apply _).1 (hf q)⟩

section Value

variable [FiniteDimensional K L] [FiniteDimensional K V] (hB : g.IsMetric B)
  (he : ∀ a, e a ∈ G.part (ε a)) (ρ : g.Representation G)

include he

/-- The value of a diagram in a representation is that of its graph. -/
theorem closedLieValue_eq_closedValue (b : (official g).HomogeneousBasis ι)
    (D : JacobiDiagram Skeleton.circle Empty) :
    D.closedLieValue hB (ρ.supertraceForm _) = (official g).closedValue B b ε
      ((LinearMap.toMatrix e e).toLinearMap ∘ₗ ρ.toLinearMap) (graph D D.pointsEquiv) :=
  (lieValue_eq_sum_tensorCoeff hB b D D.pointsEquiv _).trans
    (Finset.sum_congr rfl fun _ _ => congrArg _ (supertraceForm_eq he ρ _))

variable [CharZero K]

/-- **The weight systems agree.** Let `g` be a metrised Lie superalgebra over a field of
characteristic zero, with a representation `ρ` on a super vector space with a homogeneous basis `e`.
On the Jacobi diagrams on a circle the weight system of the proofs is the official weight system of
the matrices of `ρ`. -/
theorem closedLieWeightSystem_eq_weightSystem (x : ClosedJacobiSpace K Skeleton.circle) :
    closedLieWeightSystem hB ρ x = (official g).weightSystem K B ε
      ((LinearMap.toMatrix e e).toLinearMap ∘ₗ ρ.toLinearMap) (closedEquiv K x) := by
  refine LinearMap.congr_fun (g := (official g).weightSystem K B ε
    ((LinearMap.toMatrix e e).toLinearMap ∘ₗ ρ.toLinearMap) ∘ₗ (closedEquiv K).toLinearMap)
    (JacobiModule.linearMap_ext fun D h => ?_) x
  let b := (official g).finiteHomogeneousBasis
  obtain ⟨hm, hq⟩ := legIndex_closedDiagram D h
  have h₁ := closedLieValue_eq_closedValue hB he ρ b D
  have h₂ := LieSuperalgebraB.weightSystem_of K ((isMetric_iff g B).1 hB) b
    (isRepresentation_toMatrix he ρ) (closedDiagram D h) (Equiv.refl _)
  refine (JacobiModule.lift_mk _ _ D h).trans (h₁.trans (Eq.trans ?_
    ((congrArg _ (closedEquiv_mk h)).trans h₂).symm))
  have hE (y : Jacobi.HalfEdge (Fin D.numVertices) (Fin (D.numPoints (.inl 0)))) :
      Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) (Equiv.refl (Fin 3)))
        (closedDiagram D h).legIndex (halfEdgeEquiv D D.pointsEquiv y) =
      Sum.map id (Fin.cast hm) y := by
    rcases y with y | q
    exacts [rfl, congrArg Sum.inr (hq q)]
  refine closedValue_congr b _ hm fun y => ?_
  rw [← hE, ← hE, halfEdgeEquiv_graph_pair]
  exact Jacobi.Diagram.map_pair_apply _ _ _

end Value

end Published3.Links.LieSuper

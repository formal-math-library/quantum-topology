import Canon.Aarhus.Proofs.RationalSurgery.TreeValue
import Canon.Lemmas.Aarhus.StarPairing
import Canon.Lemmas.Inertia.Reindex
import Canon.Lemmas.Links2.PlumbingLMO.Pairing
import Canon.Lemmas.Links2.Proofs.PlumbingTree.LinkingMatrix
import Canon.Published2.PlumbingLMO

/-!
# The LMO invariant of a plumbing tree

The proofs describe a framed tree of meridians by the parent of every vertex but the first, and
they write the Århus integral of its surgery as `Aarhus.treeValue`.  This is the official value of
the LMO invariant for the plumbing graph of the tree, and every plumbing tree has such a
description.

## Main results

* `Published2.Links.PlumbingLMO.treeValue_eq_value`
* `Published2.Links.PlumbingLMO.exists_value_eq_treeValue`
-/

open Aarhus Jacobi Jacobi.GaussianParts Published2.PlumbingLMO Published2.Links.PlumbingTree

namespace Published2.Links.PlumbingLMO

/-- The official value depends only on the linking matrix and the product of wheels elements. -/
theorem value_eq {s : ℕ} (Γ : Plumbing.Graph s) :
    value Γ = Ring.inverse (wheelsPairing ℂ 1) *
      thetaExp ((3 * (((Γ.linkingMatrix.map (Int.cast : ℤ → ℝ)).posInertia : ℂ) -
        (Γ.linkingMatrix.map (Int.cast : ℤ → ℝ)).negInertia) - ∑ v, (Γ.weight v : ℂ)) / 48) *
      pairingSeries (Γ.linkingMatrix.map (Int.cast : ℤ → ℂ))⁻¹ (wheelPowers Γ.degree) := by
  rw [value, PlumbingLMO.treeSeries, seriesPairing_wheels_wheels, gaussianIntegral_eq_pairingSeries,
    gaussianPerturbation_quadraticExp_mul, wheelPowers]

/-- The series of open diagrams with coloured legs commute. -/
noncomputable local instance (s : ℕ) :
    CommMonoid (GradedCompletion (TangleSpace.degreePart ℂ (colourKinds s))) where
  mul_comm x y := commute_coloured x y

/-- The official value does not depend on the numbering of the vertices. -/
theorem value_eq_of_iso {s : ℕ} {Γ Γ' : Plumbing.Graph s} (σ : Γ.graph ≃g Γ'.graph)
    (hσ : ∀ v, Γ'.weight (σ v) = Γ.weight v) : value Γ = value Γ' := by
  have hΛ : Γ.linkingMatrix = Γ'.linkingMatrix.submatrix σ.toEquiv σ.toEquiv := by
    classical
    ext i j
    simp [Plumbing.Graph.linkingMatrix, hσ, σ.map_adj_iff]
  have hW : GradedCompletion.map (recolourHom σ.toEquiv) (recolourHom_mem_degreePart _)
      (wheelPowers Γ.degree) = wheelPowers Γ'.degree := by
    rw [wheelPowers, map_list_prod, List.map_ofFn, List.prod_ofFn, wheelPowers, List.prod_ofFn]
    refine Fintype.prod_equiv σ.toEquiv _ _ fun v => ?_
    have hdeg : Γ.degree v = Γ'.degree (σ.toEquiv v) := Nat.card_congr (σ.mapNeighborSet v)
    rw [Function.comp_apply, map_mul, map_pow, map_pow, inverse_wheelsColour,
      map_recolourHom_wheelsColour, map_recolourHom_invWheelsColour, ← inverse_wheelsColour, hdeg]
  have hw : ∑ v, (Γ.weight v : ℂ) = ∑ v, (Γ'.weight v : ℂ) :=
    Fintype.sum_equiv σ.toEquiv _ _ fun v => congrArg Int.cast (hσ v).symm
  rw [value_eq, value_eq, hΛ, hw, ← hW, pairingSeries_map_recolourHom]
  simp only [← Matrix.submatrix_map, Matrix.inv_submatrix_equiv, Matrix.posInertia_submatrix_equiv,
    Matrix.negInertia_submatrix_equiv]

variable {N : ℕ}

/-- The degree of a vertex counts the edges to children and the edge to the parent. -/
theorem degree_treeGraph (par : (j : Fin N) → Fin (j.val + 1)) (a : Fin (N + 1) → ℤ)
    (v : Fin (N + 1)) : (treeGraph par a).degree v =
      Finset.card {j : Fin N | j.succ = v} + Finset.card {j : Fin N | parentOf par j = v} := by
  have h : (treeGraph par a).graph.neighborSet v =
      parentOf par '' {j | j.succ = v} ∪ Fin.succ '' {j | parentOf par j = v} := by
    ext u
    simp only [SimpleGraph.mem_neighborSet, treeGraph_adj, exists_or, Set.mem_union, Set.mem_image,
      Set.mem_ofPred_eq, and_comm]
  have hinj : Set.InjOn (parentOf par) {j | j.succ = v} :=
    fun i hi j hj _ => Fin.succ_injective _ (hi.trans hj.symm)
  have hdisj : Disjoint (parentOf par '' {j | j.succ = v})
      (Fin.succ '' {j | parentOf par j = v}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl, rfl⟩ ⟨j, hj, h⟩
    exact (parentOf_lt_succ par i).asymm (hj ▸ h ▸ parentOf_lt_succ par j)
  rw [Plumbing.Graph.degree, h, Set.ncard_union_eq hdisj, hinj.ncard_image,
    Set.ncard_image_of_injective _ (Fin.succ_injective _), Set.ncard_eq_toFinset_card',
    Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Set.toFinset_ofPred]

/-- The product of the wheels elements. -/
theorem wheelPowers_treeGraph (par : (j : Fin N) → Fin (j.val + 1)) (a : Fin (N + 1) → ℤ) :
    wheelPowers (treeGraph par a).degree = signedWheels (treePos N) (treeNeg par) := by
  rw [wheelPowers, List.prod_ofFn, signedWheels, treePos, treeNeg]
  simp only [inverse_wheelsColour, List.map_append, List.prod_append, List.map_map,
    ← Fin.prod_univ_def, Finset.prod_mul_distrib, degree_treeGraph, pow_add, sq,
    Function.comp_apply]
  have h (g : Fin N → Fin (N + 1)) : ∏ v, invWheelsColour ℂ v ^ Finset.card {j | g j = v} =
      ∏ j, invWheelsColour ℂ (g j) := by
    simp only [← Finset.prod_const, Finset.prod_fiberwise']
  rw [h, h]

/-- **The value of a framed tree is the official value** of the LMO invariant for its plumbing
graph. -/
theorem treeValue_eq_value (par : (j : Fin N) → Fin (j.val + 1)) (a : Fin (N + 1) → ℤ) :
    treeValue par a = value (treeGraph par a) := by
  rw [value_eq, wheelPowers_treeGraph, treeValue, ← treeMatrix_eq_linkingMatrix]
  rfl

/-- **The official value of every plumbing tree is the value of a framed tree**: number the vertices
so that every vertex but the first is joined to exactly one earlier vertex. -/
theorem exists_value_eq_treeValue (Γ : Plumbing.Graph (N + 1)) (hΓ : Γ.graph.IsTree) :
    ∃ (σ : Equiv.Perm (Fin (N + 1))) (par : (j : Fin N) → Fin (j.val + 1)),
      value Γ = treeValue par (Γ.weight ∘ σ) := by
  obtain ⟨σ, par, h⟩ := exists_numbering hΓ
  refine ⟨σ, par, ((treeValue_eq_value _ _).trans (value_eq_of_iso ⟨σ, fun {u v} => ?_⟩
    fun v => rfl)).symm⟩
  exact (h u v).trans (treeGraph_adj par _).symm

end Published2.Links.PlumbingLMO

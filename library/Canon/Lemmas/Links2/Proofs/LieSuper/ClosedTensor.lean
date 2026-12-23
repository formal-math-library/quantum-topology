/-
The vertex form of a metrised Lie superalgebra and the tensor of a closed Jacobi diagram.
-/
import Canon.Lemmas.LieSuper.StateSum
import Canon.Lemmas.Links2.Proofs.Jacobi.Sites
import Canon.Lemmas.Links2.Proofs.LieSuper.JacobiTensor
import Canon.Published2.LieSuper.ClosedTensor
import Canon.Published2.LieSuper.StructureForm

/-!
# The tensor of a closed Jacobi diagram

For a metrised Lie superalgebra the proofs put a trilinear form at each trivalent vertex of a Jacobi
diagram on a circle and pair the resulting tensor with a multilinear form.  The trilinear form is
the official structure form, and the value is the official pairing with the tensor `T_g(D)`.  The
diagrams are identified by `Published2.Links.Jacobi.Matching`, as for the spaces of diagrams; every
official diagram occurs, and every diagram of the proofs without closed components.

## Main statements

* `Published2.Links.ClosedTensor.vertexForm_eq`: the forms at a trivalent vertex.
* `Published2.Links.ClosedTensor.closedLieValue_eq`: the values of a diagram on a circle.
-/

noncomputable section

open Jacobi Canon.FiniteType Published2.Links.Jacobi

namespace Published2.Links.ClosedTensor

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L]

/-- **The forms at a trivalent vertex agree**: the trilinear form of the proofs is the official
structure form of the same Lie superalgebra. -/
theorem vertexForm_eq (g : Canon.FiniteType.LieSuperalgebra K L) (B : LinearMap.BilinForm K L)
    (x : Fin 3 → L) :
    g.vertexForm B x = LieSuper.structureForm (SuperLie.toOfficial g) B (x 0) (x 1) (x 2) :=
  rfl

/-- The coefficients of the tensor of a diagram for two numberings of the trivalent vertices. -/
theorem tensorCoeff_map {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}
    (h : g.IsMetrized B) {I : Type*} [Fintype I] [DecidableEq I] (b : g.HomogeneousBasis I)
    {V J : Type*} (G : Diagram V J) {n n' m m' : ℕ} (e : V ≃ Fin n) (e' : V ≃ Fin n')
    (l : J ≃ Fin m) (hm : m = m') (a : Fin m' → I) :
    g.tensorCoeff B b (G.map (.sumCongr (.prodCongr e' (.refl (Fin 3)))
        (l.trans (finCongr hm)))) a =
      g.tensorCoeff B b (G.map (.sumCongr (.prodCongr e (.refl (Fin 3))) l)) (a ∘ finCongr hm) := by
  subst hm
  obtain rfl : n = n' := by simpa using Fintype.card_congr (e.symm.trans e')
  have h₁ : G.map (.sumCongr (.prodCongr e' (.refl (Fin 3))) (l.trans (finCongr rfl))) =
      (G.map (.sumCongr (.prodCongr e (.refl (Fin 3))) l)).relabel (e.symm.trans e') := by
    rw [Diagram.relabel, Diagram.map_map]
    congr 1
    ext x
    rcases x with ⟨v, i⟩ | j <;> simp
  rw [h₁, LieSuperalgebraB.tensorCoeff_relabel h b (h.isUnit_det_toMatrix b.basis)]
  rfl

variable {g : Canon.FiniteType.LieSuperalgebra K L} {B : LinearMap.BilinForm K L}
  {T : TangleDiagram Unit} {D : Canon.FiniteType.JacobiDiagram Skeleton.circle Empty}

/-- A numbered diagram has as many points on its circle as the official one has legs. -/
theorem length_eq (m : Matching (T.embedSites (isPartialInv_equiv circleSites)) D) :
    D.numPoints (.inl 0) = (T.legs ()).length :=
  (m.length_legs (.inl 0)).symm

/-- The numbered graph of a diagram is the official graph with numbered vertices and legs. -/
theorem exists_numbered_eq (m : Matching (T.embedSites (isPartialInv_equiv circleSites)) D) :
    ∃ e : T.V ≃ Fin D.numVertices, JacobiTensor.numbered D D.pointsEquiv =
      T.graph.map (.sumCongr (.prodCongr e (.refl (Fin 3)))
        (T.legIndex.trans (finCongr (length_eq m).symm))) := by
  obtain ⟨e, f, hm, h, -⟩ := m
  change T.V ≃ _ at e
  change T.L ≃ _ at f
  replace h : (T.legs ()).map f = List.ofFn fun p => D.pointsEquiv p := h (.inl 0)
  have hN : (T.legs ()).length = D.numPoints (.inl 0) := by simpa using congrArg List.length h
  have hl : ∀ l, f l = D.pointsEquiv (finCongr hN (T.legIndex l)) := fun l => by
    obtain ⟨i, rfl⟩ := T.legIndex.symm.surjective l
    have hi : f (T.legs ())[i] = ((T.legs ()).map f)[i.val]'(by simp) := by simp
    rw [Equiv.apply_symm_apply]
    refine hi.trans ?_
    simp only [h, List.getElem_ofFn]
    rfl
  refine ⟨e, Diagram.ext fun x => ?_⟩
  let E : HalfEdge T.V T.L ≃ HalfEdge (Fin D.numVertices) (Fin (D.numPoints (.inl 0))) :=
    .sumCongr (.prodCongr e (.refl (Fin 3))) (T.legIndex.trans (finCongr hN))
  have hE : ∀ x, ((Equiv.refl _).sumCongr D.pointsEquiv) (E x) =
      TangleDiagram.halfEdgeEquiv e f x := by
    rintro (⟨v, i⟩ | l)
    · rfl
    · exact congrArg Sum.inr (hl l).symm
  obtain ⟨x, rfl⟩ := E.surjective x
  change ((Equiv.refl _).sumCongr D.pointsEquiv).symm (D.mate _) = _
  refine (Equiv.symm_apply_eq _).2 ?_
  refine (congrArg D.mate (hE x)).trans ((hm x).trans ?_)
  refine (hE _).symm.trans (congrArg _ ?_)
  exact (Diagram.map_pair_apply E T.graph x).symm

/-- **The values of a Jacobi diagram on a circle agree**: the value of a diagram at a multilinear
form `Ψ` is the official pairing of its tensor with `Ψ`. -/
theorem closedLieValue_eq [FiniteDimensional K L] (hB : g.IsMetric B)
    (m : Matching (T.embedSites (isPartialInv_equiv circleSites)) D)
    (Ψ : MultilinearMap K (fun _ : Fin (D.numPoints (.inl 0)) => L) K) :
    D.closedLieValue hB Ψ = LieSuper.closedPairing (SuperLie.toOfficial g) B T
      (Ψ.domDomCongr (finCongr (length_eq m))) := by
  have h := SuperLie.isMetric_iff.1 hB
  obtain ⟨e, he⟩ := exists_numbered_eq m
  rw [LieSuper.closedPairing, LieSuper.closedTensor, if_pos h, map_sum,
    Canon.FiniteType.JacobiDiagram.closedLieValue,
    JacobiTensor.lieValue_eq_sum D D.pointsEquiv hB (SuperLie.toOfficial g).finiteHomogeneousBasis]
  refine Fintype.sum_equiv ((finCongr (length_eq m)).arrowCongr (Equiv.refl _)) _ _ fun a => ?_
  rw [he, tensorCoeff_map h _ _ (Fintype.equivFin T.V), map_smul, PiTensorProduct.lift.tprod]
  rfl

end Published2.Links.ClosedTensor

end

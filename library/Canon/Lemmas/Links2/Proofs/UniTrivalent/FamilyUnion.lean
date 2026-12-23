/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.Jacobi.Legged
import Canon.Lemmas.Links2.UniTrivalent.FamilyClass
import Canon.Other.Proofs.Lemmas.FiniteType.Legged.Family
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.Multilinear.Curry

/-!
# Disjoint unions of families of uni-trivalent graphs

The proofs form the disjoint union of a family of classes of graphs one after the other. The result
is the disjoint union `Published2.UniTrivalent.familyClass` of the whole family.

## Main results

* `Published2.Links.FamilyUnion.legged_familyClass`: the two disjoint unions agree.
-/

noncomputable section

open Canon.FiniteType Canon.FiniteType.LeggedGraph Jacobi Published2.UniTrivalent

namespace Published2.Links.FamilyUnion

/-- Two multilinear maps on spaces of graphs are equal if they agree on graphs. -/
theorem multilinearMap_ext {R ι N : Type*} [CommRing R] [Finite ι] {L : ι → Type*}
    [∀ i, DecidableEq (L i)] [AddCommGroup N] [Module R N]
    {f g : MultilinearMap R (fun i => Space R (L i)) N}
    (h : ∀ (n : ι → ℕ) (D : ∀ i, Diagram (Fin (n i)) (L i)),
      f (fun i => Space.of R (n i) (D i)) = g fun i => Space.of R (n i) (D i)) : f = g := by
  have key : f.compLinearMap (fun i => Space.mk R (L := L i)) =
      g.compLinearMap fun i => Space.mk R (L := L i) :=
    Module.Basis.ext_multilinear (fun i => Finsupp.basisSingleOne (ι := Gen (L i))) fun v => by
      simp only [MultilinearMap.compLinearMap_apply, Finsupp.coe_basisSingleOne]
      exact h (fun i => (v i).1) fun i => (v i).2
  ext x
  choose y hy using fun i => Space.mk_surjective R (x i)
  obtain rfl : (fun i => Space.mk R (y i)) = x := funext hy
  exact congrFun (congrArg DFunLike.coe key) y

variable {R : Type} [CommRing R]

/-- The union of a nonempty family of classes as the union of the first one with the union of the
others. -/
def unionSucc {k : ℕ} (A : Fin (k + 1) → Type) [∀ i, DecidableEq (A i)] :
    MultilinearMap R (fun i => Space R (A i)) (Space R (Σ i, A i)) :=
  LinearMap.uncurryLeft
    { toFun := fun x => (Space.relabelLegs R (sigmaFinSucc A) ∘ₗ Space.union R x).compMultilinearMap
        (familyClass R)
      map_add' := fun x y => by
        ext z
        simp
      map_smul' := fun r x => by
        ext z
        simp }

/-- The disjoint union of a nonempty family of graphs as the union of the first one with the union
of the others. -/
theorem familyUnion_succ {k : ℕ} {V A : Fin (k + 1) → Type} (D : ∀ i, Diagram (V i) (A i)) :
    familyUnion D = (((D 0).sum (familyUnion fun i : Fin k => D i.succ)).relabel
      (sigmaFinSucc V)).relabelLegs (sigmaFinSucc A) := by
  let e := (Diagram.vertexEquiv (A 0 ⊕ Σ i : Fin k, A i.succ) (sigmaFinSucc V)).trans
    (Diagram.legEquiv _ (sigmaFinSucc A))
  have he : (((D 0).sum (familyUnion fun i : Fin k => D i.succ)).relabel
      (sigmaFinSucc V)).relabelLegs (sigmaFinSucc A) =
        ((D 0).sum (familyUnion fun i : Fin k => D i.succ)).map e := Diagram.map_map _ _ _
  have h0 : ∀ x, halfEdgeEquiv V A ⟨0, x⟩ = e (Diagram.sumEquiv _ _ _ _ (.inl x)) := by
    rintro (⟨v, i⟩ | l) <;> rfl
  have h1 : ∀ i x, halfEdgeEquiv V A ⟨Fin.succ i, x⟩ = e (Diagram.sumEquiv _ _ _ _
      (.inr (halfEdgeEquiv (fun i => V i.succ) (fun i => A i.succ) ⟨i, x⟩))) := by
    rintro i (⟨v, j⟩ | l) <;> rfl
  rw [he]
  refine Diagram.ext fun x => ?_
  obtain ⟨⟨i, x⟩, rfl⟩ := (halfEdgeEquiv V A).surjective x
  rw [familyUnion_pair]
  cases i using Fin.cases with
  | zero => rw [h0, h0, Diagram.map_pair_apply, Diagram.sum_pair_inl]
  | succ i => rw [h1, h1, Diagram.map_pair_apply, Diagram.sum_pair_inr, familyUnion_pair]

/-- The disjoint union of a nonempty family of classes is the union of the first one with the union
of the others. -/
theorem familyClass_succ {k : ℕ} (A : Fin (k + 1) → Type) [∀ i, DecidableEq (A i)]
    (x : ∀ i, Space R (A i)) :
    familyClass R x = Space.relabelLegs R (sigmaFinSucc A)
      (Space.union R (x 0) (familyClass R fun i => x i.succ)) := by
  refine congrFun (congrArg DFunLike.coe (multilinearMap_ext (g := unionSucc A) fun n D => ?_)) x
  change _ = Space.relabelLegs R (sigmaFinSucc A) (Space.union R (Space.of R (n 0) (D 0))
    (familyClass R fun i => Space.of R (n i.succ) (D i.succ)))
  rw [familyClass_of, familyClass_of, ← Diagram.cls_fin, Space.union_cls_cls,
    Space.relabelLegs_cls, familyUnion_succ, Diagram.relabelLegs_relabel, Diagram.cls_relabel]

/-- **The disjoint unions of families agree.** For every finite family of classes of uni-trivalent
graphs, the union `Canon.FiniteType.LeggedGraph.familyCls` is the disjoint union
`Published2.UniTrivalent.familyClass`, under the isomorphism that carries every graph to the same
graph. -/
theorem legged_familyClass : ∀ {k : ℕ} (A : Fin k → Type) [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (x : ∀ i, Space R (A i)),
    Space.legged R (Σ i, A i) (familyClass R x) = familyCls R A fun i => Space.legged R (A i) (x i)
  | 0, A, _, _, x => by
    let D (i : Fin 0) : Diagram (Fin 0) (A i) := i.elim0
    obtain rfl : (fun i => (D i).cls R) = x := funext fun i => i.elim0
    rw [familyClass_cls, Space.legged_cls]
    refine (congrArg (cls R) (eq_of_mate fun p => ?_)).trans
      (cls_map emptyLegged (Equiv.equivOfIsEmpty Empty (Σ _ : Fin 0, Fin 0)) _)
    rcases p with ⟨v, _⟩ | l
    exacts [v.1.elim0, l.1.elim0]
  | k + 1, A, _, _, x => by
    rw [familyClass_succ, familyCls_succ, Space.legged_relabelLegs, Space.legged_union,
      legged_familyClass]

end Published2.Links.FamilyUnion

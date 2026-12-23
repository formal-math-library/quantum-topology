/-
Gluing the named legs of uni-trivalent graphs in pairs, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.Jacobi.JoinLegs
import Canon.Other.Proofs.Lemmas.FiniteType.Legged.PartialPairing
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.AllPairings
import Canon.Published2.LegPairing

/-!
# Gluing legs in pairs

The graphs with named legs of the proofs are the official uni-trivalent graphs, and the operations
that glue their legs in pairs agree: in given pairs, in all pairs, and two graphs along some legs.

The pairings of two graphs differ. In the proofs every leg has a name of its own and is glued to its
namesake, so that there is one way of gluing. The official pairing is for legs with marks, where
many legs may have one mark, and sums over all ways of gluing that respect the marks. Each of the
two is expressed by the other.

## Main results

* `Published2.Links.LegPairing.legged_relabelLegs_contract`: gluing some legs in given pairs.
* `Published2.Links.LegPairing.joinAllPairings_legged`: gluing some legs in all possible pairs.
* `Published2.Links.LegPairing.legged_pairing`: the official pairing is a sum of pairings of the
  proofs, one for each way of naming the legs that respects the marks.
* `Published2.Links.LegPairing.pairCls_legged`: the pairing of the proofs is the official one for
  legs that are marked by their own names.
* `Published2.Links.LegPairing.legged_fuse`: gluing two graphs along some legs.
-/

open Jacobi FiniteTypeFoundations Canon.FiniteType Canon.FiniteType.LeggedGraph

noncomputable section

namespace Published2.Links.LegPairing

variable {J L : Type} [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]

/-- **Gluing some of the legs in given pairs.** Let a bijection `e` carry the legs `K` of a graph to
legs `J ⊕ L`, and an involution `m` of `K` to a pairing `σ` of `J`. The official contraction along
`m` is the operation of the proofs that glues the legs `J` along `σ`; circles count the same
scalar. -/
theorem legged_relabelLegs_contract {R : Type*} [CommRing R] {K : Type} [Fintype K] [DecidableEq K]
    (c : R) {σ : Equiv.Perm J} (hσ : Function.Involutive σ) (hne : ∀ j, σ j ≠ j) {m : K → K}
    (hm : ∀ k, m (m k) = k) (e : K ≃ J ⊕ L) (he : ∀ k, JoinLegs.extend L σ (e k) = e (m k))
    (f : {k // m k = k} ≃ L) (hf : ∀ k, e k.1 = Sum.inr (f k)) (x : Space R K) :
    Space.legged R L (Space.relabelLegs R f (Space.contract R c m hm x)) =
      joinLegsCls R c hσ hne (mapLegsCls R e (Space.legged R K x)) := by
  have h := JoinLegs.legged_contract hσ hne c (Space.relabelLegs R e x)
  rw [Space.contract_relabelLegs R c e hm (JoinLegs.extend_extend hσ) he, Space.legged_relabelLegs,
    Space.legged_relabelLegs] at h
  have h' := congrArg (mapLegsCls R (JoinLegs.remaining hne L).symm) h
  rw [mapLegsCls_trans, mapLegsCls_trans, Equiv.self_trans_symm, mapLegsCls_refl] at h'
  rw [← h', Space.legged_relabelLegs]
  refine congrArg (fun e => mapLegsCls R e _) (Equiv.ext fun k => ?_)
  rw [Equiv.trans_apply _ (JoinLegs.remaining hne L).symm, Equiv.eq_symm_apply]
  exact Subtype.ext (hf k).symm

attribute [local instance] Canon.FiniteType.LeggedGraph.LegPairing.fintype in
/-- **Gluing some of the legs in all possible pairs.** In the proofs this is the sum of the official
contractions along all pairings of these legs, in which the other legs stay; circles count the same
scalar. -/
theorem joinAllPairings_legged {R : Type*} [CommRing R] (c : R) (x : Space R (J ⊕ L)) :
    joinAllPairings R J L c (Space.legged R _ x) =
      ∑ σ : Canon.FiniteType.LeggedGraph.LegPairing J, Space.legged R L (Space.relabelLegs R
        (JoinLegs.remaining σ.2.2 L).symm (Space.contract R c (JoinLegs.extend L σ.1)
          (JoinLegs.extend_extend σ.2.1) x)) := by
  rw [joinAllPairings_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h := legged_relabelLegs_contract c σ.2.1 σ.2.2 (JoinLegs.extend_extend σ.2.1) (Equiv.refl _)
    (fun _ => rfl) (JoinLegs.remaining σ.2.2 L).symm
    (fun k => congrArg Subtype.val ((JoinLegs.remaining σ.2.2 L).apply_symm_apply k).symm) x
  rw [mapLegsCls_refl] at h
  exact h.symm

/-- **The pairing of two graphs with marked legs.** The official pairing glues the legs in all ways
that respect the marks. It is the sum, over these ways of naming the legs of the first graph by the
legs of the second one, of the pairings of the proofs, in which each leg is glued to its namesake;
circles count the same scalar. -/
theorem legged_pairing {R X M : Type} [CommRing R] [Fintype M] [DecidableEq M] (c : R) (a : L → X)
    (b : M → X) [Fintype {φ : L ≃ M // ∀ l, b (φ l) = a l}] (x : Space R L) (y : Space R M) :
    Space.legged R Empty (LegPairing.pairing R c (DiagramSpace.ofSpace R a x)
        (DiagramSpace.ofSpace R b y)) =
      ∑ φ : {φ : L ≃ M // ∀ l, b (φ l) = a l},
        pairCls c (mapLegsCls R φ.1 (Space.legged R L x)) (Space.legged R M y) := by
  rw [LegPairing.pairing_ofSpace, LegPairing.glueMarked, LinearMap.sum_apply, LinearMap.sum_apply,
    map_sum]
  refine Finset.sum_congr (by congr!) fun φ _ => ?_
  have h := legged_relabelLegs_contract c sumComm_involutive sumComm_ne (pairLegs_pairLegs φ.1)
    ((φ.1.sumCongr (Equiv.refl M)).trans (Equiv.sumEmpty (M ⊕ M) Empty).symm)
    (by rintro (l | m) <;> simp [pairLegs, JoinLegs.extend]) (Equiv.equivEmpty _)
    (fun k => isEmptyElim k) (Space.union R x y)
  refine h.trans ?_
  rw [Space.legged_union, ← mapLegsCls_trans, pairCls, LinearMap.compr₂_apply,
    LinearMap.compr₂_apply, unionCls_mapLegsCls_left]

/-- **The pairing of the proofs**, in which each leg of one graph is glued to its namesake in the
other, is the official pairing of the graphs whose legs are marked by their own names. -/
theorem pairCls_legged {R : Type} [CommRing R] (c : R) (x y : Space R J) :
    pairCls c (Space.legged R J x) (Space.legged R J y) =
      Space.legged R Empty (LegPairing.pairing R c (DiagramSpace.ofSpace R id x)
        (DiagramSpace.ofSpace R id y)) := by
  let _ : Unique {φ : J ≃ J // ∀ l, id (φ l) = id l} :=
    ⟨⟨⟨Equiv.refl J, fun l => rfl⟩⟩, fun φ => Subtype.ext (Equiv.ext φ.2)⟩
  rw [legged_pairing, Fintype.sum_unique]
  exact congrArg (fun u => pairCls c u _) (mapLegsCls_refl _).symm

/-- **Gluing two graphs along some legs.** The proofs glue all legs of the first graph to legs of
the second one.  This is the official operation for a first graph without further legs; circles
count the same scalar. -/
theorem legged_fuse {R : Type} [CommRing R] (c : R) (x : Space R J) (y : Space R (J ⊕ L)) :
    Space.legged R L (Space.relabelLegs R (Equiv.emptySum Empty L)
      (LegPairing.fuse R c (Space.relabelLegs R (Equiv.sumEmpty J Empty).symm x) y)) =
      partialPairCls c (Space.legged R J x) (Space.legged R _ y) := by
  let e : (J ⊕ Empty) ⊕ (J ⊕ L) ≃ (J ⊕ J) ⊕ L :=
    ((Equiv.sumEmpty J Empty).sumCongr (Equiv.refl _)).trans (Equiv.sumAssoc J J L).symm
  have h := legged_relabelLegs_contract c sumComm_involutive sumComm_ne
    (fun z => JacobiDiagram.exchangeShared_involutive J Empty L z) e
    (by rintro ((j | ⟨⟨⟩⟩) | (j | l)) <;> rfl)
    ((JacobiDiagram.unsharedEquiv J Empty L).trans (Equiv.emptySum Empty L))
    (by rintro ⟨(j | l) | (j | l), h⟩ <;> first | rfl | exact l.elim | cases h)
    (Space.union R (Space.relabelLegs R (Equiv.sumEmpty J Empty).symm x) y)
  rw [← Space.relabelLegs_relabelLegs] at h
  refine h.trans ?_
  rw [Space.legged_union, Space.legged_relabelLegs, unionCls_mapLegsCls_left, mapLegsCls_trans,
    partialPairCls, LinearMap.compr₂_apply, LinearMap.compr₂_apply]
  refine congrArg (fun e => joinLegsCls R c _ _ (mapLegsCls R e _)) (Equiv.ext ?_)
  rintro (j | l | j) <;> rfl

end Published2.Links.LegPairing

end

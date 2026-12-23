/-
Joining two legs of a uni-trivalent graph: the operation of the proofs and the official one.
-/
import Canon.Bridge.Proofs.Jacobi.Legged
import Canon.Jacobi.Contract
import Canon.Other.Proofs.Lemmas.FiniteType.Legged.Contract

/-!
# Joining two legs

The proofs join the two last legs of a graph with the legs `L ⊕ Fin 2`, and forget the circle that
arises when these legs are the two ends of one edge.  The official contraction glues the legs along
any involution and multiplies by a scalar `δ` for every circle.  The operation of the proofs is the
official contraction for `δ = 1` and the involution that exchanges the two last legs and fixes the
others.

## Main statements

* `Published2.Links.LegContraction.toLegged_glue`: the two operations agree on graphs.
* `Published2.Links.LegContraction.legged_contract`: they agree on the spaces of graphs modulo AS
  and IHX.
-/

noncomputable section

open Jacobi Jacobi.Diagram Canon.FiniteType Canon.FiniteType.LeggedGraph

namespace Published2.Links.LegContraction

variable {V L : Type}

/-- The involution that exchanges the two last legs and fixes the others. -/
def exchange (L : Type) : L ⊕ Fin 2 → L ⊕ Fin 2 := Sum.map id Fin.rev

/-- The exchange of the two last legs is an involution. -/
theorem exchange_exchange (l : L ⊕ Fin 2) : exchange L (exchange L l) = l := by
  rcases l with l | k
  · rfl
  · exact congrArg Sum.inr (Fin.rev_rev k)

/-- The two last legs are moved. -/
theorem exchange_inr_ne (k : Fin 2) : exchange L (.inr k) ≠ .inr k := fun h =>
  (by decide : ∀ k : Fin 2, k.rev ≠ k) k (Sum.inr_injective h)

/-- The legs other than the two last ones are those that the involution fixes. -/
def remaining (L : Type) : L ≃ {l : L ⊕ Fin 2 // exchange L l = l} :=
  .ofBijective (fun l => ⟨.inl l, rfl⟩)
    ⟨fun _ _ h => Sum.inl_injective (congrArg Subtype.val h), by
      rintro ⟨l | k, h⟩
      exacts [⟨l, rfl⟩, absurd h (exchange_inr_ne k)]⟩

variable [DecidableEq L] [Fintype L]

/-- Gluing along the exchange of the two last legs is joining these legs. -/
theorem toLegged_glue [Finite V] [DecidableEq V] (D : Diagram V (L ⊕ Fin 2)) :
    (D.glue (exchange L) (D.glueValid_of_involutive exchange_exchange)).toLegged =
      (contract D.toLegged).mapLegs (remaining L) := by
  refine eq_of_mate fun p => ?_
  obtain ⟨q, rfl⟩ := ((Equiv.refl (V × Fin 3)).sumCongr (remaining L)).surjective p
  have hincl : ∀ q : LeggedPort V L,
      glueIncl (exchange L) ((Equiv.refl _).sumCongr (remaining L) q) = keptPort q := by
    rintro (a | l) <;> rfl
  have hfix : ∀ q : LeggedPort V L, legMap (exchange L) (keptPort q) = keptPort q := by
    rintro (a | l) <;> rfl
  rw [mapLegs, map_mate]
  refine glueIncl_injective (exchange L) ?_
  change glueIncl _ ((D.glue (exchange L) _).pair _) = _
  rw [glueIncl_glue_pair, hincl, hincl]
  change D.chase _ _ (D.pair (keptPort q)) = _
  rcases hj : joinedPort (D.pair (keptPort q)) with r | k
  · have hr := keptPort_of_joinedPort hj
    rw [hr, D.chase_of_fixed _ _ (hfix r), contract_mate_keptPort (G := D.toLegged) hr]
  · have hk : D.pair (keptPort q) = .inr (.inr k) := (Equiv.sumAssoc _ _ _).symm.injective hj
    obtain ⟨r, -, hr⟩ := exists_mate_rev D.toLegged hk
    have hne : legMap (exchange L) (.inr (.inr k) : HalfEdge V _) ≠ .inr (.inr k) := fun h =>
      exchange_inr_ne k (Sum.inr_injective h)
    rw [contract_mate_joined (G := D.toLegged) hk hr, hk, Fintype.card_sum, Fintype.card_fin,
      D.chase_succ_of_ne _ _ hne]
    exact (congrArg _ hr).trans (D.chase_of_fixed _ _ (hfix r))

/-- **Joining two legs.**  On the space of graphs modulo AS and IHX, the operation of the proofs
that joins the two last legs is the official contraction along the exchange of these legs, every
circle counting `1`; the legs that remain are named by `L` in the one and as the fixed legs in the
other. -/
theorem legged_contract {R : Type*} [CommRing R] (x : Space R (L ⊕ Fin 2)) :
    Space.legged R _ (Space.contract R 1 (exchange L) exchange_exchange x) =
      mapLegsCls R (remaining L) (contractCls R (Space.legged R _ x)) := by
  refine LinearMap.congr_fun
    (f := (Space.legged R _).toLinearMap ∘ₗ Space.contract R 1 (exchange L) exchange_exchange)
    (g := mapLegsCls R (remaining L) ∘ₗ contractCls R ∘ₗ (Space.legged R _).toLinearMap)
    (Space.hom_ext fun n D => ?_) x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← Diagram.cls_fin]
  rw [Space.contract_cls, one_pow, one_smul, Space.legged_cls, Space.legged_cls, contractCls_cls,
    mapLegsCls_cls, toLegged_glue]

end Published2.Links.LegContraction

import Canon.Lemmas.LMO.Graft
import Canon.Lemmas.LMO.Trees
import Canon.Lemmas.Jacobi.Sum
import Canon.Jacobi.Union

/-!
# Laws of the disjoint union of graphs, and grafting a fork at a leg of a union

On the spaces of diagrams the disjoint union of uni-trivalent graphs commutes with renaming the
legs, and is commutative and associative up to the names of the legs. Grafting a fork at a leg
of one of the two graphs of a union is the union with the grafted graph.

## Main results

* `Jacobi.Space.union_relabelLegs`: the union of renamed graphs is the renamed union.
* `Jacobi.Space.union_comm`, `Jacobi.Space.union_assoc`: commutativity and associativity.
* `Jacobi.Space.graft_union_left`, `Jacobi.Space.graft_union_right`: a fork grafted at a leg of
  the first, or of the second, graph of a union.
-/

noncomputable section

namespace Jacobi

namespace Space

variable (R : Type*) [CommRing R]

section union

variable {L L' M M' N : Type*} [DecidableEq L] [DecidableEq L'] [DecidableEq M] [DecidableEq M']
  [DecidableEq N]

/-- The disjoint union commutes with renaming the legs of the two graphs. -/
theorem union_relabelLegs (e : L ≃ L') (f : M ≃ M') (x : Space R L) (y : Space R M) :
    Space.union R (Space.relabelLegs R e x) (Space.relabelLegs R f y) =
      Space.relabelLegs R (Equiv.sumCongr e f) (Space.union R x y) := by
  induction x using Space.induction_on with
  | h0 => simp
  | hof n D =>
    induction y using Space.induction_on with
    | h0 => simp
    | hof m E =>
      rw [Space.relabelLegs_of, Space.relabelLegs_of, Space.union_of_of, Space.union_of_of,
        Space.relabelLegs_cls, Diagram.relabelLegs, Diagram.relabelLegs, Diagram.sum_map,
        Diagram.relabelLegs]
      congr 2
      ext z
      rcases z with ⟨v | w, i⟩ | l | m <;> rfl
    | hadd a b ha hb => simp only [map_add, ha, hb]
    | hsmul r a ha => simp only [map_smul, ha]
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]

/-- The disjoint union commutes with renaming the legs of the second graph. -/
theorem union_relabelLegs_right (e' : M ≃ M') (A : Space R L) (B : Space R M) :
    Space.union R A (Space.relabelLegs R e' B) =
      Space.relabelLegs R (Equiv.sumCongr (Equiv.refl L) e') (Space.union R A B) := by
  rw [← union_relabelLegs, LMO.relabelLegs_refl]

/-- The disjoint union commutes with renaming the legs of the first graph. -/
theorem union_relabelLegs_left (e : L ≃ L') (A : Space R L) (B : Space R M) :
    Space.union R (Space.relabelLegs R e A) B =
      Space.relabelLegs R (Equiv.sumCongr e (Equiv.refl M)) (Space.union R A B) := by
  rw [← union_relabelLegs, LMO.relabelLegs_refl]

/-- The disjoint union is associative, up to the names of the legs. -/
theorem union_assoc (x : Space R L) (y : Space R M) (z : Space R N) :
    Space.relabelLegs R (Equiv.sumAssoc L M N) (Space.union R (Space.union R x y) z) =
      Space.union R x (Space.union R y z) := by
  induction x using Space.induction_on with
  | h0 => simp
  | hof n D =>
    induction y using Space.induction_on with
    | h0 => simp
    | hof m E =>
      induction z using Space.induction_on with
      | h0 => simp
      | hof p F =>
        rw [← Diagram.cls_fin, ← Diagram.cls_fin, ← Diagram.cls_fin, Space.union_cls_cls,
          Space.union_cls_cls, Space.union_cls_cls, Space.union_cls_cls, Space.relabelLegs_cls,
          Diagram.sum_assoc]
        have h : ((D.sum E).sum F).map
            (Diagram.sumAssocEquiv (Fin n) (Fin m) (Fin p) L M N) =
            (((D.sum E).sum F).relabelLegs (Equiv.sumAssoc L M N)).relabel
              (Equiv.sumAssoc (Fin n) (Fin m) (Fin p)) := by
          rw [Diagram.relabelLegs, Diagram.relabel, Diagram.map_map]
          congr 1
          ext z
          rcases z with ⟨(v | w) | u, i⟩ | (l | m) | n <;> rfl
        rw [h, Diagram.cls_relabel]
      | hadd a b ha hb => simp only [map_add, ha, hb]
      | hsmul r a ha => simp only [map_smul, ha]
    | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]

/-- The disjoint union is commutative, up to the names of the legs. -/
theorem union_comm (x : Space R L) (y : Space R M) :
    Space.relabelLegs R (Equiv.sumComm L M) (Space.union R x y) = Space.union R y x := by
  induction x using Space.induction_on with
  | h0 => simp
  | hof n D =>
    induction y using Space.induction_on with
    | h0 => simp
    | hof m E =>
      rw [← Diagram.cls_fin, ← Diagram.cls_fin, Space.union_cls_cls, Space.union_cls_cls,
        Space.relabelLegs_cls, Diagram.sum_comm D E]
      have h : (D.sum E).map (Diagram.sumCommEquiv (Fin n) (Fin m) L M) =
          ((D.sum E).relabelLegs (Equiv.sumComm L M)).relabel (Equiv.sumComm (Fin n) (Fin m)) := by
        rw [Diagram.relabelLegs, Diagram.relabel, Diagram.map_map]
        congr 1
        ext z
        rcases z with ⟨v | w, i⟩ | l | m <;> rfl
      rw [h, Diagram.cls_relabel]
    | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]

/-- A fork grafted at a leg of the second of two graphs: the disjoint union with the grafted
graph is the grafted disjoint union, up to the names of the legs. -/
theorem union_graft (y : M) (A : Space R L) (B : Space R M) :
    Space.union R A (Space.graft R y B) =
      Space.relabelLegs R (Equiv.sumAssoc L M Unit)
        (Space.graft R (Sum.inr y) (Space.union R A B)) := by
  induction A using Space.induction_on with
  | h0 => simp
  | hof n D =>
    induction B using Space.induction_on with
    | h0 => simp
    | hof m E =>
      rw [Space.graft_of, ← Diagram.cls_fin, ← Diagram.cls_fin (R := R) m E, Space.union_cls_cls,
        Space.union_cls_cls, Space.graft_cls, Space.relabelLegs_cls]
      have h : D.sum (E.graft y) =
          (((D.sum E).graft (Sum.inr y)).relabelLegs (Equiv.sumAssoc L M Unit)).relabel
            (Equiv.sumAssoc (Fin n) (Fin m) Unit) := by
        rw [Diagram.graft, Diagram.sum_conj_swap_right, Diagram.sum_assoc, Diagram.graft,
          Diagram.relabelLegs, Diagram.relabel, Diagram.map_map, Diagram.map_conj_swap]
        have e : (Diagram.legEquiv ((Fin n ⊕ Fin m) ⊕ Unit) (Equiv.sumAssoc L M Unit)).trans
            (Diagram.vertexEquiv (L ⊕ M ⊕ Unit) (Equiv.sumAssoc (Fin n) (Fin m) Unit)) =
            Diagram.sumAssocEquiv (Fin n) (Fin m) Unit L M Unit := by
          ext z
          rcases z with ⟨(v | w) | u, i⟩ | (l | m) | n <;> rfl
        rw [e]
        rfl
      rw [h, Diagram.cls_relabel]
    | hadd x y hx hy => simp only [map_add, hx, hy]
    | hsmul r x hx => simp only [map_smul, hx]
  | hadd x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | hsmul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]

/-- Grafting a fork at a leg of the second graph of a union. -/
theorem graft_union_right (b : M) (x : Space R L) (y : Space R M) :
    Space.graft R (Sum.inr b) (Space.union R x y) =
      Space.relabelLegs R (Equiv.sumAssoc L M Unit).symm
        (Space.union R x (Space.graft R b y)) := by
  rw [union_graft, LMO.relabelLegs_relabelLegs, Equiv.self_trans_symm, LMO.relabelLegs_refl]

/-- Grafting a fork at a leg of the first graph of a union. -/
theorem graft_union_left (a : L) (x : Space R L) (y : Space R M) :
    Space.graft R (Sum.inl a) (Space.union R x y) =
      Space.relabelLegs R
        ((Equiv.sumAssoc L Unit M).trans
          ((Equiv.sumCongr (Equiv.refl L) (Equiv.sumComm Unit M)).trans
            (Equiv.sumAssoc L M Unit).symm))
        (Space.union R (Space.graft R a x) y) := by
  have h := Space.graft_relabelLegs R (Sum.inr a : M ⊕ L) (Equiv.sumComm M L) (Space.union R y x)
  rw [union_comm, graft_union_right, LMO.relabelLegs_relabelLegs,
    ← union_comm R (Space.graft R a x) y, LMO.relabelLegs_relabelLegs] at h
  rw [show Space.graft R (Sum.inl a) (Space.union R x y) =
    Space.graft R ((Equiv.sumComm M L) (Sum.inr a)) (Space.union R x y) from rfl, h]
  congr 2
  ext z
  rcases z with (l | u) | m <;> rfl

end union

end Space

end Jacobi

end

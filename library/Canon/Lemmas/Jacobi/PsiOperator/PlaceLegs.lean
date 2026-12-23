/-
An open diagram placed at the legs of a diagram.
-/
import Canon.Jacobi.ChordSubstitution
import Canon.Lemmas.Jacobi.ChordSubstitutionStrut
import Canon.Lemmas.Jacobi.LinkRelation
import Canon.Lemmas.Jacobi.VogelOpen

/-!
# Placing open diagrams at given legs

An open diagram is put at the legs of a fixed diagram, averaged over the bijections of the legs.
This puts a series with two legs in the place of a chord between any two points of any skeleton.

## Main definitions and statements

* `Jacobi.TangleSpace.placeLegs κ C`: an open diagram at the legs of `C`.
* `Jacobi.TangleSpace.placeLegs_strut`: the strut at the legs of a chord is the chord.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram Diagram

variable {k : Type*} [Field k] [CharZero k]

omit [CharZero k] in
/-- On two legs there is one graph without trivalent vertices. -/
theorem eq_of_isEmpty_of_card_two {V L : Type} [IsEmpty V] [Fintype L] (G G' : Diagram V L)
    (hL : Fintype.card L = 2) : G = G' := by
  classical
  refine Diagram.ext fun x => ?_
  rcases x with ⟨v, i⟩ | l
  · exact isEmptyElim v
  rcases h : G.pair (Sum.inr l) with ⟨v, i⟩ | a
  · exact isEmptyElim v
  rcases h' : G'.pair (Sum.inr l) with ⟨v, i⟩ | b
  · exact isEmptyElim v
  have ha : a ≠ l := fun e => G.pair_ne _ (h.trans (congrArg Sum.inr e))
  have hb : b ≠ l := fun e => G'.pair_ne _ (h'.trans (congrArg Sum.inr e))
  obtain ⟨x, hx⟩ : ∃ x, Finset.univ.erase l = {x} := Finset.card_eq_one.mp (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, hL])
  have h1 : a = x := Finset.mem_singleton.mp (hx ▸ Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩)
  have h2 : b = x := Finset.mem_singleton.mp (hx ▸ Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩)
  rw [h1, h2]

variable {S : Type} (κ : S → SiteKind) (C : TangleDiagram S)

/-- An open diagram placed at the legs of `C`, averaged over the bijections of the legs; a
diagram with another number of legs goes to zero. -/
def placeLegs : OpenSpace k →ₗ[k] TangleSpace k κ :=
  lift (fun D => ((Nat.factorial (Fintype.card C.L) : k))⁻¹ •
      ∑ g : D.L ≃ C.L, ofGraph κ C (Space.relabelLegs k g (D.graph.cls k)))
    (fun D E h => by
      obtain ⟨f, g, hg, -⟩ := h
      congr 1
      refine (Fintype.sum_equiv (Equiv.equivCongr g (Equiv.refl C.L)) _ _ fun e => ?_).symm
      rw [hg, map_sumCongr_eq, cls_relabel, cls_relabelLegs, Space.relabelLegs_relabelLegs]
      congr 3
      ext l
      change e l = g.trans ((g.symm.trans e).trans (Equiv.refl C.L)) l
      simp)
    (fun D v i j hij => by
      rw [← smul_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun g _ => ?_
      refine (congrArg (fun y => ofGraph κ C (Space.relabelLegs k g y))
        (cls_swap_slots (R := k) D.graph v hij)).trans ?_
      exact (congrArg (ofGraph κ C) (map_neg _ _)).trans (map_neg _ _))
    (fun D v w hD hvw => by
      rw [← smul_add]
      congr 1
      refine Eq.trans ?_ Finset.sum_add_distrib
      refine Finset.sum_congr rfl fun g _ => ?_
      refine (congrArg (fun y => ofGraph κ C (Space.relabelLegs k g y))
        (cls_ihx (R := k) D.graph hvw hD)).trans ?_
      exact (congrArg (ofGraph κ C) (map_add _ _ _)).trans (map_add _ _ _))
    (fun _ _ _ _ _ _ _ hs _ => absurd hs (by simp))
    (fun _ _ _ hs _ => absurd hs (by simp))

theorem placeLegs_of (D : TangleDiagram Unit) :
    placeLegs (k := k) κ C (of k _ D) = ((Nat.factorial (Fintype.card C.L) : k))⁻¹ •
      ∑ g : D.L ≃ C.L, ofGraph κ C (Space.relabelLegs k g (D.graph.cls k)) :=
  lift_of _ _ _ _ _ _ D

/-- The strut placed at the two legs of a chord is the chord. -/
theorem placeLegs_strut [IsEmpty C.V] (hC : Fintype.card C.L = 2) :
    placeLegs (k := k) κ C (of k _ SmallDiagram.strut) = of k κ C := by
  classical
  have hg : ∀ g : SmallDiagram.strut.L ≃ C.L,
      ofGraph κ C (Space.relabelLegs k g (SmallDiagram.strut.graph.cls k)) = of k κ C := by
    intro g
    have : IsEmpty SmallDiagram.strut.V := inferInstanceAs (IsEmpty Empty)
    have hgraph : (SmallDiagram.strut.graph.relabelLegs g).relabel
        (Equiv.equivOfIsEmpty SmallDiagram.strut.V C.V) = C.graph := by
      exact eq_of_isEmpty_of_card_two _ _ hC
    have h : ((SmallDiagram.strut.graph.relabelLegs g).cls k) = C.graph.cls k := by
      rw [← hgraph, cls_relabel]
    rw [← cls_relabelLegs, h, ofGraph_cls κ C C.graph C.linked_leg]
    rfl
  rw [placeLegs_of, Finset.sum_congr rfl fun g _ => hg g, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul k, smul_smul]
  have e : SmallDiagram.strut.L ≃ C.L :=
    Fintype.equivOfCardEq ((Fintype.card_fin 2).trans hC.symm)
  rw [Fintype.card_equiv e, hC, show Fintype.card SmallDiagram.strut.L = 2 from Fintype.card_fin 2,
    Nat.factorial_two, Nat.cast_two, inv_mul_cancel₀ (two_ne_zero' k), one_smul]

end TangleSpace

end Jacobi

end

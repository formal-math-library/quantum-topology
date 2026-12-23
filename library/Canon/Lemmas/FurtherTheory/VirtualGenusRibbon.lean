/-
The ribbon graph of a checkerboard coloured diagram lies on the surface of the diagram.
-/
import Canon.Lemmas.FurtherTheory.VirtualGenus
import Canon.Lemmas.Virtual.ColourGenus

/-!
# The genus by the ribbon graph of one colour

* `FurtherTheory.VirtualGenus.genus_eq_ribbonGraph_genus`: a checkerboard colourable diagram and
  the ribbon graph of one of its colours have one genus.
-/

open Equiv Equiv.Perm Diagram Virtual Virtual.LinkDiagram FurtherTheory.TwoValent

namespace FurtherTheory.VirtualGenus

variable {D : LinkDiagram} {χ : D.code.Dart → Bool}

/-- The pieces of the coloured diagram are the classes under turns and arcs. -/
theorem pieceStep_setoid_eq (D : LinkDiagram) :
    Relation.EqvGen.setoid D.PieceStep = carrier D := by
  have et : ∀ y, carrier D y (D.turn y) := fun y =>
    (le_sup_left : SameCycle.setoid D.turn ≤ carrier D)
      (⟨1, by rw [zpow_one]⟩ : D.turn.SameCycle y (D.turn y))
  have ee : ∀ y, carrier D y (D.code.edge y) := fun y =>
    (le_sup_right : SameCycle.setoid D.code.edgePerm ≤ carrier D)
      (⟨1, by rw [zpow_one]; rfl⟩ : D.code.edgePerm.SameCycle y (D.code.edge y))
  refine le_antisymm (Setoid.eqvGen_le fun a b h => ?_) (sup_le ?_ ?_)
  · rcases h with rfl | rfl | ⟨hv, rfl⟩
    · exact ee a
    · exact Setoid.trans' _ (ee a) (et _)
    · have e2 : D.turn (D.turn a) = D.code.opp a := by
        have h1 : D.turn a = D.code.rot a := by
          show (if D.isVirtual a.1 then D.code.opp a else D.code.rot a) = _
          rw [hv]; rfl
        rw [h1]
        show (if D.isVirtual a.1 then D.code.opp (D.code.rot a) else D.code.rot (D.code.rot a)) = _
        rw [hv]
        exact Prod.ext rfl (by show a.2 + 1 + 1 = a.2 + 2; rw [add_assoc, one_add_one_eq_two])
      rw [← e2]
      exact Setoid.trans' _ (et a) (et _)
  · refine sameCycle_setoid_le_of_step _ _ fun a => ?_
    refine Relation.EqvGen.trans _ (D.code.edge a) _ (Relation.EqvGen.rel _ _ (Or.inl rfl))
      (Relation.EqvGen.rel _ _ (Or.inr (Or.inl ?_)))
    show D.turn a = D.turn (D.code.edge (D.code.edge a))
    rw [D.code.edge_edge]
  · exact sameCycle_setoid_le_of_step _ _ fun a => Relation.EqvGen.rel _ _ (Or.inl rfl)

/-- The regions of the two colours are the boundary circles, the loops cutting their spheres in
two. -/
theorem card_blackRegion_add (hχ : D.IsCheckerboardColouring χ) :
    Nat.card (BlackRegion hχ) + Nat.card (BlackRegion hχ.compl) =
      numCycles D.nextCorner + 2 * D.code.loops := by
  let f : D.BlackDart χ ⊕ D.BlackDart (fun d => !χ d) → D.code.Dart :=
    Sum.elim Subtype.val Subtype.val
  let ν : Perm (D.BlackDart χ ⊕ D.BlackDart fun d => !χ d) :=
    Perm.sumCongr (blackWalk hχ) (blackWalk hχ.compl)
  have hf : Function.Bijective f := by
    refine ⟨?_, fun d => ?_⟩
    · rintro (⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩) h <;> cases h
      · rfl
      · exact absurd hb (by simp [ha])
      · exact absurd ha (by simp [hb])
      · rfl
    · cases h : χ d
      · exact ⟨Sum.inr ⟨d, by simp [h]⟩, rfl⟩
      · exact ⟨Sum.inl ⟨d, h⟩, rfl⟩
  have hν : ∀ z, D.nextCorner (f z) = f (ν z) := by rintro (a | a) <;> rfl
  let sB := SameCycle.setoid (blackWalk hχ)
  let sW := SameCycle.setoid (blackWalk hχ.compl)
  have h1 : Nat.card (Quotient (SameCycle.setoid ν)) = Nat.card (Quotient sB ⊕ Quotient sW) := by
    let c : _ → Quotient sB ⊕ Quotient sW := Sum.map (Quotient.mk sB) (Quotient.mk sW)
    refine card_quotient_eq_of_classifier _ c ?_ fun x y => ⟨fun h => ?_, fun h => ?_⟩
    · rintro (q | q) <;> induction q using Quotient.inductionOn with
        | h a => first | exact ⟨Sum.inl a, rfl⟩ | exact ⟨Sum.inr a, rfl⟩
    · rcases x with x | x <;> rcases y with y | y <;>
        simp only [c, Sum.map_inl, Sum.map_inr, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq] at h
      · exact (sameCycle_map_iff (σ' := ν) Sum.inl_injective fun _ => rfl).2 (Quotient.exact h)
      · exact (sameCycle_map_iff (σ' := ν) Sum.inr_injective fun _ => rfl).2 (Quotient.exact h)
    · refine (sameCycle_setoid_le_of_step ν (Setoid.ker c) fun z => ?_) h
      rcases z with a | a
      · exact congrArg Sum.inl (Quotient.sound (s := sB) (⟨1, by rw [zpow_one]⟩ :
          (blackWalk hχ).SameCycle a (blackWalk hχ a)))
      · exact congrArg Sum.inr (Quotient.sound (s := sW) (⟨1, by rw [zpow_one]⟩ :
          (blackWalk hχ.compl).SameCycle a (blackWalk hχ.compl a)))
  have h2 : numCycles D.nextCorner = Nat.card (Quotient (SameCycle.setoid ν)) := by
    rw [numCycles_eq_numOrbits, CombinatorialMapB.numOrbits_singleton]
    exact (Nat.card_congr (Quotient.congr (Equiv.ofBijective f hf) fun a b =>
      (sameCycle_map_iff (σ := ν) hf.injective hν).symm)).symm
  rw [h2, h1, Nat.card_sum]
  show Nat.card (Quotient sB ⊕ Fin D.code.loops) + Nat.card (Quotient sW ⊕ Fin D.code.loops) = _
  rw [Nat.card_sum, Nat.card_sum, Nat.card_fin]
  omega

/-- **The graph of one colour lies on the surface of the diagram.** -/
theorem genus_eq_ribbonGraph_genus (hχ : D.IsCheckerboardColouring χ) :
    (D.ribbonGraph χ hχ).genus = D.genus := by
  obtain ⟨e, -⟩ := exists_ribbonGraph_edgeEquiv hχ
  have hE : Nat.card (D.ribbonGraph χ hχ).Edge = D.numClassical := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
  have hk : (D.ribbonGraph χ hχ).numComponentsOn Set.univ = D.numPieces + D.code.loops := by
    rw [numComponentsOn_univ_eq hχ, Nat.card_sum, Nat.card_fin, numPieces_eq_card,
      ← pieceStep_setoid_eq]
  have h := card_blackRegion_add hχ
  show (2 * _ + _ - (_ + _)) / 2 = _
  rw [hk, hE, numBoundary_univ hχ, h]
  simp only [LinkDiagram.genus]
  omega

end FurtherTheory.VirtualGenus

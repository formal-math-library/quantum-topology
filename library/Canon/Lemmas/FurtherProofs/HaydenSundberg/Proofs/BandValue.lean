/-
The values of the two band moves on the diagram of `J`.
-/
import Canon.Bridge.Proofs.BarNatan.Reading
import Canon.Bridge.Proofs.BarNatan.StepValue
import Canon.Bridge.Proofs.Knot.Movie.SaddleStepMovie
import Canon.Knot.BallSurface.Proofs.Khovanov.BandNaturality
import Canon.Knot.BallSurface.Proofs.Khovanov.Steps
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.DiscCycle

/-!
# The values of the two band moves

A cobordism that shows the step of a band move keeps every crossing with its number, so its band
lies at the two edges that the move cuts, and it acts on chains as the saddle along this band.

## Main results

* `FurtherProofs.HaydenSundberg.exists_value_of_bandStep`.
-/

noncomputable section

open CategoryTheory
open Canon (LinkDiagram VirtualTangleDiagram)
open Canon.BarNatan (toKobUpToSign)
open Canon.LinkHomology
open Canon.LinkCobordism (drawnBracket)
open Knot.HaydenSundberg (knotCode bandCode bandStep)
open FarFloer.HaydenSundberg (slotIndex slotIndex_injective exists_saddle_relabelling)
open TopologicalFour.BallSurfaces

attribute [local instance] Mat_.linear

namespace FurtherProofs.HaydenSundberg

/-- A saddle keeps the edges away from the ends of its band. -/
theorem edge_saddle_of_not_isEndPlace {C : LinkDiagram} (b : C.SaddleBand)
    {y : Fin C.numCrossings × Fin 4} (h : ¬ b.IsEndPlace (.inl y)) :
    (C.saddle b).edge y = C.edge y := by
  show b.rewire (C.edge y) = C.edge y
  cases b with
  | betweenEdges x u hx hu ne hf =>
    have hxy : y ≠ x ∧ y ≠ C.edge x := ⟨fun e => h (.inl ⟨x, rfl, .inl e⟩),
      fun e => h (.inl ⟨x, rfl, .inr e⟩)⟩
    have huy : y ≠ u ∧ y ≠ C.edge u := ⟨fun e => h (.inr ⟨u, rfl, .inl e⟩),
      fun e => h (.inr ⟨u, rfl, .inr e⟩)⟩
    have hflip : ∀ z, y ≠ C.edge z → C.edge y ≠ z := fun z hz e => hz (by rw [← e, C.edge_edge])
    show (Equiv.swap x u * Equiv.swap (C.edge x) (C.edge u)) (C.edge y) = C.edge y
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (C.edge.injective.ne hxy.1)
      (C.edge.injective.ne huy.1), Equiv.swap_apply_of_ne_of_ne (hflip x hxy.2) (hflip u huy.2)]
  | _ => rfl

/-- The diagram after the band move number `i`. -/
abbrev bandDiagram (i : Fin 2) : LinkDiagram := (bandCode i).1.toLinkDiagram (bandCode i).2

/-- The band move cuts the edges at its two slots. -/
theorem slotIndex_edge_bandDiagram_ne : ∀ i : Fin 2,
    slotIndex ((bandDiagram i).edge (discSlot i)) ≠ slotIndex (discDiagram.edge (discSlot i)) ∧
      slotIndex ((bandDiagram i).edge (discSlot' i)) ≠
        slotIndex (discDiagram.edge (discSlot' i)) := by
  decide +kernel

variable {i : Fin 2} {F : Knot.Frame knotCode} {G : Knot.Frame (bandCode i)}
  {E : Knot.LinkCobordism F.link G.link}

/-- **The value of a band move.** -/
theorem exists_value_of_bandStep (h : (bandStep i).IsShownBy F G E) :
    ∃ (ψ : drawnBracket F.drawnDiagram ⟶ drawnBracket G.drawnDiagram)
      (N : (discDiagram.saddle (discBand i)).Relabelling (bandDiagram i)),
      E.toSlab.IsFormalValue F.toDrawing G.toDrawing ((toKobUpToSign ℤ).map ψ) ∧
        formalChains GaussianInt ψ =
          relabelChains GaussianInt N ∘ₗ saddleChains GaussianInt 0 0 (discBand i) := by
  obtain ⟨F', G', I, E', I', hI, hE, hI', hiso⟩ := h
  have hs : Knot.IsSaddleStep F' G' E' (bandStep i) := hE
  obtain ⟨-, -, -, C, b, -, -, -, -, pre, post, -, -, -, -, -, -, -, -, -, hμ⟩ :=
    hs.exists_underlies rfl
  obtain ⟨ψ, hψ, hψc⟩ := exists_isFormalValue_of_isSaddleStep rfl hs hμ
  have hX := F'.toDrawing.isPlanar_ofLinkDiagram
  have hY := G'.toDrawing.isPlanar_ofLinkDiagram
  have hC := LinkDiagram.SlidTriangle.isPlanar_of_relabelling pre.inverse hX
  have hS := LinkDiagram.SlidTriangle.isPlanar_of_relabelling post hY
  -- every crossing keeps its number
  have hnum : ∀ c, ((post.crossing (pre.crossing c) : Fin 17) : ℕ) = c := fun c =>
    (((hμ.2.1 (c, 0) (post.crossing (pre.crossing c), 0)).2
      ⟨(DressedStep.stepRel_crossing_iff _ _ _).2 ⟨_, rfl, rfl⟩, rfl⟩).1).symm
  have hslot : ∀ y, slotIndex (Prod.map post.crossing id (Prod.map pre.crossing id y)) =
      slotIndex y := fun y => congrArg (4 * · + (y.2 : ℕ)) (hnum y.1)
  have hend : ∀ y, slotIndex ((bandDiagram i).edge y) ≠ slotIndex (discDiagram.edge y) →
      b.IsEndPlace (pre.point (.inl y)) := fun y hy => by_contra fun hb => hy <| by
    have ht : Prod.map post.crossing id (Prod.map pre.crossing id y) = y :=
      slotIndex_injective (hslot y)
    have e : (bandDiagram i).edge (Prod.map post.crossing id (Prod.map pre.crossing id y)) =
        Prod.map post.crossing id (Prod.map pre.crossing id (discDiagram.edge y)) :=
      (post.edge_eq _).symm.trans (congrArg (Prod.map post.crossing id)
        ((edge_saddle_of_not_isEndPlace b hb).trans (pre.edge_eq y).symm))
    rw [ht] at e
    exact (congrArg slotIndex e).trans (hslot _)
  obtain ⟨N, -, -, hN⟩ := exists_saddle_relabelling (R := GaussianInt) pre (discSlot i)
    (discSlot' i) (isOutgoing_discSlot i) (isOutgoing_discSlot' i) (discSlot_ne i) (canBand_disc i)
    b (hend _ (slotIndex_edge_bandDiagram_ne i).1) (hend _ (slotIndex_edge_bandDiagram_ne i).2)
    hC hS
  refine ⟨ψ, LinkDiagram.Relabelling.between post N.inverse, ?_, ?_⟩
  · have := (Knot.LinkCobordism.isFormalValue_stack
      (Knot.LinkCobordism.isFormalValue_stack hI.isPlainIsotopy.isFormalValue hψ)
      hI'.isPlainIsotopy.isFormalValue).of_isotopic
        (Knot.LinkCobordism.isIsotopicRelBoundary_toSlab hiso)
    rwa [Category.id_comp, Category.comp_id] at this
  · rw [hψc, hN, ← LinearMap.comp_assoc, relabelChains_comp_of_isPlanar
      (P := LinkDiagram.Relabelling.between post N.inverse) (fun _ => rfl) (fun _ => rfl)
      (LinkDiagram.SlidTriangle.isPlanar_of_relabelling N hS) hS hY]

end FurtherProofs.HaydenSundberg

end

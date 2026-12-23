/-
The surfaces of interactions whose pictures have at most one circle are spherical.
-/
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.ActConnects
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.MarkInduction
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.Spherical

/-!
# Spherical surfaces of interactions

The surface of an interaction between two states with at most one circle in the hole, counted at
both ends, consists of spheres with holes if its Euler characteristic is zero: all components but
at most one meet both ends, so there are no more than half as many as there are circles at the ends.

## Main results

* `FurtherTheory.isSpherical_actSurface`.
-/

noncomputable section

namespace FurtherTheory

open BarNatan Diagram Diagram.PD _root_.ClarkMorrisonWalker DisorientedSurface Function Sum

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) []}
  {L L' : OrientedTangleDiagram s₀} {T : ∀ j, OrientedTangleDiagram (ss j)}
  {m : ℕ} {J : D.PieceRegion (withActive L T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T)}
  {hJ : D.IsRegionGluing (withActive L T) J}
  {m' : ℕ} {J' : D.PieceRegion (withActive L' T) → Fin m'}
  {ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T)}
  {hJ' : D.IsRegionGluing (withActive L' T) J'}
  {a : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool}
  {a' : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings → Bool}
  {mate : HoleMark L L' → HoleMark L L'}
  (hm : IsSeamPairing (stateMate (actMate D T J ν hJ J' ν' hJ' mate (a := a) (a' := a'))))

/-- Elements outside the range of one function are no more than another function covers. -/
theorem natCard_le_of_mem_range_or {α β γ : Type*} [Finite α] [Finite β] {f : α → γ} {g : β → γ}
    (h : ∀ c, c ∈ Set.range f ∨ c ∈ Set.range g) : Nat.card γ ≤ Nat.card α + Nat.card β := by
  rw [← Nat.card_sum]
  refine Nat.card_le_card_of_surjective (Sum.elim f g) fun c => ?_
  rcases h c with ⟨x, hx⟩ | ⟨x, hx⟩
  exacts [⟨inl x, hx⟩, ⟨inr x, hx⟩]

/-- **The surface of an interaction with at most one circle in the hole is spherical** if its Euler
characteristic is zero. -/
theorem isSpherical_actSurface
    (hχ : (stateSurface hm (ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False)).eulerChar = 0)
    (hc : Nat.card (L.smoothing (holeState L T a)).Loop +
      Nat.card (L'.smoothing (holeState L' T a')).Loop ≤ 1) :
    (stateSurface hm (ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False)).IsSpherical := by
  let Y := stateSurface hm (ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False)
  obtain ⟨f, hf⟩ := exists_mem_range_upperComp_or hm
  obtain ⟨f', hf'⟩ := exists_mem_range_lowerComp_or hm
  have h₁ : Nat.card Y.Component ≤ _ := natCard_le_of_mem_range_or hf
  have h₂ : Nat.card Y.Component ≤ _ := natCard_le_of_mem_range_or hf'
  have h₃ := Y.eulerChar_add_le
  obtain ⟨n, h₄⟩ := even_eulerChar_add
    (exists_markPotential (D.composite (withActive L T) J ν hJ).toCode.1 _ a)
    (exists_markPotential (D.composite (withActive L' T) J' ν' hJ').toCode.1 _ a') Y
  refine ⟨fun _ => rfl, fun k => ?_, ?_⟩
  · obtain ⟨u | v, rfl⟩ := surjective_pointComponent hm k
    exacts [(exists_lowerComp_eq hm u).imp' inl fun _ h => h,
      (exists_upperComp_eq hm v).imp' inr fun _ h => h]
  · show Y.eulerChar + _ + _ = 2 * (Nat.card Y.Component : ℤ)
    have h₅ : Y.eulerChar = 0 := hχ
    omega

end FurtherTheory

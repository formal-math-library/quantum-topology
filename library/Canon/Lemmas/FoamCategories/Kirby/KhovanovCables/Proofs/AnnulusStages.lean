/-
The stages of an annulus between parallels on towers.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.ParallelComparisons
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.StageValues
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.TurnSigns

/-!
# Annuli in stages and the maps of towers

An annulus is born between two parallels of a cable in three stages: a circle is born, it grows to a
pair of parallels that turn back at the marked point, and a saddle joins the ends.  The map of an
annulus on the towers is composed likewise.  On labelled states both are proportional.

## Main results

* `FoamCat.exists_birth_value`, `FoamCat.exists_death_value`.
-/

open CategoryTheory
open Canon.LinkHomology
open FoamCat.KirbyColour KhRTwo
open scoped Manifold Topology

noncomputable section

namespace FoamCat

variable {k : Type} [Field k] [CharZero k] {r : ℕ} {T : FramedTangle r [] []} {S : CableSetting T}
  {m : Fin r → ℕ} {i : Fin r} {j : ℕ} (hj : j ≤ m i) {y : Parallel m → ℝ} {hy : ArePlaces y}
  {x : Parallel (addPair m i) → ℝ} {hx : ArePlaces x} (hxy : ∀ b, x (newParallel i j b) = y b)
  (C₁ : CableComparison k S hy) (C₂ : CableComparison k S hx) (t : Fin r → ℤ) {V W : DrawnLink}
  {M : (mirrorDrawn (S.cable hy)).diagram.addCircle.Relabelling (mirrorDrawn V).diagram}
  {F : Chains ℤ (mirrorDrawn V).diagram →ₗ[ℤ] Chains ℤ (mirrorDrawn W).diagram}
  {F' : Chains ℤ (mirrorDrawn W).diagram →ₗ[ℤ] Chains ℤ (mirrorDrawn V).diagram}
  {Ω : Set (ℝ × ℝ)} (hM : IsAddedCircle (mirrorDrawn (S.cable hy)) (mirrorDrawn V) M)
  (hF : IsOutsideEquiv (mirrorDrawn V) (mirrorDrawn W) (Equiv.refl _) Ω F F')
  (hcol : ∀ y ∈ Ω, ∀ q q', IsOver (mirrorDrawn V) q y → IsOver (mirrorDrawn W) q' y →
    windingColour (mirrorDrawn W) q' = windingColour (mirrorDrawn V) q)
  (hΩ : ∀ c, Ω ∈ 𝓝 ((mirrorDrawn (S.cable hy)).drawing.crossingPoint c))
  (hΩ' : ∀ (j s : ℕ) (l : Fin r) (up : Bool) (b : Fin (m l)),
    (levelWord [] T.layers j)[s]? = some (some l, up) → (j, s) ≠ S.marking.point i →
      planePoint (S.tube l (S.strands.place (j, s), (y ⟨l, b⟩ : ℂ))) ∈ Ω)
  (hW : IsTurnedPicture (mirrorDrawn W) S.diagram (fun i t => S.link i t 2) S.level S.window
    (addPair m i) (fun i a => -(S.width * Real.arctan (placeAt x i a))) i j
      (S.strands.place (S.marking.point i)))
  {C : Canon.LinkDiagram} {b : C.SaddleBand} {N N' : Canon.Link} (D : C.Drawing N)
  (D' : (C.saddle b).Drawing N')
include hj hxy hM hF hcol hΩ hΩ' hW D D'

/-- **An annulus is born in stages.** -/
theorem exists_birth_value {B : Knot.LinkCobordism (S.cable hy).link V.link}
    {G : Knot.LinkCobordism V.link W.link} {E : Knot.LinkCobordism W.link (S.cable hx).link}
    (hB : HasMirrorValue B (circleIn M)) (hG : HasMirrorValue G F)
    {pre : (mirrorDrawn W).diagram.Relabelling C}
    {post : (C.saddle b).Relabelling (mirrorDrawn (S.cable hx)).diagram} (hp : IsSaddled pre post)
    (hE : HasMirrorValue E (saddleMap pre post)) :
    ∃ Z : (S.tower t m k).1 ⟶ (S.tower t (addPair m i) k).1,
      S.marking.IsGeneratorMap .cup t t m (addPair m i) i j (S.towerAfter_stages t m)
          (S.towerAfter_stages t (addPair m i)) ((tangleClass k 0).map Z) ∧
        HasCommonValue ((B.stack G).stack E) (C₁.isStateComparison t) (C₂.states t) Z := by
  have hm := addPair_eq_update m i
  have hsigns : (mirrorDrawn W).diagram.numPositive = (S.code hx).numPositive ∧
      (mirrorDrawn W).diagram.numNegative = (S.code hx).numNegative :=
    ⟨(numPositive_saddle pre post).symm, (numNegative_saddle pre post).symm⟩
  have hwrithe := S.writhe_addPair hx hy
  obtain ⟨A⟩ := S.nonempty_turnedComparison k t hj (-1) hW (by
    rw [hsigns.2]
    exact S.strands.numNegative_placedCable S.isProjectionOf S.isFamilyGrid S.isRibbon S.width_le
      hx (X := S.cable hx) (Fintype.equivFin (Parallel _)).symm fun _ _ => rfl)
  obtain ⟨F₁, F₂, hgen, hk₁, hk₂⟩ := S.marking.exists_annulusBirth_keeps k t (some fun w => (0, w))
    hj hm (S.towerAfter_stages t m) (S.towerAfter_stages t (addPair m i))
    (S.towerAfter_turnedStages t hj (-1))
  obtain ⟨Ω₁, hΩ₁, hcross₁, hover₁, hcar₁, -⟩ := A.exists_oldPlaces hW C₁ hxy hΩ hΩ'
  obtain ⟨Ω₂, hcross₂, -, hover₂, hover₂', hiff₂, hcar₂, -⟩ := A.exists_allPlaces hW C₂
  refine ⟨F₁ ≫ F₂, hgen, HasCommonValue.stack (h' := A.isStateComparison)
    (hasCommonValue_birth hM hF hcol hB hG _ A.isStateComparison ?_
      (fun c => ⟨hΩ₁ (hcross₁ c), hcar₁ F₁ hk₁ (hcross₁ c)⟩)
      fun q => (hover₁ q).imp fun p h => ⟨⟨hΩ₁ h.1, hcar₁ F₁ hk₁ h.1⟩, h.2⟩)
    (hasCommonValue_saddle D D' hp hE _ (C₂.isStateComparison t) ?_ (hcar₂ F₂ hk₂) hcross₂ hover₂
      hover₂' hiff₂) (C₂.isStateComparison t)⟩
  · rw [hsigns.1, hsigns.2]
    linarith
  · rw [hsigns.1, hsigns.2]
    ring

/-- **An annulus dies in stages.** -/
theorem exists_death_value {B : Knot.LinkCobordism V.link (S.cable hy).link}
    {G : Knot.LinkCobordism W.link V.link} {E : Knot.LinkCobordism (S.cable hx).link W.link}
    (hB : HasMirrorValue B (circleOut M)) (hG : HasMirrorValue G F')
    {pre : (mirrorDrawn (S.cable hx)).diagram.Relabelling C}
    {post : (C.saddle b).Relabelling (mirrorDrawn W).diagram} (hp : IsSaddled pre post)
    (hE : HasMirrorValue E (saddleMap pre post)) :
    ∃ Z : (S.tower t (addPair m i) k).1 ⟶ (S.tower t m k).1,
      S.marking.IsGeneratorMap .cap t t (addPair m i) m i j (S.towerAfter_stages t (addPair m i))
          (S.towerAfter_stages t m) ((tangleClass k 0).map Z) ∧
        HasCommonValue (E.stack (G.stack B)) (C₂.isStateComparison t) (C₁.states t) Z := by
  have hm := addPair_eq_update m i
  have hsigns : (mirrorDrawn W).diagram.numPositive = (S.code hx).numPositive ∧
      (mirrorDrawn W).diagram.numNegative = (S.code hx).numNegative :=
    ⟨numPositive_saddle pre post, numNegative_saddle pre post⟩
  have hwrithe := S.writhe_addPair hx hy
  obtain ⟨A⟩ := S.nonempty_turnedComparison k t hj 1 hW (by
    rw [hsigns.2]
    exact S.strands.numNegative_placedCable S.isProjectionOf S.isFamilyGrid S.isRibbon S.width_le
      hx (X := S.cable hx) (Fintype.equivFin (Parallel _)).symm fun _ _ => rfl)
  obtain ⟨F₁, F₂, hgen, hk₁, hk₂⟩ := S.marking.exists_annulusDeath_keeps k t (some fun w => (0, w))
    hj hm (S.towerAfter_stages t m) (S.towerAfter_stages t (addPair m i))
    (S.towerAfter_turnedStages t hj 1)
  obtain ⟨Ω₁, hΩ₁, hcross₁, hover₁, -, hcar₁⟩ := A.exists_oldPlaces hW C₁ hxy hΩ hΩ'
  obtain ⟨Ω₂, -, hcross₂, hover₂, hover₂', hiff₂, -, hcar₂⟩ := A.exists_allPlaces hW C₂
  refine ⟨F₁ ≫ F₂, hgen, HasCommonValue.stack (h' := A.isStateComparison)
    (hasCommonValue_saddle D D' hp hE _ A.isStateComparison ?_ (hcar₂ F₁ hk₁) hcross₂ hover₂'
      hover₂ fun p hp => (hiff₂ p hp).symm)
    (hasCommonValue_death hM hF hcol hB hG (C₁.isStateComparison t) A.isStateComparison ?_
      (fun c => ⟨hΩ₁ (hcross₁ c), hcar₁ F₂ hk₂ (hcross₁ c)⟩)
      fun q => (hover₁ q).imp fun p h => ⟨⟨hΩ₁ h.1, hcar₁ F₂ hk₂ h.1⟩, h.2⟩)
    (C₁.isStateComparison t)⟩
  · rw [hsigns.1, hsigns.2]
    ring
  · rw [hsigns.1, hsigns.2]
    linarith

end FoamCat

end

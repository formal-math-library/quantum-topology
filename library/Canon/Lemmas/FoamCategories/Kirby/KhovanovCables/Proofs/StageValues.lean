/-
The stages of the movie of an annulus on labelled states.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CarriedPlaces
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CommonMaps
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CupComparison

/-!
# The stages of the movie of an annulus

In the movie of an annulus a circle is born and moves, and a saddle joins it to itself.  On labelled
states each of these two parts is proportional to every chain map that keeps enough of the plane and
has the right degree.

## Main results

* `FoamCat.hasCommonValue_birth`, `FoamCat.hasCommonValue_death`: the circle.
* `FoamCat.hasCommonValue_saddle`: the saddle.
-/

noncomputable section

open BarNatan Set
open Canon.LinkHomology KhRTwo

namespace FoamCat

variable {k : Type} [Field k] [CharZero k] {X V W : DrawnLink} {L L' : TangleKom k 0} {d d' : ℤ}
  {φ : ∀ i, EmptyChains L i →ₗ[k] Chains k (mirrorDrawn X).diagram}
  {φ' : ∀ i, EmptyChains L' i →ₗ[k] Chains k (mirrorDrawn W).diagram} {S : Set (ℝ × ℝ)}

section Circle

variable {M : (mirrorDrawn X).diagram.addCircle.Relabelling (mirrorDrawn V).diagram}
  {F : Chains ℤ (mirrorDrawn V).diagram →ₗ[ℤ] Chains ℤ (mirrorDrawn W).diagram}
  {F' : Chains ℤ (mirrorDrawn W).diagram →ₗ[ℤ] Chains ℤ (mirrorDrawn V).diagram}
  (hM : IsAddedCircle (mirrorDrawn X) (mirrorDrawn V) M)
  (hF : IsOutsideEquiv (mirrorDrawn V) (mirrorDrawn W) (Equiv.refl _) S F F')
  (hcol : ∀ y ∈ S, ∀ q q', IsOver (mirrorDrawn V) q y → IsOver (mirrorDrawn W) q' y →
    windingColour (mirrorDrawn W) q' = windingColour (mirrorDrawn V) q)
include hM hF hcol

/-- **A circle is born and moves.** -/
theorem hasCommonValue_birth {B : Knot.LinkCobordism X.link V.link}
    {G : Knot.LinkCobordism V.link W.link} (hB : HasMirrorValue B (circleIn M))
    (hG : HasMirrorValue G F) (h : IsStateComparison L (mirrorDrawn X).diagram d φ)
    (h' : IsStateComparison L' (mirrorDrawn W).diagram d' φ') (hd : d' = d + 1) {C : L.1 ⟶ L'.1}
    (hcross : ∀ x, (mirrorDrawn X).drawing.crossingPoint x ∈ S ∩ carriedPlaces φ φ' C)
    (hover : ∀ q, ∃ y ∈ S ∩ carriedPlaces φ φ' C, IsOver (mirrorDrawn X) q y) :
    HasCommonValue (B.stack G) h φ' C := by
  refine ⟨_, hB.stack hG, areProportional_circleIn (hF.mono inter_subset_left) hM hcross hover ?_⟩
  have key := keepsOver_carryStates h h' (F := C) (S := S ∩ carriedPlaces φ φ' C) inter_subset_right
    fun y hy q q' hq hq' =>
      (hcol y hy.1 _ q' (hM.isOver q y hq) hq').trans (hM.colour q)
  rwa [hd, add_sub_cancel_left] at key

/-- **A circle moves back and dies.** -/
theorem hasCommonValue_death {B : Knot.LinkCobordism V.link X.link}
    {G : Knot.LinkCobordism W.link V.link} (hB : HasMirrorValue B (circleOut M))
    (hG : HasMirrorValue G F') (h : IsStateComparison L (mirrorDrawn X).diagram d φ)
    (h' : IsStateComparison L' (mirrorDrawn W).diagram d' φ') (hd : d = d' + 1) {C : L'.1 ⟶ L.1}
    (hcross : ∀ x, (mirrorDrawn X).drawing.crossingPoint x ∈ S ∩ carriedPlaces φ' φ C)
    (hover : ∀ q, ∃ y ∈ S ∩ carriedPlaces φ' φ C, IsOver (mirrorDrawn X) q y) :
    HasCommonValue (G.stack B) h' φ C := by
  refine ⟨_, hG.stack hB, areProportional_circleOut (hF.mono inter_subset_left) hM hcross hover ?_⟩
  have key := keepsOver_carryStates h' h (F := C) (S := S ∩ carriedPlaces φ' φ C) inter_subset_right
    fun y hy q q' hq hq' =>
      ((hcol y hy.1 _ q (hM.isOver q' y hq') hq).trans (hM.colour q')).symm
  rwa [hd, add_sub_cancel_left] at key

end Circle

/-- **A saddle.** -/
theorem hasCommonValue_saddle {C : Canon.LinkDiagram} {b : C.SaddleBand} {N N' : Canon.Link}
    (D : C.Drawing N) (D' : (C.saddle b).Drawing N') {pre : (mirrorDrawn X).diagram.Relabelling C}
    {post : (C.saddle b).Relabelling (mirrorDrawn W).diagram} (hp : IsSaddled pre post)
    {E : Knot.LinkCobordism X.link W.link} (hE : HasMirrorValue E (saddleMap pre post))
    (h : IsStateComparison L (mirrorDrawn X).diagram d φ)
    (h' : IsStateComparison L' (mirrorDrawn W).diagram d' φ') (hd : d = d' + 1) {G : L.1 ⟶ L'.1}
    (hS : S ⊆ carriedPlaces φ φ' G) (hcross : ∀ x, (mirrorDrawn X).drawing.crossingPoint x ∈ S)
    (hX : ∀ q, ∃ y ∈ S, IsOver (mirrorDrawn X) q y) (hW : ∀ q, ∃ y ∈ S, IsOver (mirrorDrawn W) q y)
    (hXW : ∀ y ∈ S, (∃ q, IsOver (mirrorDrawn X) q y) ↔ ∃ q, IsOver (mirrorDrawn W) q y) :
    HasCommonValue E h φ' G := by
  subst hd
  have key := keepsOver_carryStates h h' hS fun y _ q q' hq hq' => by
    have e : post.point (post.inverse.point q') = q' := post.inverse.point_inverse_point q'
    exact e ▸ hp.colour y q (post.inverse.point q') hq (e.symm ▸ hq')
  rw [show d' - (d' + 1) = -1 by ring] at key
  have hcov : ∀ {W : DrawnLink}, (∀ q, ∃ y ∈ S, IsOver (mirrorDrawn W) q y) →
      ∀ B (l : (mirrorDrawn W).diagram.toUnorientedDiagram.Circle B),
        ∃ q, ∃ y ∈ S, IsOver (mirrorDrawn W) q y ∧ markedCircle q B = l := fun h B l => by
    obtain ⟨q, rfl⟩ := Canon.LinkHomology.markedCircle_surjective B l
    obtain ⟨y, hy, hq⟩ := h q
    exact ⟨q, y, hy, hq, rfl⟩
  obtain ⟨c, hc⟩ := key.exists_eq_smul_saddleMap hp D D' hcross (hcov hX) (hcov hW) hXW
  exact ⟨_, hE, _, 1, c, comm_extendStates hE.comm, .of_eq (one_smul _ _).symm, .of_eq hc⟩

end FoamCat

end

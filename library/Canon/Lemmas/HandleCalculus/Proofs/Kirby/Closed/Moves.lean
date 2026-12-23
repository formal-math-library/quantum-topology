/-
The moves keep surgery a sum of copies of the product of a circle and a sphere.
-/
import Canon.Bridge.Proofs.Kirby.HandleSlide
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Closed.Boundary
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Closed.DottedSlide
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Closed.MeridianPair

/-!
# The moves and the boundary

By Kirby's theorem slides and cancelling pairs keep surgery on the link of a diagram, and a
distant zero-framed unknot adds one copy of `S¹ × S²`.  Surgery on the link of a diagram that
presents a closed manifold is a sum of such copies.

## Main results

* `HandleCalculus.exists_isHandleSurgery_iff_of_move`
* `HandleCalculus.exists_isHandleSurgery_of_presents`
-/

noncomputable section

open Set Metric Function
open scoped Manifold ContDiff
open Canon (SpatialFramedLink)

namespace HandleCalculus

variable {m n k : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- Kirby equivalent framed links have the same surgeries. -/
theorem isHandleSurgery_iff_of_isKirbyEquivalent {F G : SpatialFramedLink}
    {a : Fin n ≃ Fin F.numComponents} {b : Fin m ≃ Fin G.numComponents}
    (hL : L.IsotopicB (Knot.IntFramedLink.ofPeriodOne F a).toSphere)
    (hL' : L'.IsotopicB (Knot.IntFramedLink.ofPeriodOne G b).toSphere)
    (h : F.IsKirbyEquivalent G) : IsHandleSurgery k L ↔ IsHandleSurgery k L' := by
  obtain ⟨M, hM⟩ := F.exists_isSurgeryPresentation
  obtain ⟨N, hN⟩ := G.exists_isSurgeryPresentation
  obtain ⟨e, -⟩ := h.areOrientedHomeomorphic hM hN
  rw [isHandleSurgery_iff hL hM, isHandleSurgery_iff hL' hN]
  exact ⟨fun h => h.of_homeomorph e, fun h => h.of_homeomorph e.symm⟩

/-- Handle slides keep the property. -/
theorem isHandleSurgery_iff_of_isHandleSlide (h : Kirby.IsHandleSlide L L') :
    IsHandleSurgery k L ↔ IsHandleSurgery k L' := by
  obtain ⟨F, a, hF⟩ := L.exists_isotopicB_ofPeriodOne
  obtain ⟨G, b, hG⟩ := L'.exists_isotopicB_ofPeriodOne
  exact isHandleSurgery_iff_of_isKirbyEquivalent hF hG (h.isKirbyEquivalent hF hG)

variable {D D' : KirbyDiagram}

/-- Slides keep the property. -/
theorem isHandleSurgery_iff_of_isSlide (h : D.IsSlide D') :
    IsHandleSurgery k D.link ↔ IsHandleSurgery k D'.link := by
  obtain ⟨e, i, j, hd, h⟩ := h
  refine isHandleSurgery_iff_of_isHandleSlide ⟨e, i, j, ?_⟩
  exact h.elim (·.2) (isHandleSlideAt_of_isDottedSlideAt hd)

/-- Cancelling pairs keep the property. -/
theorem isHandleSurgery_iff_of_isCancellingPair (h : D.IsCancellingPair D') :
    IsHandleSurgery k D.link ↔ IsHandleSurgery k D'.link := by
  obtain ⟨A, G, a, e, hA, hG, hK⟩ := exists_isKirbyEquivalent_of_isCancellingPair h
  exact (isHandleSurgery_iff_of_isKirbyEquivalent hG hA hK).symm

/-- **The moves keep surgery a sum of copies of `S¹ × S²`**, some number of them. -/
theorem exists_isHandleSurgery_iff_of_move
    (h : D.IsSlide D' ∨ D.IsCancellingPair D' ∨ D.IsUnknotAddition D') :
    (∃ k, IsHandleSurgery k D.link) ↔ ∃ k, IsHandleSurgery k D'.link := by
  rcases h with h | h | ⟨a, ι, -, hι, hsub, hfr, -, ha, hs⟩
  · exact exists_congr fun k => isHandleSurgery_iff_of_isSlide h
  · exact exists_congr fun k => isHandleSurgery_iff_of_isCancellingPair h
  · refine ⟨fun ⟨k, hk⟩ => ⟨k + 1, (isHandleSurgery_succ_iff hι hsub hfr ha hs k).1.2 hk⟩, ?_⟩
    rintro ⟨_ | k, hk⟩
    · exact absurd hk (isHandleSurgery_succ_iff hι hsub hfr ha hs 0).2
    · exact ⟨k, (isHandleSurgery_succ_iff hι hsub hfr ha hs k).1.1 hk⟩

/-- A link equal to an unlink has its curves. -/
theorem curve_eq_of_eq_unlink {U : Canon.Link} {m : ℕ} (h : U = Canon.Link.unlink m)
    (hm : U.numComponents = m) (i : Fin U.numComponents) :
    U.curve i = (Canon.Link.unlink m).curve (Fin.cast hm i) := by
  subst h
  rfl

/-- **Surgery on the link of a diagram of a closed manifold** is a sum of copies of
`S¹ × S²`. -/
theorem exists_isHandleSurgery_of_presents {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) 1 M]
    {o : Manifold.Orientation (𝓡 4) M} (h : D.Presents M o) :
    ∃ k, IsHandleSurgery k D.link := by
  obtain ⟨D', ⟨e, δ, hiso, hfe, -⟩, hD'⟩ := h
  obtain ⟨U, N, hU, hU0, hUN, hN, -⟩ := hD'.exists_unlink_surgery
  set m := U.numComponents
  have hk : IsHandleSum m N := by
    have hL : (Knot.IntFramedLink.ofPeriodOne U (Equiv.refl (Fin m))).toSphere.IsotopicB
        (Knot.IntFramedLink.ofPeriodOne U (Equiv.refl (Fin m))).toSphere :=
      Knot.IntFramedLink.isotopicB_of_toLink (Knot.Link.IsotopicB.of_eq rfl) fun _ => rfl
    refine (isHandleSurgery_iff hL hUN).1 ?_
    obtain ⟨U, v, hv⟩ := U
    simp only [m] at *
    refine isHandleSurgery_unlink _ _ ?_ fun i => hU0 i
    exact Knot.Link.ext fun i t => by
      show Knot.stereoInv (U.curve i _) = Knot.stereoInv ((Canon.Link.unlink _).curve i _)
      exact congrArg Knot.stereoInv (congrFun (curve_eq_of_eq_unlink hU rfl i) _)
  exact ⟨m, (show IsHandleSurgery m D'.link from ⟨N, hN, hk⟩).of_isotopicB
    (show D.link.IsotopicB D'.link from ⟨e, δ, hiso, hfe⟩).symm⟩

end HandleCalculus

end

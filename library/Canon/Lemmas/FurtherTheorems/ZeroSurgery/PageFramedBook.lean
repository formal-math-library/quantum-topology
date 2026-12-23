/-
A submersion of the complement of a link that is the angle of a tube is an open book.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.BindingSurgery.Fibration
import Canon.Lemmas.FurtherProofs.ContactClass.Untwist.TurnedBook
import Canon.Manifold3.PageFraming

/-!
# Open books from page framed tubes

Let `π` be a smooth submersion of the complement of a link in a closed three-manifold to the unit
circle.  If some positive tube frames the link by the level sets of `π`, then a flow turns these
level sets into each other, so `π` is a fibre bundle and the link is the binding of an open book.
Surgery along the framing of the tube then fibres over the circle.

## Main results

* `FurtherTheorems.ZeroSurgery.isOpenBook_of_isPageFramed`: the open book.
* `FurtherTheorems.ZeroSurgery.nonempty_bindingSurgery_of_isPageFramed`: the surgery.
-/

open Set Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.ZeroSurgery

/-- **A page framed tube makes an open book**: a smooth submersion of the complement of a link in a
closed three-manifold to the unit circle which is the angle of the disc coordinate in a positive
tube about the link is an open book. -/
theorem isOpenBook_of_isPageFramed {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ}
    {T : Knot.Tube L} (hT : T.PreservesOrientation o)
    (hπ : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)
    (hf : IsPageFramed L π T) : IsSupportingOpenBook.IsOpenBook o L π := by
  obtain ⟨H, hH, hadd, hturn, htube⟩ := FarFloer.Contact.exists_pageTurn hπ hf
  exact FurtherProofs.ContactClass.IsTurnedBook.isOpenBook
    { contMDiffAt_angle := fun x hx => (hπ x hx).1
      norm_angle := fun x hx => (hπ x hx).2.1
      preservesOrientation := hT
      angle_tube := hf
      contMDiff := hH
      map_add := hadd
      isPageTurn := hturn
      turn_tube := htube }

/-- Surgery on a knot in a based three-manifold along a positive tube that is framed by a submersion
of the complement to the circle is a surgery on the binding of an open book. -/
theorem nonempty_bindingSurgery_of_isPageFramed {X : FloerAnalysis.BasedThreeManifold}
    {K : Knot.Link (𝓡 3) X.carrier 1} {π : X.carrier → ℂ} {T : Knot.Tube K}
    (hT : T.PreservesOrientation X.orientation)
    (hπ : ∀ x ∉ ⋃ i, range (K i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)
    (hf : IsPageFramed K π T) (hw : X.basepoint ∉ range (K 0)) :
    Nonempty (HeegaardFloer.BindingSurgery X K π) :=
  FurtherProofs.ContactClass.nonempty_bindingSurgery (isOpenBook_of_isPageFramed hT hπ hf) hw

end FurtherTheorems.ZeroSurgery

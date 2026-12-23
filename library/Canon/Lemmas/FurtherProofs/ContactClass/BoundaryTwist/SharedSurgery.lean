/-
Two open books, one with one more boundary twist, have one surgery on their bindings.
-/
import Canon.Lemmas.Knot.PeripheralCircles
import Canon.Lemmas.FurtherProofs.ContactClass.BoundaryTwist.TwistedBook

/-!
# The surgeries on the two bindings

Surgery on the binding of an open book framed by the pages forgets the twists along the boundary
of the page: an open book and the one with one more twist have surgeries with one result, one
fibration and one normal field.

## Main definitions

* `FurtherProofs.ContactClass.dualSurgery`: the surgery on the binding that a dual tube gives.
* `FurtherProofs.ContactClass.twistedSurgery`, `FurtherProofs.ContactClass.untwistedSurgery`:
  the surgeries on the new and the old binding.

## Main results

* `FurtherProofs.ContactClass.dualAngle_skipTube`: they have one fibration.
-/

open Set Function FloerAnalysis HeegaardFloer Knot.Tube Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

section Surgery

variable {X X' : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  {π : X.carrier → ℂ}

/-- A field of the surgered manifold that crosses the fibres of the extended angle. -/
abbrev CrossField (D : DualTube X X' T) (π : X.carrier → ℂ) : Type :=
  {u : ∀ x : X'.carrier, TangentSpace (𝓡 3) x //
    SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u ∧
      BindingSurgery.IsPositive (𝓡 3) (dualAngle D π) u}

/-- The surgery on the binding that a dual tube gives, with a field across the fibres. -/
def dualSurgery (D : DualTube X X' T) (hB : IsSupportingOpenBook.IsOpenBook X.orientation K π)
    (hT : T.PreservesOrientation X.orientation) (hπ : IsPageFramed K π T)
    (hw : X.basepoint ∉ T.closedTube) (u : CrossField D π) : BindingSurgery X K π where
  result := X'
  cobordism := traceCobordism T D hw
  tube := ⟨T, hπ⟩
  cylinder := traceCylinder T
  isTwoHandle := isTwoHandle_traceCobordism D hT hw
  fibration := dualAngle D π
  isExtended := by
    have hK : ∀ x ∉ range (K 0), x ∉ ⋃ i, range (K i) := fun x hx => by rwa [iUnion_range_knot]
    refine ⟨contMDiff_dualAngle D hπ fun x hx => (hB.1 x (hK x hx)).1,
      fun x => ⟨norm_dualAngle D hπ (fun x hx => (hB.1 x (hK x hx)).2.1) x,
        mfderiv_dualAngle_ne_zero D hπ
          (fun x hx => ⟨(hB.1 x (hK x hx)).1, (hB.1 x (hK x hx)).2.2⟩) x⟩, fun x hx x₀ h => ?_⟩
    obtain ⟨rfl, -⟩ := eq_symm_of_outEnd_eq D hx h
    rw [dualAngle_of_notMem D, D.toBase.apply_symm_apply]
    rw [← D.toBase_mem_core_iff, D.toBase.apply_symm_apply]
    rintro ⟨t, rfl⟩
    exact hx (mem_closedTube_iff_one _ |>.2 ⟨(t, 0), by simp, Knot.Tube.core _ 0 t⟩)
  normal := u

/-- There is a field across the fibres of the extended angle. -/
theorem nonempty_crossField (D : DualTube X X' T)
    (hB : IsSupportingOpenBook.IsOpenBook X.orientation K π) (hπ : IsPageFramed K π T) :
    Nonempty (CrossField D π) := by
  have hK : ∀ x ∉ range (K 0), x ∉ ⋃ i, range (K i) := fun x hx => by rwa [iUnion_range_knot]
  obtain ⟨Y, hY, hpos⟩ := exists_forwardField
    (contMDiff_dualAngle D hπ fun x hx => (hB.1 x (hK x hx)).1)
    (norm_dualAngle D hπ fun x hx => (hB.1 x (hK x hx)).2.1)
    (mfderiv_dualAngle_ne_zero D hπ
      fun x hx => ⟨(hB.1 x (hK x hx)).1, (hB.1 x (hK x hx)).2.2⟩)
  refine ⟨Y, ⟨hY.continuous, fun x h0 => ?_, fun x hx => ?_⟩, hpos⟩
  · have h := hpos x
    rw [h0, map_zero] at h
    have h' : 0 < (starRingEnd ℂ (dualAngle D π x) * (0 : ℂ)).im := h
    rw [mul_zero, Complex.zero_im] at h'
    exact lt_irrefl 0 h'
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim

end Surgery

variable {N X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) N.carrier 1} {T : Knot.Tube K}
  {π : N.carrier → ℂ}

/-- The two surgeries have one extended angle. -/
theorem dualAngle_skipTube (D : DualTube N X (backTurn T)) (D₀ : DualTube X X₀ D.tube) :
    dualAngle (skipTube D D₀) π = dualAngle D₀ (π ∘ D.toBase) :=
  rfl

/-- The tube run backwards has the closed solid torus of the tube. -/
theorem closedTube_backTurn (T : Knot.Tube K) : (backTurn T).closedTube = T.closedTube :=
  (closedTube_twist _ _).trans (closedTube_rev T)

section Surgeries

variable (D : DualTube N X (backTurn T)) (D₀ : DualTube X X₀ D.tube)
  (hB : IsSupportingOpenBook.IsOpenBook N.orientation K π) (hπ : IsPageFramed K π T)
  (hw : N.basepoint ∉ T.closedTube) (u : CrossField D₀ (π ∘ D.toBase))

/-- The surgery on the new binding. -/
def twistedSurgery : BindingSurgery X D.knot (π ∘ D.toBase) :=
  dualSurgery D₀ (isOpenBook_backTurn D hπ hB) D.preservesOrientation (isPageFramed_backTurn D hπ)
    (D.basepoint_notMem (closedTube_backTurn T ▸ hw)) u

/-- The surgery on the old binding, with the same result. -/
def untwistedSurgery (hT : T.PreservesOrientation N.orientation) : BindingSurgery N K π :=
  dualSurgery (skipTube D D₀) hB hT hπ hw u

/-- The two surgeries have one canonical structure. -/
theorem canonicalClass_untwistedSurgery (hT : T.PreservesOrientation N.orientation) :
    (untwistedSurgery D D₀ hB hπ hw u hT).canonicalClass =
      (twistedSurgery D D₀ hB hπ hw u).canonicalClass :=
  rfl

end Surgeries

end FurtherProofs.ContactClass

end

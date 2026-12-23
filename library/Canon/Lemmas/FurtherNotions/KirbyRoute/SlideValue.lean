/-
The values of a handle slide over a component that has been doubled.
-/
import Canon.Lemmas.FurtherNotions.KirbyRoute.BoxMove
import Canon.Lemmas.FurtherNotions.KirbyValue.NewHandle

/-!
# The values of a handle slide

In the picture of a link in a handlebody, two strands run side by side through a box.  The first one
slides over the component of the second one: this component is doubled, and in the box the first
strand turns back into the new parallel strand.  The two pictures have the same value.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.ShowsBox.closedVal_eq`: the values of the two
  pictures.
-/

open CategoryTheory MonoidalCategory Set FurtherNotions.KirbyPlug FurtherNotions.KirbyRoute
open Function (Injective)
open RibbonGraphB hiding strands
open LatticeConjectures.Skein (mapSpaceFigure)

noncomputable section

namespace FurtherNotions.RelativeHandlebody.OneHandlebody

attribute [local instance] KirbyValue.rightRigidCategory

variable {N s t n : ℕ} {V : OneHandlebody s t} {c : AttachingMap → ℝ}
  {g : Fin n → ℝ × ℝ → V.region.Front} {i : Fin n} {w : ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The coupons in the feet of the handles, with one more handle. -/
theorem addHandleSquares_subset {ι : Fin N → AttachingMap}
    {K : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow (KirbyFeet N))} (hK : K ⊆ V.plugSquares c ι id) :
    addHandleSquares K ⊆ V.plugSquares c ι Fin.castSucc := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨j, e, m, m', rfl⟩ := hK hz
  have h : CarriesHandle (Enlargement.toFooted KirbyValue.isRibbon_twist
      (KirbyPlug.handles KirbyValue.isRibbon_twist kirbyRings N)) j j.castSucc :=
    ⟨fun P => (firstFoot_castSucc P j).symm, fun P => (secondFoot_castSucc P j).symm⟩
  exact ⟨j, e, m, m', Prod.ext rfl (congrArg Arrow.mk (h.plug e m m'))⟩

/-- **The values of a handle slide.** -/
theorem ShowsBox.closedVal_eq {D D' : FeetDiagram N s t} (hD : V.ShowsBox (cutRadius c) g i w D)
    (hg : V.IsStraight (cutRadius c) g) (hup : ∀ φ ∈ V.region.feet, IsUpright φ)
    (hs : shape D.figure = shape D'.figure) {ι : Fin N → AttachingMap} (hι : Injective ι)
    (hf : ∀ j, ι j ∈ V.region.feet) (hp : ∀ z ∈ D.figure.1, z.2.2.2 = strands 1)
    (hq : ∀ z ∈ D'.figure.1, (z.1 ∈ V.coreSet g i → z.2.2.2 = strands 2) ∧
      (z.1 ∉ V.coreSet g i → z.2.2.2 = strands 1))
    {K K' : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow (KirbyFeet N))} (hK : K ⊆ V.plugSquares c ι id)
    (hK' : K' ⊆ V.plugSquares c ι id)
    (hw : D.figure.2 =
      insert (unitSquare.domRestrict w, Arrow.mk (𝟙 (strands 1 ⊗ strands 1 : KirbyFeet N))) K)
    (hw' : D'.figure.2 = insert (unitSquare.domRestrict w, Arrow.mk (Enlargement.incl turnBack :
      (strands 1 ⊗ (strands 1 ⊗ strands 1) : KirbyFeet N) ⟶
        strands 1 ⊗ (strands 1 ⊗ strands 1))) K') : closedVal D = closedVal D' := by
  have h1 : ∀ {L : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow (KirbyFeet N))},
      L ⊆ V.plugSquares c ι id → ∀ z ∈ L, z.1 ≠ unitSquare.domRestrict w := by
    intro L hL z hz h
    obtain ⟨j, e, m, m', rfl⟩ := hL hz
    have h4 : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ unitSquare := by
      constructor <;> constructor <;> norm_num
    refine hD.shows.footSquare_notMem _ (hf j) e _ h4 ⟨_, ⟨h4.1, by norm_num, by norm_num⟩, ?_⟩
    exact (congrFun h ⟨_, h4⟩).symm
  have h2 : ∀ {T : FeetDiagram N s t} {E : FeetDiagram (N + 1) s t} {L a b},
      T.figure.2 = insert (unitSquare.domRestrict w, a) L →
      E.figure = ((mapSpaceFigure (addHandle N) T.figure).1,
        insert (unitSquare.domRestrict w, b) (addHandleSquares L)) →
      shape T.figure = shape E.figure := by
    intro T E L a b hT hE
    rw [hE, shape, shape, hT]
    refine Prod.ext ?_ ?_
    · simp only [mapSpaceFigure, image_image]
    · simp only [image_insert_eq, image_image]
  refine closedVal_eq_of_slide hw hw' (h1 hK) (h1 hK') fun f v E E' hE hE' => ?_
  have h3 := (hD.of_figure (h2 hw hE)).presentedVal_eq hg hup
    ((h2 hw hE).symm.trans (hs.trans (h2 hw' hE'))) hι hf ?_ ?_ (addHandleSquares_subset hK)
    (addHandleSquares_subset hK') f v (congrArg Prod.snd hE) (congrArg Prod.snd hE')
    (isCentred_footBoundary _ s) (isCentred_footBoundary _ t)
  · rw [closedVal, closedVal, h3]
  · rw [hE]
    rintro _ ⟨z, hz, rfl⟩
    have h4 : (addHandle N).obj z.2.2.2 = strands 1 := congrArg (addHandle N).obj (hp z hz)
    exact ⟨fun _ => h4, fun _ => h4⟩
  · rw [hE']
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨fun h => congrArg (addHandle N).obj ((hq z hz).1 h),
      fun h => congrArg (addHandle N).obj ((hq z hz).2 h)⟩

end FurtherNotions.RelativeHandlebody.OneHandlebody

end

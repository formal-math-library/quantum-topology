/-
Ribbon diagrams with a new 1-handle at a coupon.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.NewHandle

/-!
# A new 1-handle at a coupon of a ribbon diagram

The colours of a ribbon diagram over `N` handles are also colours over `N + 1` handles.  The new
handle is put in at one coupon, with a small circle through it.  The value of the new diagram
determines that of the old one.

## Main definitions

* `Kirby.DiskValue.mapBoundary`: a boundary with carried colours.

## Main results

* `Kirby.DiskValue.exists_used`: the diagram with the new handle, and its value.
* `Kirby.DiskValue.presentedVal_eq_of_used`: diagrams have the same value if they have the same
  value with the new handle.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB FurtherTheory.UnitScalars
open LatticeConjectures.Skein
open FurtherNotions FurtherNotions.KirbyPlug FurtherNotions.KirbyPlug.Enlargement FurtherNotions.RelativeHandlebody

noncomputable section

namespace Kirby.DiskValue

section Boundary

variable {C V : Type*} [Category C] [Category V] (F : C ⥤ V) (A : Boundary C)

/-- The points of a boundary with colours that are carried along a functor. -/
def mapBoundary : Boundary V where
  pts := mapPt F '' A.pts
  finite := A.finite.image _
  mem_openSquare := by
    rintro _ ⟨a, ha, rfl⟩
    exact A.mem_openSquare a ha
  framing_ne_zero := by
    rintro _ ⟨a, ha, rfl⟩
    exact A.framing_ne_zero a ha
  position_injective := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    rw [A.position_injective a ha b hb h]

variable {A}

/-- Carried colours leave the points where they are. -/
theorem isCentred_mapBoundary (h : A.IsCentred) : (mapBoundary F A).IsCentred := by
  rintro _ ⟨a, ha, rfl⟩
  exact h a ha

end Boundary

attribute [local instance] KirbyValue.rightRigidCategory

variable {N : ℕ} {A B : Boundary (KirbyFeet N)} (hA : A.IsCentred) (hB : B.IsCentred)
  {D : Diagram A B} {w : unitSquare → ℝ × ℝ × ℝ} {X Y : KirbyTangleCat} {f : X ⟶ Y}
  {K : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow (KirbyFeet N))}

/-- **A new handle at a coupon.**  The value of the new diagram is the old value with this
handle. -/
theorem exists_used
    (hD : D.figure.2 = insert (w, Arrow.mk (incl f : (⟨X⟩ : KirbyFeet N) ⟶ ⟨Y⟩)) K)
    (hK : ∀ z ∈ K, z.1 ≠ w) :
    ∃ E : Diagram (mapBoundary (addHandle N) A) (mapBoundary (addHandle N) B),
      E.figure = ((mapSpaceFigure (addHandle N) D.figure).1, insert (w, Arrow.mk
        (used {Fin.last N} f : (⟨X⟩ : KirbyFeet (N + 1)) ⟶ ⟨Y⟩)) (addHandleSquares K)) ∧
      Arrow.mk (E.presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist)
        (isCentred_mapBoundary _ hA) (isCentred_mapBoundary _ hB)) =
      Arrow.mk (act (handleScalar (Fin.last N)) _ ≫ (addHandle N).map
        (D.presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB)) := by
  let E' := mapColours (A' := mapBoundary (addHandle N) A) (B' := mapBoundary (addHandle N) B)
    (Map.isRecolouring _).toIsStrictOnObjects rfl rfl D
  have hE' : E'.figure = mapSpaceFigure (addHandle N) D.figure := figure_mapColours ..
  have h₂ := (congrArg Prod.snd hE').trans (figure_snd_map hD)
  have hK' : ∀ z ∈ addHandleSquares K, z.1 ≠ w := by
    rintro _ ⟨z, hz, rfl⟩
    exact hK z hz
  obtain ⟨E, hE⟩ := exists_figure_eq h₂ hK'
    (used {Fin.last N} f : (⟨X⟩ : KirbyFeet (N + 1)) ⟶ ⟨Y⟩)
  have h := presentedVal_act (D' := E) (isRibbon_twistIso _ KirbyValue.isRibbon_twist)
    (isCentred_mapBoundary _ hA) (isCentred_mapBoundary _ hB) (handleScalar (Fin.last N))
    (congrArg (·.1) hE) h₂ ((congrArg (·.2) hE).trans (by rw [act_handleScalar_comp])) hK'
  have e : ∀ {P Q P' Q' : KirbyFeet (N + 1)} {u : P ⟶ Q} {u' : P' ⟶ Q'}, P = P' → Q = Q' →
      u ≍ u' → Arrow.mk (act (handleScalar (Fin.last N)) P ≫ u) =
        Arrow.mk (act (handleScalar (Fin.last N)) P' ≫ u') := by
    rintro P Q _ _ u _ rfl rfl h
    rw [eq_of_heq h]
  have hF := Map.isRecolouring (toFooted KirbyValue.isRibbon_twist
    (handles KirbyValue.isRibbon_twist kirbyRings N))
  refine ⟨E, hE' ▸ hE, (congrArg Arrow.mk h).trans (e (evalObj_of_pts hF.toIsStrictOnObjects rfl)
    (evalObj_of_pts hF.toIsStrictOnObjects rfl) ?_)⟩
  exact presentedVal_heq (isRibbon_twistIso _ KirbyValue.isRibbon_twist)
    (isRibbon_twistIso _ KirbyValue.isRibbon_twist) (Map.isRecolouring _) hA hB
    (isCentred_mapBoundary _ hA) (isCentred_mapBoundary _ hB) rfl rfl D E' hE'

/-- **Diagrams have the same value** if they have the same value with a new handle at a coupon. -/
theorem presentedVal_eq_of_used {D' : Diagram A B} {X' Y' : KirbyTangleCat} {f' : X' ⟶ Y'}
    {w' : unitSquare → ℝ × ℝ × ℝ} {K' : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow (KirbyFeet N))}
    (hD : D.figure.2 = insert (w, Arrow.mk (incl f : (⟨X⟩ : KirbyFeet N) ⟶ ⟨Y⟩)) K)
    (hD' : D'.figure.2 = insert (w', Arrow.mk (incl f' : (⟨X'⟩ : KirbyFeet N) ⟶ ⟨Y'⟩)) K')
    (hK : ∀ z ∈ K, z.1 ≠ w) (hK' : ∀ z ∈ K', z.1 ≠ w')
    (h : ∀ E E' : Diagram (mapBoundary (addHandle N) A) (mapBoundary (addHandle N) B),
      E.figure = ((mapSpaceFigure (addHandle N) D.figure).1, insert (w, Arrow.mk
        (used {Fin.last N} f : (⟨X⟩ : KirbyFeet (N + 1)) ⟶ ⟨Y⟩)) (addHandleSquares K)) →
      E'.figure = ((mapSpaceFigure (addHandle N) D'.figure).1, insert (w', Arrow.mk
        (used {Fin.last N} f' : (⟨X'⟩ : KirbyFeet (N + 1)) ⟶ ⟨Y'⟩)) (addHandleSquares K')) →
      E.presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist) (isCentred_mapBoundary _ hA)
          (isCentred_mapBoundary _ hB) =
        E'.presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist) (isCentred_mapBoundary _ hA)
          (isCentred_mapBoundary _ hB)) :
    D.presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB =
      D'.presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB := by
  obtain ⟨E, hE, e⟩ := exists_used hA hB hD hK
  obtain ⟨E', hE', e'⟩ := exists_used hA hB hD' hK'
  have h1 := (Arrow.mk_inj _ _).1 (e.symm.trans ((congrArg Arrow.mk (h E E' hE hE')).trans e'))
  exact congrArg Footed.top ((act_comp_map _).symm.trans (h1.trans (act_comp_map _)))

end Kirby.DiskValue

end

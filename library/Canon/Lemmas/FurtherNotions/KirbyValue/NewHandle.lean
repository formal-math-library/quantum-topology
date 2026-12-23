/-
A new 1-handle with a small circle through it does not change the value of a picture.
-/
import Canon.Lemmas.FurtherNotions.KirbyPlug.Scalars
import Canon.Lemmas.FurtherNotions.KirbyPlug.SlideBox
import Canon.Lemmas.FurtherNotions.KirbyValue.Numbering

/-!
# New handles in a picture

The colours of the picture of a framed link over `N` handles are also colours over `N + 1` handles.
The new handle is put in at one coupon of the picture, with a small circle through it.  The value
stays the same.

## Main results

* `FurtherNotions.RelativeHandlebody.closedVal_eq_of_used`: a new handle at a coupon.
* `FurtherNotions.RelativeHandlebody.closedVal_eq_of_slide`: the values of a handle slide.
-/

open Set CategoryTheory MonoidalCategory FurtherTheory.UnitScalars
open RibbonGraphB (unitSquare)
open LatticeConjectures.Skein (figure_mapColours mapColours mapSpaceFigure)

noncomputable section

namespace FurtherNotions.RelativeHandlebody

open Kirby KirbyPlug Enlargement

attribute [local instance] KirbyValue.rightRigidCategory

variable {N s t : ℕ}

/-- Morphisms with the feet of `N` handles among those with the feet of one more handle. -/
abbrev addHandle (N : ℕ) : KirbyFeet N ⥤ KirbyFeet (N + 1) :=
  (toFooted KirbyValue.isRibbon_twist (handles KirbyValue.isRibbon_twist kirbyRings N)).functor

/-- A picture over `N` handles is a picture over `N + 1` handles. -/
theorem exists_figure_eq_map (D : FeetDiagram N s t) :
    ∃ E : FeetDiagram (N + 1) s t, E.figure = mapSpaceFigure (addHandle N) D.figure :=
  ⟨mapColours (Map.isRecolouring _).toIsStrictOnObjects
    (pts_footBoundary_map (addHandle N) (strands 1) s)
    (pts_footBoundary_map (addHandle N) (strands 1) t) D, figure_mapColours _ _ _ _⟩

variable {D : FeetDiagram N s t} {w : unitSquare → ℝ × ℝ × ℝ} {X Y : KirbyTangleCat}
  {K : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow (KirbyFeet N))}

/-- The squares of a picture over `N` handles, in the picture over `N + 1` handles. -/
abbrev addHandleSquares (K : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow (KirbyFeet N))) :
    Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow (KirbyFeet (N + 1))) :=
  (fun z => (z.1, (addHandle N).mapArrow.obj z.2)) '' K

/-- In the picture over one more handle a coupon with the colour `f` keeps its square and its
colour. -/
theorem figure_snd_map {T : RibbonGraphB.Figure (KirbyFeet N)} {f : X ⟶ Y}
    (hT : T.2 = insert (w, Arrow.mk (incl f : (⟨X⟩ : KirbyFeet N) ⟶ ⟨Y⟩)) K) :
    (mapSpaceFigure (addHandle N) T).2 =
      insert (w, Arrow.mk (incl f : (⟨X⟩ : KirbyFeet (N + 1)) ⟶ ⟨Y⟩)) (addHandleSquares K) := by
  refine (congrArg _ hT).trans ((image_insert_eq ..).trans ?_)
  exact congrArg (insert · _) (Prod.ext rfl (congrArg Arrow.mk (Map.functor_map_incl _ f)))

/-- **A new handle at a coupon.**  The handle is put in with a small circle through it. -/
theorem closedVal_eq_of_used {E : FeetDiagram (N + 1) s t} {f : X ⟶ Y}
    (hD : D.figure.2 = insert (w, Arrow.mk (incl f : (⟨X⟩ : KirbyFeet N) ⟶ ⟨Y⟩)) K)
    (hK : ∀ z ∈ K, z.1 ≠ w) (h₁ : E.figure.1 = (mapSpaceFigure (addHandle N) D.figure).1)
    (h₂ : E.figure.2 = insert (w, Arrow.mk
      (used {Fin.last N} f : (⟨X⟩ : KirbyFeet (N + 1)) ⟶ ⟨Y⟩)) (addHandleSquares K)) :
    closedVal E = closedVal D := by
  obtain ⟨E', hE'⟩ := exists_figure_eq_map D
  have h := presentedVal_act (D := E') (D' := E) (isRibbon_twistIso _ KirbyValue.isRibbon_twist)
    (isCentred_footBoundary _ s) (isCentred_footBoundary _ t) (handleScalar (Fin.last N))
    (h₁.trans (congrArg Prod.fst hE').symm) ((congrArg Prod.snd hE').trans (figure_snd_map hD))
    (h₂.trans (by rw [act_handleScalar_comp])) (by
      rintro _ ⟨z, hz, rfl⟩
      exact hK z hz)
  rw [closedVal, h, Category.assoc, ← Category.assoc, ← act_naturality, Category.assoc]
  exact (congrArg (fun k => contract (act (handleScalar (Fin.last N)) _ ≫ k))
    (presentedVal_eq_map hE')).trans (contract_act_comp_map _)

/-- **The values of a handle slide.**  In the box `w` of the picture `D` two strands run side by
side.  In the picture `D'` the second one has been doubled along its whole component, and the first
one is joined to the new parallel strand.  If a morphism `c` at the second strand may be led once
round its component, the two pictures have the same value. -/
theorem closedVal_eq_of_slide {D' : FeetDiagram N s t}
    {K' : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow (KirbyFeet N))}
    (hD : D.figure.2 = insert (w, Arrow.mk (𝟙 (strands 1 ⊗ strands 1 : KirbyFeet N))) K)
    (hD' : D'.figure.2 = insert (w, Arrow.mk (incl turnBack :
      (strands 1 ⊗ (strands 1 ⊗ strands 1) : KirbyFeet N) ⟶
        strands 1 ⊗ (strands 1 ⊗ strands 1))) K')
    (hK : ∀ z ∈ K, z.1 ≠ w) (hK' : ∀ z ∈ K', z.1 ≠ w)
    (h : ∀ (c : strands 1 ⟶ strands 1 ⊗ strands 1)
      (g : strands 1 ⊗ (strands 1 ⊗ strands 1) ⟶ strands 1 ⊗ strands 1)
      (E E' : FeetDiagram (N + 1) s t),
      E.figure = ((mapSpaceFigure (addHandle N) D.figure).1,
        insert (w, Arrow.mk (strands 1 ◁ c ≫ g)) (addHandleSquares K)) →
      E'.figure = ((mapSpaceFigure (addHandle N) D'.figure).1,
        insert (w, Arrow.mk (g ≫ strands 1 ◁ c)) (addHandleSquares K')) →
      closedVal E = closedVal E') : closedVal D = closedVal D' := by
  obtain ⟨c, g, hc, hg⟩ := exists_slide (Fin.last N)
  obtain ⟨E, hE⟩ := exists_figure_eq_map D
  obtain ⟨E', hE'⟩ := exists_figure_eq_map D'
  obtain ⟨F, hF⟩ := exists_figure_eq ((congrArg Prod.snd hE).trans (figure_snd_map hD)) (by
    rintro _ ⟨z, hz, rfl⟩
    exact hK z hz) (strands 1 ◁ c ≫ g)
  obtain ⟨F', hF'⟩ := exists_figure_eq ((congrArg Prod.snd hE').trans (figure_snd_map hD')) (by
    rintro _ ⟨z, hz, rfl⟩
    exact hK' z hz) (g ≫ strands 1 ◁ c)
  rw [hE] at hF
  rw [hE'] at hF'
  have h₁ : closedVal F = closedVal D := closedVal_eq_of_used hD hK (congrArg (·.1) hF)
    ((congrArg (·.2) hF).trans (congrArg (fun k => insert (w, Arrow.mk k) (addHandleSquares K)) hc))
  have h₂ : closedVal F' = closedVal D' := closedVal_eq_of_used hD' hK' (congrArg (·.1) hF')
    ((congrArg (·.2) hF').trans
      (congrArg (fun k => insert (w, Arrow.mk k) (addHandleSquares K')) hg))
  exact h₁.symm.trans ((h c g F F' hF hF').trans h₂)

end FurtherNotions.RelativeHandlebody

end

/-
The value of the part of a picture in a slab without feet.
-/
import Canon.Lemmas.FurtherNotions.KirbyHandles.ReadUndotted
import Canon.Lemmas.FurtherNotions.KirbyPlug.Plugs
import Canon.Lemmas.FurtherNotions.KirbyStack.Slab
import Canon.Lemmas.FurtherNotions.KirbyValue.ReadValue

/-!
# The value of a slab without feet

Between two rows of feet the picture of a framed link that runs over 1-handles consists of strands
only.  Its value is a Kirby tangle, the same for any number of 1-handles elsewhere in the picture.

## Main results

* `FurtherNotions.RelativeHandlebody.exists_incl_of_slabFigure`.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open Kirby Kirby.KirbyTangleCat StatementNotions.KirbyReading
open FurtherNotions.KirbyHandles.Undotted FurtherNotions.KirbyPlug FurtherNotions.KirbyPlug.Enlargement
open FurtherNotions.KirbyValue

universe w

noncomputable section

namespace FurtherNotions.RelativeHandlebody

attribute [local instance] KirbyValue.rightRigidCategory

section

variable {E : Enlargement.{w} kirbyRings} {A B : Boundary E.Obj} {D : Diagram A B}

/-- The value of a boundary whose points have the colour of one strand is a row of strands. -/
theorem evalObj_eq {v : List Bool} (h : A.colWord = v.map (Prod.mk (⟨strand⟩ : E.Obj))) :
    A.evalObj = ⟨KirbyTangleCat.mk v.length⟩ := by
  obtain ⟨e, -⟩ := exists_tensorListIso_eq (TangleB.RibbonCat.signedObj (C := E.Obj)) A.colWord
  exact (congrArg tensorList A.map_ptObj_pointList).trans (e.trans
    ((congrArg (Autonomous.listObj TangleB.RibbonCat.signedObj) h).trans
      ((listObj_map_mk _ v).trans (listObj_strand v))))

/-- The value of a diagram of strands without coupons, as an arrow, is the class of Kirby tangles
read from its framed tangle. -/
theorem arrow_mk_presentedVal (h0 : D.graph.coupons = 0) (hX : IsColoured ⟨strand⟩ D)
    (hA : A.IsCentred) (hB : B.IsCentred) {n c s t : ℕ} {S : FramedTangleB n c} (hS : D.IsTangle S)
    {x : KirbyTangleCat.mk s ⟶ ⟨t⟩} (hx : IsReadAs S x) :
    Arrow.mk (D.presentedVal (E.isRibbon_twistIso isRibbon_twist) hA hB) =
      Arrow.mk (incl x : (⟨_⟩ : E.Obj) ⟶ ⟨_⟩) := by
  have h := presentedVal_heq_of_isReadAs h0 hX hA hB hS hx
  obtain ⟨v, w, m, rfl, rfl, hm, -⟩ := hx
  obtain ⟨ha, hb⟩ := IsDrawnBy.colWord_eq ⟨h0, hX, n, c, S, hS, hm⟩ hA hB
  have key {X Y X' Y' : E.Obj} (hX : X = X') (hY : Y = Y') {f : X ⟶ Y} {g : X' ⟶ Y'}
      (h : HEq f g) : Arrow.mk f = Arrow.mk g := by
    subst hX hY
    rw [eq_of_heq h]
  exact key (evalObj_eq ha) (evalObj_eq hb) h

end

/-- **The value of a part of a picture without feet**: a diagram of strands in a slab, for any
number of 1-handles, has the same Kirby tangle as its value. -/
theorem exists_incl_of_slabFigure (a h : ℝ) (P : Space → Space → Space → Prop) :
    ∃ (X Y : KirbyTangleCat) (f : X ⟶ Y), ∀ {N : ℕ} {A B : Boundary (KirbyFeet N)}
      (hA : A.IsCentred) (hB : B.IsCentred) (D : Diagram A B),
        D.figure = slabFigure a h P (KirbyPlug.strands 1) ∅ →
          Arrow.mk (D.presentedVal (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist)
            hA hB) = Arrow.mk (incl f : (⟨X⟩ : KirbyFeet N) ⟶ ⟨Y⟩) := by
  by_cases hD : ∃ (N : ℕ) (A B : Boundary (KirbyFeet N)) (_ : A.IsCentred) (_ : B.IsCentred)
      (D : Diagram A B), D.figure = slabFigure a h P (KirbyPlug.strands 1) ∅
  swap
  · exact ⟨𝟙_ _, 𝟙_ _, 𝟙 _, fun hA hB D h => (hD ⟨_, _, _, hA, hB, D, h⟩).elim⟩
  obtain ⟨N, A, B, hA, hB, D, hD⟩ := hD
  have h0 {N : ℕ} {A B : Boundary (KirbyFeet N)} {D : Diagram A B}
      (hD : D.figure = slabFigure a h P (KirbyPlug.strands 1) ∅) : D.graph.coupons = 0 := by
    rw [Diagram.coupons_eq_zero_iff_figure, hD]
    simp [slabFigure]
  have key {N N' : ℕ} {A B : Boundary (KirbyFeet N)} {A' B' : Boundary (KirbyFeet N')}
      {D : Diagram A B} {D' : Diagram A' B'}
      (hD : D.figure = slabFigure a h P (KirbyPlug.strands 1) ∅)
      (hD' : D'.figure = slabFigure a h P (KirbyPlug.strands 1) ∅) :
      ∀ z ∈ D.figure.1, ∃ z' ∈ D'.figure.1, z'.1 = z.1 ∧ z'.2.1 = z.2.1 ∧ z'.2.2.1 = z.2.2.1 := by
    rw [hD, hD']
    rintro _ ⟨p, τ, ν, hP, hp, c, hc, b, hb, k, rfl⟩
    exact ⟨_, ⟨p, τ, ν, hP, hp, c, hc, b, hb, k, rfl⟩, rfl, rfl, rfl⟩
  obtain ⟨T, hT⟩ := exists_draws (D.tangle (h0 hD) hA hB)
  refine ⟨_, _, toKirby.map T, fun {N' A' B'} hA' hB' D' hD' => ?_⟩
  refine arrow_mk_presentedVal (h0 hD') ?_ hA' hB' (S := D.tangle (h0 hD) hA hB) ?_ hT.isReadAs
  · rw [IsColoured, hD']
    rintro z ⟨p, τ, ν, -, -, c, -, b, -, k, rfl⟩
    rfl
  · obtain ⟨hw, hh, ho, hf⟩ := D.isTangle_tangle (h0 hD) hA hB
    refine ⟨hw, hh, ho.trans (Subset.antisymm ?_ ?_), fun q hq => ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨z', hz', e₁, e₂, -⟩ := key hD hD' z hz
      exact ⟨z', hz', Prod.ext (congrArg toBox e₁) (congrArg (-toBoxL ·) e₂)⟩
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨z', hz', e₁, e₂, -⟩ := key hD' hD z hz
      exact ⟨z', hz', Prod.ext (congrArg toBox e₁) (congrArg (-toBoxL ·) e₂)⟩
    · obtain ⟨z, hz, rfl⟩ := hf q hq
      obtain ⟨z', hz', e₁, -, e₃⟩ := key hD hD' z hz
      exact ⟨z', hz', by rw [e₁, e₃]⟩

end FurtherNotions.RelativeHandlebody

end

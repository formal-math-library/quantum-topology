/-
The value of a ribbon diagram that shows a framed tangle.
-/
import Canon.Lemmas.FurtherNotions.KirbyStack.SlabTangle
import Canon.Lemmas.FurtherNotions.KirbyValue.Squeeze
import Canon.Lemmas.RibbonGraph.Surface.DiscWords.FramingPush

/-!
# The value of a diagram of an undotted tangle

An undotted tangle draws framed tangles.  When a framed tangle is drawn in the coordinates of the
cube as a diagram of strands, the value of this diagram is the class of the undotted tangle,
whatever the directions of the strands are.

## Main results

* `FurtherNotions.KirbyValue.exists_isTangle_reverse`: a framed tangle with the points and the framing
  of a diagram.
* `FurtherNotions.KirbyValue.arrow_mk_presentedVal_of_draws`: the value of a diagram of an undotted
  tangle.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB

universe v u w

noncomputable section

namespace FurtherNotions.KirbyValue

variable {a c : ℕ}

/-- A framed tangle with the points and the framing of a diagram is a tangle of this diagram when
suitable components are reversed. -/
theorem exists_isTangle_reverse {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {A B : Boundary C} {D : Diagram A B} {S : FramedTangleB a c}
    (h0 : D.graph.coupons = 0) (hA : A.IsCentred) (hB : B.IsCentred) (hw : S.width = 1)
    (hh : S.height = 1) (hc : S.carrier = (fun z => toBox z.1) '' D.figure.1)
    (hf : ∀ q ∈ S.framing, ∃ z ∈ D.figure.1, q = (toBox z.1, toBoxL z.2.2.1)) :
    ∃ (σ : Fin a → Bool) (ρ : Fin c → Bool), D.IsTangle (S.reverse σ ρ) := by
  have hT := D.isTangle_tangle h0 hA hB
  have hc' : S.carrier = (D.tangle h0 hA hB).carrier := by
    rw [hc, ← TangleB.image_fst_orientedCarrier, hT.2.2.1, image_image]
  obtain ⟨rfl, rfl⟩ := TangleB.eq_and_eq_of_carrier_eq (hw.trans hT.1.symm)
    (hh.trans hT.2.1.symm) hc'
  obtain ⟨σ, ρ, h⟩ := TangleB.exists_isReparam_reverse_of_carrier_eq (hw.trans hT.1.symm)
    (hh.trans hT.2.1.symm) hc'
  refine ⟨σ, ρ, hw, hh, (TangleB.isReparam_iff_orientedCarrier_eq.1 h).2.2.trans hT.2.2.1,
    fun q hq => hf q ?_⟩
  exact (S.pairs_reverse σ ρ).subset hq

open Kirby Kirby.KirbyTangleCat KirbyHandles KirbyPlug KirbyPlug.Enlargement

attribute [local instance] rightRigidCategory Kirby.KirbyTangleCat.strandPairing

variable {E : Enlargement.{w} kirbyRings}

/-- **The value of a diagram of an undotted tangle.**  If a diagram of strands without coupons shows
a framed tangle in the coordinates of the cube, its value is the class of the undotted tangle which
draws this framed tangle. -/
theorem arrow_mk_presentedVal_of_draws {P Q : Undotted} {T : P ⟶ Q} {S : FramedTangleB a c}
    (hT : Undotted.Draws T S) {A B : Boundary E.Obj} {D : Diagram A B} (h0 : D.graph.coupons = 0)
    (hX : IsColoured ⟨strand⟩ D) (hA : A.IsCentred) (hB : B.IsCentred)
    (hc : squeeze S.height '' S.carrier = (fun z => toBox z.1) '' D.figure.1)
    (hf : ∀ q ∈ S.framing, ∃ z ∈ D.figure.1,
      (squeeze S.height q.1, fderiv ℝ (squeeze S.height) q.1 q.2) = (toBox z.1, toBoxL z.2.2.1)) :
    Arrow.mk (D.presentedVal (E.isRibbon_twistIso isRibbon_twist) hA hB) =
      Arrow.mk (incl (Undotted.toKirby.map T) : (⟨_⟩ : E.Obj) ⟶ ⟨_⟩) := by
  obtain ⟨S', hS, hw, hh, hc', hf'⟩ := exists_freeEndIsotopic_squeeze S
  obtain ⟨σ, ρ, h⟩ := exists_isTangle_reverse h0 hA hB hw hh (hc'.trans hc) fun q hq => by
    obtain ⟨q₀, hq₀, r, hr, rfl⟩ := hf' q hq
    obtain ⟨z, hz, e⟩ := hf q₀ hq₀
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    refine ⟨_, D.mem_figure_rescale hz one_pos hr 0, Prod.ext e1 ?_⟩
    simp only [e2, zero_smul, add_zero, map_smul]
  exact RelativeHandlebody.arrow_mk_presentedVal h0 hX hA hB h
    ((hT.of_freeEndIsotopic hS).reverse σ ρ).isReadAs

end FurtherNotions.KirbyValue

end

/-
The values of a picture of strands and of the picture turned by a half turn.
-/
import Canon.Lemmas.FurtherNotions.KirbyHandles.Soundness
import Canon.Lemmas.FurtherNotions.KirbyHandles.TurnedDraws
import Canon.Lemmas.FurtherNotions.KirbyStack.SlabTangle

/-!
# Pictures turned by a half turn

A picture of strands without coupons is turned by a half turn in the plane of the drawing.  The
value of the new picture is the dual of the value of the given one.

## Main definitions

* `FurtherNotions.KirbyValue.halfTurn`: the half turn of the cube.

## Main results

* `FurtherNotions.KirbyValue.toKirby_turned`: an undotted tangle turned upside down is the dual
  morphism.
* `FurtherNotions.KirbyValue.exists_presentedVal_halfTurn`: the two values.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set
open Kirby Kirby.KirbyTangleCat StatementNotions.KirbyReading
open FurtherNotions.KirbyHandles FurtherNotions.KirbyHandles.Undotted FurtherNotions.KirbyPlug
open FurtherNotions.KirbyPlug.Enlargement FurtherNotions.RelativeHandlebody

noncomputable section

namespace FurtherNotions.KirbyValue

attribute [local instance] rightRigidCategory

/-- An undotted tangle turned upside down is the dual morphism of Kirby tangles. -/
theorem toKirby_turned {A B : Undotted} (T : A ⟶ B) :
    toKirby.map (turned T) = rightAdjointMate (toKirby.map T) := by
  let := Undotted.pairing A.rank
  let := Undotted.pairing B.rank
  have h := congrArg toKirby.map (Pivotal.coevaluation_rightMate (Undotted.bundle A.rank)
    (Undotted.bundle A.rank) (Undotted.bundle B.rank) (Undotted.bundle B.rank) T)
  change toKirby.map (minima B.rank ≫ Undotted.bundle B.rank ◁ turned T) =
    toKirby.map (minima A.rank ≫ T ▷ Undotted.bundle A.rank) at h
  rw [Functor.map_comp, Functor.map_comp, toKirby_minima, toKirby_minima, toKirby_whiskerLeft,
    toKirby_whiskerRight, ← bundlePairing_coevaluation, ← bundlePairing_coevaluation] at h
  let := bundlePairing (toKirby.obj A)
  let := bundlePairing (toKirby.obj B)
  exact CenterInduction.eq_rightMate_of_coevaluation (toKirby.obj A) (toKirby.obj A)
    (toKirby.obj B) (toKirby.obj B) _ _ h

/-- The half turn of the cube in the plane of the drawing. -/
def halfTurn (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (q.1, 1 - q.2.1, 1 - q.2.2)

/-- The derivative of the half turn of the cube. -/
theorem fderiv_halfTurn (q v : ℝ × ℝ × ℝ) :
    fderiv ℝ halfTurn q v = (v.1, -v.2.1, -v.2.2) := by
  have h : HasFDerivAt halfTurn ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((-(ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        (-(ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) q :=
    hasFDerivAt_fst.prodMk ((hasFDerivAt_snd.fst.const_sub 1).prodMk
      (hasFDerivAt_snd.snd.const_sub 1))
  rw [h.fderiv]
  rfl

section

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {A B A' B' : Boundary C} {D : Diagram A B} {D' : Diagram A' B'}

/-- The tangle of a diagram turned by a half turn. -/
theorem isTangle_halfTurn (h : D'.figure = D.figure.map halfTurn) {a c : ℕ} {S : FramedTangleB a c}
    (hS : D.IsTangle S) : D'.IsTangle (S.flip true true) := by
  obtain ⟨hw, hh, ho, hf⟩ := hS
  have hp : ∀ q, TangleB.flipPoint true true 1 1 (toBox q) = toBox (halfTurn q) :=
    fun _ => rfl
  have hv : ∀ q v, TangleB.flipVec true true (toBoxL v) =
      toBoxL (fderiv ℝ halfTurn q v) := fun q v => by rw [fderiv_halfTurn]; rfl
  refine ⟨hw, hh, ?_, ?_⟩
  · ext ⟨p, v⟩
    rw [FramedTangleB.flip_toTangle, TangleB.mem_orientedCarrier_flip, ho, hw, hh, h, Figure.map,
      image_image]
    refine exists_congr fun z => and_congr_right fun _ => ?_
    have e : -toBoxL (fderiv ℝ halfTurn z.1 z.2.1) =
        TangleB.flipVec true true (-toBoxL z.2.1) := by
      rw [← hv, ← neg_one_smul ℝ (toBoxL z.2.1), TangleB.flipVec_smul, neg_one_smul]
    refine Prod.mk_inj.trans (Iff.trans ?_ Prod.mk_inj.symm)
    rw [← hp, e]
    exact and_congr (Function.Involutive.eq_iff (TangleB.flipPoint_flipPoint true true 1 1)).symm
      (Function.Involutive.eq_iff (TangleB.flipVec_flipVec true true)).symm
  · rw [KirbyHandles.framing_flip, hw, hh]
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hf q hq
    rw [h]
    exact ⟨_, mem_image_of_mem _ hz, Prod.ext (hp _) (hv _ _)⟩

end

variable {N : ℕ} {A B A' B' : Boundary (KirbyFeet N)} {D : Diagram A B} {D' : Diagram A' B'}

/-- **The value of a picture of strands turned by a half turn** is the dual of its value. -/
theorem exists_presentedVal_halfTurn (h0 : D.graph.coupons = 0)
    (hX : IsColoured (⟨strand⟩ : KirbyFeet N) D) (h : D'.figure = D.figure.map halfTurn)
    (hA : A.IsCentred) (hB : B.IsCentred) (hA' : A'.IsCentred) (hB' : B'.IsCentred) :
    ∃ (m n : ℕ) (x : KirbyTangleCat.mk m ⟶ KirbyTangleCat.mk n),
      Arrow.mk (D.presentedVal (isRibbon_twistIso _ isRibbon_twist) hA hB) =
          Arrow.mk (incl x : (KirbyPlug.strands m : KirbyFeet N) ⟶ KirbyPlug.strands n) ∧
        Arrow.mk (D'.presentedVal (isRibbon_twistIso _ isRibbon_twist) hA' hB') =
          Arrow.mk (incl (rightAdjointMate x) :
            (KirbyPlug.strands n : KirbyFeet N) ⟶ KirbyPlug.strands m) := by
  have hS := D.isTangle_tangle h0 hA hB
  obtain ⟨T, hT⟩ := exists_draws (D.tangle h0 hA hB)
  refine ⟨_, _, toKirby.map T, arrow_mk_presentedVal h0 hX hA hB hS hT.isReadAs, ?_⟩
  refine (arrow_mk_presentedVal ?_ ?_ hA' hB' (isTangle_halfTurn h hS) hT.turned.isReadAs).trans
    (congrArg (fun y => Arrow.mk (incl y)) (toKirby_turned T))
  · rw [Diagram.coupons_eq_zero_iff_figure, h, Figure.map,
      (Diagram.coupons_eq_zero_iff_figure D).1 h0, image_empty]
  · rw [IsColoured, h]
    rintro z ⟨z, hz, rfl⟩
    exact hX z hz

end FurtherNotions.KirbyValue

end

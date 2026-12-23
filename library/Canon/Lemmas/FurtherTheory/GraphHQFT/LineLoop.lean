/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Colouring
import Canon.Lemmas.FurtherTheory.GraphHQFT.RoundLoop
import Canon.Lemmas.FurtherTheory.GraphHQFT.TrivialLines
import Canon.Lemmas.TensorCat.PointedSkelRigid

/-!
# The round loop coloured by a line

## Main definitions

* `FurtherTheory.GraphHQFT.lineLoop`: the round loop over a point, coloured by a line and a scalar.
-/

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- The round loop in the sphere, with the map of its complement to a point. -/
def pointLoop : GGraph PUnit.{1} PUnit.unit where
  space := FieldTheoryResults.SurgeryHQFT.sphereBare.toCobordism
  graph := roundLoop
  points := roundLoop.points
  point_mem := roundLoop.point_mem
  existsUnique_point w _ _ := roundLoop.existsUnique_point w
  mapClass := .mk ⟨.const _ _, fun _ _ => rfl⟩

/-- The round loop coloured by a line. -/
def lineLoopColours : Precolouring (lines (1 : PUnit.{1} →* PUnit.{1})) pointEquiv pointLoop where
  colour _ := ⟨1⟩
  colour_mem _ := rfl
  iso _ _ _ _ _ _ := PointedSkel.scalarIso rfl 1
  iso_refl _ _ _ := by
    ext
    exact PointedSkel.hom_ext (lines_unitIso_inv_val _ _).symm
  iso_trans _ _ _ _ _ _ _ _ _ _ _ _ _ := by
    ext
    exact PointedSkel.hom_ext (show (1 : ℚ) = 1 * (1 * 1) by norm_num)

theorem tensorIso_val {A G : Type} [CommGroup A] [CommGroup G] (d : A →* G) (a : G) :
    ∀ {m n : ℕ} {X : Fin m → PointedSkel ℚ A} {Y : Fin n → PointedSkel ℚ A} (h : m = n)
      (f : ∀ i, X i ≅ ((lines d).action.F a).obj (Y (i.cast h))), (∀ i, (f i).hom.1 = 1) →
        (tensorIso ((lines d).action.F a) h f).hom.1 = 1
  | 0, 0, _, _, _, _, _ => rfl
  | _ + 1, _ + 1, _, Y, h, f, hf => by
    let g := tensorIso ((lines d).action.F a) (Y := fun i => Y i.succ) (Nat.succ.inj h)
      fun i => f i.succ
    have hg : g.hom.1 = 1 := tensorIso_val d a _ _ fun i => hf i.succ
    change (f 0).hom.1 * g.hom.1 * 1 = 1
    rw [hg, hf 0]
    norm_num

theorem baseIso_lineLoopColours_val {p q : pointLoop.Point} {c : Fin pointLoop.graph.coupons}
    (β : pointLoop.Detour p q) (γ : pointLoop.Track q (.inr c)) (γ' : pointLoop.Track p (.inr c))
    (hγ a ha) (top : Bool) : (lineLoopColours.baseIso β γ γ' hγ a ha top).hom.1 = 1 := by
  refine tensorIso_val _ _ _ _ fun i => ?_
  have key : ∀ {ε : Bool} (_ : ε = true) {F : PointedSkel ℚ PUnit.{1} ⥤ PointedSkel ℚ PUnit.{1}}
      [F.Monoidal] {X Y : PointedSkel ℚ PUnit.{1}} (f : X ≅ F.obj Y),
      (signedIso F f (rfl : ε = ε)).hom.1 = f.hom.1 := by
    rintro _ rfl _ _ _ _ _
    rfl
  refine (key ?_ _).trans rfl
  cases top
  · exact congrArg (fun a => a.2 != false) (RibbonGraph.get_legsOfInputs_false c i)
  · exact congrArg (fun a => a.2 != true) (RibbonGraph.get_legsOfInputs_true c i)

/-- The round loop coloured by a line, and its coupon by the scalar `c`. -/
def lineLoop (c : ℚ) : ColouredXGraph (lines (1 : PUnit.{1} →* PUnit.{1})) pointEquiv where
  toXGraph := pointLoop
  colouring :=
    { lineLoopColours with
      hom := fun _ => PointedSkel.ofScalar (Subsingleton.elim _ _) c
      hom_natural := fun β γ γ' hγ a ha => PointedSkel.hom_ext <| by
        change c * (lineLoopColours.baseIso β γ γ' hγ a ha true).hom.1 =
          (lineLoopColours.baseIso β γ γ' hγ a ha false).hom.1 * c
        rw [baseIso_lineLoopColours_val, baseIso_lineLoopColours_val, mul_comm] }

end FurtherTheory.GraphHQFT

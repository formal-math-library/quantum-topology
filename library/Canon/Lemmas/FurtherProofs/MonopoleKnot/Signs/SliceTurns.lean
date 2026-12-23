/-
Gauge transformations of a slice act on its monopoles and on the limits of operators over its
cylinder.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.Labels
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TurnedSections

/-!
# Gauge transformations of a slice and limits on its ends

A gauge transformation of a slice carries monopoles to monopoles.  So it acts on the limits of the
linearised equations on an end.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.carriesTerm_smul`: **the limits** are carried along.
* `FurtherProofs.MonopoleKnot.SliceDatum.eq_one_of_smul_eq`: the action on monopoles is free.
-/

open scoped Manifold
open MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {N : SliceDatum}

private theorem gaugeField_mul (g h : N.turns) (x : MonopoleFloer.Field N.Slice) :
    gaugeField N.isLocalFrameOn N.field (fun y => ((g * h).1 y : ℂ)) x =
      gaugeField N.isLocalFrameOn N.field (fun y => (g.1 y : ℂ))
        (gaugeField N.isLocalFrameOn N.field (fun y => (h.1 y : ℂ)) x) := by
  rw [gaugeField_gaugeField N.field_ne_zero (coe_mem_gaugeGroup g) (coe_mem_gaugeGroup h)]
  have h1 : (fun y => ((g * h).1 y : ℂ)) = fun y => (h.1 y : ℂ) * (g.1 y : ℂ) :=
    funext fun y => mul_comm (g.1 y : ℂ) (h.1 y)
  rw [h1]

/-- Gauge transformations act on the monopoles. -/
instance : MulAction N.turns N.Monopole where
  smul g x := ⟨gaugeField N.isLocalFrameOn N.field (fun y => (g.1 y : ℂ)) x.1,
    x.2.gaugeField (coe_mem_gaugeGroup g)⟩
  one_smul x := Subtype.ext (gaugeField_one x.1)
  mul_smul g h x := Subtype.ext (gaugeField_mul g h x.1)

/-- Gauge transformations keep the classes of monopoles. -/
theorem Monopole.toClass_smul (g : N.turns) (x : N.Monopole) : (g • x).toClass = x.toClass :=
  (g • x).isRepresentedBy.eq (x.isRepresentedBy.gaugeField (coe_mem_gaugeGroup g))

/-- **Gauge transformations carry the limits** to each other. -/
theorem carriesTerm_smul (g : N.turns) (s : N.Label) :
    CarriesTerm N.isParallelSymbol_slicePairSymbol.operator (N.turnSection g) s.term (g • s).term :=
  match s with
  | .inl x => carriesTerm_limitTerm g x.2.smooth (g • x).2.smooth
  | .inr β => carriesTerm_carriedTerm exists_carriesTerm g β.1

/-- No gauge transformation but one fixes a monopole. -/
theorem eq_one_of_smul_eq {g : N.turns} {x : N.Monopole} (h : g • x = x) : g = 1 :=
  Subtype.ext <| funext fun y => Circle.ext <| congrFun (eq_one_of_gaugeField_eq
    (coe_mem_gaugeGroup g) x.2.spinor_ne_zero (congrArg Subtype.val h)) y

end FurtherProofs.MonopoleKnot.SliceDatum

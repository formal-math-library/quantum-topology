/-
The sign of a further parameter of the equations on a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.FurtherParameter
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.CylinderParameter

/-!
# The sign of a further parameter

A further parameter `r` and the condition `c * r = 0`, where `c` is positive, change the signs of
the linearised equations on a cylinder by a constant.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.Signs.sgn_withParameter`.
-/

open Set MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

/-- **The signs of the equations with a further parameter.** -/
theorem Signs.sgn_withParameter {D : SliceDatum} (o : D.Signs)
    {x : ∀ k : Unit ⊕ Unit, (Sum.elim (fun _ => D) (fun _ => D) k).CriticalClass}
    {v : ℝ × D.Slice → PairSpace}
    (hv : ((), v) ∈ (D.family Unit).solutions (withLimits D.cylinder.toEnd x))
    {Φ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ]
    {L : Unit × D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume × Φ}
    (hL : .fst ℝ _ Φ ∘L L ∘L .inr ℝ Unit _ =
      ((D.family Unit).problem fun _ _ => ()).fieldOperator ((), v)) (hi : L.IsInvertible) {r : ℝ}
    (hr : 0 < r) :
    (o.withParameter x).sgn (Ψ := Φ × ℝ) (((), 0), v) (InstantonKnot.withParameter L r) =
      lastSign Unit * lastSign Φ * (o x).sgn ((), v) L := by
  have hv' : (((), 0), v) ∈ (D.family (Unit × ℝ)).solutions (withLimits D.cylinder.toEnd x) :=
    ⟨⟨hv.1.isField, hv.1.equation_eq_zero, rfl⟩, hv.2⟩
  have h1 := Orientation.signOf_withParameter (o x) (z := (⟨((), v), hv⟩ :
    D.metric.cylinder.FieldSpace ((D.family Unit).solutions (withLimits D.cylinder.toEnd x)))) hL hi
      hr.ne'
  have h2 : lastSign Unit * lastSign Φ * (SignType.sign r : ℤ) = lastSign Unit * lastSign Φ := by
    simp [sign_pos hr]
  have h3 : (o x).sgn ((), v) L = Orientation.signOf (o x) _ L := dif_pos hv
  exact (dif_pos hv').trans (h1.trans (congrArg₂ (· * ·) h2 h3.symm))

end FurtherProofs.MonopoleKnot.SliceDatum

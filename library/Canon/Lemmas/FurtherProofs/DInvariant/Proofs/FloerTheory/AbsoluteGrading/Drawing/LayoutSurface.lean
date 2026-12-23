import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Drawing.Glue
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Drawing.LayoutSpans

/-!
# The plane of a layout in the surface

The inverse of the drawing of a layout maps the plane less the open discs onto the surface less
the basepoint and the plane less the widened discs into the cut surface.  The far circle, run once
counterclockwise from the summit, is the span of the whole layout.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout.surfaceMap`: the map of the
  widened layout.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout.origin`: the image of the summit.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout.farLoop`: the far circle.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout.surfaceMap_mem`: it maps into the
  cut surface.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout.farLoop_eq`: the class of the far
  circle. -/

noncomputable section

open Set FloerAnalysis HeegaardFloer.CurveFamily

open scoped Manifold ContDiff Topology unitInterval Real

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

open LinePlane

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {n : ℕ} {z : S}
  {D : Set S} {a b : Fin n → Circle → S} {stem : Fin n → ℝ → S} {β : Fin n → ℝ}
  (L : LineLayout z D a b stem β)

include L in
/-- The circles are continuous. -/
theorem circle_continuous (i : Fin n) : Continuous (a i) :=
  (L.circle_attaching.1 i).isEmbedding.continuous

include L in
/-- The basepoint is off the circles. -/
theorem base_notMem (i : Fin n) : z ∉ range (a i) := fun h =>
  L.circle_attaching.2.2.2 (mem_iUnion.2 ⟨i, h⟩)

/-- The inclusion of the plane less the widened discs. -/
def widen : C(↥L.widePlane, ↥(holedPlane L.centre L.radius)) :=
  ⟨fun w => ⟨w, fun q => le_trans (by unfold wide; linarith [L.gap_pos]) (w.2 q)⟩, by fun_prop⟩

/-- The plane less the open discs, mapped to the surface less the basepoint. -/
def closedMap : C(↥(holedPlane L.centre L.radius), ↥({z}ᶜ : Set S)) :=
  L.toCutDrawing.glueMap L.circle_continuous L.base_notMem

/-- **The map of the widened layout** to the surface less the basepoint. -/
def surfaceMap : C(↥L.widePlane, ↥({z}ᶜ : Set S)) := L.closedMap.comp L.widen

/-- **The plane less the widened discs is mapped into the cut surface**, and drawn back there. -/
theorem surfaceMap_mem (w : ↥L.widePlane) :
    (L.surfaceMap w : S) ∈ cutDomain z a ∧ L.draw (L.surfaceMap w) = w := by
  obtain ⟨x, hx, hxw⟩ : (w : ℂ) ∈ L.draw '' cutDomain z a := L.image_eq ▸ fun q =>
    lt_of_lt_of_le (by unfold wide; linarith [L.gap_pos]) (w.2 q)
  have e : (L.surfaceMap w : S) = x := by
    show L.toCutDrawing.glue w = x
    rw [← hxw, L.toCutDrawing.glue_draw hx]
  rw [e]
  exact ⟨hx, hxw⟩

/-- It misses the circles. -/
theorem surfaceMap_notMem (w : ↥L.widePlane) (i : Fin n) : (L.surfaceMap w : S) ∉ range (a i) :=
  fun h => notMem_cutDomain_of_mem_range h (L.surfaceMap_mem w).1

variable [NeZero n]

/-- The image of the summit. -/
def origin : ↥({z}ᶜ : Set S) := L.surfaceMap L.summit

/-- **The far circle**, once counterclockwise from the summit. -/
def farLoop : Path (L.summit : ↥L.widePlane) L.summit where
  toFun t := ⟨(L.outer : ℂ) * Complex.exp ((π / 2 + 2 * π * t : ℝ) * Complex.I),
    L.mem_widePlane_of_outer_le (by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
      exact le_abs_self _)⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by
    show (L.outer : ℂ) * _ = (L.outer : ℂ) * Complex.I
    simp [Complex.exp_pi_div_two_mul_I])
  target' := Subtype.ext (by
    show (L.outer : ℂ) * _ = (L.outer : ℂ) * Complex.I
    simp [add_mul, Complex.exp_add, Complex.exp_pi_div_two_mul_I])

/-- **The far circle is the span of the whole layout.** -/
theorem farLoop_eq :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk L.farLoop) = L.outerSpan := by
  have h := tie_circle_eq_span L.centre_im L.summit (c := 0) L.outer_pos.le
    (fun θ => by
      rw [Complex.ofReal_zero, zero_add]
      exact L.mem_widePlane_of_outer_le
        (by simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos L.outer_pos]))
    L.farLoop ⟨fun t : I => π / 2 + 2 * π * (t : ℝ), by fun_prop⟩
    ⟨by simp; positivity, by simp; linarith [Real.pi_pos]⟩ (by simp)
    (fun t => by simp [farLoop]) (u := L.farLeft) (v := L.farRight) (by simp [farLeft])
    (by simp [farRight])
  rw [← show _ = L.outerSpan from h, tie, arc_self, Path.Homotopic.Quotient.refl_trans,
    Path.Homotopic.Quotient.trans_refl]

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout

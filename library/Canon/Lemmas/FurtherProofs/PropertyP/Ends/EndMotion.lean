/-
Self-maps of a product end induced by moving its slices.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Index.ProductEnd

/-!
# Slicewise motions of a product end

A family of self-maps of the slice, indexed by time, acts on the ambient space: on the end it
changes only the slice coordinate, and elsewhere it does nothing.

## Contents

* `FurtherProofs.PropertyP.endMotion κ F`: the action of the family `F` through the chart `κ`.
* `FurtherProofs.PropertyP.IsProductEnd.contMDiffOn_endMotion`: the action is smooth on the end.
* `FurtherProofs.PropertyP.IsProductEnd.measurable_endMotion`: each of its maps is measurable.
-/

open Set Manifold
open scoped Topology ContDiff Manifold

noncomputable section

namespace FurtherProofs
namespace PropertyP

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {B : Type*} [TopologicalSpace B] {I₁ : ModelWithCorners ℝ V B}
variable {X : Type*} [TopologicalSpace X] [ChartedSpace B X]
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {C : Type*} [TopologicalSpace C] {I₂ : ModelWithCorners ℝ W C}
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace C Y]

open scoped Classical in
/-- The map at time `a` induced by the family `F`: a point covered by the chart `κ` has its slice
coordinate moved by `F a`, and every other point stays where it is. -/
def endMotion (κ : OpenPartialHomeomorph (ℝ × Y) X)
    (F : ℝ → Y → Y) (a : ℝ) (q : X) : X :=
  if q ∈ κ.target then
    κ ((κ.symm q).1, F a (κ.symm q).2)
  else q

namespace IsProductEnd

variable {K : Type*} [Group K] [MulAction K Y] [MulAction K X]
variable {v : Fin 3 → (b : Y) → TangentSpace I₂ b}
variable {A : Y → Matrix (Fin 4) (Fin 4) ℝ}
variable {u : Fin 4 → (q : X) → TangentSpace I₁ q}
variable {ρ : X → ℝ} {κ : OpenPartialHomeomorph (ℝ × Y) X}

theorem endMotion_apply (hE : IsProductEnd K v u ρ A κ) {F : ℝ → Y → Y}
    {r : ℝ} (hr : 0 < r) (a : ℝ) (b : Y) :
    endMotion κ F a (κ (r, b)) = κ (r, F a b) := by
  have hin : (r, b) ∈ κ.source := hE.mem_source (p := (r, b)) hr
  calc
    endMotion κ F a (κ (r, b))
        = κ ((κ.symm (κ (r, b))).1, F a (κ.symm (κ (r, b))).2) :=
          if_pos (κ.map_source hin)
    _ = κ (r, F a b) := by rw [κ.left_inv hin]

/-- Over the end, the induced motion is **smooth** in time and position together. -/
theorem contMDiffOn_endMotion (hE : IsProductEnd K v u ρ A κ) {F : ℝ → Y → Y}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod I₂) I₂ ∞ fun w : ℝ × Y => F w.1 w.2) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I₁) I₁ ∞
      (fun w : ℝ × X => endMotion κ F w.1 w.2) (univ ×ˢ {q | 0 < ρ q}) := by
  have hlands : ∀ w : ℝ × X, 0 < ρ w.2 →
      ((κ.symm w.2).1, F w.1 (κ.symm w.2).2) ∈ κ.source := fun w hw =>
    hE.mem_source (p := (_, _))
      (show 0 < (κ.symm w.2).1 from (hE.fst_symm hw).symm ▸ hw)
  have hback : ContMDiffOn (𝓘(ℝ, ℝ).prod I₁) (𝓘(ℝ, ℝ).prod I₂) ∞
      (fun w : ℝ × X => κ.symm w.2) (univ ×ˢ {q | 0 < ρ q}) :=
    hE.contMDiffOn_symm.comp contMDiffOn_snd
      fun _ hq => hE.target_eq.superset hq.2
  have hslide : ContMDiffOn (𝓘(ℝ, ℝ).prod I₁) (𝓘(ℝ, ℝ).prod I₂) ∞
      (fun w : ℝ × X => ((κ.symm w.2).1, F w.1 (κ.symm w.2).2))
      (univ ×ˢ {q | 0 < ρ q}) := by
    refine (contMDiff_fst.comp_contMDiffOn hback).prodMk ?_
    exact hF.comp_contMDiffOn
      (contMDiffOn_fst.prodMk (contMDiff_snd.comp_contMDiffOn hback))
  refine (hE.contMDiffOn.comp hslide fun w hw => hlands w hw.2).congr ?_
  intro w hw
  exact if_pos (hE.target_eq.superset hw.2)

theorem measurable_endMotion (hE : IsProductEnd K v u ρ A κ) {F : ℝ → Y → Y}
    [MeasurableSpace X] [BorelSpace X]
    (hF : ∀ a, Continuous (F a)) (a : ℝ) :
    Measurable (endMotion κ F a) := by
  classical
  have hlands : MapsTo (fun q => ((κ.symm q).1, F a (κ.symm q).2))
      κ.target κ.source := by
    intro q hq
    have hρ : 0 < ρ q := hE.target_eq.subset hq
    exact hE.mem_source (p := (_, _))
      (show 0 < (κ.symm q).1 from (hE.fst_symm hρ).symm ▸ hρ)
  have hpair : ContinuousOn (fun q => ((κ.symm q).1, F a (κ.symm q).2)) κ.target :=
    (continuous_fst.comp_continuousOn κ.continuousOn_symm).prodMk
      ((hF a).comp_continuousOn
        (continuous_snd.comp_continuousOn κ.continuousOn_symm))
  have hslide : ContinuousOn (fun q => κ ((κ.symm q).1, F a (κ.symm q).2)) κ.target :=
    κ.continuousOn.comp hpair hlands
  -- the chart covers an open set, off which the map is the identity
  exact hslide.measurable_piecewise continuousOn_id κ.open_target.measurableSet

end IsProductEnd

end PropertyP
end FurtherProofs

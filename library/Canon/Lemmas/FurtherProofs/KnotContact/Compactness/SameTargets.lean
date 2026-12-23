/-
Targets that agree on the covectors that are not zero.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Setting
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.SmoothLimits
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.TwoEnds

/-!
# Targets that agree

Targets that agree on the covectors that are not zero have the same curves, with the same energy
densities and actions.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace KnotContact.Compactness

variable {T T' : Target} {L : Set Phase} {R : ℝ} {S D : Set ℂ} {u : ℂ → Phase}

/-- Maps that agree with `g` on the open set of the covectors that are not zero tend to it. -/
theorem tendstoSmoothlyOn_of_eqOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℕ → Phase → F} {g : Phase → F} (h : ∀ n, EqOn (f n) g punctured) :
    TendstoSmoothlyOn univ punctured f g := by
  refine fun k => TendstoUniformlyOn.tendstoLocallyUniformlyOn fun U hU =>
    .of_forall fun n x hx => ?_
  have h1 : f n =ᶠ[𝓝[univ] x] g := by
    rw [nhdsWithin_univ]
    exact (h n).eventuallyEq_of_mem (isOpen_punctured.mem_nhds hx.1)
  rw [h1.iteratedFDerivWithin_eq (h n hx.1)]
  exact refl_mem_uniformity hU

theorem IsCurve.congr {J J' : Phase → Phase →L[ℝ] Phase} (h : IsCurve J L S D u)
    (hJ : EqOn J J' punctured) : IsCurve J' L S D u where
  __ := h
  holomorphic z hz := hJ (h.mapsTo hz) ▸ h.holomorphic z hz

namespace Target

theorem IsSame.refl (T : Target) : T.IsSame T :=
  ⟨eqOn_refl _ _, eqOn_refl _ _⟩

namespace IsSame

theorem symm (h : T.IsSame T') : T'.IsSame T :=
  ⟨h.1.symm, h.2.symm⟩

theorem trans {T'' : Target} (h : T.IsSame T') (h' : T'.IsSame T'') : T.IsSame T'' :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem scale (h : T.IsSame T') {c : ℝ} (hc : c ≠ 0) : (T.scale c).IsSame (T'.scale c) := by
  have h0 {x : Phase} (hx : x ∈ punctured) : scaleFibre c x ∈ punctured := smul_ne_zero hc hx
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · simp only [Target.scale, h.1 (h0 hx)]
  · simp only [Target.scale, h.2 (h0 hx)]

theorem area_eq (h : T.IsSame T') {x : Phase} (hx : x ∈ punctured) (v w : Phase) :
    T.area x v w = T'.area x v w := by
  rw [area, area, (h.2.eventuallyEq_of_mem (isOpen_punctured.mem_nhds hx)).fderiv_eq, h.2 hx]

theorem density_eq (h : T.IsSame T') {z : ℂ} (hz : u z ∈ punctured) :
    T.density S u z = T'.density S u z :=
  h.area_eq hz _ _

theorem energy_eq (h : T.IsSame T') (hDS : MeasurableSet (D ∩ S))
    (hu : MapsTo u (D ∩ S) punctured) : T.energy S D u = T'.energy S D u :=
  setLIntegral_congr_fun hDS fun z hz => by rw [h.density_eq (hu hz)]

theorem halfAction_eq (h : T.IsSame T') {x r : ℝ}
    (hu : ∀ t ∈ Icc 0 Real.pi, u (x + r * Complex.exp (t * Complex.I)) ∈ punctured) :
    T.halfAction u x r = T'.halfAction u x r := by
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le Real.pi_pos.le] at ht
  simp only [form, h.2 (hu t ht)]

theorem isBoundedCurve (h : T.IsSame T') (hu : IsBoundedCurve T L R S D u) :
    IsBoundedCurve T' L R S D u :=
  ⟨hu.toIsCurve.congr h.1, hu.norm_le⟩

end IsSame

theorem tendstoTarget_of_isSame {T : ℕ → Target} (h : ∀ n, (T n).IsSame T') : TendstoTarget T T' :=
  ⟨tendstoSmoothlyOn_of_eqOn fun n => (h n).1, tendstoSmoothlyOn_of_eqOn fun n => (h n).2⟩

end Target

end KnotContact.Compactness

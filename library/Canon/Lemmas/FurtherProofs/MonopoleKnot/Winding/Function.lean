/-
Functions of the pairs on a slice which see the classes of gauge transformations.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.SliceFunction
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Flow

/-!
# Winding functions

The integral of the one-form of a pair against the curvature of the base connection is not invariant
under gauge transformations: it changes by the spectral flow to the transform, up to a factor.  So
it is a function with values in the circle on the classes of pairs.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.IsWinding f`: functions with this behaviour.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isWinding`: there is one.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsWinding.add`: invariant functions may be added.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsWinding.sub_const`: the values may be translated.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsWinding.comp`: periodic functions make it invariant.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable (D : SliceDatum)

/-- The function `f` of the smooth pairs is of class `C²` in the norm of `L²`, and gauge
transformations change it by the flow to the transform. -/
structure IsWinding (f : MonopoleFloer.Field D.Slice → ℝ) : Prop where
  apply_gaugeField {x : MonopoleFloer.Field D.Slice} {g : D.Slice → ℂ} : IsSmoothField x →
    g ∈ gaugeGroup D.Slice → f (gaugeField D.isLocalFrameOn D.field g x) =
      f x + D.flow x (gaugeField D.isLocalFrameOn D.field g x)
  exists_contDiff : ∃ c : Lp SlicePair 2 D.metric.volume → ℝ, ContDiff ℝ 2 c ∧
    ∀ x, IsSmoothField x → ∀ w : Lp SlicePair 2 D.metric.volume,
      w =ᵐ[D.metric.volume] D.toSection (0, x) → f x = c w

/-- **The integral against the curvature** sees the classes of gauge transformations. -/
theorem exists_isWinding : ∃ f, D.IsWinding f := by
  let F (y : D.Slice) (k : Fin 3) : ℝ := starCurvature D.isLocalFrameOn D.field 0 y k
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field
    D.field_ne_zero
  have hF : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ F := contMDiff_pi_space.2 fun k =>
    (contMDiff_starCurvature_family (P := ℝ) D.isLocalFrameOn hn (z := fun _ => 0)
      ⟨contMDiff_const, contMDiff_const⟩ k).comp
      (contMDiff_const (c := (0 : ℝ)).prodMk contMDiff_id)
  have hs {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x) :
      MemLp (D.toSection (0, x)) 2 D.metric.volume :=
    (D.isSmooth_toSection ⟨contMDiff_const, hx⟩).memLp _ (.of_compactSpace _)
  let u := (hs (x := (F, 0)) ⟨hF, contMDiff_const⟩).toLp
  let c (w : Lp SlicePair 2 D.metric.volume) : ℝ := (2 * Real.pi ^ 2)⁻¹ * ⟪u, w⟫
  have h1 {x : MonopoleFloer.Field D.Slice} {w : Lp SlicePair 2 D.metric.volume}
      (hw : w =ᵐ[D.metric.volume] D.toSection (0, x)) :
      c w = (2 * Real.pi ^ 2)⁻¹ * ∫ y, 1 / 4 * ∑ k, x.1 y k * F y k ∂frameVolume D.frame := by
    refine congrArg ((2 * Real.pi ^ 2)⁻¹ * ·) ((L2.inner_def u w).trans
      (integral_congr_ae (μ := frameVolume D.frame) ?_))
    filter_upwards [(hs (x := (F, 0)) ⟨hF, contMDiff_const⟩).coeFn_toLp, hw] with y h1 h2
    rw [h1, h2]
    have h3 : toSpinor D.isLocalFrameOn D.contMDiff_field D.field_ne_zero 0 y = 0 :=
      norm_eq_zero.1 ((norm_toSpinor ..).trans norm_zero)
    simp only [toSection, WithLp.prod_inner_apply, PiLp.inner_apply, Pi.zero_apply, inner_zero_left,
      zero_add, h3, add_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => (real_inner_eq_re_inner ..).trans (by simp; ring)
  refine ⟨fun x => (2 * Real.pi ^ 2)⁻¹ * ∫ y, 1 / 4 * ∑ k, x.1 y k * F y k ∂frameVolume D.frame,
    fun {x g} hx hg => ?_, c, contDiff_const.mul (contDiff_const.inner ℝ contDiff_id),
      fun x hx w hw => (h1 hw).symm⟩
  have h2 := flow_gaugeField hg hx
  have h3 := chernSimonsDirac_gaugeField D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero
    hg hx
  rw [functional, functional, D.isTame.exists_gradient.choose_spec.1 g hg x hx, h3] at h2
  have hi {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x) :
      Integrable (fun y => 1 / 4 * ∑ k, x.1 y k * F y k) (frameVolume D.frame) :=
    integrable_frameVolume D.isLocalFrameOn <| continuous_const.mul <| continuous_finsetSum _
      fun k _ => ((continuous_apply k).comp hx.1.continuous).mul
        ((continuous_apply k).comp hF.continuous)
  have h4 : ∫ y, ∑ k, (starRingEnd ℂ (g y) * frameDeriv D.frame k g y).im * F y k
      ∂frameVolume D.frame = 2 * (∫ y, 1 / 4 * ∑ k, x.1 y k * F y k ∂frameVolume D.frame -
        ∫ y, 1 / 4 * ∑ k, (gaugeField D.isLocalFrameOn D.field g x).1 y k * F y k
          ∂frameVolume D.frame) := by
    rw [← integral_sub (hi hx) (hi (isSmoothField_gaugeField hn hg hx)), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [gaugeField, Complex.inv_eq_conj (hg.2 y), Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hπ : 2 * Real.pi ^ 2 ≠ 0 := by positivity
  rw [h4] at h2
  rw [← mul_right_inj' hπ, mul_add, mul_inv_cancel_left₀ hπ, mul_inv_cancel_left₀ hπ]
  linarith

variable {D} {f f' : MonopoleFloer.Field D.Slice → ℝ}

/-- **Invariant functions** may be added. -/
theorem IsWinding.add (h : D.IsWinding f) (h' : D.IsInvariantFunction f') :
    D.IsWinding (f + f') where
  apply_gaugeField {x g} hx hg := by
    rw [Pi.add_apply, h.apply_gaugeField hx hg, h'.apply_gaugeField hx hg, Pi.add_apply]
    ring
  exists_contDiff := by
    obtain ⟨c, hc, h1⟩ := h.exists_contDiff
    obtain ⟨c', hc', h2⟩ := h'.exists_contDiff
    exact ⟨c + c', hc.add hc', fun x hx w hw => congrArg₂ (· + ·) (h1 x hx w hw) (h2 x hx w hw)⟩

/-- **The values** may be translated. -/
theorem IsWinding.sub_const (h : D.IsWinding f) (c : ℝ) : D.IsWinding fun x => f x - c where
  apply_gaugeField {x g} hx hg := by
    rw [h.apply_gaugeField hx hg]
    ring
  exists_contDiff := by
    obtain ⟨a, ha, h1⟩ := h.exists_contDiff
    exact ⟨fun w => a w - c, ha.sub contDiff_const, fun x hx w hw => by rw [h1 x hx w hw]⟩

/-- **Periodic functions** of a winding function are invariant. -/
theorem IsWinding.comp (h : D.IsWinding f) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hp : Function.Periodic φ 1) : D.IsInvariantFunction (φ ∘ f) where
  apply_gaugeField {x g} hx hg := by
    rw [Function.comp_apply, h.apply_gaugeField hx hg]
    simpa using hp.int_mul (D.flow x (gaugeField D.isLocalFrameOn D.field g x)) (f x)
  exists_contDiff := by
    obtain ⟨c, hc, h1⟩ := h.exists_contDiff
    exact ⟨φ ∘ c, hφ.comp hc, fun x hx w hw => congrArg φ (h1 x hx w hw)⟩

end FurtherProofs.MonopoleKnot.SliceDatum

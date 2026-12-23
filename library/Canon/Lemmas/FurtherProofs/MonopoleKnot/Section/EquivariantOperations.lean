/-
Operations with equivariant functions of the pairs on a slice.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.Equivariant
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Families

/-!
# Operations with equivariant functions

Characters multiply when equivariant functions are multiplied.  Equivariant functions are continuous
along smooth paths.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsEquivariantFunction.mul`,
  `FurtherProofs.MonopoleKnot.SliceDatum.IsEquivariantFunction.add`,
  `FurtherProofs.MonopoleKnot.SliceDatum.IsEquivariantFunction.star`: products, sums and complex
  conjugates.
-/

open scoped Manifold ContDiff ComplexConjugate
open Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

namespace IsEquivariantFunction

variable {D : SliceDatum} {χ χ' : (D.Slice → ℂ) → ℂ} {f f' : MonopoleFloer.Field D.Slice → ℂ}

/-- Products of equivariant functions. -/
protected theorem mul (hf : D.IsEquivariantFunction χ f) (hf' : D.IsEquivariantFunction χ' f') :
    D.IsEquivariantFunction (fun g => χ g * χ' g) fun x => f x * f' x where
  apply_gaugeField hx hg := by
    rw [hf.apply_gaugeField hx hg, hf'.apply_gaugeField hx hg, mul_mul_mul_comm]
  exists_contDiff := by
    obtain ⟨c, hc, h⟩ := hf.exists_contDiff
    obtain ⟨c', hc', h'⟩ := hf'.exists_contDiff
    exact ⟨_, hc.mul hc', fun x hx w hw => congrArg₂ (· * ·) (h x hx w hw) (h' x hx w hw)⟩
  contDiff hz := (hf.contDiff hz).mul (hf'.contDiff hz)

/-- Sums of equivariant functions. -/
protected theorem add (hf : D.IsEquivariantFunction χ f) (hf' : D.IsEquivariantFunction χ f') :
    D.IsEquivariantFunction χ fun x => f x + f' x where
  apply_gaugeField hx hg := by
    rw [hf.apply_gaugeField hx hg, hf'.apply_gaugeField hx hg, mul_add]
  exists_contDiff := by
    obtain ⟨c, hc, h⟩ := hf.exists_contDiff
    obtain ⟨c', hc', h'⟩ := hf'.exists_contDiff
    exact ⟨_, hc.add hc', fun x hx w hw => congrArg₂ (· + ·) (h x hx w hw) (h' x hx w hw)⟩
  contDiff hz := (hf.contDiff hz).add (hf'.contDiff hz)

/-- Constants are invariant functions. -/
protected theorem const (a : ℂ) : D.IsEquivariantFunction (fun _ => 1) fun _ => a where
  apply_gaugeField _ _ := (one_mul a).symm
  exists_contDiff := ⟨_, contDiff_const, fun _ _ _ _ => rfl⟩
  contDiff _ := contDiff_const

/-- Complex conjugates of equivariant functions. -/
protected theorem star (hf : D.IsEquivariantFunction χ f) :
    D.IsEquivariantFunction (fun g => conj (χ g)) fun x => conj (f x) where
  apply_gaugeField hx hg := by rw [hf.apply_gaugeField hx hg, map_mul]
  exists_contDiff := by
    obtain ⟨c, hc, h⟩ := hf.exists_contDiff
    exact ⟨_, Complex.conjCLE.contDiff.comp hc, fun x hx w hw => congrArg conj (h x hx w hw)⟩
  contDiff hz := Complex.conjCLE.contDiff.comp (hf.contDiff hz)

/-- Only the values of the character on gauge transformations matter. -/
theorem congr (hf : D.IsEquivariantFunction χ f) (h : ∀ g ∈ gaugeGroup D.Slice, χ' g = χ g) :
    D.IsEquivariantFunction χ' f where
  apply_gaugeField hx hg := by rw [hf.apply_gaugeField hx hg, h _ hg]
  exists_contDiff := hf.exists_contDiff
  contDiff := hf.contDiff

/-- Linear functions of the values of an invariant function. -/
theorem clm (hf : D.IsEquivariantFunction (fun _ => 1) f) (L : ℂ →L[ℝ] ℝ) :
    D.IsEquivariantFunction (fun _ => 1) fun x => (L (f x) : ℂ) where
  apply_gaugeField hx hg := by rw [hf.apply_gaugeField hx hg, one_mul, one_mul]
  exists_contDiff := by
    obtain ⟨c, hc, h⟩ := hf.exists_contDiff
    exact ⟨_, (Complex.ofRealCLM.comp L).contDiff.comp hc, fun x hx w hw =>
      congrArg (fun a => (L a : ℂ)) (h x hx w hw)⟩
  contDiff hz := (Complex.ofRealCLM.comp L).contDiff.comp (hf.contDiff hz)

/-- Equivariant functions are continuous along smooth paths. -/
protected theorem continuous (hf : D.IsEquivariantFunction χ f)
    {z : ℝ → MonopoleFloer.Field D.Slice} (hz : IsSmoothFamily z) : Continuous fun t => f (z t) :=
  (hf.contDiff (isSmoothFamily_comp hz (contDiff_apply ℝ ℝ (0 : Fin 1)))).continuous.comp
    (continuous_pi fun _ => continuous_id)

end IsEquivariantFunction

end FurtherProofs.MonopoleKnot.SliceDatum

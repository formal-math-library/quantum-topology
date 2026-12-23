/-
Functions of the pairs on a slice which gauge transformations multiply by a character.
-/
import Canon.Lemmas.MonopoleFloer.SectionDeriv
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Families
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.SliceFunction
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.Regular
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Flow

/-!
# Equivariant functions

A section of the line bundle of a basepoint is evaluated at one point of a slice, and therefore it
is not smooth in the norm of `L²`.  A factor of modulus one turns it to a function which gauge
transformations multiply by another character, and there are many such functions which are smooth in
the norm of `L²`.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.IsEquivariantFunction χ f`: the function `f` of the pairs
  is multiplied by the character `χ`.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsBasepointFactor p χ τ`: the factor `τ` between the
  character `χ` and the values at `p`.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsOnTrajectory m c`: the pair `c` lies on a trajectory of
  dimension at most `m`.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsBasepointFactor.isBasepointSection`: sections of the
  line bundle of a basepoint.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory MonopoleFloer
open SeibergWitten (direction)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable (D : SliceDatum)

/-- Gauge transformations `g` multiply the function `f` of the smooth pairs by `χ g`.  It is of
class `C²` in the norm of `L²`, and smooth along smooth families. -/
structure IsEquivariantFunction (χ : (D.Slice → ℂ) → ℂ) (f : MonopoleFloer.Field D.Slice → ℂ) :
    Prop where
  apply_gaugeField {x : MonopoleFloer.Field D.Slice} {g : D.Slice → ℂ} : IsSmoothField x →
    g ∈ gaugeGroup D.Slice → f (gaugeField D.isLocalFrameOn D.field g x) = χ g * f x
  exists_contDiff : ∃ c : Lp SlicePair 2 D.metric.volume → ℂ, ContDiff ℝ 2 c ∧
    ∀ x, IsSmoothField x → ∀ w : Lp SlicePair 2 D.metric.volume,
      w =ᵐ[D.metric.volume] D.toSection (0, x) → f x = c w
  contDiff {k : ℕ} {z : (Fin k → ℝ) → MonopoleFloer.Field D.Slice} : IsSmoothFamily z →
    ContDiff ℝ ∞ fun t => f (z t)

/-- The factor `τ` of modulus one turns functions which gauge transformations `g` multiply by `χ g`
to functions which they multiply by `g p`. -/
structure IsBasepointFactor (p : D.Slice) (χ : (D.Slice → ℂ) → ℂ)
    (τ : MonopoleFloer.Field D.Slice → ℂ) : Prop where
  norm_eq_one (x : MonopoleFloer.Field D.Slice) : ‖τ x‖ = 1
  apply_gaugeField {x : MonopoleFloer.Field D.Slice} {g : D.Slice → ℂ} : IsSmoothField x →
    g ∈ gaugeGroup D.Slice → τ (gaugeField D.isLocalFrameOn D.field g x) * χ g = g p * τ x
  contDiff {k : ℕ} {z : (Fin k → ℝ) → MonopoleFloer.Field D.Slice} : IsSmoothFamily z →
    ContDiff ℝ ∞ fun t => τ (z t)

/-- The pair `c` lies on a trajectory in a moduli space of dimension at most `m`. -/
def IsOnTrajectory (m : ℤ) (c : MonopoleFloer.Field D.Slice) : Prop :=
  ∃ x y z, D.IsGenerator x ∧ D.IsGenerator y ∧
      IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z ∧ D.flow x y ≤ m ∧ z 0 = c

variable {D}

/-- **Sections of the line bundle of a basepoint** from equivariant functions. -/
theorem IsBasepointFactor.isBasepointSection {p : D.Slice} {χ : (D.Slice → ℂ) → ℂ}
    {τ f : MonopoleFloer.Field D.Slice → ℂ} (hτ : D.IsBasepointFactor p χ τ)
    (hf : D.IsEquivariantFunction χ f) :
    IsBasepointSection D.frame (direction D.isLocalFrameOn D.field) p
      fun c : BlownUp D.Slice => τ c.blowDown * f c.blowDown := by
  refine (isBasepointSection_direction_iff D.isLocalFrameOn D.field).2
    ⟨fun c g hg hc => ?_, fun k F hF => ?_⟩
  · have h : IsSmoothField c.blowDown :=
      ⟨hc.1, (c.radius • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.2⟩
    simp only [blowDown_gauge]
    rw [hf.apply_gaugeField h hg, ← mul_assoc, hτ.apply_gaugeField h hg, mul_assoc]
  · have h : IsSmoothFamily fun t => (F t).blowDown :=
      ⟨hF.1.1, (hF.2.contMDiff.comp contMDiff_fst).smul hF.1.2⟩
    exact (hτ.contDiff h).mul (hf.contDiff h)

end FurtherProofs.MonopoleKnot.SliceDatum

/-
The value of a perturbation at a connection over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.Symbol
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.PerturbationSeries
import Canon.Lemmas.FurtherProofs.Orbifold.SecondOrder.JetSize

/-!
# The values of perturbations

The value of a perturbation of the equation of anti-self-duality at a connection is a section of
class `L²_1` if it vanishes off a compact set.  Its norm is bounded in terms of the bounds of the
perturbation and of the volume of the set.

## Main result

* `FurtherProofs.Orbifold.Perturbation.exists_isJet_toFun`: the section.
-/

open scoped ENNReal NNReal
open Set MeasureTheory
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (imaginaryPart norm_imaginaryPart_le)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} [I.Boundaryless] [T2Space M]

/-- The value of a perturbation at a connection, as a section of class `L²_1`, if it vanishes off a
compact set. -/
theorem Perturbation.exists_isJet_toFun {P : Perturbation F} {A : M → FormSpace}
    (hA : F.IsConnection A) {k : ℝ≥0} (hk : ∀ x, F.forms.orderSize 1 A x ≤ k) {L : Set M}
    (hL : IsCompact L) (h0 : ∀ x ∉ L, P.toFun A x = 0) {V : ℝ≥0} (hV : T.volume L ≤ V) :
    ∃ c : F.imaginaryValues.jets,
      F.imaginaryValues.IsJet c.1 (fun x => imaginaryPart (P.toFun A x)) ∧
        ‖c‖ ≤ 2 * ((1 + V) * (2 * P.bound + P.majorant.bound * k) : ℝ≥0) := by
  have hp := MetricBundle.isParallel_projection (F.isInvariant_imaginary.tensor T.values)
  have hs := P.isSmooth hA
  have hu : F.imaginaryValues.IsSmooth fun x => imaginaryPart (P.toFun A x) := hp.isSmooth hs
  have h0' (x) (hx : x ∉ L) : imaginaryPart (P.toFun A x) = 0 := by rw [h0 x hx, map_zero]
  obtain ⟨c, hc⟩ := hu.exists_isJet (HasCompactSupport.intro hL h0')
  refine ⟨c, hc, ?_⟩
  have hs' : tsupport (fun x => imaginaryPart (P.toFun A x)) ⊆ L :=
    closure_minimal (fun x hx => by_contra fun h => hx (h0' x h)) hL.isClosed
  have h1 : eLpNorm (F.imaginaryValues.orderSize 1 fun x => imaginaryPart (P.toFun A x)) 2
      T.volume ≤ ((1 + V) * (2 * P.bound + P.majorant.bound * k) : ℝ≥0) := by
    refine (eLpNorm_mono_enorm_ae (g := L.indicator fun _ =>
      ((2 * P.bound + P.majorant.bound * k : ℝ≥0) : ℝ≥0∞)) ?_).trans ?_
    · filter_upwards [P.majorant.ae_le (C := k)] with x hx
      by_cases hxL : x ∈ L
      · rw [indicator_of_mem hxL, enorm_eq_self, enorm_eq_self]
        refine (hp.orderSize_le norm_imaginaryPart_le 1 hs x).trans ?_
        rw [MetricBundle.orderSize_succ, MetricBundle.orderSize_zero]
        refine (add_le_add (P.enorm_le x hA) ((P.enorm_gradient_le x hA).trans
          (add_le_add_right ((P.majorant.mono hk x).trans hx) _))).trans_eq ?_
        push_cast
        ring
      · rw [MetricBundle.orderSize_eq_zero_of_notMem_tsupport 1 fun h => hxL (hs' h)]
        simp
    · rw [eLpNorm_indicator_const hL.measurableSet two_ne_zero ENNReal.ofNat_ne_top,
        enorm_eq_self, mul_comm, ENNReal.coe_mul]
      refine mul_le_mul' ?_ le_rfl
      have h2 : T.volume L ≤ ((1 + V : ℝ≥0) : ℝ≥0∞) := hV.trans (ENNReal.coe_le_coe.2 le_add_self)
      refine (ENNReal.rpow_le_rpow h2 (by positivity)).trans ?_
      refine (ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_coe_iff.2 le_self_add)
        (?_ : 1 / (2 : ℝ≥0∞).toReal ≤ 1)).trans_eq (ENNReal.rpow_one _)
      norm_num
  have h2 := MetricBundle.norm_le_of_eLpNorm_orderSize_le hc zero_le_one
    (by rwa [ENNReal.ofReal_one, mul_one])
  rw [mul_one] at h2
  exact h2

end FurtherProofs.Orbifold

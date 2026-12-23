/-
Sobolev norms of decaying forms over four-orbifolds with cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.DecayingOperator
import Mathlib.Analysis.Seminorm

/-!
# Sobolev norms of decaying forms

The one-forms which decay exponentially on the ends of a four-orbifold with all their derivatives
have Sobolev norms of all orders, and so have the right sides of the linearised equation of
anti-self-duality.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.formSize`,
  `FurtherProofs.Orbifold.QuaternionBundle.Ends.valueSize`: the norms.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.memLp_exp`: exponential functions of the time.
* `FurtherProofs.Orbifold.eLpNorm_orderSize_ne_top`: the norms are finite.
-/

open scoped ENNReal NNReal
open MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ}

/-- Exponential functions of the time are square integrable. -/
theorem QuaternionBundle.Ends.memLp_exp (W : F.Ends N ε) {δ : ℝ} (hδ : 0 < δ) :
    MemLp (fun x => Real.exp (-δ * W.time x)) 2 T.volume := by
  have hc : Continuous fun x => Real.exp (-δ * W.time x) :=
    Real.continuous_exp.comp (continuous_const.mul W.isEndSystem.contMDiff.continuous)
  refine (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
    ((W.isEndSystem.integrable_exp (mul_pos two_pos hδ)).congr (.of_forall fun x => ?_))
  simp only [sq, ← Real.exp_add]
  ring_nf

section Size

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {G : MetricBundle T V} {w z : M → V} {m : ℕ}

/-- Sections which decay exponentially have finite norms. -/
theorem eLpNorm_orderSize_ne_top (W : F.Ends N ε) (m : ℕ)
    (h : ∃ δ > 0, ∀ m, ∃ C : ℝ≥0, ∀ x, G.orderSize m z x ≤
      C * ENNReal.ofReal (Real.exp (-δ * W.time x))) :
    eLpNorm (G.orderSize m z) 2 T.volume ≠ ⊤ := by
  obtain ⟨δ, hδ, h⟩ := h
  obtain ⟨C, hC⟩ := h m
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (W.memLp_exp hδ).2.ne)
    (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := C) (.of_forall fun x => ?_) 2)
  rw [enorm_eq_self, Real.enorm_of_nonneg (Real.exp_pos _).le]
  exact hC x

/-- The norm of a sum. -/
private theorem toReal_add_le (hw : G.IsSmooth w) (hz : G.IsSmooth z)
    (h : eLpNorm (G.orderSize m w) 2 T.volume ≠ ⊤) (h' : eLpNorm (G.orderSize m z) 2 T.volume ≠ ⊤) :
    (eLpNorm (G.orderSize m (w + z)) 2 T.volume).toReal ≤
      (eLpNorm (G.orderSize m w) 2 T.volume).toReal +
        (eLpNorm (G.orderSize m z) 2 T.volume).toReal := by
  rw [← ENNReal.toReal_add h h']
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h, h'⟩)
    ((eLpNorm_mono_enorm fun x => MetricBundle.orderSize_add_le m hw hz x).trans
      (eLpNorm_add_le (MetricBundle.measurable_orderSize m hw).aestronglyMeasurable
        (MetricBundle.measurable_orderSize m hz).aestronglyMeasurable one_le_two))

/-- The norm of a multiple. -/
private theorem toReal_smul_le (hw : G.IsSmooth w) (c : ℝ)
    (h : eLpNorm (G.orderSize m w) 2 T.volume ≠ ⊤) :
    (eLpNorm (G.orderSize m (c • w)) 2 T.volume).toReal ≤
      ‖c‖ * (eLpNorm (G.orderSize m w) 2 T.volume).toReal := by
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top h)
    (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := ‖c‖₊) (.of_forall fun x => ?_) 2)).trans_eq
      (by rw [ENNReal.toReal_mul]; rfl)
  exact (MetricBundle.orderSize_const_smul m hw c x).le

end Size

omit [I.Boundaryless] in
private theorem toReal_zero {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (G : MetricBundle T V) (m : ℕ) :
    (eLpNorm (G.orderSize m (0 : M → V)) 2 T.volume).toReal = 0 := by
  have h : G.orderSize m (0 : M → V) = 0 := funext fun x =>
    MetricBundle.orderSize_eq_zero_of_notMem_tsupport m (by simp)
  rw [h, eLpNorm_zero, ENNReal.toReal_zero]

namespace QuaternionBundle.Ends

variable (W : F.Ends N ε) (m : ℕ)

/-- The norm in `L²` of a form with its derivatives up to the order `m`. -/
def formSize : Seminorm ℝ W.decayingForms :=
  .ofSMulLE (fun w => (eLpNorm (F.forms.orderSize m w.1) 2 T.volume).toReal) (toReal_zero _ m)
    (fun w z => toReal_add_le w.2.1.1 z.2.1.1 (eLpNorm_orderSize_ne_top W m w.2.2)
      (eLpNorm_orderSize_ne_top W m z.2.2))
    fun c w => toReal_smul_le w.2.1.1 c (eLpNorm_orderSize_ne_top W m w.2.2)

/-- The norm in `L²` of a right side with its derivatives up to the order `m`. -/
def valueSize : Seminorm ℝ W.decayingValues :=
  .ofSMulLE (fun v => (eLpNorm (F.values.orderSize m v.1) 2 T.volume).toReal) (toReal_zero _ m)
    (fun w z => toReal_add_le w.2.1 z.2.1 (eLpNorm_orderSize_ne_top W m w.2.2.2)
      (eLpNorm_orderSize_ne_top W m z.2.2.2))
    fun c w => toReal_smul_le w.2.1 c (eLpNorm_orderSize_ne_top W m w.2.2.2)

end QuaternionBundle.Ends

end FurtherProofs.Orbifold

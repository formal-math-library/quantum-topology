/-
The term of order zero in the equation of the velocity of a gradient line.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SliceMajorant
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.Velocity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SliceForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.Leibniz
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.MiddleProducts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Trajectory.StripSize

/-!
# The coefficients of the equation of the velocity

The velocity `a` of a gradient line `A` of the perturbed Chern-Simons function solves a linear
equation with a term of order zero, which depends on `A`.  On strips of the cylinder this term is
bounded in `L²` with as many derivatives as `A` and `a`.

## Main definition

* `FurtherProofs.InstantonKnot.SliceTerm.zeroTerm S A a`: the term.

## Main result

* `FurtherProofs.InstantonKnot.SliceTerm.exists_eLpNorm_zeroTerm_le`: the bound.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace Majorant formBracket)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The majorant which does not take averages. -/
private def idMajorant {M : Type*} [MeasurableSpace M] (μ : Measure M) : Majorant μ where
  toFun f := f
  bound := 1
  mono h := h
  add_le _ _ := le_rfl
  smul _ _ _ := rfl
  measurable h := h
  eLpNorm_le _ _ := by simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}

namespace SliceTerm

omit [I.Boundaryless] in
/-- The term of order zero in the equation of the velocity `a` of the gradient line `A`. -/
def zeroTerm (S : SliceTerm F) (A a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (p : ℝ × N) :
    FormSpace :=
  formBracket (pathForm A p) (pathForm a p) + headForm 3 ℍ[ℝ] (S.deriv (A p.1) (a p.1) p.2)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N] in
/-- The form on the cylinder has the same derivatives. -/
private theorem orderSize_headForm_le {b : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hb : F.IsConnectionPath b) (i : ℕ) (p : ℝ × N) :
    F.cylinder.forms.orderSize i (fun p => headForm 3 ℍ[ℝ] (b p.1 p.2)) p ≤
      F.forms.cylinder.orderSize i (fun p => b p.1 p.2) p :=
  F.toMetricBundle.isParallel_headForm.orderSize_le (fun v => (norm_headForm v).le) i hb.isSmooth p

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N] in
/-- The form on the cylinder, as a section of the bundle of values. -/
private theorem isParallel_headForm_values (F : QuaternionBundle T) :
    IsParallel F.forms.cylinder F.cylinder.values (headForm 3 ℍ[ℝ]) :=
  F.toMetricBundle.cylinder_values ▸ F.toMetricBundle.isParallel_headForm

variable {S : SliceTerm F} {A a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- The term of order zero is smooth. -/
theorem isSmooth_zeroTerm (hA : F.IsConnectionPath A) (ha : F.IsConnectionPath a) :
    F.cylinder.values.IsSmooth (S.zeroTerm A a) :=
  (F.cylinder.isParallelPairing_formBracket.isSmooth hA.isConnection_pathForm.1
    ha.isConnection_pathForm.1).add
      ((isParallel_headForm_values F).isSmooth (S.isConnectionPath_deriv hA ha).isSmooth)

variable [CompactSpace N] [T2Space N]

/-- The bracket. -/
private theorem exists_eLpNorm_bracket_le (F : QuaternionBundle T) (hE : finrank ℝ E = 3) (m : ℕ)
    (Λ : ℝ≥0) : ∃ D : ℝ≥0, ∀ (A a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (Q : ℝ≥0),
      F.IsConnectionPath A → F.IsConnectionPath a → Q ≠ 0 →
      (∀ p ∈ strip N 2 0, ‖A p.1 p.2‖ₑ ≤ Λ ∧ ‖a p.1 p.2‖ₑ ≤ Q) →
      F.forms.stripSize m (fun p => A p.1 p.2) 3 0 ≤ Λ →
      F.forms.stripSize m (fun p => a p.1 p.2) 3 0 ≤ Q →
      eLpNorm (F.cylinder.values.orderSize m fun p => formBracket (pathForm A p) (pathForm a p)) 2
        (T.cylinder.volume.restrict (strip N 2 0)) ≤ D * Q := by
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology N := ChartedSpace.secondCountable_of_sigmaCompact H N
  have hE' : finrank ℝ (ℝ × E) = 4 := by rw [finrank_prod, finrank_self, hE]
  obtain ⟨C, hC⟩ := F.cylinder.isParallelPairing_formBracket.exists_orderSize_le m
  refine (F.forms.cylinder.exists_eLpNorm_le_of_products hE' F.forms.cylinder
    (idMajorant T.cylinder.volume) isCompact_strip isCompact_strip
    (strip_subset_interior (by norm_num)) (fun _ _ h => h) (fun _ => le_rfl) m
    (α := {z : (ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) × (ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) //
      F.IsConnectionPath z.1 ∧ F.IsConnectionPath z.2}) (A := fun z p => z.1.1 p.1 p.2)
    (a := fun z p => z.1.2 p.1 p.2) (fun z => z.2.1.isSmooth) (fun z => z.2.2.isSmooth)
    (b := fun z => F.cylinder.values.orderSize m fun p =>
      formBracket (pathForm z.1.1 p) (pathForm z.1.2 p)) (fun P => ?_) Λ).imp
    fun D hD A a Q hA ha hQ h0 h1 h2 => hD ⟨(A, a), hA, ha⟩ Q hQ h0 h1 h2
  refine ⟨C * P, fun z p _ R Q hR h1 h2 => ?_⟩
  exact (hC _ _ z.2.1.isConnection_pathForm.1 z.2.2.isConnection_pathForm.1 p R P Q
    (by exact_mod_cast hR) (fun i hi => (orderSize_headForm_le z.2.1 i p).trans (h1 i hi))
    fun i hi => (orderSize_headForm_le z.2.2 i p).trans (h2 i hi)).trans_eq (by push_cast; rfl)

/-- The derivative of the perturbation. -/
private theorem exists_eLpNorm_deriv_le (S : SliceTerm F) (hE : finrank ℝ E = 3) (m : ℕ)
    (Λ : ℝ≥0) : ∃ D : ℝ≥0, ∀ (A a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (Q : ℝ≥0),
      F.IsConnectionPath A → F.IsConnectionPath a → Q ≠ 0 →
      (∀ p ∈ strip N 2 0, ‖A p.1 p.2‖ₑ ≤ Λ ∧ ‖a p.1 p.2‖ₑ ≤ Q) →
      F.forms.stripSize m (fun p => A p.1 p.2) 3 0 ≤ Λ →
      F.forms.stripSize m (fun p => a p.1 p.2) 3 0 ≤ Q →
      F.forms.stripSize m (fun p => S.deriv (A p.1) (a p.1) p.2) 2 0 ≤ D * Q := by
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology N := ChartedSpace.secondCountable_of_sigmaCompact H N
  have hE' : finrank ℝ (ℝ × E) = 4 := by rw [finrank_prod, finrank_self, hE]
  obtain ⟨C, hC⟩ := S.orderSize_deriv_le m
  refine (F.forms.cylinder.exists_eLpNorm_le_of_products hE' F.forms.cylinder
    S.cylinderMajorant isCompact_strip isCompact_strip
    (strip_subset_interior (by norm_num)) (fun f h hfh p hp => ?_)
    (fun p => S.majorant_one_le p.2) m
    (α := {z : (ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) × (ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) //
      F.IsConnectionPath z.1 ∧ F.IsConnectionPath z.2}) (A := fun z p => z.1.1 p.1 p.2)
    (a := fun z p => z.1.2 p.1 p.2) (fun z => z.2.1.isSmooth) (fun z => z.2.2.isSmooth)
    (b := fun z => F.forms.cylinder.orderSize m fun p => S.deriv (z.1.1 p.1) (z.1.2 p.1) p.2)
    (fun P => ?_) Λ).imp
    fun D hD A a Q hA ha hQ h0 h1 h2 => hD ⟨(A, a), hA, ha⟩ Q hQ h0 h1 h2
  · exact congrFun (congrArg S.majorant.toFun (funext fun y => hfh (x := (p.1, y))
      ⟨hp.1, mem_univ _⟩)) p.2
  · refine ⟨C * (1 + P) ^ m, fun z p _ R Q hR h1 h2 => ?_⟩
    refine (hC z.1.1 z.1.2 p.1 p.2 ((1 + P) * R) Q z.2.1 z.2.2 (one_le_mul le_self_add hR)
      (fun i hi him => (h1 i him).trans ?_) fun i hi => (h2 i hi).trans ?_).trans_eq ?_
    · rw [ENNReal.coe_mul, mul_pow]
      refine mul_le_mul' ?_ le_rfl
      rw [← ENNReal.coe_pow, ENNReal.coe_le_coe]
      exact le_add_self.trans (le_self_pow₀ le_self_add (Nat.one_le_iff_ne_zero.1 hi))
    · rw [ENNReal.coe_mul, mul_pow, ← ENNReal.coe_pow]
      exact mul_le_mul' le_rfl (le_mul_of_one_le_left zero_le
        (ENNReal.one_le_coe_iff.2 (one_le_pow₀ le_self_add)))
    · push_cast
      rw [mul_pow]
      ring

/-- **The term of order zero** on the strip at time zero. -/
theorem exists_eLpNorm_zeroTerm_le (S : SliceTerm F) (hE : finrank ℝ E = 3) (m : ℕ) (Λ : ℝ≥0) :
    ∃ D : ℝ≥0, ∀ (A a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (Q : ℝ≥0),
      F.IsConnectionPath A → F.IsConnectionPath a → Q ≠ 0 →
      (∀ p ∈ strip N 2 0, ‖A p.1 p.2‖ₑ ≤ Λ ∧ ‖a p.1 p.2‖ₑ ≤ Q) →
      F.forms.stripSize m (fun p => A p.1 p.2) 3 0 ≤ Λ →
      F.forms.stripSize m (fun p => a p.1 p.2) 3 0 ≤ Q →
      eLpNorm (F.cylinder.values.orderSize m (S.zeroTerm A a)) 2
        (T.cylinder.volume.restrict (strip N 2 0)) ≤ D * Q := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_bracket_le F hE m Λ
  obtain ⟨D, hD⟩ := S.exists_eLpNorm_deriv_le hE m Λ
  refine ⟨C + D, fun A a Q hA ha hQ h0 h1 h2 => ?_⟩
  have h3 := F.cylinder.isParallelPairing_formBracket.isSmooth hA.isConnection_pathForm.1
    ha.isConnection_pathForm.1
  have hs := (S.isConnectionPath_deriv hA ha).isSmooth
  have h4 := (isParallel_headForm_values F).isSmooth hs
  refine (eLpNorm_mono_enorm fun p => MetricBundle.orderSize_add_le m h3 h4 p).trans
    ((eLpNorm_add_le (MetricBundle.measurable_orderSize m h3).aestronglyMeasurable
      (MetricBundle.measurable_orderSize m h4).aestronglyMeasurable one_le_two).trans ?_)
  rw [ENNReal.coe_add, add_mul]
  exact add_le_add (hC A a Q hA ha hQ h0 h1 h2) ((eLpNorm_mono_enorm fun p =>
    (isParallel_headForm_values F).orderSize_le (fun v => (norm_headForm v).le) m hs p).trans
      (hD A a Q hA ha hQ h0 h1 h2))

end SliceTerm

end FurtherProofs.InstantonKnot

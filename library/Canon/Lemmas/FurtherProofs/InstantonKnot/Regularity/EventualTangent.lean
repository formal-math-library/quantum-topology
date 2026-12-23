/-
Bounds of all derivatives for solutions of linearised equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.Deformation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.PerturbationSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.EventualOrders
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.Leibniz

/-!
# Bounds of all derivatives for solutions of linearised equations

Connections are bounded with all their derivatives on compact sets, late along a filter.  Then so
are the solutions of the linearised perturbed equations of anti-self-duality at these connections
which are bounded in `L²` on compact sets.

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.exists_eLpNorm_orderSize_deriv_le_of_le`: one bound
  for the derivatives of a perturbation.
* `FurtherProofs.InstantonKnot.Perturbation.exists_eventually_orderSize_tangent_le`: the bounds of
  solutions.
-/

open scoped Manifold ContDiff Topology Quaternion ENNReal NNReal
open Set Manifold MeasureTheory Module Filter
open FurtherProofs.PropertyP (FormSpace formBracket)

noncomputable section

namespace FurtherProofs.InstantonKnot.Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- **The derivatives of a perturbation** at connections which are bounded on a compact set have one
bound. -/
theorem exists_eLpNorm_orderSize_deriv_le_of_le (P : Perturbation F) {K : Set M} (hK : IsCompact K)
    (m : ℕ) : ∃ L, IsCompact L ∧ ∀ B : ℝ≥0, ∃ D : ℝ≥0, ∀ A a, F.IsConnection A → F.IsConnection a →
      (∀ x ∈ L, F.forms.orderSize m A x ≤ B) →
        eLpNorm (F.values.orderSize m (P.deriv A a)) 2 (T.volume.restrict K) ≤
          D * eLpNorm (F.forms.orderSize m a) 2 (T.volume.restrict L) := by
  obtain ⟨C, hC⟩ := P.orderSize_deriv_le m
  obtain ⟨L, hL, hLK⟩ := P.exists_isCompact hK
  refine ⟨L, hL, fun B => ?_⟩
  set R : ℝ≥0 := max 1 (P.majorant.bound * B)
  have hR : 1 ≤ R := le_max_left _ _
  refine ⟨(C + 1) * R ^ m * P.majorant.bound, fun A a hA ha hB => ?_⟩
  set g : M → ℝ≥0∞ := L.indicator (F.forms.orderSize m A)
  set f : M → ℝ≥0∞ := L.indicator (F.forms.orderSize m a)
  have hg : Measurable g := (MetricBundle.measurable_orderSize m hA.1).indicator hL.measurableSet
  have hf : Measurable f := (MetricBundle.measurable_orderSize m ha.1).indicator hL.measurableSet
  have h1 : eLpNorm g ⊤ T.volume ≤ B := by
    rw [eLpNorm_exponent_top]
    refine essSup_le_of_ae_le _ (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ L
    · simpa [g, hx] using hB x hx
    · simp [g, hx]
  have h2 := (P.majorant.eLpNorm_le hg le_top).trans (mul_le_mul_right h1 _)
  rw [eLpNorm_exponent_top] at h2
  have h3 : ∀ᵐ x ∂T.volume.restrict K, F.values.orderSize m (P.deriv A a) x ≤
      ((C + 1) * R ^ m : ℝ≥0) * P.majorant.toFun f x := by
    filter_upwards [ae_restrict_of_ae (enorm_ae_le_eLpNormEssSup (P.majorant.toFun g) T.volume),
      ae_restrict_mem hK.measurableSet] with x hx hxK
    have h4 : P.majorant.toFun (F.forms.orderSize m A) x ≤ P.majorant.bound * B := by
      rw [hLK _ g (eqOn_indicator.symm) hxK]
      exact (enorm_eq_self _).ge.trans (hx.trans h2)
    have h5 : P.majorant.toFun (F.forms.orderSize m a) x = P.majorant.toFun f x :=
      hLK _ f (eqOn_indicator.symm) hxK
    obtain h0 | h0 := eq_or_ne (P.majorant.toFun f x) ⊤
    · rw [h0, ENNReal.mul_top]
      · exact le_top
      · have := pow_pos (zero_lt_one.trans_le hR) m
        positivity
    obtain ⟨Q, hQ⟩ : ∃ Q : ℝ≥0, (Q : ℝ≥0∞) = P.majorant.toFun f x := ⟨_, ENNReal.coe_toNNReal h0⟩
    refine (hC A a x R Q hA ha hR (fun i hi him => ?_) fun i him => ?_).trans ?_
    · refine (P.majorant.mono (fun y => F.forms.orderSize_le_orderSize him) x).trans (h4.trans ?_)
      rw [← ENNReal.coe_mul, ← ENNReal.coe_pow]
      exact ENNReal.coe_le_coe.2 ((le_max_right 1 _).trans (le_self_pow₀ hR (by omega)))
    · refine (P.majorant.mono (fun y => F.forms.orderSize_le_orderSize him) x).trans ?_
      rw [h5, ← hQ]
      exact le_mul_of_one_le_right zero_le (one_le_pow₀ (ENNReal.one_le_coe_iff.2 hR))
    · rw [← hQ]
      norm_cast
      rw [mul_right_comm]
      gcongr
      exact le_self_add
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (g := P.majorant.toFun f)
    (h3.mono fun x hx => by rwa [enorm_eq_self, enorm_eq_self]) 2).trans ?_
  rw [ENNReal.coe_mul ((C + 1) * R ^ m), mul_assoc]
  refine mul_le_mul_right ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    ((P.majorant.eLpNorm_le hf one_le_two).trans_eq ?_)) _
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hL.measurableSet]

variable [BoundarylessManifold I M] [SigmaCompactSpace M] {P : Perturbation F} {ι : Type*}
  {l : Filter ι} {A v : ι → M → FormSpace}

/-- **Solutions of linearised equations** have bounded derivatives of all orders on compact sets. -/
theorem exists_eventually_orderSize_tangent_le (hA : ∀ i, F.IsConnection (A i))
    (hAb : ∀ m K, IsCompact K → ∃ C : ℝ≥0, ∀ᶠ i in l, ∀ x ∈ K, F.forms.orderSize m (A i) x ≤ C)
    (hv : ∀ i, F.IsConnection (v i))
    (h0 : ∀ K, IsCompact K → ∃ C : ℝ≥0, ∀ᶠ i in l, eLpNorm (v i) 2 (T.volume.restrict K) ≤ C)
    (heq : ∀ K, IsCompact K → ∀ᶠ i in l, ∀ x ∈ K,
      F.deformation (A i) (v i) x + P.deriv (A i) (v i) x = 0) (m : ℕ) {K : Set M}
    (hK : IsCompact K) : ∃ C : ℝ≥0, ∀ᶠ i in l, ∀ x ∈ K, F.forms.orderSize m (v i) x ≤ C := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  refine F.isParallelSymbol_valueSymbol.exists_eventually_orderSize_le isDiracSymbol_valueSymbol
    (fun i => (hv i).1) h0 (fun m ih K hK => ?_) m hK
  obtain ⟨K', hK', hKK⟩ := exists_compact_superset hK
  obtain ⟨L, hL, hP⟩ := P.exists_eLpNorm_orderSize_deriv_le_of_le hK m
  obtain ⟨α, hα⟩ := hAb m (K ∪ L) (hK.union hL)
  obtain ⟨B, hB⟩ := ih (K ∪ L) (hK.union hL)
  obtain ⟨C, hC⟩ := F.isParallelPairing_formBracket.exists_orderSize_le m
  obtain ⟨D, hD⟩ := hP α
  refine ⟨C * α * B + D * B, ?_⟩
  filter_upwards [hα, hB, heq K' hK'] with i h1 h2 h3
  have s1 := F.isParallelPairing_formBracket.isSmooth (hA i).1 (hv i).1
  have s2 := P.isSmooth_deriv (hA i) (hv i)
  set f := fun x => formBracket.toLinearMap₁₂ (A i x) (v i x)
  have e1 {S' : Set M} (hS' : S' ⊆ K ∪ L) :
      eLpNorm (F.forms.orderSize m (v i)) 2 (T.volume.restrict S') ≤ B :=
    (eLpNorm_mono_measure _ (Measure.restrict_mono hS' le_rfl)).trans h2
  have t1 : eLpNorm (F.values.orderSize m f) 2 (T.volume.restrict K) ≤ (C * α : ℝ≥0) * B := by
    refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := C * α) (ae_restrict_of_forall_mem
      hK.measurableSet fun x hx => ?_) 2).trans (mul_le_mul' le_rfl (e1 subset_union_left))
    refine (hC _ _ (hA i).1 (hv i).1 x 1 α (F.forms.orderSize m (v i) x) le_rfl (fun j hj => ?_)
      fun j hj => ?_).trans_eq (by simp)
    · exact (F.forms.orderSize_le_orderSize hj).trans ((h1 x (.inl hx)).trans_eq (by simp))
    · exact (F.forms.orderSize_le_orderSize hj).trans_eq (by simp)
  have t2 : eLpNorm (F.values.orderSize m (P.deriv (A i) (v i))) 2 (T.volume.restrict K) ≤ D * B :=
    (hD _ _ (hA i) (hv i) fun x hx => h1 x (.inr hx)).trans
      (mul_le_mul' le_rfl (e1 subset_union_right))
  have h4 (x : M) (hx : x ∈ K) : F.values.orderSize m
      (fun x => ∑ k, valueSymbol ℍ[ℝ] k (F.forms.deriv k (v i) x)) x ≤
        F.values.orderSize m f x + F.values.orderSize m (P.deriv (A i) (v i)) x := by
    rw [MetricBundle.orderSize_congr_of_eventuallyEq (g := fun x => (-1 : ℝ) •
      (f x + P.deriv (A i) (v i) x)) m (eventually_of_mem
        (mem_interior_iff_mem_nhds.1 (hKK hx)) fun y hy => ?_)]
    · rw [MetricBundle.orderSize_const_smul m (s1.add s2), enorm_neg, enorm_one, one_mul]
      exact MetricBundle.orderSize_add_le m s1 s2 x
    · have h5 := h3 y hy
      rw [QuaternionBundle.deformation_eq, add_assoc, add_eq_zero_iff_eq_neg] at h5
      exact h5.trans (neg_one_smul ℝ _).symm
  have q {f : M → FormSpace} (hf : F.values.IsSmooth f) :=
    (MetricBundle.measurable_orderSize m hf).aestronglyMeasurable (μ := T.volume.restrict K)
  refine (eLpNorm_mono_enorm_ae (ae_restrict_of_forall_mem hK.measurableSet h4)).trans
    ((eLpNorm_add_le (q s1) (q s2) one_le_two).trans ?_)
  push_cast at t1 ⊢
  exact add_le_add t1 t2

end FurtherProofs.InstantonKnot.Perturbation

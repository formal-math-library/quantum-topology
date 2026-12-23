/-
Solutions on an end as solutions on a cylinder, with their energy.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.EndEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Slab

/-!
# The energy of solutions on pieces of an end

Where a perturbation is the term of the slices of an end, the solutions on the end are solutions on
the cylinder, and the energy between two times is that of the slices.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.volume_piece_singleton`: slices have no
  volume.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.ofReal_integral_sliceEnergy`: the energy.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_isSolutionOn_piece`: solutions on a
  piece of an end as solutions on the cylinder.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_isSolutionOn`: solutions on an end as
  solutions on the cylinder.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {W : F.Ends N ε} {k : κ} {A : M → FormSpace} {P : Perturbation F} {R r : ℝ}

/-- The slices of an end have no volume. -/
theorem volume_piece_singleton (W : F.Ends N ε) (k : κ) (c : ℝ) : T.volume (W.piece k {c}) = 0 := by
  have := J.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H' (N k).Slice
  have hτ := W.isEndSystem.contMDiff.continuous.measurable (measurableSet_singleton c)
  have he := (W.endAt k).isIdentification.toIsIdentification
  rw [piece, inter_comm, ← Measure.restrict_apply hτ, ← he.map_restrict,
    Measure.map_apply_of_aemeasurable he.aemeasurable hτ,
    Measure.restrict_apply' (W.endAt k).map.open_source.measurableSet]
  refine measure_mono_null (t := {ε k * c} ×ˢ univ) (fun p hp => ⟨?_, mem_univ _⟩) ?_
  · have h1 : W.time ((W.endAt k).map p) = ε k * p.1 := W.isEndSystem.apply_map k p hp.2
    rw [mem_singleton_iff, ← show W.time ((W.endAt k).map p) = c from hp.1, h1, ← mul_assoc,
      W.sign_mul_self, one_mul]
  · rw [MetricFrame.volume_cylinder, Measure.prod_prod, Real.volume_singleton, zero_mul]

/-- **The energy between two times** is that of the slices. -/
theorem ofReal_integral_sliceEnergy [BoundarylessManifold I M] (hA : F.IsConnection A)
    {D : ℝ × (N k).Slice → FormSpace} (hD : (N k).bundle.cylinder.IsConnection D) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hDA : ∀ p : ℝ × (N k).Slice, a < ε k * p.1 → D =ᶠ[𝓝 p] A ∘ (W.endAt k).map) :
    ENNReal.ofReal (∫ s in a..b, (N k).bundle.sliceEnergy D (ε k * s)) =
      ∫⁻ x in W.piece k (Ico a b), F.endDensity W.time A x ∂T.volume := by
  have h1 : |∫ t in (ε k * a)..(ε k * b), (N k).bundle.sliceEnergy D t| =
      ∫ s in a..b, (N k).bundle.sliceEnergy D (ε k * s) := by
    have h2 : 0 ≤ ∫ s in a..b, (N k).bundle.sliceEnergy D (ε k * s) :=
      intervalIntegral.integral_nonneg hab fun s _ => sliceEnergy_nonneg D _
    rw [← intervalIntegral.mul_integral_comp_mul_left, abs_mul, abs_of_nonneg h2]
    rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with h | h <;> simp [h]
  rw [← h1, W.ofReal_abs_integral_sliceEnergy hA hD ha hab hDA]
  refine setLIntegral_congr (eventuallyEq_set.2 ?_)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (W.volume_piece_singleton k a),
    measure_eq_zero_iff_ae_notMem.1 (W.volume_piece_singleton k b)] with x hxa hxb
  constructor
  · rintro ⟨⟨h2, h3⟩, hx⟩
    exact ⟨hx, h2.le, lt_of_le_of_ne h3 fun h => hxb ⟨hx, h⟩⟩
  · rintro ⟨hx, h2, h3⟩
    exact ⟨⟨lt_of_le_of_ne h2 fun h => hxa ⟨hx, h.symm⟩, h3.le⟩, hx⟩

/-- **Solutions on a piece of an end are solutions on the cylinder**, with the same energy. -/
theorem exists_isSolutionOn_piece [BoundarylessManifold I M]
    (hP : (W.toEnd k).IsSliceTermAfter P.toFun R) (hA : F.IsConnection A) (hR : 0 ≤ R)
    (hr : R < r) {Θ : Set ℝ} (hΘ : Θ ⊆ Ici r) (h0 : ∀ x ∈ W.piece k Θ, P.equation A x = 0) :
    ∃ D, (N k).term.IsSolutionOn {t | ε k * t ∈ Θ} D ∧
      (∀ p : ℝ × (N k).Slice, r ≤ ε k * p.1 → D =ᶠ[𝓝 p] A ∘ (W.endAt k).map) ∧
      ∀ a b, r ≤ a → a ≤ b → ENNReal.ofReal (∫ s in a..b, (N k).bundle.sliceEnergy D (ε k * s)) =
        ∫⁻ x in W.piece k (Ico a b), F.endDensity W.time A x ∂T.volume := by
  obtain ⟨D, hD, hDA⟩ : ∃ D, (N k).term.IsSolutionOn {t | ε k * t ∈ Θ} D ∧
      ∀ p : ℝ × (N k).Slice, r ≤ ε k * p.1 → D =ᶠ[𝓝 p] A ∘ (W.endAt k).map := by
    refine (W.toEnd k).exists_isSolutionOn hA (hR.trans_lt hr) (fun t ht => hΘ ht)
      fun t ht y i => ?_
    have h1 := h0 ((W.endAt k).map (t, y)) ((mem_piece_iff fun s hs =>
      (hR.trans_lt hr).trans_le (hΘ hs)).2 ⟨(t, y), ht, rfl⟩)
    rw [Perturbation.equation, Pi.add_apply] at h1
    exact congrArg (fun a : FormSpace => a i.succ)
      ((congrArg _ (hP A hA t y (hr.trans_le (hΘ ht))).symm).trans h1)
  exact ⟨D, hD, hDA, fun a b ha hab => ofReal_integral_sliceEnergy hA hD.isConnection
    ((hR.trans hr.le).trans ha) hab fun p hp => hDA p (ha.trans hp.le)⟩

/-- **Solutions on an end are solutions on the cylinder**, with the same energy. -/
theorem exists_isSolutionOn [BoundarylessManifold I M]
    (hP : (W.toEnd k).IsSliceTermAfter P.toFun R) (hA : F.IsSolution P.toFun A) (hR : 0 ≤ R)
    (hr : R < r) :
    ∃ D, (N k).term.IsSolutionOn {t | r ≤ ε k * t} D ∧
      (∀ p : ℝ × (N k).Slice, r ≤ ε k * p.1 → D =ᶠ[𝓝 p] A ∘ (W.endAt k).map) ∧
      ∀ a b, r ≤ a → a ≤ b → ENNReal.ofReal (∫ s in a..b, (N k).bundle.sliceEnergy D (ε k * s)) =
        ∫⁻ x in W.piece k (Ico a b), F.endDensity W.time A x ∂T.volume :=
  exists_isSolutionOn_piece hP hA.isConnection hR hr subset_rfl fun x _ =>
    congrFun (Perturbation.isSolution_iff.1 hA).2 x

end FurtherProofs.InstantonKnot.QuaternionBundle.Ends

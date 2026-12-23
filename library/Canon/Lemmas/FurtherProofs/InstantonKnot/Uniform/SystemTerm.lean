/-
Averages of functions of holonomies for tempered families of loops.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.SystemTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Uniform.BoxField

/-!
# Functions of the holonomies around tempered families of loops

The averages of the invariant functions of the holonomies around a tempered family of loops are
smooth slice terms with constants in the growth class, if the solid tori are covered by tempered
boxes whose number lies in the growth class.

## Main result

* `FurtherProofs.InstantonKnot.LoopSystem.IsTempered.exists_sliceTerm`.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory Metric

noncomputable section

namespace FurtherProofs.InstantonKnot.LoopSystem.IsTempered

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T} {Λ : Type*} {ι : Λ → Type} [∀ α, Fintype (ι α)]
  [∀ α, DecidableEq (ι α)] {D : Subalgebra ℝ≥0 (Λ → ℝ≥0)} {S : ∀ α, LoopSystem F (ι α)}
  {f : ∀ α, (ι α → ℍ[ℝ]) → ℝ} [T2Space N] [BoundarylessManifold I N] [SigmaCompactSpace N]

/-- **Averages of invariant functions of the holonomies** around a tempered family of loops.  Each
solid torus is covered by the boxes `b`, with the functions `χ` as a partition of the density and of
the cut-off in the time. -/
theorem exists_sliceTerm (h : IsTempered D S f) {ψ : Λ → Plane → ℝ}
    (hψ : ∀ α, ContDiff ℝ ∞ (ψ α)) (hψc : ∀ α, HasCompactSupport (ψ α))
    (hψS : ∀ α, tsupport (ψ α) ⊆ (S α).core) (hψD : ∃ C ∈ D, ∀ α, ∫ y, |ψ α y| ≤ C α)
    {κ : (Σ α, ι α) → Type} [∀ i, Fintype (κ i)]
    (hκ : (fun i => (Fintype.card (κ i) : ℝ≥0)) ∈ growthSigma D ι)
    {b : ∀ i : Σ i, κ i, Box T ((S i.1.1).loop i.1.2)} {χ : (Σ i, κ i) → ℝ × Plane → ℝ}
    (hb : IsTemperedBox (growthSigma (growthSigma D ι) κ) (S := fun i : Σ i, κ i => S i.1.1) b χ)
    (hχ : ∀ i p, ∑ j, χ ⟨i, j⟩ p =
      GaugeAnalysis.timeCut (S i.1).width (p.1 - 2 * Real.pi) * ψ i.1 p.2) :
    ∃ P : Λ → SliceTerm F, (∀ α, (P α).IsSmoothTerm ∧
      DependsOn (P α).majorant.toFun (S α).tori ∧
        ∀ A, (P α).function A = ∫ y, ψ α y * f α ((S α).holonomy A y)) ∧
      ∀ m, ∃ C ∈ D, ∀ α, (P α).IsBound m (C α) := by
  obtain ⟨P, hP, hPb⟩ := ((h.sigma ι).sigma κ).exists_sliceField (k := fun i => i.1.2) hb
  choose Q hQ hQb using fun α => SliceField.IsSmoothTerm.exists_sum_isBound
    (Finset.univ : Finset (Σ k, κ ⟨α, k⟩)) (P := fun i => P ⟨⟨α, i.1⟩, i.2⟩) (K := (S α).tori)
      fun i _ => ⟨(hP ⟨⟨α, i.1⟩, i.2⟩).1, (hP ⟨⟨α, i.1⟩, i.2⟩).2.1⟩
  obtain ⟨B, hBD, hB⟩ := h.exists_function_le 0
  obtain ⟨Cψ, hCψD, hCψ⟩ := hψD
  refine ⟨fun α => (S α).averageTerm (h.contDiff α) (h.apply_conj α) (hψ α) (hψc α) (hψS α)
    (B := B α) (fun x hx => norm_iteratedFDeriv_zero.symm.trans_le (hB α x hx)) (Q α)
      fun A a hA ha => ?_, fun α => ⟨SliceTerm.isSmoothTerm_ofField (hQ α).1.1, (hQ α).1.2,
        fun A => rfl⟩, fun m => ?_⟩
  · simp only [(hQ α).2, (hP _).2.2, Finset.sum_apply]
    refine ((S α).integral_inner_sum_spread (κ := fun k => κ ⟨α, k⟩)
      (b := fun i => b ⟨⟨α, i.1⟩, i.2⟩) (χ := fun i => χ ⟨⟨α, i.1⟩, i.2⟩) (h.contDiff α)
        (fun i => hb.contDiff _) (fun i => hb.hasCompactSupport _)
          (fun i => hb.tsupport_subset ⟨⟨α, i.1⟩, i.2⟩) (fun i p hp => hb.mem_Icc _ hp)
            (fun i p hp => hb.mem_core _ hp) hA ha).trans ?_
    simp only [hχ]
  · obtain ⟨C, ⟨C₁, ⟨C₂, hC₂, hC₁⟩, hC⟩, hCP⟩ := hPb m
    obtain ⟨C₃, hC₃, hC₃'⟩ := hκ
    refine ⟨(fun α => (Fintype.card (ι α) : ℝ≥0)) * C₃ * C₂ + Cψ * B, D.add_mem
      (D.mul_mem (D.mul_mem h.card_mem hC₃) hC₂) (D.mul_mem hCψD hBD), fun α => ?_⟩
    refine (SliceTerm.isBound_ofField (hQb α m (C₂ α) fun i _ =>
      (hCP _).mono ((hC _).trans (hC₁ _)))).mono (add_le_add (mul_le_mul_left ?_ _)
        (mul_le_mul_left (Real.toNNReal_le_iff_le_coe.2 (hCψ α)) _))
    rw [Finset.card_univ, Fintype.card_sigma, Nat.cast_sum]
    exact (Finset.sum_le_card_nsmul _ _ (C₃ α) fun k _ => hC₃' ⟨α, k⟩).trans_eq (nsmul_eq_mul _ _)

end FurtherProofs.InstantonKnot.LoopSystem.IsTempered

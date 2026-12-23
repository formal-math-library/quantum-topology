/-
Small slice terms on disjoint unions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Size
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.GradientBound
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SteepUnion

/-!
# Small slice terms on disjoint unions

If a closed framed three-manifold is the disjoint union of finitely many open parts, then a term
which restricts to small terms on the parts is small.

## Main results

* `FurtherProofs.PropertyP.SliceTerm.hasSize_union`: the size of the term.
* `FurtherProofs.PropertyP.SliceTerm.hasGradientBound_union`: the function and its gradient.
-/

open scoped Manifold ContDiff NNReal ENNReal Quaternion
open Set Manifold MeasureTheory Function

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]} {f : Fin 3 → (y : N) → TangentSpace J y}

/-- Connections restrict to parts. -/
theorem IsFrameEmbedding.isConnection_comp {K : Type*} [TopologicalSpace K] [ChartedSpace H K]
    [MulAction G K] {e : Fin 3 → (y : K) → TangentSpace J y} {φ : K → N}
    (h : IsFrameEmbedding J J G e f φ) {A : Fin 3 → N → ℍ[ℝ]} (hA : IsConnection J q A) :
    IsConnection J q fun i y => A i (φ y) := fun i =>
  ⟨(hA i).1.comp h.isLocalDiffeomorph.contMDiff, fun _ => (hA i).2.1 _, fun g y =>
    (congrArg _ (h.map_smul g y)).trans ((hA i).2.2 g _)⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold J ∞ N]
  [MeasurableSpace N] [BorelSpace N] {hf : IsLocalFrameOn J E ∞ f univ}
  {ι : Type*} [Fintype ι] {K : ι → Type*} [∀ l, TopologicalSpace (K l)] [∀ l, ChartedSpace H (K l)]
  [∀ l, IsManifold J ∞ (K l)] [∀ l, MulAction G (K l)] [∀ l, MeasurableSpace (K l)]
  [∀ l, BorelSpace (K l)] [∀ l, BoundarylessManifold J (K l)] [∀ l, CompactSpace (K l)]
  {e : ∀ l, Fin 3 → (y : K l) → TangentSpace J y} {he : ∀ l, IsLocalFrameOn J E ∞ (e l) univ}
  {φ : ∀ l, K l → N} (h : ∀ l, IsFrameEmbedding J J G (e l) f (φ l))
  (hb : Bijective fun p : Σ l, K l => φ p.1 p.2) {S : SliceTerm hf q} {P : ∀ l, SliceTerm (he l) q}
  (hS : ∀ l A i y, S.toFun A i (φ l y) = (P l).toFun (fun i y => A i (φ l y)) i y)
include h hb hS

/-- **The size of a term on a disjoint union.** -/
theorem SliceTerm.hasSize_union (hS' : ∀ l A a i y, S.deriv A a i (φ l y) =
    (P l).deriv (fun i y => A i (φ l y)) (fun i y => a i (φ l y)) i y) {c : ℝ≥0}
    (hP : ∀ l, (P l).HasSize c) : S.HasSize (Fintype.card ι * c) := by
  have hn : ∀ l : ι, c ≤ Fintype.card ι * c := fun l =>
    le_mul_of_one_le_left zero_le (by exact_mod_cast Fintype.card_pos_iff.2 ⟨l⟩)
  refine ⟨fun {A} z hA => ?_, fun {A a} hA ha => ?_, fun {A} hA => ?_⟩
  · obtain ⟨⟨l, y⟩, rfl⟩ := hb.2 z
    refine le_trans (le_of_eq ?_) (((hP l).formSize_le y ((h l).isConnection_comp hA)).trans
      (ENNReal.coe_le_coe.2 (hn l)))
    simp only [formSize, hS]
  · have h1 : ∀ u : N → ℝ≥0∞, eLpNorm u 2 (frameVolume f) ^ 2 =
        ∑ l, eLpNorm (fun y => u (φ l y)) 2 (frameVolume (e l)) ^ 2 := fun u => by
      have h2 := fun l => eLpNorm_nnreal_pow_eq_lintegral (f := fun y => u (φ l y))
        (μ := frameVolume (e l)) (p := 2) two_ne_zero
      have h3 := eLpNorm_nnreal_pow_eq_lintegral (f := u) (μ := frameVolume f) (p := 2) two_ne_zero
      simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_ofNat] at h2 h3
      simp only [h2, h3]
      exact lintegral_frameVolume_eq_sum h hb _
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
    rw [mul_pow, h1, h1, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [← mul_pow]
    refine pow_le_pow_left₀ zero_le (le_trans (le_of_eq ?_)
      (((hP l).eLpNorm_deriv_le ((h l).isConnection_comp hA) ((h l).isConnection_comp ha)).trans
        (mul_le_mul_left (ENNReal.coe_le_coe.2 (hn l)) _))) 2
    simp only [formSize, hS']
    rfl
  · rw [SliceTerm.function_union h hb hS hA]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun l _ =>
      (hP l).abs_function_le ((h l).isConnection_comp hA)).trans_eq ?_)
    simp

/-- **The function of a term on a disjoint union** and its gradient. -/
theorem SliceTerm.hasGradientBound_union {C : ℝ} (hP : ∀ l, (P l).HasGradientBound C) :
    S.HasGradientBound C := by
  refine ⟨fun hA => ?_, fun {A} hA => ?_⟩
  · rw [SliceTerm.function_union h hb hS hA]
    exact Finset.sum_nonneg fun l _ => (hP l).nonneg ((h l).isConnection_comp hA)
  · have h1 : Continuous fun z => ∑ i, ‖S.toFun A i z‖ ^ 2 := continuous_finsetSum _ fun i _ =>
      (SliceTerm.isConnection (P := S) hA i).1.continuous.norm.pow 2
    rw [SliceTerm.function_union h hb hS hA, Finset.mul_sum,
      integral_frameVolume_eq_sum (he := he) h hb h1]
    simp only [hS]
    exact Finset.sum_le_sum fun l _ => (hP l).integral_sq_le ((h l).isConnection_comp hA)

end FurtherProofs.PropertyP

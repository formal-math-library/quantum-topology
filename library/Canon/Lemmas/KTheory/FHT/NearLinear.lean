/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Interpolating between a map and its derivative

Where a map approximates an invertible linear map well, all the maps on the segment from it to an
affine map with this linear part do so.  So, over an open set, they form one open embedding of
the product with the space of parameters: an isotopy through open embeddings.

## Main results

* `KTheory.NearLinear.isOpenEmbedding_interpolate`: the isotopy.
* `KTheory.NearLinear.exists_approximatesLinearOn_ball`: a small ball for a strict derivative.
-/

open Metric Set Filter Topology
open scoped NNReal

namespace KTheory.NearLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : E → F} {L : E ≃L[ℝ] F} {s : Set E} {c : ℝ≥0}

/-- The maps between `f` and an affine map with linear part `L` approximate `L` as well as `f`
does. -/
theorem approximatesLinearOn_interpolate (hf : ApproximatesLinearOn f (L : E →L[ℝ] F) s c) (b : F)
    {r : ℝ} (hr : |r| ≤ 1) :
    ApproximatesLinearOn (fun x => b + L x + r • (f x - b - L x)) (L : E →L[ℝ] F) s c := by
  intro x hx y hy
  have h : b + L x + r • (f x - b - L x) - (b + L y + r • (f y - b - L y)) - L (x - y) =
      r • (f x - f y - L (x - y)) := by
    simp only [map_sub]
    module
  change ‖b + L x + r • (f x - b - L x) - (b + L y + r • (f y - b - L y)) - L (x - y)‖ ≤ _
  rw [h, norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) hr).trans (hf x hx y hy)

/-- **The maps between a map and its linear part form an isotopy through open embeddings.** -/
theorem isOpenEmbedding_interpolate [CompleteSpace E] {T : Type*} [TopologicalSpace T]
    (hs : IsOpen s) (hf : ApproximatesLinearOn f (L : E →L[ℝ] F) s c)
    (hc : c < ‖(L.symm : F →L[ℝ] E)‖₊⁻¹) (b : F) {θ : T → ℝ} (hθ : Continuous θ)
    (hθ₁ : ∀ t, |θ t| ≤ 1) :
    IsOpenEmbedding fun q : s × T =>
      (b + L q.1 + θ q.2 • (f q.1 - b - L q.1), q.2) := by
  set g := fun t x => b + L x + θ t • (f x - b - L x) with hg
  have ha : ∀ t, ApproximatesLinearOn (g t) (L : E →L[ℝ] F) s c := fun t =>
    approximatesLinearOn_interpolate hf b (hθ₁ t)
  have hfc : Continuous fun x : s => f x := hf.continuousOn.domRestrict
  have hcont : Continuous fun q : s × T => (g q.2 q.1, q.2) := by
    refine Continuous.prodMk ?_ continuous_snd
    have hL : Continuous fun q : s × T => L q.1 :=
      L.continuous.comp (continuous_subtype_val.comp continuous_fst)
    exact (continuous_const.add hL).add ((hθ.comp continuous_snd).smul
      (((hfc.comp continuous_fst).sub continuous_const).sub hL))
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap hcont ?_ ?_
  · rintro ⟨x, t⟩ ⟨y, t'⟩ h
    obtain ⟨h₁, h₂⟩ : g t x = g t' y ∧ t = t' := by simpa using h
    subst h₂
    exact Prod.ext (Subtype.ext ((ha t).injOn (Or.inr hc) x.2 y.2 h₁)) rfl
  refine IsOpenMap.of_nhds_le fun q => ?_
  obtain ⟨x, t⟩ := q
  intro W hW
  obtain ⟨V, hV, T', hT', hVT⟩ := mem_nhds_prod_iff.1 (Filter.mem_map.1 hW)
  rw [nhds_subtype_eq_comap] at hV
  obtain ⟨V', hV', hV'V⟩ := hV
  obtain ⟨ε, hε, hεV⟩ := nhds_basis_closedBall.mem_iff.1
    (inter_mem hV' (hs.mem_nhds x.2) : V' ∩ s ∈ 𝓝 (x : E))
  set κ : ℝ := ((‖(L.symm : F →L[ℝ] E)‖₊⁻¹ : ℝ≥0) - c) * ε with hκ
  have hκ0 : 0 < κ := mul_pos (sub_pos.2 (NNReal.coe_lt_coe.2 hc)) hε
  have hgt : Continuous fun t' => g t' x :=
    continuous_const.add (hθ.smul continuous_const)
  have hU : {p : F × T | dist p.1 (g p.2 x) < κ} ∩ Prod.snd ⁻¹' T' ∈ 𝓝 (g t x, t) :=
    inter_mem ((isOpen_lt (continuous_fst.dist (hgt.comp continuous_snd))
      continuous_const).mem_nhds
      (by simpa using hκ0)) (continuous_snd.continuousAt.preimage_mem_nhds hT')
  refine Filter.mem_of_superset hU ?_
  rintro ⟨y, t'⟩ ⟨hy, ht'⟩
  have hsurj := (ha t').surjOn_closedBall_of_nonlinearRightInverse L.toNonlinearRightInverse hε.le
    (fun z hz => (hεV hz).2)
  have hy' : y ∈ closedBall (g t' x) κ := mem_closedBall.2 (le_of_lt hy)
  obtain ⟨z, hz, hzy⟩ := hsurj (by
    simpa [hκ, ContinuousLinearEquiv.toNonlinearRightInverse] using hy')
  have hzs := hεV hz
  have := hVT (Set.mk_mem_prod (hV'V (show (⟨z, hzs.2⟩ : s).1 ∈ V' from hzs.1)) ht')
  simpa [show b + L z + θ t' • (f z - b - L z) = y from hzy] using this

/-- A strict derivative that is invertible gives a ball on which the map approximates it as well
as needed. -/
theorem exists_approximatesLinearOn_ball [Nontrivial E] {a : E}
    (hf : HasStrictFDerivAt f (L : E →L[ℝ] F) a) :
    ∃ ε > 0, ∃ c : ℝ≥0, c < ‖(L.symm : F →L[ℝ] E)‖₊⁻¹ ∧
      ApproximatesLinearOn f (L : E →L[ℝ] F) (ball a ε) c := by
  have hN : 0 < ‖(L.symm : F →L[ℝ] E)‖₊⁻¹ := inv_pos.2 L.nnnorm_symm_pos
  obtain ⟨s, hs, hfs⟩ := hf.approximates_deriv_on_nhds (Or.inr (half_pos hN))
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 hs
  exact ⟨ε, hε, _, NNReal.half_lt_self hN.ne', hfs.mono_set hεs⟩

end KTheory.NearLinear

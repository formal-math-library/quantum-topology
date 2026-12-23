/-
The energy of solutions on manifolds with a product end or a neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Basic
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.CylinderEnergy
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductForm
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductVolume

/-!
# The energy on product parts and product ends

On a part of a framed four-manifold which is a product let the perturbation be the gradient of a
bounded function of the connections on the slices, multiplied by a function of the time which grows.
Then the charge of a solution bounds the square of the mixed part of its curvature, up to twice the
bound of the function.

## Main results

* `FurtherProofs.PropertyP.IsProductPart.integral_mixed_le`: the bound on a neck.
* `FurtherProofs.PropertyP.IsProductEnd.setIntegral_mixed_le`: the bound on a product end.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type*} [Group G] [MulAction G M] [MulAction G N] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 3 → (y : N) → TangentSpace J y} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M} {O : Set ℝ}
  {A : Fin 4 → M → ℍ[ℝ]}

/-- A connection on a product part is one on the cylinder. -/
theorem IsProductPart.isConnectionOver (h : IsProductPart G f e O τ R j)
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (ht' : IsTwist f q)
    (hA : IsConnection I q A) : IsConnectionOver J q O (productForm R j A) where
  contMDiffAt i p hp := h.contMDiffAt_productForm hp (fun k => (hA k).1) i
  re_eq_zero i p _ := Finset.sum_induction _ (fun z : ℍ[ℝ] => z.re = 0)
    (fun a b ha hb => by simp [ha, hb]) rfl fun k _ => by simp [(hA k).2.1]
  smul i g t y hs := h.productForm_smul he ht ht' hA i g hs y

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N]
  [BorelSpace N] [IsManifold J ∞ N] [BoundarylessManifold J N] [CompactSpace N]
  {hf : IsLocalFrameOn J E' ∞ f univ} {he : IsLocalFrameOn I E ∞ e univ} (S : SliceTerm hf q)
  {ρ : ℝ → ℝ} {β : ℝ}

/-- **The energy on a neck.**  The function of the slice term is bounded by `β`. -/
theorem IsProductPart.integral_mixed_le [T2Space N] (h : IsProductPart G f e O τ R j)
    (hO : IsOpen O) (ht : IsTwist e q) (ht' : IsTwist f q) (hτ : Measurable τ)
    (hρ : ContDiff ℝ 1 ρ) (hρm : Monotone ρ) (hβ : ∀ A, IsConnection J q A → |S.function A| ≤ β)
    (hA : IsConnection I q A) {a b : ℝ} (hab : a ≤ b) (habO : Icc a b ⊆ O) (hρa : 0 ≤ ρ a)
    (hA0 : ∀ t ∈ Icc a b, ∀ i y,
      ∑ k, selfDualTurn (R y) i k • selfDualCurvature he A k (j (t, y)) +
        ρ t • S.toFun (fun i y => productForm R j A i.succ (t, y)) i y = 0) :
    ∫ t in a..b, ∫ y, ∑ i : Fin 3, ‖curvature (isLocalFrameOn_cylinderFrame hf)
        (productForm R j A) 0 i.succ (t, y)‖ ^ 2 ∂frameVolume f ≤
      (∫ x in τ ⁻¹' Ioc a b, chargeDensity he A x ∂frameVolume e) + 2 * β * ρ b := by
  have := isLocallyFiniteMeasure_frameVolume hf
  have hB := h.isConnectionOver he ht ht' hA
  have hd (k x) : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (A k) x := (hA k).1.mdifferentiable (by simp) _
  refine (hB.integral_mixed_le S hO hab habO hρ (fun t hs i y => ?_) hρm hρa hβ).trans_eq ?_
  · have h1 := h.selfDualCurvature_productForm (p := (t, y)) hf he (habO hs) (fun k => hd k _) i
    have h2 := hA0 t hs i y
    rw [← h1] at h2
    exact h2
  · have hj (p : ℝ × N) (hp : p.1 ∈ Icc a b) : ContinuousAt (fun p => chargeDensity he A (j p)) p :=
      hA.continuous_chargeDensity.continuousAt.comp (h.contMDiffAt (habO hp)).continuousAt
    obtain ⟨hm, h1⟩ := h.map_prod_restrict hf he measurableSet_Ioc
      (Ioc_subset_Icc_self.trans habO) hτ
    rw [← h1, integral_map hm hA.continuous_chargeDensity.aestronglyMeasurable,
      integral_prod _ (integrable_restrict_prod hf hj), intervalIntegral.integral_of_le hab]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun t hs => integral_congr_ae (.of_forall ?_)
    exact fun y => h.chargeDensity_productForm (p := (t, y)) hf he (habO (Ioc_subset_Icc_self hs))
      fun k => hd k _

namespace IsProductEnd

variable (h : IsProductEnd G f e τ R j)
include h

/-- The square of the mixed part of the curvature is integrable on the end. -/
theorem integrable_mixed (hf : IsLocalFrameOn J E' ∞ f univ) (ht : IsTwist e q) (ht' : IsTwist f q)
    (hτ : Measurable τ) (hA : IsConnection I q A)
    (hi : Integrable (energyDensity he A) (frameVolume e)) :
    Integrable (fun p => ∑ i : Fin 3,
      ‖curvature (isLocalFrameOn_cylinderFrame hf) (productForm R j A) 0 i.succ p‖ ^ 2)
        ((volume.restrict (Ioi 0)).prod (frameVolume f)) := by
  have := isLocallyFiniteMeasure_frameVolume hf
  have h1 := (h.setIntegral_eq hf he measurableSet_Ioi Subset.rfl hτ hi.integrableOn).1
  have h2 : (volume.restrict (Ioi (0 : ℝ))).prod (frameVolume f) =
      (volume.prod (frameVolume f)).restrict (Ioi 0 ×ˢ univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hm : MeasurableSet (Ioi (0 : ℝ) ×ˢ (univ : Set N)) := measurableSet_Ioi.prod .univ
  rw [h2] at h1 ⊢
  refine h1.mono' (ContinuousOn.aestronglyMeasurable (fun p hp => ?_) hm)
    ((ae_restrict_iff' hm).2 (.of_forall fun p hp => ?_))
  · exact (tendsto_finsetSum _ fun i _ => ((h.isProductPart.isConnectionOver he ht ht'
      hA).continuousAt_curvature hf isOpen_Ioi hp.1 0 _).norm.pow 2).mono_left nhdsWithin_le_nhds
  · rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity),
      ← h.energyDensity_productForm hf he hp.1 fun k => (hA k).1.mdifferentiable (by simp) _]
    exact Finset.sum_le_sum fun _ _ => le_add_of_nonneg_right (by positivity)

/-- **The energy on a product end.**  The function of the slice term is bounded by `β`. -/
theorem setIntegral_mixed_le [T2Space N] (ht : IsTwist e q) (ht' : IsTwist f q) (hτ : Measurable τ)
    {P : Perturbation (I := I) e q} (hP : P.IsEndTerm S τ R j ρ) (hρ : ContDiff ℝ 1 ρ)
    (hρm : Monotone ρ) (hρ01 : ∀ t, ρ t ∈ Icc 0 1)
    (hβ : ∀ A, IsConnection J q A → |S.function A| ≤ β) (hA : IsConnection I q A)
    (hi : Integrable (energyDensity he A) (frameVolume e))
    (hA0 : ∀ i x, 0 < τ x → selfDualCurvature he A i x + P.toFun A i x = 0) :
    ∫ t in Ioi 0, ∫ y, ∑ i : Fin 3, ‖curvature (isLocalFrameOn_cylinderFrame hf)
        (productForm R j A) 0 i.succ (t, y)‖ ^ 2 ∂frameVolume f ≤
      (∫ x in {x | 0 < τ x}, chargeDensity he A x ∂frameVolume e) + 2 * β := by
  have := isLocallyFiniteMeasure_frameVolume hf
  have h1 := (h.integrable_mixed hf ht ht' hτ hA hi).integral_prod_left
  have hc : Integrable (chargeDensity he A) (frameVolume e) :=
    hi.mono' hA.continuous_chargeDensity.aestronglyMeasurable
      (.of_forall fun x => abs_chargeDensity_le he A x)
  have hβ0 : 0 ≤ β := (abs_nonneg _).trans (hβ _ ((h.isConnectionPath he ht ht' hA
    (φ := fun _ => 1) contDiff_const fun _ => one_pos).isConnection 0))
  have h4 : Monotone fun n : ℕ => Ioc ((n + 1 : ℝ)⁻¹) (n + 1 : ℝ) := fun m n hmn =>
    Ioc_subset_Ioc (by gcongr) (by gcongr)
  have h5 : ⋃ n : ℕ, Ioc ((n + 1 : ℝ)⁻¹) (n + 1 : ℝ) = Ioi 0 := by
    refine Subset.antisymm (iUnion_subset fun n t ht => ?_) fun t ht => ?_
    · exact lt_trans (by positivity) ht.1
    obtain ⟨n, hn⟩ := exists_nat_gt (max t t⁻¹)
    refine mem_iUnion.2 ⟨n, inv_lt_of_inv_lt₀ ht ?_, ?_⟩
    · linarith [le_max_right t t⁻¹]
    · linarith [le_max_left t t⁻¹]
  have hn (n : ℕ) : (n + 1 : ℝ)⁻¹ ≤ n + 1 :=
    (inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])).trans
      (by linarith [n.cast_nonneg (α := ℝ)])
  have h6 := tendsto_setIntegral_of_monotone (μ := volume) (fun _ => measurableSet_Ioc) h4
    (by rwa [h5])
  have h7 := tendsto_setIntegral_of_monotone (fun n => hτ measurableSet_Ioc)
    (fun m n hmn => preimage_mono (h4 hmn)) hc.integrableOn
  rw [h5] at h6
  rw [← preimage_iUnion, h5] at h7
  refine le_of_tendsto_of_tendsto' h6 (h7.add_const _) fun n => ?_
  have h8 : Icc (n + 1 : ℝ)⁻¹ (n + 1) ⊆ Ioi 0 := fun t ht => lt_of_lt_of_le (by positivity) ht.1
  have h9 := h.isProductPart.integral_mixed_le (he := he) S isOpen_Ioi ht ht' hτ hρ hρm hβ hA (hn n)
    h8 (hρ01 _).1 fun t hs i y => by
      have h10 (k) := hA0 k (j (t, y)) ((h8 hs).trans_eq (h.height (t, y) (h8 hs)).symm)
      have h11 := hP.toFun_eq i y hA (h8 hs)
      refine (congrArg (_ + ·) h11).symm.trans ?_
      simp only [← Finset.sum_add_distrib, ← smul_add, h10, smul_zero, Finset.sum_const_zero]
  rw [intervalIntegral.integral_of_le (hn n)] at h9
  exact h9.trans (add_le_add_right (mul_le_of_le_one_right (by positivity) (hρ01 _).2) _)

end IsProductEnd

end FurtherProofs.PropertyP

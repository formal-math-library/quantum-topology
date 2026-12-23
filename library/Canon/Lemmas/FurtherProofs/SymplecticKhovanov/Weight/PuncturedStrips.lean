/-
Solutions on the strip without a point, where they converge, are discs.
-/
import Canon.Lemmas.FloerAnalysis.REG.Removal.Extension
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ExtendedShear
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ExtendedSigns

/-!
# Strips without a point

A solution of Floer's equation on the strip without an inner point may converge there in a larger
manifold.  Then it is a disc in the larger manifold.

## Main results

* `SeidelSmith.IsStraightPair.exists_isDiscBetween`: continuous extensions are discs.
* `Manifold.IsChartExtension.isStripSolution`: solutions on a manifold are solutions on an
  extension.
-/

open Set Filter Function HeegaardFloer FloerAnalysis Metric
open FloerAnalysis.GLUB (stripBot stripTop)
open FloerAnalysis.Orientation (IsTamedPath)
open Manifold.IsChartExtension (restrictPath)
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {v : ℝ × ℝ → X} {z₀ : ℝ × ℝ} {q x y : X}

/-- **Continuous extensions are discs.**  A solution on the strip without an inner point that is
continuous there and converges at the ends to common points is a disc. -/
theorem IsStraightPair.exists_isDiscBetween (hT : IsStraightPair (d := d) Tα Tβ)
    (hJ : IsTamedPath Tα Tβ J) (hz₀ : z₀ ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (hv : IsStripSolution Tβ Tα (fun z => J z.1) (univ \ {z₀}) v) (hq : Tendsto v (𝓝[≠] z₀) (𝓝 q))
    (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) (hbot : Tendsto v stripBot (𝓝 x))
    (htop : Tendsto v stripTop (𝓝 y)) : ∃ u, IsDiscBetween Tα Tβ J x y u ∧
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ, stripForm u z = update v z₀ q z := by
  have hfam : IsStructureFamily Tβ Tα (pathFamily fun _ : ℕ => J) :=
    hT.isStructureFamily (fun _ => hJ) hJ tendsto_const_nhds
  have hev : ∀ w, w ≠ z₀ → update v z₀ q =ᶠ[𝓝 w] v := fun w hw => by
    filter_upwards [isOpen_ne.mem_nhds hw] with p hp
    exact update_of_ne hp _ _
  have hval : update v z₀ q z₀ = q := update_self _ _ _
  obtain ⟨hat, heq⟩ := hv.contDiffAt_update_interior (i := (0 : ℕ)) hfam isOpen_univ (mem_univ _)
    hz₀ (hq.mono_left (nhdsWithin_mono _ fun p hp => hp.2)) (IsManifold.chart_mem_maximalAtlas q)
    (mem_chart_source (Fin d → ℂ) q)
  have hc : ContinuousAt (update v z₀ q) z₀ := continuousAt_update_same.2 hq
  have hsm : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (update v z₀ q) z₀ := by
    refine ContMDiffAt.congr_of_eventuallyEq (f := (chartAt (Fin d → ℂ) q).symm ∘
      (chartAt (Fin d → ℂ) q ∘ update v z₀ q)) (ContMDiffAt.comp z₀ ?_ hat.contMDiffAt) ?_
    · refine (contMDiffOn_chart_symm (x := q)).contMDiffAt
        ((chartAt (Fin d → ℂ) q).open_target.mem_nhds ?_)
      rw [comp_apply, hval]
      exact mem_chart_target _ q
    · filter_upwards [hc.preimage_mem_nhds ((chartAt (Fin d → ℂ) q).open_source.mem_nhds
        (hval.symm ▸ mem_chart_source _ q))] with w hw
      exact ((chartAt (Fin d → ℂ) q).left_inv hw).symm
  have hmd : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ)
      𝓘(ℝ, Fin d → ℂ) ∞ (update v z₀ q) (Icc (0 : ℝ) 1 ×ˢ univ) z := fun z hz => by
    obtain rfl | hne := eq_or_ne z z₀
    · exact hsm.contMDiffWithinAt
    · refine ((hv.contMDiffOn z ⟨⟨mem_univ _, hne⟩, hz⟩).mono_of_mem_nhdsWithin ?_
        ).congr_of_eventuallyEq (nhdsWithin_le_nhds (hev z hne)) (update_of_ne hne _ _)
      exact inter_mem (mem_nhdsWithin_of_mem_nhds (hv.isOpen.mem_nhds ⟨mem_univ _, hne⟩))
        self_mem_nhdsWithin
  have hedge : ∀ s t : ℝ, s = 0 ∨ s = 1 → ((s, t) : ℝ × ℝ) ≠ z₀ := by
    rintro s t hs rfl
    obtain ⟨⟨h0, h1⟩, -⟩ := hz₀
    rcases hs with rfl | rfl
    · exact lt_irrefl _ h0
    · exact lt_irrefl _ h1
  have hbot' : Tendsto (update v z₀ q) stripBot (𝓝 x) := hbot.congr' <| by
    filter_upwards [mem_inf_of_left (preimage_mem_comap (Iio_mem_atBot z₀.2))] with z hz
    exact (update_of_ne (fun h : z = z₀ => lt_irrefl z₀.2 (by simp [h] at hz)) _ _).symm
  have htop' : Tendsto (update v z₀ q) stripTop (𝓝 y) := htop.congr' <| by
    filter_upwards [mem_inf_of_left (preimage_mem_comap (Ioi_mem_atTop z₀.2))] with z hz
    exact (update_of_ne (fun h : z = z₀ => lt_irrefl z₀.2 (by simp [h] at hz)) _ _).symm
  obtain ⟨u, hu, huv⟩ := GLUB.exists_whitneyDisk_of_strip
    (fun z hz => (hmd z hz).continuousWithinAt) hbot' htop' (fun t => by
      rw [update_of_ne (hedge _ _ (Or.inl rfl))]
      exact hv.edge_zero t ⟨mem_univ _, hedge _ _ (Or.inl rfl)⟩) (fun t => by
      rw [update_of_ne (hedge _ _ (Or.inr rfl))]
      exact hv.edge_one t ⟨mem_univ _, hedge _ _ (Or.inr rfl)⟩) hx hy
  refine ⟨u, ⟨hx, hy, hu, isHolomorphicDisk_of_strip hJ.1.1 huv
    (fun z hz => (hmd z (prod_mono Ioo_subset_Icc_self subset_rfl hz)).mono
      (prod_mono Ioo_subset_Icc_self subset_rfl)) fun z hz => ?_⟩, huv⟩
  obtain rfl | hne := eq_or_ne z z₀
  · refine equation_of_fderiv_comp (J := fun z => J z.1) (IsManifold.chart_mem_maximalAtlas q)
      (hsm.mdifferentiableAt (by simp)) (by rw [hval]; exact mem_chart_source _ q) ?_
    rw [hval]
    exact heq
  · have h := hv.equation z ⟨⟨mem_univ _, hne⟩, hz⟩
    rw [(hev z hne).mfderiv_eq, update_of_ne hne]
    exact h

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace (Fin d → ℂ) Z]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] {j : Z → X}

/-- Solutions on a manifold are solutions on an extension. -/
theorem _root_.Manifold.IsChartExtension.isStripSolution
    (hj : Manifold.IsChartExtension (Fin d → ℂ) j) {T₀ T₁ : Set Z} {D : Set (ℝ × ℝ)} {w : ℝ × ℝ → Z}
    (hw : IsStripSolution T₀ T₁ (fun z => restrictPath j J z.1) D w) :
    IsStripSolution (j '' T₀) (j '' T₁) (fun z => J z.1) D (j ∘ w) where
  isOpen := hw.isOpen
  contMDiffOn := (hj.isLocalDiffeomorph ∞).contMDiff.comp_contMDiffOn hw.contMDiffOn
  equation z hz := by
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) w z :=
      ((hw.contMDiffOn z ⟨hz.1, Ioo_subset_Icc_self hz.2.1, hz.2.2⟩).contMDiffAt (inter_mem
        (hw.isOpen.mem_nhds hz.1) (Icc_prod_univ_mem_nhds hz.2))).mdifferentiableAt (by simp)
    have h2 := ((hj.hasMFDerivAt (I := 𝓘(ℝ, Fin d → ℂ)) (w z)).comp z h1.hasMFDerivAt).mfderiv
    rw [h2]
    exact hw.equation z hz
  edge_zero t ht := mem_image_of_mem j (hw.edge_zero t ht)
  edge_one t ht := mem_image_of_mem j (hw.edge_one t ht)

end SeidelSmith

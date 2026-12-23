/-
Uniform bounds for the structures of a bordered diagram.
-/
import Canon.Lemmas.FloerTheory.BorderedNice.Regularity.StructureBound

/-!
# Bounds for structures

The tangent spaces of a Riemann surface have norms up to positive factors, so the norm of a real
linear map of one of them to itself does not depend on coordinates.  For a path of structures these
norms are bounded and the structures are Lipschitz in the path.

## Main results

* `FurtherProofs.BorderedCells.exists_structure_bounds`: the bounds of a path.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.PathCoefficients BorderedFloer BorderedFloer.Strips
  FloerAnalysis

noncomputable section

namespace FurtherProofs.BorderedCells

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {V : Set H.Surface}

/-- The derivative of a holomorphic chart is the multiplication by a number other than zero. -/
theorem exists_mfderiv_chart_eq (x₀ : H.Surface) {q : H.Surface}
    (hq : q ∈ (extChartAt 𝓘(ℝ, ℂ) x₀).source) : ∃ c : ℂ, c ≠ 0 ∧
      ∀ v : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x₀) q v : ℂ) = c * v := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  have : IsManifold 𝓘(ℝ, ℂ) 1 H.Surface := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x₀) q
  have hL : ∀ w : ℂ, L (Complex.I * w) = Complex.I * L w := fun w =>
    Scaling.mfderiv_chart_smul_I (by rwa [← extChartAt_source 𝓘(ℝ, ℂ)]) w
  refine ⟨L 1, fun h => ?_, fun v => ?_⟩
  · obtain ⟨L', hL'⟩ := isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, ℂ)) hq
    have h' : L' (1 : ℂ) = L' 0 := by
      rw [map_zero]
      exact (DFunLike.congr_fun hL' (1 : ℂ)).trans h
    exact one_ne_zero (α := ℂ) (L'.injective h')
  · rw [mul_comm]
    exact FloerTheory.BorderedNice.eq_mul_of_map_I_mul hL v

/-- **A family in a holomorphic chart**: it is conjugate to its coefficients by the multiplication
by one number. -/
theorem exists_apply_eq_coefficients (x₀ : H.Surface) {q : H.Surface}
    (hq : q ∈ (extChartAt 𝓘(ℝ, ℂ) x₀).source) : ∃ c : ℂ, c ≠ 0 ∧
      (∀ v : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x₀) q v : ℂ) = c * v) ∧
      ∀ (J : H.StructureFamily) (s : ℝ) (v : ℂ), (show ℂ from J s q v) =
        c⁻¹ * coefficients J x₀ (s, extChartAt 𝓘(ℝ, ℂ) x₀ q) (c * v) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  obtain ⟨c, hc, hcv⟩ := exists_mfderiv_chart_eq x₀ hq
  refine ⟨c, hc, hcv, fun J s v => ?_⟩
  have h := MapChart.coefficients_apply_mfderiv J x₀ s hq v
  rw [eq_inv_mul_iff_mul_eq₀ hc]
  have h1 := hcv (J s q v)
  have h2 := hcv v
  exact h1.symm.trans (h.trans (congrArg _ h2))

/-- A bound of the coefficients bounds the family. -/
theorem norm_apply_sub_le {x₀ q : H.Surface} (hq : q ∈ (extChartAt 𝓘(ℝ, ℂ) x₀).source)
    (J K : H.StructureFamily) (r s : ℝ) {B : ℝ}
    (hB : ‖coefficients J x₀ (r, extChartAt 𝓘(ℝ, ℂ) x₀ q) -
      coefficients K x₀ (s, extChartAt 𝓘(ℝ, ℂ) x₀ q)‖ ≤ B) (v : ℂ) :
    ‖(show ℂ from J r q v) - (show ℂ from K s q v)‖ ≤ B * ‖v‖ := by
  obtain ⟨c, hc, -, h⟩ := exists_apply_eq_coefficients x₀ hq
  rw [h, h, ← mul_sub, ← sub_apply, norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 hc)]
  refine ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hB
    (norm_nonneg _))).trans_eq ?_
  rw [norm_mul]
  ring

/-- **The bounds of a path of structures.** -/
theorem exists_structure_bounds {J : H.StructureFamily}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) :
    ∃ M L : ℝ, 1 ≤ M ∧ 0 ≤ L ∧ ∀ r ∈ Icc (0 : ℝ) 1, ∀ (a : H.Surface) (v : ℂ),
      ‖(show ℂ from J r a v)‖ ≤ M * ‖v‖ ∧ ∀ s ∈ Icc (0 : ℝ) 1,
        ‖(show ℂ from J r a v) - (show ℂ from J s a v)‖ ≤ L * |r - s| * ‖v‖ := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  have hun := isCompact_univ (X := H.Surface)
  suffices h : ∃ M L : ℝ, 1 ≤ M ∧ 0 ≤ L ∧ ∀ a ∈ (univ : Set H.Surface), ∀ r ∈ Icc (0 : ℝ) 1,
      ∀ v : ℂ, ‖(show ℂ from J r a v)‖ ≤ M * ‖v‖ ∧ ∀ s ∈ Icc (0 : ℝ) 1,
        ‖(show ℂ from J r a v) - (show ℂ from J s a v)‖ ≤ L * |r - s| * ‖v‖ by
    obtain ⟨M, L, hM, hL, h⟩ := h
    exact ⟨M, L, hM, hL, fun r hr a v => h a (mem_univ a) r hr v⟩
  refine hun.induction_on (p := fun S => ∃ M L : ℝ, 1 ≤ M ∧ 0 ≤ L ∧ ∀ a ∈ S, ∀ r ∈ Icc (0 : ℝ) 1,
      ∀ v : ℂ, ‖(show ℂ from J r a v)‖ ≤ M * ‖v‖ ∧ ∀ s ∈ Icc (0 : ℝ) 1,
        ‖(show ℂ from J r a v) - (show ℂ from J s a v)‖ ≤ L * |r - s| * ‖v‖)
    ⟨1, 0, le_rfl, le_rfl, by simp⟩
    (fun S T hST ⟨M, L, hM, hL, h⟩ => ⟨M, L, hM, hL, fun a ha => h a (hST ha)⟩)
    (fun S T ⟨M, L, hM, hL, h⟩ ⟨M', L', hM', hL', h'⟩ => ⟨max M M', max L L',
      hM.trans (le_max_left _ _), hL.trans (le_max_left _ _), fun a ha r hr v => ?_⟩)
    fun x₀ _ => ?_
  · rcases ha with ha | ha
    · obtain ⟨h1, h2⟩ := h a ha r hr v
      refine ⟨h1.trans (by gcongr; exact le_max_left _ _), fun s hs => (h2 s hs).trans ?_⟩
      gcongr
      exact le_max_left _ _
    · obtain ⟨h1, h2⟩ := h' a ha r hr v
      refine ⟨h1.trans (by gcongr; exact le_max_right _ _), fun s hs => (h2 s hs).trans ?_⟩
      gcongr
      exact le_max_right _ _
  set e := extChartAt 𝓘(ℝ, ℂ) x₀
  obtain ⟨ρ, hρ, hρe⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target (I := 𝓘(ℝ, ℂ)) x₀) _
    (mem_extChartAt_target x₀)
  set D := Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (e x₀) (ρ / 2)
  have hDe : D ⊆ Icc (0 : ℝ) 1 ×ˢ e.target :=
    prod_mono_right ((Metric.closedBall_subset_ball (half_lt_self hρ)).trans hρe)
  have hDc : IsCompact D := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hc := (contDiffOn_coefficients hJ.1.2 x₀).mono hDe
  obtain ⟨M, hM⟩ := hDc.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨L, hL⟩ := ((hc.of_le (by exact_mod_cast le_top)).locallyLipschitzOn
    ((convex_Icc _ _).prod (convex_closedBall _ _))).exists_lipschitzOnWith_of_compact hDc
  refine ⟨e.source ∩ e ⁻¹' Metric.closedBall (e x₀) (ρ / 2), ?_, max M 1, L, le_max_right _ _,
    L.2, fun a ha r hr v => ⟨?_, fun s hs => ?_⟩⟩
  · rw [nhdsWithin_univ]
    exact inter_mem (extChartAt_source_mem_nhds x₀) ((continuousAt_extChartAt x₀).preimage_mem_nhds
      (Metric.closedBall_mem_nhds _ (half_pos hρ)))
  · obtain ⟨c, hc0, -, h⟩ := exists_apply_eq_coefficients x₀ ha.1
    rw [h, norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 hc0)]
    refine ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      ((hM (r, e a) ⟨hr, ha.2⟩).trans (le_max_left M 1)) (norm_nonneg _))).trans_eq ?_
    rw [norm_mul]
    ring
  · refine norm_apply_sub_le ha.1 J J r s ?_ v
    refine (lipschitzOnWith_iff_norm_sub_le.1 hL (x := (r, e a)) (y := (s, e a)) ⟨hr, ha.2⟩
      ⟨hs, ha.2⟩).trans_eq ?_
    simp [Prod.norm_def]

end FurtherProofs.BorderedCells

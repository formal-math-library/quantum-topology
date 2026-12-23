/-
The invariance of the star of Seifert blocks under the circle action.
-/
import Canon.Lemmas.Gauge.SeifertFlow.ContactFibre
import Canon.Lemmas.Gauge.SeifertFlow.OperatorFormula.LineInvariant

/-!
# The star of Seifert blocks is invariant

In the chart of Seifert blocks the metric with fibres of length `2π` and the orientation do not
depend on the angle, so the Lie derivative along the generator commutes with the Hodge star at the
points of the chart; these are dense, so it does everywhere.

## Main results

* `Manifold3.SeifertBlocks.isStarInvariant_fibreData`: the invariance, for every coefficient form.
* `Manifold3.SeifertBlocks.isStretched_contactMetric`: the metrics with fibres of length `2π ε` are
  stretched.
-/

open Set Function Filter Topology Bundle Manifold Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.SeifertBlocks

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b) (hβ : ∀ i, 0 < β i)
  {W : Type*} [NormedAddCommGroup W]

include hβ in
/-- A smooth form which vanishes on the chart is zero. -/
theorem eq_zero_of_forall_chart [NormedSpace ℝ W] {k : ℕ}
    {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] W} (hη : Manifold.IsSmoothForm (𝓡 3) η)
    (h : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) → η (B.chart p) = 0) : η = 0 := by
  refine funext (B.forall_blocks hβ h fun i t => ?_)
  refine ContinuousAlternatingMap.ext fun w => ?_
  have hb := ((B.isLocalDiffeomorph_torus i (t, 0)).mfderivToContinuousLinearEquiv
    (by simp)).surjective
  obtain ⟨v, hv⟩ : ∃ v : Fin k → ℝ × ℂ,
      (fun j => mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus i) (t, 0) (v j)) = w :=
    ⟨fun j => (hb (w j)).choose, funext fun j => (hb (w j)).choose_spec⟩
  have hc : ContinuousAt (fun q : ℝ × ℂ => η (B.torus i q)
      (fun j => mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus i) q (v j))) (t, 0) := by
    have hd := Manifold.contDiffWithinAt_formInChart_pullback
      (Eventually.of_forall (p := fun q => ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (B.torus i) q)
        fun q => (B.contMDiff_torus i).contMDiffAt) (hη.contDiffWithinAt (B.torus i (t, 0)))
    rw [Manifold.formInChart_modelSpace] at hd
    have hd' := hd.differentiableWithinAt (by simp)
    simp [chartAt_self_eq] at hd'
    exact ((differentiableWithinAt_univ.1 hd').continuousAlternatingMap_apply_const v).continuousAt
  have hl : Tendsto (fun s : ℝ => ((t, (s : ℂ)) : ℝ × ℂ)) (𝓝[>] 0) (𝓝 (t, 0)) :=
    ((continuous_const.prodMk Complex.continuous_ofReal).tendsto' 0 (t, 0) (by simp)).mono_left
      nhdsWithin_le_nhds
  have h0 := hc.tendsto.comp hl
  refine tendsto_nhds_unique (hv ▸ h0) (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with s hs hs'
  obtain ⟨q, -, hq, hx, -⟩ := B.exists_torus_factor hβ i (p := (t, (s : ℂ)))
    (by simpa using (ne_of_gt (mem_Ioi.1 hs))) (by simpa [abs_of_pos (mem_Ioi.1 hs)] using hs')
  simp only [comp_apply]
  rw [hx, h q hq]
  simp

/-- **The metrics with fibres of length `2π ε` are stretched.** -/
theorem isStretched_contactMetric {ε : ℝ} (hε : ε ≠ 0) :
    (B.fibreData hβ).IsStretched (B.contactMetric hβ hε) ε := fun x v w => by
  rw [contactMetric_inner, contactMetric_inner]
  exact B.contactBilin_stretch ε x v w

variable [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

include hβ in
/-- The star is invariant for the zero coefficient form. -/
theorem isStarInvariant_zeroCalculus :
    ((B.fibreData hβ).zeroCalculus W).IsStarInvariant := by
  have hX : ∀ q : ℝ × ℂ, q.2 ∈ ({0, 1}ᶜ : Set ℂ) → ∀ᶠ q' in 𝓝 q,
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart q' ((1, 0) : ℝ × ℂ) =
        (B.fibreData hβ).field (B.chart q') := fun q hq =>
    eventually_of_mem (((toFinite _).isClosed.isOpen_compl.preimage continuous_snd).mem_nhds hq)
      fun q' hq' => (B.circleField_chart hβ hq').symm
  have hline : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) →
      ∀ s : ℝ, (p + s • ((1, 0) : ℝ × ℂ)).2 ∈ ({0, 1}ᶜ : Set ℂ) := fun p hp s => by simpa using hp
  have hg : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) → ∀ (s : ℝ) (u v : ℝ × ℂ),
      (B.contactMetric hβ one_ne_zero).inner (B.chart (p + s • ((1, 0) : ℝ × ℂ)))
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart (p + s • ((1, 0) : ℝ × ℂ)) u)
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart (p + s • ((1, 0) : ℝ × ℂ)) v) =
      (B.contactMetric hβ one_ne_zero).inner (B.chart p)
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart p u) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart p v) :=
    fun p hp s u v => by
      refine (B.contactBilin_chart hβ 1 (hline p hp s) u v).trans
        (Eq.trans ?_ (B.contactBilin_chart hβ 1 hp u v).symm)
      simp
  have hπ : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) →
      ∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ B.chart q := fun p hp =>
    eventually_of_mem (((toFinite _).isClosed.isOpen_compl.preimage continuous_snd).mem_nhds hp)
      fun q hq => B.contMDiffAt_chart hβ hq
  have key : ∀ {k : ℕ} (x y : Gauge.valuedForms (𝓡 3) M W k),
      (∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) → x.1 (B.chart p) = y.1 (B.chart p)) → x = y :=
    fun x y h => Subtype.ext <| sub_eq_zero.1 <|
      B.eq_zero_of_forall_chart hβ (Manifold.IsSmoothForm.sub x.2 y.2)
        fun p hp => sub_eq_zero.2 (h p hp)
  refine ⟨fun a => key _ _ fun p hp => ?_, fun b => key _ _ fun p hp => ?_⟩
  · exact (B.fibreData hβ).lie_star_line
      (fun s => B.preservesAt_chart hβ (hline p hp s)) (hg p hp) (hπ p hp) (hX p hp) a
  · exact (B.fibreData hβ).lieZero_star_line
      (fun s => B.preservesAt_chart hβ (hline p hp s)) (hg p hp) (hπ p hp) (hX p hp) b

include hβ in
/-- **The star of Seifert blocks is invariant** for every coefficient form. -/
theorem isStarInvariant_fibreData
    {Φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}
    (hF : ∀ (x : M) (v : TangentSpace (𝓡 3) x),
      Gauge.twistedCurvature Φ x ((B.fibreData hβ).field x) v = 0)
    (hΦ : Manifold.IsSmoothForm (𝓡 3) Φ) :
    ((B.fibreData hβ).circleCalculus hF hΦ).IsStarInvariant :=
  (B.fibreData hβ).isStarInvariant_of_zero hF hΦ (B.isStarInvariant_zeroCalculus hβ)

end Manifold3.SeifertBlocks

end

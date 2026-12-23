/-
Uniform bounds of the one-forms of a bifold bundle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Forms

/-!
# Bounds of one-forms

Let the components of a family of one-forms with values in the adjoint bundle be bounded on each
compact set of each chart by multiples of one function of the parameter.  Then the norms of the
one-forms are bounded by a multiple of this function on the whole closed manifold.

## Main result

* `FurtherProofs.InstantonKnot.Official.exists_norm_toForm_le_mul`: the bounds.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Manifold InstantonWeb GaugeAnalysis GaugeAnalysis.Marking GaugeAnalysis.ConvexCharts
open FarTopology.Excision FarTopology.Excision.ParallelFrame InstantonWeb.FlatModel

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] {A : BifoldAtlas n I M (∅ : Set M)}
  (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A}
  {B : FrameOneForm A}

omit [FiniteDimensional ℝ E] [CompactSpace M] in
/-- The norm of a section in a gauge. -/
private theorem norm_read {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (F : MetricBundle T V) (k : T.Index) (f : M → V) (p : M) :
    ‖F.read k f p‖ = ‖f p‖ :=
  (F.turn k p).norm_map _

/-- A one-form at a point is bounded by its components in a chart. -/
private theorem exists_norm_toForm_le_sum (hB : P.IsConnection B) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ b, P.IsOneForm b → ∀ p (k : (frameCover (I := I) g ho hA).Index),
      p ∈ A.chart k.1 '' A.domain k.1 → ‖toForm (I := I) g ho hA b p‖ ≤
        c * ∑ j, ∑ μ, ‖column g k.1 j (inv A k.1 p)‖ * ‖b k.1 (inv A k.1 p) μ‖ := by
  let L : (Fin n → ℍ[ℝ]) →L[ℝ] PiLp 2 fun _ : Fin n => ℍ[ℝ] :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => ℍ[ℝ]).symm.toContinuousLinearMap
  refine ⟨‖L‖ * ‖spinCLM‖, by positivity, fun b hb p k hk => ?_⟩
  have h1 := norm_read (quaternionBundle (I := I) g ho hA hB).forms k (toForm (I := I) g ho hA b) p
  have h2 := fun j => read_toForm (I := I) g ho hA hB hb hk j
  generalize (quaternionBundle (I := I) g ho hA hB).forms.read k (toForm (I := I) g ho hA b) p = v
    at h1 h2
  have h3 (j : Fin n) : 0 ≤ ∑ μ, ‖column g k.1 j (inv A k.1 p)‖ * ‖b k.1 (inv A k.1 p) μ‖ :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [← h1, mul_assoc]
  refine (L.le_opNorm (WithLp.ofLp v)).trans (mul_le_mul_of_nonneg_left
    ((pi_norm_le_iff_of_nonneg (mul_nonneg spinCLM.opNorm_nonneg
      (Finset.sum_nonneg fun j _ => h3 j))).2 fun j => ?_) (norm_nonneg L))
  refine (congrArg norm (h2 j)).trans_le ?_
  rw [← spinCLM_apply]
  refine (spinCLM.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ spinCLM.opNorm_nonneg)
  refine le_trans ?_ (Finset.single_le_sum (fun j _ => h3 j) (Finset.mem_univ j))
  refine norm_sum_le_of_le _ fun μ _ => ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le _ μ) (norm_nonneg _)

/-- **Uniform bounds of one-forms** which are bounded on the compact sets of the charts. -/
theorem exists_norm_toForm_le_mul (hB : P.IsConnection B) {ι : Type*} {b : ι → FrameOneForm A}
    (hb : ∀ t, P.IsOneForm (b t)) {e : ι → ℝ} (he : ∀ t, 0 ≤ e t)
    (h : ∀ i C, IsCompact C → C ⊆ A.domain i → ∃ c, ∀ t, ∀ x ∈ C, ∀ μ, ‖b t i x μ‖ ≤ c * e t) :
    ∃ c, ∀ t p, ‖toForm (I := I) g ho hA (b t) p‖ ≤ c * e t := by
  suffices h1 : ∃ c, 0 ≤ c ∧ ∀ t, ∀ p ∈ (univ : Set M), ‖toForm (I := I) g ho hA (b t) p‖ ≤ c * e t
    from h1.imp fun c hc t p => hc.2 t p (mem_univ p)
  obtain ⟨K, hK, hKb⟩ := exists_norm_toForm_le_sum (I := I) g ho hA hB
  refine isCompact_univ.induction_on ⟨0, le_rfl, fun t p hp => hp.elim⟩
    (fun s s' hs ⟨c, hc, h1⟩ => ⟨c, hc, fun t p hp => h1 t p (hs hp)⟩)
    (fun s s' ⟨c, hc, h1⟩ ⟨c', hc', h2⟩ => ⟨c + c', add_nonneg hc hc', fun t p hp => ?_⟩)
    fun p _ => ?_
  · rw [add_mul]
    rcases hp with hp | hp
    · exact (h1 t p hp).trans (le_add_of_nonneg_right (mul_nonneg hc' (he t)))
    · exact (h2 t p hp).trans (le_add_of_nonneg_left (mul_nonneg hc (he t)))
  have hk := mem_baseChart (I := I) g ho hA p
  set k := (frameCover (I := I) g ho hA).first p
  obtain ⟨C, hC, hpC, hCk⟩ := exists_compact_subset (A.isOpen_domain k.1) (inv_spec hk).1
  have hO := (A.isOpen_image k.1 _ (A.isOpen_domain k.1) Subset.rfl).mem_nhds hk
  have hi : Tendsto (inv A k.1) (𝓝 p) (𝓝 (inv A k.1 p)) :=
    ((wholeSection (I := I) (hA k.1)).contMDiffOn_toFun.contMDiffAt
      ((wholeSection (hA k.1)).isOpen_baseSet.mem_nhds hk)).continuousAt
  obtain ⟨c, hc⟩ := h k.1 C hC hCk
  have hcol (j : Fin n) : ∃ D, ∀ x ∈ C, ‖column g k.1 j x‖ ≤ D :=
    hC.exists_bound_of_continuousOn ((contDiffOn_column g k.1 j).continuousOn.mono hCk)
  choose D hD using hcol
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (inter_mem hO (hi (mem_interior_iff_mem_nhds.1 hpC))),
    K * ∑ j, ∑ _ : Fin n, |D j| * |c|, mul_nonneg hK (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)), fun t q hq => ?_⟩
  refine (hKb (b t) (hb t) q k hq.1).trans ?_
  rw [mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hK
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun μ _ => ?_
  rw [mul_assoc]
  exact mul_le_mul ((hD j _ hq.2).trans (le_abs_self _)) ((hc t _ hq.2 μ).trans
    (mul_le_mul_of_nonneg_right (le_abs_self c) (he t))) (norm_nonneg _) (abs_nonneg _)

end FurtherProofs.InstantonKnot.Official

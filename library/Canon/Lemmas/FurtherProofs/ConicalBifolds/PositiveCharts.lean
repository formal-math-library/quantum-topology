/-
Charts of bifolds which keep an orientation.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.Charts
import Canon.Lemmas.StatementNotions.ConicalBifold.SmoothChart

/-!
# Positive charts of bifolds

Let `Φ` be a local diffeomorphism from a manifold to Euclidean space.  The free points of a convex
open set are connected, so a small chart of a bifold on the manifold, or this chart after a
reflection, keeps the orientation at all of its free points.  These charts are an oriented atlas of
the bifold.

## Main definitions

* `FoamBifolds.IsPositiveChart`: charts on convex sets which keep the orientation.
* `FoamBifolds.positiveAtlas`: their atlas.

## Main results

* `FoamBifolds.isPreconnected_inter_isFree`: free points are connected.
* `FoamBifolds.isOriented_positiveAtlas`: positive charts are oriented.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory InstantonWeb GaugeAnalysis

noncomputable section

namespace FoamBifolds

variable {n : ℕ}

private theorem ae_apply_ne_zero {f : Coord n →L[ℝ] ℝ} {v : Coord n} (h : f v ≠ 0) :
    ∀ᵐ z : Coord n, f z ≠ 0 :=
  measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_submodule volume f.ker fun e =>
    h (show v ∈ f.ker from e ▸ Submodule.mem_top))

/-- For almost all `z` the segment from a free point `x` to `z` consists of free points. -/
private theorem ae_isFree {T : Finset (Fin n)} {x : Coord n} (hx : IsFree T x) :
    ∀ᵐ z : Coord n, ∀ w ∈ segment ℝ x z, IsFree T w := by
  have h1 (k : Fin n) : ∀ᵐ z : Coord n, z k ≠ 0 :=
    ae_apply_ne_zero (f := EuclideanSpace.proj k) (v := EuclideanSpace.single k 1) (by simp)
  have h2 (k l : Fin n) : ∀ᵐ z : Coord n, k ≠ l → x k ≠ 0 → x l * z k - x k * z l ≠ 0 := by
    by_cases h : k ≠ l ∧ x k ≠ 0
    · exact (ae_apply_ne_zero (f := x l • EuclideanSpace.proj k - x k • EuclideanSpace.proj l)
        (v := EuclideanSpace.single l 1) (by simp [h.1, h.2])).mono fun z hz _ _ => hz
    · exact .of_forall fun z h1 h2 => (h ⟨h1, h2⟩).elim
  filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 fun k => ae_all_iff.2 (h2 k)] with z h3 h4
  rintro w ⟨a, b, -, -, hab, rfl⟩
  by_contra h
  obtain ⟨k, hk, l, hl, hkl⟩ :=
    Finset.one_lt_card.1 (StatementNotions.ConicalBifold.two_le_card_of_not_isFree h)
  have e1 : a * x k + b * z k = 0 := (Finset.mem_filter.1 hk).2
  have e2 : a * x l + b * z l = 0 := (Finset.mem_filter.1 hl).2
  have hb : b ≠ 0 := fun hb => h (by rwa [hb, (by linarith : a = 1), one_smul, zero_smul, add_zero])
  have hk : x k ≠ 0 := fun h0 => h3 k ((mul_eq_zero.1 (by simpa [h0] using e1)).resolve_left hb)
  refine h4 k l hkl hk ((mul_eq_zero.1 ?_).resolve_left hb)
  linear_combination x l * e1 - x k * e2

/-- **The free points of a convex open set are connected.** -/
theorem isPreconnected_inter_isFree {U : Set (Coord n)} (hU : IsOpen U) (hc : Convex ℝ U)
    (T : Finset (Fin n)) : IsPreconnected (U ∩ {x | IsFree T x}) := by
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  obtain ⟨z, ⟨h1, h2⟩, hz⟩ := (Measure.dense_of_ae
    ((ae_isFree hx.2).and (ae_isFree hy.2))).exists_mem_open hU ⟨x, hx.1⟩
  exact ⟨segment ℝ x z ∪ segment ℝ y z, union_subset
    (fun w hw => ⟨hc.segment_subset hx.1 hz hw, h1 w hw⟩)
    fun w hw => ⟨hc.segment_subset hy.1 hz hw, h2 w hw⟩, .inl (left_mem_segment ℝ x z),
    .inr (left_mem_segment ℝ y z), (convex_segment x z).isPreconnected.union z
      (right_mem_segment ℝ x z) (right_mem_segment ℝ y z) (convex_segment y z).isPreconnected⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}
  {A : BifoldAtlas n I M S} {Φ : M → Coord n} {T : Finset (Fin n)} {D : Set (Coord n)}
  {c : Coord n → M}

/-- The chart `c` of the bifold `A`, on a convex set, keeps the orientation in the coordinates `Φ`
at the free points. -/
structure IsPositiveChart (A : BifoldAtlas n I M S) (Φ : M → Coord n) (T : Finset (Fin n))
    (D : Set (Coord n)) (c : Coord n → M) : Prop extends IsChartOf A T D c where
  convex : Convex ℝ D
  det_pos {x : Coord n} : x ∈ D → IsFree T x → 0 < (jacobian (Φ ∘ c) x).det

/-- The positive charts of a bifold. -/
abbrev PositiveChart (A : BifoldAtlas n I M S) (Φ : M → Coord n) : Type :=
  {q : Finset (Fin n) × Set (Coord n) × (Coord n → M) // IsPositiveChart A Φ q.1 q.2.1 q.2.2}

variable (hΦ : IsLocalDiffeomorph I 𝓘(ℝ, Coord n) ∞ Φ)

include hΦ

private theorem IsChartOf.contDiffAt (h : IsChartOf A T D c) {x : Coord n} (hx : x ∈ D)
    (hf : IsFree T x) : ContDiffAt ℝ ∞ (Φ ∘ c) x :=
  ((hΦ (c x)).contMDiffAt.comp x (h.contMDiffAt x hx hf)).contDiffAt

private theorem IsChartOf.det_ne_zero (h : IsChartOf A T D c) {x : Coord n} (hx : x ∈ D)
    (hf : IsFree T x) : (jacobian (Φ ∘ c) x).det ≠ 0 := by
  have h1 : Function.Bijective (fderiv ℝ (Φ ∘ c) x) := by
    rw [← mfderiv_eq_fderiv, mfderiv_comp x ((hΦ (c x)).mdifferentiableAt (by simp))
      ((h.contMDiffAt x hx hf).mdifferentiableAt (by simp)),
      ← (hΦ (c x)).mfderivToContinuousLinearEquiv_coe (by simp)]
    exact ((hΦ (c x)).mfderivToContinuousLinearEquiv (by simp)).bijective.comp
      (h.bijective_mfderiv x hx hf)
  rw [det_jacobian_eq_det_fderiv]
  exact (LinearEquiv.ofBijective (fderiv ℝ (Φ ∘ c) x).toLinearMap h1).isUnit_det'.ne_zero

/-- A convex chart of a bifold, or a reflection of it, is positive. -/
private theorem IsChartOf.exists_isPositiveChart (h : IsChartOf A T D c) (hD : Convex ℝ D) :
    ∃ s : Fin n → ℤˣ, IsPositiveChart A Φ T (signAct s ⁻¹' D) (c ∘ signAct s) := by
  have key (s : Fin n → ℤˣ) (hs : ∀ y ∈ D, IsFree T y →
      0 < (jacobian (Φ ∘ c) y).det * ∏ k, ((s k : ℤ) : ℝ)) :
      IsPositiveChart A Φ T (signAct s ⁻¹' D) (c ∘ signAct s) := by
    refine ⟨h.comp_signAct s, ?_, fun {x} hx hf => ?_⟩
    · rw [← BifoldCone.coe_signMap]
      exact hD.linear_preimage (BifoldCone.signMap s).toLinearMap
    · have hf' : IsFree T (signAct s x) := by
        have h1 := (h.comp_signAct s).mem_iff x hx
        have h2 := h.mem_iff _ hx
        exact not_not.1 fun h3 => (h1.1 (h2.2 h3)) hf
      rw [← Function.comp_assoc, jacobian_comp ((h.contDiffAt hΦ hx hf').differentiableAt (by simp))
        ((contDiff_signAct s).differentiable (by simp) x), jacobian_signAct, Matrix.det_mul,
        Matrix.det_diagonal]
      exact hs _ hx hf'
  have h0 : ContinuousOn (fun x => (jacobian (Φ ∘ c) x).det) (D ∩ {x | IsFree T x}) := by
    intro x hx
    simp only [det_jacobian_eq_det_fderiv]
    exact (ContinuousLinearMap.continuous_det.continuousAt.comp ((h.contDiffAt hΦ hx.1
      hx.2).fderiv_right (m := ∞) (by simp)).continuousAt).continuousWithinAt
  by_cases h1 : ∀ x ∈ D, IsFree T x → 0 < (jacobian (Φ ∘ c) x).det
  · exact ⟨1, key 1 (by simpa using h1)⟩
  push Not at h1
  obtain ⟨x, hx, hxf, h1⟩ := h1
  obtain ⟨k⟩ : Nonempty (Fin n) := by
    by_contra h2
    rw [not_nonempty_iff] at h2
    rw [Matrix.det_isEmpty] at h1
    linarith
  refine ⟨Pi.mulSingle k (-1), key _ fun y hy hyf => ?_⟩
  have h2 : ∏ l, (((Pi.mulSingle k (-1) : Fin n → ℤˣ) l : ℤ) : ℝ) = -1 :=
    (Finset.prod_eq_single k (fun l _ hl => by simp [hl]) (by simp)).trans (by simp)
  rw [h2, mul_neg_one, neg_pos]
  by_contra! h3
  obtain ⟨z, hz, e⟩ := (isPreconnected_inter_isFree h.isOpen_domain hD T).intermediate_value
    ⟨hx, hxf⟩ ⟨hy, hyf⟩ h0 ⟨h1, h3⟩
  exact h.det_ne_zero hΦ hz.1 hz.2 e

/-- Positive charts cover the bifold. -/
theorem exists_positiveChart (p : M) :
    ∃ q : PositiveChart A Φ, ∃ x ∈ q.1.2.1, q.1.2.2 x = p := by
  obtain ⟨i, x, hx, rfl⟩ := A.exists_chart p
  obtain ⟨r, hr, hr0⟩ := ((eventually_isChartOf_ball hx).and self_mem_nhdsWithin).exists
  obtain ⟨s, hs⟩ := hr.exists_isPositiveChart hΦ (convex_ball x r)
  have h1 : signAct s (signAct s x) = x := by
    ext k
    rcases Int.units_eq_one_or (s k) with h | h <;> simp [signAct, h]
  refine ⟨⟨(_, _, _), hs⟩, signAct s x, ?_, congrArg (A.chart i) h1⟩
  show signAct s (signAct s x) ∈ Metric.ball x r
  exact h1.symm ▸ Metric.mem_ball_self hr0

variable (A) in
/-- **The atlas of the positive charts** of a bifold. -/
def positiveAtlas : BifoldAtlas n I M S :=
  IsChartOf.atlas (fun q : PositiveChart A Φ => q.2.toIsChartOf) (exists_positiveChart hΦ)

/-- It is oriented. -/
theorem isOriented_positiveAtlas : (positiveAtlas A hΦ).IsOriented := by
  intro i j U ψ h x hx
  have h0 {y} (hy : y ∈ U) (hf : IsFree i.1.1 y) : 0 < (jacobian ψ y).det := by
    have hf' : IsFree j.1.1 (ψ y) := by
      have h1 := (positiveAtlas A hΦ).chart_mem_iff j _ (h.2.2.1 hy)
      rw [h.2.2.2.2 y hy, (positiveAtlas A hΦ).chart_mem_iff i _ (h.2.1 hy)] at h1
      exact not_not.1 fun h2 => h1.2 h2 hf
    have h1 : Φ ∘ i.1.2.2 =ᶠ[𝓝 y] (Φ ∘ j.1.2.2) ∘ ψ := by
      filter_upwards [h.1.mem_nhds hy] with z hz using congrArg Φ (h.2.2.2.2 z hz).symm
    have h2 : jacobian (Φ ∘ i.1.2.2) y = jacobian (Φ ∘ j.1.2.2) (ψ y) * jacobian ψ y := by
      rw [← jacobian_comp ((j.2.toIsChartOf.contDiffAt hΦ (h.2.2.1 hy) hf').differentiableAt
        (by simp)) ((h.2.2.2.1.contDiffAt (h.1.mem_nhds hy)).differentiableAt (by simp))]
      simp only [jacobian, h1.fderiv_eq]
    have h3 := i.2.det_pos (h.2.1 hy) hf
    rw [h2, Matrix.det_mul] at h3
    exact pos_of_mul_pos_right h3 (j.2.det_pos (h.2.2.1 hy) hf').le
  rw [det_jacobian_eq_det_fderiv]
  refine lt_of_le_of_ne ?_ (det_fderiv_lift_ne_zero h hx).symm
  have h1 : ContinuousAt (fun r => LinearMap.det (fderiv ℝ ψ r : Coord n →ₗ[ℝ] Coord n)) x :=
    ContinuousLinearMap.continuous_det.continuousAt.comp
      ((h.2.2.2.1.continuousOn_fderiv_of_isOpen h.1 (by simp)).continuousAt (h.1.mem_nhds hx))
  refine (isClosed_Ici (a := (0 : ℝ))).closure_subset_iff.2 ?_
    (h1.continuousWithinAt.mem_closure_image (mem_closure_isFree (T := i.1.1) h.1 hx))
  rintro _ ⟨y, ⟨hy, hf⟩, rfl⟩
  exact (det_jacobian_eq_det_fderiv ψ y ▸ h0 hy hf).le

end FoamBifolds

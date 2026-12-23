/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Homotopy.Contractible

/-!
# Pushing a manifold off finitely many points of its boundary

A manifold with boundary is deformed into the complement of finitely many boundary points, by a
deformation that keeps this complement. So a map into the complement that contracts in the
manifold contracts in the complement.

## Main results

* `FurtherTheory.exists_push`: the deformation.
* `FurtherTheory.nullhomotopic_of_boundary`: contractible maps off the points.
-/

open Set Topology Metric
open scoped Manifold unitInterval

noncomputable section

namespace FurtherTheory

variable {n : ℕ} [NeZero n] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace n) S]

/-- The half-space is pushed inwards near a point `y₀`, by half the distance to the sphere of
radius `r`. -/
private def halfPush (y₀ : EuclideanHalfSpace n) (r : ℝ) (q : I × EuclideanHalfSpace n) :
    EuclideanHalfSpace n :=
  ⟨q.2.1 + ((q.1 : ℝ) * (max 0 (r - dist q.2.1 y₀.1) / 2)) • EuclideanSpace.single 0 (1 : ℝ), by
    have h1 : (0 : ℝ) ≤ (q.1 : ℝ) * (max 0 (r - dist q.2.1 y₀.1) / 2) :=
      mul_nonneg q.1.2.1 (by positivity)
    simpa using add_nonneg q.2.2 h1⟩

private theorem continuous_halfPush (y₀ : EuclideanHalfSpace n) (r : ℝ) :
    Continuous (halfPush y₀ r) := by
  unfold halfPush
  refine Continuous.subtype_mk ?_ _
  have h : Continuous fun q : I × EuclideanHalfSpace n => q.2.1 :=
    continuous_subtype_val.comp continuous_snd
  fun_prop

private theorem halfPush_of_le {y₀ y : EuclideanHalfSpace n} {r : ℝ} (h : r ≤ dist y.1 y₀.1)
    (t : I) : halfPush y₀ r (t, y) = y := by
  refine Subtype.ext ?_
  simp [halfPush, max_eq_left (sub_nonpos.2 h)]

private theorem dist_halfPush_lt {y₀ y : EuclideanHalfSpace n} {r : ℝ} (h : dist y.1 y₀.1 < r)
    (t : I) : dist (halfPush y₀ r (t, y)).1 y₀.1 < r := by
  have h1 : dist (halfPush y₀ r (t, y)).1 y.1 ≤ (r - dist y.1 y₀.1) / 2 := by
    rw [dist_eq_norm]
    simp only [halfPush, add_sub_cancel_left, norm_smul, PiLp.norm_single, norm_one,
      mul_one, Real.norm_eq_abs]
    rw [max_eq_right (sub_pos.2 h).le, abs_of_nonneg (mul_nonneg t.2.1 (by linarith))]
    exact mul_le_of_le_one_left (by linarith) t.2.2
  have := dist_triangle (halfPush y₀ r (t, y)).1 y.1 y₀.1
  linarith

private theorem halfPush_eq {y₀ y : EuclideanHalfSpace n} {r : ℝ} (hr : 0 < r) (h0 : y₀.1 0 = 0)
    {t : I} (h : halfPush y₀ r (t, y) = y₀) : t = 0 ∧ y = y₀ := by
  have hnn : (0 : ℝ) ≤ (t : ℝ) * (max 0 (r - dist y.1 y₀.1) / 2) :=
    mul_nonneg t.2.1 (by positivity)
  have h1 := congrArg (fun z : EuclideanHalfSpace n => z.1 0) h
  simp only [halfPush, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, if_true,
    smul_eq_mul, mul_one, h0] at h1
  have h2 : (t : ℝ) * (max 0 (r - dist y.1 y₀.1) / 2) = 0 := by linarith [y.2]
  have hy : y = y₀ := by
    refine Subtype.ext ?_
    have := congrArg Subtype.val h
    simpa [halfPush, h2] using this
  subst hy
  refine ⟨?_, rfl⟩
  rw [dist_self, sub_zero, max_eq_right hr.le] at h2
  rcases mul_eq_zero.1 h2 with h | h
  · exact Subtype.ext h
  · linarith

/-- **A push off one boundary point**, inside a given neighbourhood. -/
theorem exists_push_off_point [T2Space S] {p : S} (hp : p ∈ (𝓡∂ n).boundary S) {U : Set S}
    (hU : U ∈ 𝓝 p) :
    ∃ F : C(I × S, S), (∀ x, F (0, x) = x) ∧ (∀ t, ∀ x ∉ U, F (t, x) = x) ∧
      (∀ t, ∀ x ∈ U, F (t, x) ∈ U) ∧ ∀ t x, F (t, x) = p → t = 0 ∧ x = p := by
  classical
  set e := chartAt (EuclideanHalfSpace n) p
  have hpe : p ∈ e.source := mem_chart_source _ p
  have h0 : (e p).1 0 = 0 := by
    have h : (𝓡∂ n).IsBoundaryPoint p := hp
    rw [ModelWithCorners.isBoundaryPoint_iff,
      frontier_range_modelWithCornersEuclideanHalfSpace] at h
    exact h.symm
  -- a ball around the point, in the chart and in `U`
  have hV : e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (e p) :=
    Filter.inter_mem (e.open_target.mem_nhds (e.map_source hpe))
      ((e.continuousAt_symm (e.map_source hpe)).preimage_mem_nhds (by rwa [e.left_inv hpe]))
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, ∀ y : EuclideanHalfSpace n, dist y.1 (e p).1 ≤ r →
      y ∈ e.target ∧ e.symm y ∈ U := by
    obtain ⟨W, hW, hWV⟩ := mem_nhds_induced Subtype.val (e p) _ |>.1 hV
    obtain ⟨r, hr, hrW⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hW
    exact ⟨r, hr, fun y hy => hWV (hrW hy)⟩
  -- the push in the chart
  let v : I × EuclideanHalfSpace n → EuclideanHalfSpace n := halfPush (e p) r
  have hv : ∀ t y, y ∈ e.target → v (t, y) ∈ e.target := fun t y hy => by
    rcases lt_or_ge (dist y.1 (e p).1) r with h | h
    · exact (hball _ (dist_halfPush_lt h t).le).1
    · rwa [show v (t, y) = y from halfPush_of_le h t]
  let F : I × S → S := fun q => if q.2 ∈ e.source then e.symm (v (q.1, e q.2)) else q.2
  let K : Set S := e.symm '' {y | dist y.1 (e p).1 ≤ r}
  have hK : IsClosed K := by
    refine IsCompact.isClosed (IsCompact.image_of_continuousOn ?_
      (e.continuousOn_symm.mono fun y hy => (hball y hy).1))
    have hcl : IsClosedEmbedding (Subtype.val : EuclideanHalfSpace n → EuclideanSpace ℝ (Fin n)) :=
      IsClosed.isClosedEmbedding_subtypeVal
        (isClosed_le continuous_const (continuous_apply 0 |>.comp (PiLp.continuous_ofLp 2 _)))
    exact hcl.isCompact_preimage (isCompact_closedBall (e p).1 r)
  have hoff : ∀ t, ∀ x ∉ K, F (t, x) = x := fun t x hx => by
    by_cases hs : x ∈ e.source
    · have : r ≤ dist (e x).1 (e p).1 :=
        le_of_not_ge fun h => hx ⟨e x, h, e.left_inv hs⟩
      simp only [F, if_pos hs, v, halfPush_of_le this, e.left_inv hs]
    · exact if_neg hs
  have hKU : K ⊆ U := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hball y hy).2
  have hF : Continuous F := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t, x⟩
    by_cases hs : x ∈ e.source
    · have hopen : univ ×ˢ e.source ∈ 𝓝 (t, x) :=
        (isOpen_univ.prod e.open_source).mem_nhds ⟨trivial, hs⟩
      refine ContinuousOn.continuousAt (s := univ ×ˢ e.source) ?_ hopen
      refine ContinuousOn.congr (f := fun q => e.symm (v (q.1, e q.2))) ?_ fun q hq => if_pos hq.2
      refine e.continuousOn_symm.comp ((continuous_halfPush _ _).comp_continuousOn ?_)
        fun q hq => hv _ _ (e.map_source hq.2)
      exact continuousOn_fst.prodMk (e.continuousOn.comp continuousOn_snd fun q hq => hq.2)
    · have hx : x ∉ K := fun ⟨y, hy, h⟩ => hs (h ▸ e.map_target (hball y hy).1)
      refine continuousAt_snd.congr ?_
      filter_upwards [(isOpen_univ.prod hK.isOpen_compl).mem_nhds ⟨trivial, hx⟩] with q hq
      exact (hoff q.1 q.2 hq.2).symm
  refine ⟨⟨F, hF⟩, fun x => ?_, fun t x hx => hoff t x fun h => hx (hKU h), fun t x hx => ?_,
    fun t x h => ?_⟩
  · by_cases hs : x ∈ e.source
    · have : v (0, e x) = e x := Subtype.ext (by simp [v, halfPush])
      simp only [ContinuousMap.coe_mk, F, if_pos hs, this, e.left_inv hs]
    · exact if_neg hs
  · by_cases hxK : x ∈ K
    · obtain ⟨y, hy, rfl⟩ := hxK
      have hs := e.map_target (hball y hy).1
      simp only [ContinuousMap.coe_mk, F, if_pos hs, e.right_inv (hball y hy).1]
      rcases lt_or_ge (dist y.1 (e p).1) r with h | h
      · exact (hball _ (dist_halfPush_lt h t).le).2
      · rwa [show v (t, y) = y from halfPush_of_le h t]
    · rwa [ContinuousMap.coe_mk, hoff t x hxK]
  · change F (t, x) = p at h
    by_cases hs : x ∈ e.source
    · simp only [F, if_pos hs] at h
      obtain ⟨h1, h2⟩ := halfPush_eq hr h0 (t := t) (y := e x)
        ((e.right_inv (hv t _ (e.map_source hs))).symm.trans (congrArg e h))
      exact ⟨h1, e.injOn hs hpe h2⟩
    · simp only [F, if_neg hs] at h
      exact absurd (h ▸ hpe) hs

/-- **A push off finitely many boundary points.**  The manifold is deformed into the complement
of the points, which is reached at once and never left. -/
theorem exists_push [T2Space S] {M : Finset S} (hM : ∀ p ∈ M, p ∈ (𝓡∂ n).boundary S) :
    ∃ F : C(I × S, S), (∀ x, F (0, x) = x) ∧ ∀ t x, F (t, x) ∈ M → t = 0 ∧ x ∈ M := by
  classical
  suffices key : ∀ N ⊆ M, ∃ F : C(I × S, S), (∀ x, F (0, x) = x) ∧
      (∀ t x, F (t, x) ∈ M → x ∈ M) ∧ ∀ t x, F (t, x) ∈ N → t = 0 by
    obtain ⟨F, h0, h1, h2⟩ := key M subset_rfl
    exact ⟨F, h0, fun t x h => ⟨h2 t x h, h1 t x h⟩⟩
  intro N
  induction N using Finset.induction_on with
  | empty => exact fun _ => ⟨⟨Prod.snd, continuous_snd⟩, fun _ => rfl, fun _ _ h => h, by simp⟩
  | insert p N hp ih =>
    intro hN
    obtain ⟨F, F0, F1, F2⟩ := ih ((Finset.subset_insert p N).trans hN)
    have hpM : p ∈ M := hN (Finset.mem_insert_self p N)
    have hU : (↑(M.erase p) : Set S)ᶜ ∈ 𝓝 p :=
      (M.erase p).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
    obtain ⟨G, G0, G1, G2, G3⟩ := exists_push_off_point (hM p hpM) hU
    have hG : ∀ t y, G (t, y) ∈ M → (t = 0 ∧ y = p) ∨ (y ∈ M.erase p ∧ G (t, y) = y) := by
      intro t y h
      by_cases hy : y ∈ M.erase p
      · exact Or.inr ⟨hy, G1 t y fun h => h hy⟩
      · refine Or.inl (G3 t y (by_contra fun hne => G2 t y hy (Finset.mem_coe.2 ?_)))
        exact Finset.mem_erase.2 ⟨hne, h⟩
    refine ⟨⟨fun q => G (q.1, F q), by fun_prop⟩, fun x => ?_, fun t x h => F1 t x ?_,
      fun t x h => ?_⟩
    · simp [F0, G0]
    · rcases hG t _ h with ⟨-, e⟩ | ⟨e, -⟩
      exacts [e ▸ hpM, Finset.mem_of_mem_erase e]
    · rcases hG t _ (hN h) with ⟨e, -⟩ | ⟨e, e'⟩
      · exact e
      · refine F2 t x (Finset.mem_of_mem_insert_of_ne (a := p) ?_ (Finset.ne_of_mem_erase e))
        rwa [ContinuousMap.coe_mk, e'] at h

/-- **Contracting off the boundary points.**  A map into the complement of finitely many boundary
points that contracts in the manifold contracts in the complement. -/
theorem nullhomotopic_of_boundary [T2Space S] {M : Finset S}
    (hM : ∀ p ∈ M, p ∈ (𝓡∂ n).boundary S) {X : Type*} [TopologicalSpace X]
    {f : C(X, {x : S // x ∉ (↑M : Set S)})}
    (h : (ContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩ f).Nullhomotopic) :
    f.Nullhomotopic := by
  obtain ⟨F, F0, F1⟩ := exists_push hM
  obtain ⟨x₀, ⟨H⟩⟩ := h
  -- the manifold is carried into the complement
  let P : C(S, {x : S // x ∉ (↑M : Set S)}) :=
    ⟨fun x => ⟨F (1, x), fun h => one_ne_zero (F1 1 x h).1⟩, by fun_prop⟩
  refine ⟨P x₀, ContinuousMap.Homotopic.trans (g := P.comp (ContinuousMap.comp
    ⟨Subtype.val, continuous_subtype_val⟩ f)) ⟨⟨⟨fun q => ⟨F (q.1, f q.2),
      fun h => (f q.2).2 (F1 _ _ h).2⟩, by fun_prop⟩, fun x => Subtype.ext (F0 _), fun x => rfl⟩⟩ ?_⟩
  exact (ContinuousMap.Homotopic.refl P).comp ⟨H⟩

end FurtherTheory

end

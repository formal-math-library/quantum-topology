/-
The pieces of the orbits between the boxes.
-/
import Canon.Lemmas.Manifold.OneFormBracket
import Canon.Lemmas.Manifold.ShearGeneric
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.Settles

/-!
# The pieces of the orbits between the boxes

From the top of a box to the bottom of one the orbits of the changed flow are those of the old flow,
and run off the insides of the boxes.  A one-form that is large on the old field there has an
integral along them that bounds how far they go.

## Main results

* `RimField.FlowBoxes.flow_mem_closure`: the orbits run off the insides of the boxes;
* `RimField.FlowBoxes.mul_dist_le_integral`: the integral bounds the distance.
-/

noncomputable section

open Set Filter Topology Complex
open Canon Canon.MorseDynamics
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation.RimField.FlowBoxes

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

section Places

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M] {N : ℕ}
  {B : FlowBoxes M N}

/-- Different places in the boxes are different points. -/
theorem eq_of_point_eq {i j : Fin N} {p q : ℂ × ℝ} (hp : p ∈ box B.thickness)
    (hq : q ∈ box B.thickness) (h : B.point i p = B.point j q) : i = j ∧ p = q := by
  obtain rfl : i = j := by
    by_contra hne
    exact disjoint_left.1 (B.disjoint hne) (B.point_mem_source i hp) (h ▸ B.point_mem_source j hq)
  exact ⟨rfl, by rw [← B.coord_point i hp, h, B.coord_point i hq]⟩

end Places

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {N : ℕ} (B : FlowBoxes M N)

omit [T2Space M] in
/-- The boundary of a box is in the closure of the points outside the boxes. -/
theorem point_mem_closure (i : Fin N) {p : ℂ × ℝ} (hp : p ∈ box B.thickness)
    (h : normSq p.1 = 1 + 2 * B.thickness ∨ |p.2| = 2) : B.point i p ∈ closure B.boxesᶜ := by
  have hc : ContinuousAt (fun η : ℝ => B.point i ((1 + η) • p)) 0 := by
    refine ContinuousAt.comp (g := B.point i) ?_ (by fun_prop)
    simpa using B.continuousAt_point i hp
  have h0 : Tendsto (fun η : ℝ => B.point i ((1 + η) • p)) (𝓝[>] 0) (𝓝 (B.point i p)) := by
    have h1 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h1
  have htarget : ∀ᶠ η : ℝ in 𝓝[>] 0, ofModel B.radius B.halfHeight ((1 + η) • p) ∈
      (B.chart i).target := by
    refine nhdsWithin_le_nhds (ContinuousAt.eventually_mem (f := fun η : ℝ =>
      ofModel B.radius B.halfHeight ((1 + η) • p)) (by fun_prop) ?_)
    simpa using (B.chart i).open_target.mem_nhds (B.subset_target i ⟨p, hp, rfl⟩)
  refine mem_closure_of_tendsto h0 ?_
  filter_upwards [htarget, self_mem_nhdsWithin] with η hη hη0 hbox
  have hη0' : 0 < η := hη0
  obtain ⟨j, _, ⟨q, hq, rfl⟩, hqy⟩ := mem_iUnion.1 hbox
  have hs : B.point i ((1 + η) • p) ∈ (B.chart i).source := (B.chart i).map_target hη
  obtain rfl : j = i := by
    by_contra hne
    refine disjoint_left.1 (B.disjoint hne) (B.point_mem_source j hq) ?_
    rwa [show B.point j q = B.point i ((1 + η) • p) from hqy]
  have h1 : q = (1 + η) • p := by
    rw [← B.coord_point j hq, show B.point j q = B.point j ((1 + η) • p) from hqy, coord, point,
      (B.chart j).right_inv hη, toModel_ofModel B.radius_pos.ne' B.halfHeight_pos.ne']
  rcases h with h | h
  · have h2 := hq.1
    rw [h1, Prod.smul_fst, real_smul, normSq_mul, normSq_ofReal, h] at h2
    have h3 := B.thickness_pos
    have h4 : 0 < (2 * η + η * η) * (1 + 2 * B.thickness) := by positivity
    linarith
  · have h2 := abs_le.2 hq.2
    rw [h1, Prod.smul_snd, smul_eq_mul, abs_mul, h, abs_of_pos (by linarith)] at h2
    linarith

variable {B} {x : M} {i j : Fin N} {z : ℂ} {p : ℂ × ℝ} {s : ℝ}

/-- From the top of a box to the bottom of one an orbit off the core stays off the insides of the
boxes. -/
theorem flow_mem_closure (hz : normSq z ≤ 1 + 2 * B.thickness) (hp2 : p.2 = -2)
    (hpn : normSq p.1 ≤ 1 + 2 * B.thickness) (hs : B.flow s (B.point i (z, 2)) = B.point j p)
    (hcore : ∀ σ ∈ Icc 0 s, B.flow σ (B.point i (z, 2)) ∉ B.core) {t : ℝ} (ht : t ∈ Icc 0 s) :
    B.flow t (B.point i (z, 2)) ∈ closure B.boxesᶜ := by
  have hM := B.speed_pos
  by_cases hb : B.flow t (B.point i (z, 2)) ∈ B.boxes
  swap
  · exact subset_closure hb
  obtain ⟨m, _, ⟨q, hq, rfl⟩, hqx⟩ := mem_iUnion.1 hb
  replace hqx : B.point m q = B.flow t (B.point i (z, 2)) := hqx
  rw [← hqx]
  by_cases h : normSq q.1 = 1 + 2 * B.thickness ∨ |q.2| = 2
  · exact B.point_mem_closure m hq h
  push Not at h
  exfalso
  have hq1 : normSq q.1 < 1 + 2 * B.thickness := lt_of_le_of_ne hq.1 h.1
  have hq2 : |q.2| < 2 := lt_of_le_of_ne (abs_le.2 hq.2) h.2
  obtain ⟨hq3, hq4⟩ := abs_lt.1 hq2
  -- the vertical line through the point
  have hV : ∀ b ∈ Icc (-2 : ℝ) 2, B.flow (t + (b - q.2) / (2 / B.halfHeight)) (B.point i (z, 2)) =
      B.point m (q.1, b) := fun b hb => by
    rw [add_comm, B.isFlow.map_add, ← hqx]
    rcases le_total q.2 b with h1 | h1
    · exact B.flow_vertical m hq.1 hq.2.1 h1 hb.2
    · have h2 := B.flow_vertical m hq.1 hb.1 h1 hq.2.2
      rw [show B.point m q = B.point m (q.1, q.2) from rfl, ← h2, ← B.isFlow.map_add,
        ← add_div, sub_add_sub_cancel, sub_self, zero_div, B.isFlow.map_zero]
  have hT : ∀ σ, t + (q.2 + 2 / B.halfHeight * (σ - t) - q.2) / (2 / B.halfHeight) = σ :=
    fun σ => by rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hM.ne', add_sub_cancel]
  by_cases h0 : t + (0 - q.2) / (2 / B.halfHeight) ∈ Icc 0 s
  · refine hcore _ h0 ?_
    rw [hV 0 (by norm_num)]
    exact (B.point_mem_core_iff m (p := (q.1, 0)) ⟨hq.1, by norm_num⟩).2
      (by simpa [level, toPlane] using hq1)
  rcases not_and_or.1 h0 with h1 | h1
  · -- the line begins at the starting point
    rw [not_le, zero_sub, neg_div, ← sub_eq_add_neg, sub_neg, lt_div_iff₀' hM] at h1
    have h2 : 0 ≤ 2 / B.halfHeight * t := mul_nonneg hM.le ht.1
    have h3 : q.2 + 2 / B.halfHeight * (0 - t) ∈ Icc (-2 : ℝ) 2 := ⟨by linarith, by linarith⟩
    have h4 := hV _ h3
    rw [hT, B.isFlow.map_zero] at h4
    have h5 := congrArg Prod.snd (eq_of_point_eq (p := (z, 2))
      (q := (q.1, q.2 + 2 / B.halfHeight * (0 - t))) ⟨hz, by norm_num⟩ ⟨hq.1, h3⟩ h4).2
    simp only at h5
    linarith
  · rw [not_le, zero_sub, neg_div, ← sub_eq_add_neg, lt_sub_comm, div_lt_iff₀' hM] at h1
    have h2 : 0 ≤ 2 / B.halfHeight * (s - t) := mul_nonneg hM.le (sub_nonneg.2 ht.2)
    have h3 : q.2 + 2 / B.halfHeight * (s - t) ∈ Icc (-2 : ℝ) 2 := ⟨by linarith, by linarith⟩
    have h4 := hV _ h3
    rw [hT, hs] at h4
    have h5 := congrArg Prod.snd (eq_of_point_eq (q := (q.1, q.2 + 2 / B.halfHeight * (s - t)))
      ⟨hpn, by rw [hp2]; norm_num⟩ ⟨hq.1, h3⟩ h4).2
    rw [hp2] at h5
    linarith

omit [T2Space M] in
/-- A map to a normed space along an orbit. -/
theorem hasDerivAt_comp_orbit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → M → M} {X : M → Space} (hφ : IsFlowOf φ X) {e : M → E}
    (he : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ e) (x : M) (t : ℝ) :
    HasDerivAt (fun s => e (φ s x)) (differential (𝓡 3) 𝓘(ℝ, E) e (φ t x) (X (φ t x)) : E) t := by
  have h := ((he (φ t x)).mdifferentiableAt (by simp)).hasMFDerivAt.comp t (hφ.isIntegralCurve x t)
  rw [hasMFDerivAt_iff_hasFDerivAt] at h
  have h1 : HasFDerivAt (fun s => e (φ s x)) ((differential (𝓡 3) 𝓘(ℝ, E) e (φ t x)).comp
    ((1 : ℝ →L[ℝ] ℝ).smulRight (X (φ t x)))) t := h
  simpa using h1.hasDerivAt

/-- An orbit of the old flow off the core is an orbit of the changed flow. -/
theorem eqOn_flow {ψ : ℝ → M → M} (hψ : IsFlowOf ψ B.newField) (hs : 0 ≤ s)
    (h : ∀ σ ∈ Icc 0 s, B.flow σ x ∉ B.core) (hx : ∀ᶠ y in 𝓝 x, y ∉ B.core)
    (hx' : ∀ᶠ y in 𝓝 (B.flow s x), y ∉ B.core) : EqOn (ψ · x) (B.flow · x) (Icc 0 s) := by
  have hc : Continuous fun t => B.flow t x :=
    B.isFlow.continuous.comp (continuous_id.prodMk continuous_const)
  have h0 : ∀ᶠ t in 𝓝 (0 : ℝ), B.flow t x ∉ B.core :=
    (hc.tendsto 0).eventually (by simpa only [B.isFlow.map_zero] using hx)
  have h1 : ∀ᶠ t in 𝓝 s, B.flow t x ∉ B.core := (hc.tendsto s).eventually hx'
  obtain ⟨η, hη, h0⟩ := Metric.eventually_nhds_iff.1 h0
  obtain ⟨η', hη', h1⟩ := Metric.eventually_nhds_iff.1 h1
  refine fun t ht => B.isFlow.eqOn_of_forall_eq hψ B.contMDiff_newField (a := -η) (b := s + η')
    ⟨by linarith, by linarith⟩ (fun t ht => B.newField_eq_of_notMem_core ?_)
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rcases lt_or_ge t 0 with h2 | h2
  · exact h0 (by rw [Real.dist_eq, sub_zero, abs_of_neg h2]; linarith [ht.1])
  · rcases le_or_gt t s with h3 | h3
    · exact h t ⟨h2, h3⟩
    · exact h1 (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [ht.2])

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {e : M → E}
  {l : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {k : ℝ}

/-- From the top of a box to the bottom of one the integral of a form that is large on the old field
off the boxes is at least the distance. -/
theorem mul_dist_le_integral {ψ : ℝ → M → M} (hψ : IsFlowOf ψ B.newField)
    (he : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ e) (hl : Manifold.IsSmoothForm (𝓡 3) l) (hk : 0 < k)
    (h : ∀ x ∉ B.boxes, k * ‖(differential (𝓡 3) 𝓘(ℝ, E) e x (B.field x) : E)‖ ≤ l x ![B.field x])
    (hz : normSq z ≤ 1 + 2 * B.thickness) (hp2 : p.2 = -2)
    (hpn : normSq p.1 ≤ 1 + 2 * B.thickness) (hs0 : 0 ≤ s)
    (hs : B.flow s (B.point i (z, 2)) = B.point j p)
    (hcore : ∀ σ ∈ Icc 0 s, B.flow σ (B.point i (z, 2)) ∉ B.core) {t : ℝ} (ht : t ∈ Icc 0 s) :
    k * dist (e (B.flow t (B.point i (z, 2)))) (e (B.point i (z, 2))) ≤
      ∫ τ in 0..s, l (ψ τ (B.point i (z, 2))) ![B.newField (ψ τ (B.point i (z, 2)))] := by
  set x : M := B.point i (z, 2)
  have hG : Continuous fun τ => l (ψ τ x) ![B.newField (ψ τ x)] :=
    (hl.contMDiff_apply_vectorField B.contMDiff_newField).continuous.comp
      (hψ.continuous.comp (continuous_id.prodMk continuous_const))
  set G : ℝ → ℝ := fun τ => l (ψ τ x) ![B.newField (ψ τ x)]
  have hclosed : IsClosed {x : M |
      k * ‖(differential (𝓡 3) 𝓘(ℝ, E) e x (B.field x) : E)‖ ≤ l x ![B.field x]} :=
    isClosed_le (continuous_const.mul ((Manifold.continuous_mfderiv_apply_of_contMDiff
      (he.of_le (by simp))).comp B.contMDiff_field.continuous).norm)
      (hl.contMDiff_apply_vectorField B.contMDiff_field).continuous
  have heq := eqOn_flow hψ hs0 hcore
    (B.eventually_notMem_core (.inr (mem_iUnion.2 ⟨i, _, ⟨.inl rfl, hz⟩, rfl⟩)))
    (B.eventually_notMem_core (.inr (mem_iUnion.2 ⟨j, p, ⟨.inr hp2, hpn⟩, hs.symm⟩)))
  have hle : ∀ τ ∈ Icc 0 s, k * ‖(differential (𝓡 3) 𝓘(ℝ, E) e (B.flow τ x)
      (B.field (B.flow τ x)) : E)‖ ≤ G τ := fun τ hτ => by
    have h1 := closure_minimal h hclosed (flow_mem_closure hz hp2 hpn hs hcore hτ)
    have h2 : G τ = l (B.flow τ x) ![B.newField (B.flow τ x)] :=
      congrArg (fun y => l y ![B.newField y]) (heq hτ)
    rw [h2, B.newField_eq_of_notMem_core (hcore τ hτ)]
    exact h1
  have hP : ∀ τ, HasDerivAt (fun τ => k⁻¹ * ∫ σ in 0..τ, G σ) (k⁻¹ * G τ) τ := fun τ =>
    (intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable _ _)
      (hG.stronglyMeasurableAtFilter _ _) hG.continuousAt).const_mul _
  have hd : ∀ τ, HasDerivAt (fun τ => e (B.flow τ x) - e x) (differential (𝓡 3) 𝓘(ℝ, E) e
      (B.flow τ x) (B.field (B.flow τ x)) : E) τ := fun τ =>
    (hasDerivAt_comp_orbit B.isFlow he x τ).sub_const _
  have h1 := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := s)
    (fun τ _ => (hd τ).continuousAt.continuousWithinAt) (fun τ _ => (hd τ).hasDerivWithinAt)
    (by simp [B.isFlow.map_zero]) hP (fun τ hτ => by
      rw [inv_mul_eq_div, le_div_iff₀' hk]
      exact hle τ (Ico_subset_Icc_self hτ)) ht
  rw [inv_mul_eq_div, le_div_iff₀' hk, ← dist_eq_norm] at h1
  refine h1.trans ?_
  rw [← intervalIntegral.integral_add_adjacent_intervals (hG.intervalIntegrable 0 t)
    (hG.intervalIntegrable t s)]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg ht.2 fun τ hτ =>
    (mul_nonneg hk.le (norm_nonneg _)).trans (hle τ ⟨ht.1.trans hτ.1, hτ.2⟩))

end FurtherProofs.TautFoliation.RimField.FlowBoxes

end

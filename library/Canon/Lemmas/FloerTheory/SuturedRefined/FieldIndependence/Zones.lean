/-
The parts of the lower side on which the fields are prescribed.
-/
import Canon.Lemmas.FloerTheory.SuturedRefined.FieldIndependence.SideFlows
import Canon.Lemmas.Sutured.GeneratorSpinc.Trajectory

/-!
# Zones on the lower side

The zone of a flow is what lies below the low level, at the boundary or on orbits meeting the
surface away from the circles.  It is closed and the trajectories through the circles do not meet
it.  What lies below the level, at the boundary or over the outside of the compact part is in the
zones of both flows, and there the segment of the two fields has no zero.

## Main definitions

* `FarFloer.Sutured.SideData.zone`, `FarFloer.Sutured.SideData.zone'`: the two zones.
* `FarFloer.Sutured.SideData.farZone`: the part common to both.

## Main results

* `FarFloer.Sutured.SideData.disjoint_closure_trajectory`: trajectories avoid the first zone.
* `FarFloer.Sutured.SideData.segment_ne_zero_farZone`: no zero on the segment.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Topology

noncomputable section

namespace FarFloer.Sutured

open _root_.Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D D' : BalancedDiagram γ}

/-- A trajectory through a point of the surface that descends to a zero above the level has its
closure away from the outside of an open set about the point. -/
theorem disjoint_closure_outside (E : BalancedDiagram γ) {S : Type*} [TopologicalSpace S] {d : ℕ}
    {ι : S → M} {C : Fin d → Circle → S} {a : Fin d → M}
    {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {Θ : ℝ → M → M}
    (H : Slides.IsSideFlow ι C a v E.height Θ) {c : ℝ} (hca : ∀ i, c < E.height (a i))
    (heq : ∀ q, c ≤ E.height q → E.height q ≤ 0 → v q = E.field q) {O : Set M} (hO : IsOpen O)
    (hCO : ∀ i, ι '' range (C i) ⊆ O) {p : M} {i : Fin d} (hp : p ∈ ι '' range (C i))
    {σ : ℝ → M} (hσ : IsMIntegralCurve σ E.field) (hσ0 : σ 0 = p) :
    Disjoint (closure (range σ)) {q | E.height q ≤ 0 ∧
      (E.height q ≤ c ∨ q ∈ (𝓡∂ 3).boundary M ∨ ∃ t, E.height (Θ t q) = 0 ∧ Θ t q ∉ O)} := by
  classical
  set Z := {q | E.height q ≤ 0 ∧
      (E.height q ≤ c ∨ q ∈ (𝓡∂ 3).boundary M ∨ ∃ t, E.height (Θ t q) = 0 ∧ Θ t q ∉ O)}
  have hZ : IsClosed Z := H.isClosed_outside hO hCO
  have hgc := E.isGradientLike.2.1.continuous
  obtain ⟨hpi, hp0, hlim⟩ := (H.image_range i).subset hp
  have hvp : v p ≠ 0 := H.field_ne_zero_of_eq_zero hp0
  have h := H.flow
  have hge : ∀ t ≤ (0 : ℝ), c < E.height (Θ t p) ∧ E.height (Θ t p) ≤ 0 := fun t ht =>
    ⟨(hca i).trans_le ((h.monotone_height p).le_of_tendsto ((hgc.tendsto _).comp hlim) t),
      by simpa [h.map_zero, hp0] using h.monotone_height p ht⟩
  -- the curve is the orbit up to time zero
  set σ' : ℝ → M := fun t => if t ≤ 0 then Θ t p else σ t
  have h₁ : EqOn σ' (fun t => Θ t p) (Iic 0) := fun t (ht : t ≤ 0) => if_pos ht
  have h₂ : EqOn σ' σ (Ici 0) := fun t (ht : 0 ≤ t) => by
    rcases ht.eq_or_lt with rfl | ht'
    · simp [σ', h.map_zero, hσ0]
    · exact if_neg (not_le.2 ht')
  have hd₁ : ∀ t ∈ Iic (0 : ℝ), HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 3) σ' (Iic 0) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (E.field (σ' t))) := fun t ht => by
    rw [h₁ ht]
    simp only
    rw [← heq _ (hge t ht).1.le (hge t ht).2]
    exact (h.isMIntegralCurve p t).hasMFDerivWithinAt.congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall h₁) (h₁ ht)
  have hd₂ : ∀ t ∈ Ici (0 : ℝ), HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 3) σ' (Ici 0) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (E.field (σ' t))) := fun t ht => by
    rw [h₂ ht]
    exact (hσ t).hasMFDerivWithinAt.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall h₂)
      (h₂ ht)
  have hσ' : IsMIntegralCurve σ' E.field := by
    intro t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact (hd₁ t ht.le).hasMFDerivAt (Iic_mem_nhds ht)
    · have h := (hd₁ 0 self_mem_Iic).union (hd₂ 0 self_mem_Ici)
      rw [Iic_union_Ici] at h
      exact hasMFDerivWithinAt_univ.1 h
    · exact (hd₂ t ht.le).hasMFDerivAt (Ici_mem_nhds ht)
  have hσσ' : σ = σ' := E.trajectory_unique hσ hσ' (t₀ := 1) (h₂ (zero_le_one' ℝ)).symm
  -- up to time zero it is off the zone
  have hdown : ∀ t ≤ (0 : ℝ), σ t ∉ Z := fun t ht hZt => by
    rw [show σ t = Θ t p from (congrFun hσσ' t).trans (h₁ ht)] at hZt
    rcases hZt.2 with hc | hb | ⟨u, hu, huO⟩
    · exact hc.not_gt (hge t ht).1
    · rw [← ModelWithCorners.compl_interior] at hb
      exact hb ((h.mem_interior_iff t p).2 hpi)
    · refine huO ?_
      rw [← h.map_add] at hu ⊢
      rw [(h.strictMono_height hvp).injective (a₁ := u + t) (a₂ := 0)
        (by simp only [h.map_zero, hp0, hu]), h.map_zero]
      exact hCO i hp
  obtain ⟨U, hU, hUc, hUZ⟩ := exists_mem_nhds_isClosed_subset (hZ.isOpen_compl.mem_nhds
    (show a i ∉ Z from fun hai =>
      (H.notMem_range_outside hca hai (H.mem_interior i)).2 (mem_range_self i)))
  obtain ⟨T, hT⟩ : ∃ T : ℝ, ∀ t ≤ T, t ≤ 0 → σ t ∈ U := by
    obtain ⟨T, hT⟩ := eventually_atBot.1 (hlim.eventually hU)
    exact ⟨T, fun t ht h0 => (congrFun hσσ' t).trans (h₁ h0) ▸ hT t ht⟩
  -- just after time zero it rises above the surface
  have hmono := E.monotone_height_comp hσ
  have hfp : E.field p ≠ 0 := by
    rw [← heq p (hp0.symm ▸ ((hca i).trans (H.height_neg i)).le) hp0.le]
    exact hvp
  obtain ⟨δ, hδ, hδpos⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ioc 0 δ, 0 < E.height (σ t) := by
    have hpos : 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) E.height (σ 0) (E.field (σ 0))) :=
      E.height_deriv_pos (hσ0 ▸ hpi) (hσ0 ▸ hfp)
    have hev := (E.hasDerivAt_height_comp hσ 0).tendsto_slope_zero_right.eventually
      (eventually_gt_nhds hpos)
    obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
    refine ⟨δ, hδ, fun t ht => ?_⟩
    have h1 : 0 < t⁻¹ • ((E.height ∘ σ) (0 + t) - (E.height ∘ σ) 0) := hsub ht
    simp only [Function.comp_apply, zero_add, hσ0, hp0, sub_zero, smul_eq_mul] at h1
    exact pos_of_mul_pos_right h1 (inv_nonneg.2 ht.1.le)
  set R : Set M := U ∪ σ '' Icc (min T 0) δ ∪ {q | E.height (σ δ) ≤ E.height q}
  have hσc : Continuous σ := continuous_iff_continuousAt.2 fun t => (hσ t).continuousAt
  have hR : IsClosed R :=
    (hUc.union (isCompact_Icc.image hσc).isClosed).union (isClosed_le continuous_const hgc)
  have hrange : range σ ⊆ R := by
    rintro _ ⟨t, rfl⟩
    rcases lt_or_ge t (min T 0) with h1 | h1
    · exact Or.inl (Or.inl (hT t (h1.le.trans (min_le_left _ _)) (h1.le.trans (min_le_right _ _))))
    rcases le_total t δ with h2 | h2
    · exact Or.inl (Or.inr ⟨t, ⟨h1, h2⟩, rfl⟩)
    · exact Or.inr (hmono h2)
  refine Disjoint.mono_left (closure_minimal hrange hR) (disjoint_left.2 fun q hq hqZ => ?_)
  rcases hq with (hq | ⟨t, ht, rfl⟩) | hq
  · exact hUZ hq hqZ
  · rcases le_or_gt t 0 with h0 | h0
    · exact hdown t h0 hqZ
    · exact (hδpos t ⟨h0, ht.2⟩).not_ge hqZ.1
  · exact ((hδpos δ (right_mem_Ioc.2 hδ)).trans_le hq).not_ge hqZ.1

namespace SideData

variable (P : SideData D D')

/-- What lies below the level, at the boundary or on orbits of the first flow meeting the surface
away from the circles. -/
def zone : Set M :=
  {q | D.height q ≤ 0 ∧ (D.height q ≤ P.c ∨ q ∈ (𝓡∂ 3).boundary M ∨
    ∃ t, D.height (P.Θ t q) = 0 ∧ P.Θ t q ∉ P.nearCircles)}

/-- The same for the second flow. -/
def zone' : Set M :=
  {q | D'.height q ≤ 0 ∧ (D'.height q ≤ P.c ∨ q ∈ (𝓡∂ 3).boundary M ∨
    ∃ t, D'.height (P.Θ' t q) = 0 ∧ P.Θ' t q ∉ P.nearCircles)}

/-- What lies below the level, at the boundary or over the outside of the compact part. -/
def farZone : Set M :=
  {q | D.height q ≤ 0 ∧ (D.height q ≤ P.c ∨ q ∈ (𝓡∂ 3).boundary M ∨
    ∃ t, D.height (P.Θ t q) = 0 ∧ P.Θ t q ∉ P.nearCore)}

/-- The first zone is closed. -/
theorem isClosed_zone : IsClosed P.zone :=
  P.side.isClosed_outside P.isOpen_nearCircles P.circle_subset

/-- The second zone is closed. -/
theorem isClosed_zone' : IsClosed P.zone' :=
  P.side'.isClosed_outside P.isOpen_nearCircles P.circle_subset

/-- The common part is closed. -/
theorem isClosed_farZone : IsClosed P.farZone :=
  P.side.isClosed_outside P.isOpen_nearCore P.circle_subset_nearCore

/-- The trajectories of the first diagram through the circles avoid its zone. -/
theorem disjoint_closure_trajectory {z : D.Surface} (hz : z ∈ Manifold3.circleSet D.lower)
    {σ : ℝ → M} (hσ : IsMIntegralCurve σ D.field) (hσ0 : σ 0 = D.inclusion z) :
    Disjoint (closure (range σ)) P.zone := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 hz
  exact disjoint_closure_outside D P.side P.c_lt P.eq_field P.isOpen_nearCircles P.circle_subset
    ⟨z, hi, rfl⟩ hσ hσ0

/-- The trajectories of the second diagram through the circles avoid its zone. -/
theorem disjoint_closure_trajectory' {z : D.Surface} (hz : z ∈ Manifold3.circleSet D.lower)
    {σ : ℝ → M} (hσ : IsMIntegralCurve σ D'.field) (hσ0 : σ 0 = D.inclusion z) :
    Disjoint (closure (range σ)) P.zone' := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 hz
  refine disjoint_closure_outside D' P.side' P.c_lt' (fun q h1 h0 => ?_) P.isOpen_nearCircles
    P.circle_subset ⟨z, hi, rfl⟩ hσ hσ0
  refine P.eq_field' q ?_ ((P.height_nonpos q).1 h0)
  by_contra hlt
  linarith [P.height_eq (q := q) (by linarith [P.lt_b])]

/-- An interior point of the common part above the level is on an orbit over the outside. -/
theorem exists_outside_of_mem_farZone {q : M} (hq : q ∈ P.farZone) (hc : P.c < D.height q)
    (hqi : q ∈ (𝓡∂ 3).interior M) :
    ∃ z ∉ interior P.core, ∃ t, P.Θ t (D.inclusion z) = q := by
  rcases hq.2 with h | h | ⟨t, ht, htO⟩
  · exact absurd h hc.not_ge
  · rw [← ModelWithCorners.compl_interior] at h
    exact absurd hqi h
  · obtain ⟨z, hz⟩ := P.side.range_eq.symm.subset
      ⟨(P.side.flow.mem_interior_iff t q).2 hqi, ht⟩
    refine ⟨z, fun h => htO ?_, -t, ?_⟩
    · rw [← hz]
      exact P.preimage_nearCore.symm.subset h
    · rw [hz, P.side.flow.flow_neg_flow]

/-- The common part is in the first zone. -/
theorem farZone_subset : P.farZone ⊆ P.zone := fun q hq => by
  by_cases hc : D.height q ≤ P.c
  · exact ⟨hq.1, Or.inl hc⟩
  by_cases hqb : q ∈ (𝓡∂ 3).boundary M
  · exact ⟨hq.1, Or.inr (Or.inl hqb)⟩
  obtain ⟨z, hz, t, rfl⟩ := P.exists_outside_of_mem_farZone hq (not_le.1 hc)
    (by rwa [← ModelWithCorners.compl_boundary])
  refine ⟨hq.1, Or.inr (Or.inr ⟨-t, ?_, ?_⟩)⟩
  · rw [P.side.flow.flow_neg_flow, (inclusion_mem D z).2]
  · rw [P.side.flow.flow_neg_flow]
    exact fun h => hz (P.nearCircles_subset h)

/-- The common part is in the second zone. -/
theorem farZone_subset' : P.farZone ⊆ P.zone' := fun q hq => by
  refine ⟨(P.height_nonpos q).2 hq.1, ?_⟩
  by_cases hc : D.height q ≤ P.c
  · exact Or.inl ((P.height_eq (hc.trans P.lt_b.le)).trans_le hc)
  by_cases hqb : q ∈ (𝓡∂ 3).boundary M
  · exact Or.inr (Or.inl hqb)
  obtain ⟨z, hz, t, rfl⟩ := P.exists_outside_of_mem_farZone hq (not_le.1 hc)
    (by rwa [← ModelWithCorners.compl_boundary])
  refine Or.inr (Or.inr ⟨-t, ?_, ?_⟩) <;>
    rw [← (P.agree z hz t (not_le.1 hc).le hq.1).1, P.side'.flow.flow_neg_flow]
  · exact (P.side'.range_eq.subset (mem_range_self z)).2
  · exact fun h => hz (P.nearCircles_subset h)

/-- Along the segment the fields have no zero on the common part. -/
theorem segment_ne_zero_farZone {q : M} (hq : q ∈ P.farZone) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) • D.field q + t • D'.field q ≠ 0 := by
  by_cases hqb : q ∈ (𝓡∂ 3).boundary M
  · have hne : ∀ E : BalancedDiagram γ, E.field q ≠ 0 := fun E h0 => by
      rw [← ModelWithCorners.compl_interior] at hqb
      rcases (E.isGradientLike.2.2.2.1 q).1 h0 with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact hqb (E.isGradientLike.2.2.2.2.1 i).1.1
      · exact hqb (E.isGradientLike.2.2.2.2.2.1 j).1.1
    exact SuturedManifold.IsBoundaryVector.segment_ne_zero ⟨hqb, by simp [D.tori_eq_empty]⟩
      (D.isGradientLike.2.2.2.2.2.2.2.2 q) (hne D) (D'.isGradientLike.2.2.2.2.2.2.2.2 q) ht
  have hqi : q ∈ (𝓡∂ 3).interior M := by rwa [← ModelWithCorners.compl_boundary]
  rcases le_or_gt (D.height q) P.c with hc | hc
  · refine P.segment_ne_zero_bottom hc (fun h0 => ?_) (fun h0 => ?_) ht
    · rcases (D.isGradientLike.2.2.2.1 q).1 h0 with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact (P.c_lt i).not_ge hc
      · linarith [(D.isGradientLike.2.2.2.2.2.1 j).2, P.c_neg]
    · have hc' : D'.height q = D.height q := P.height_eq (hc.trans P.lt_b.le)
      rcases (D'.isGradientLike.2.2.2.1 q).1 h0 with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · obtain ⟨k, hk⟩ := P.range_zero.symm.subset (mem_range_self i)
        exact (P.c_lt' k).not_ge (hk ▸ (hc'.trans_le hc))
      · linarith [(D'.isGradientLike.2.2.2.2.2.1 j).2, P.c_neg]
  · obtain ⟨z, hz, u, rfl⟩ := P.exists_outside_of_mem_farZone hq hc hqi
    rw [(P.agree z hz u hc.le hq.1).2, ← add_smul, sub_add_cancel, one_smul]
    intro h0
    rw [← P.eq_field _ hc.le hq.1] at h0
    exact P.side.flow.field_flow_ne_zero
      (P.side.field_ne_zero_of_eq_zero (inclusion_mem D z).2) u h0

end SideData

end FarFloer.Sutured

end

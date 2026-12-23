import Canon.Knot.Complement
import Canon.Lemmas.Knot.TubeTopology

/-!
# The boundary of a tubular neighbourhood and of the exterior

Let `T : Knot.Tube L` be a tubular neighbourhood of a link in a 3-manifold `M`, Hausdorff where
closures are taken.  The closed tubular neighbourhood is the closure of the open one and the open one is the interior of
the closed one (`Knot.Tube.closure_openTube`, `Knot.Tube.interior_closedTube`); the exterior is
the closure of the complement of the closed neighbourhood (`Knot.Tube.closure_compl_closedTube`)
and its interior is that complement (`Knot.Tube.interior_exterior`).  The open neighbourhood, the
closed neighbourhood and the exterior have the same topological boundary, the union of the
boundary tori (`Knot.Tube.frontier_openTube`, `Knot.Tube.frontier_closedTube`,
`Knot.Tube.frontier_exterior`), and each boundary torus is homeomorphic to the torus `S¹ × S¹`
(`Knot.Tube.nonempty_homeomorph_boundaryTorus`).  In a compact manifold the exterior is compact
(`Knot.Tube.isCompact_exterior`).

The complement `M − L` is homeomorphic to the interior of the exterior `M − N(L)`
(`Knot.Tube.nonempty_complement_homeomorph_interior_exterior`): the homeomorphism pushes the
punctured discs of the tube radially onto the complements of the closed unit discs, and is the
identity outside the discs of radius `2`.  It is built from `Knot.Tube.radial`, the radial map
`w ↦ (ρ ‖w‖ / ‖w‖) w` of the plane with profile `ρ`, and `Knot.Tube.push`, the map of `M` that
applies a map of the plane to the disc coordinate of the points of a tube and fixes the other
points.
-/

open scoped Manifold ContDiff Topology
open Set Metric

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- A point `T i (t, w)` lies in the closed tubular neighbourhood exactly if `‖w‖ ≤ 1`. -/
theorem apply_mem_closedTube_iff (T : Tube L) {i : Fin n} {t : ℝ} {w : ℂ} :
    T i (t, w) ∈ T.closedTube ↔ ‖w‖ ≤ 1 := by
  constructor
  · intro h
    obtain ⟨k, ⟨s, w'⟩, ⟨-, hw'⟩, h'⟩ := mem_iUnion.1 h
    rw [(T.injective h').2.1] at hw'
    simpa using hw'
  · intro h
    exact mem_iUnion.2 ⟨i, (t, w), ⟨mem_univ _, by simpa using h⟩, rfl⟩

/-- The part of a solid torus of a tube over a closed disc of any radius is compact. -/
theorem isCompact_image_closedBall (T : Tube L) (i : Fin n) (R : ℝ) :
    IsCompact (T i '' (univ ×ˢ closedBall (0 : ℂ) R)) := by
  have h : T i '' (univ ×ˢ closedBall (0 : ℂ) R) =
      (fun x : Circle × ℂ => T i ((1 : ℤ) * Complex.arg (x.1 : ℂ), x.2)) ''
        (univ ×ˢ closedBall (0 : ℂ) R) := by
    ext x
    constructor
    · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
      refine ⟨(Circle.exp t, w), ⟨mem_univ _, hw⟩, ?_⟩
      simpa using T.apply_arg_exp i t w
    · rintro ⟨⟨v, w⟩, ⟨-, hw⟩, rfl⟩
      exact ⟨(_, w), ⟨mem_univ _, hw⟩, rfl⟩
  rw [h]
  exact (isCompact_univ.prod (isCompact_closedBall 0 R)).image (T.continuous_apply_int_mul_arg i 1)

/-- The open tubular neighbourhood is the interior of the closed one. -/
theorem interior_closedTube (T : Tube L) : interior T.closedTube = T.openTube := by
  have hsub : T.openTube ⊆ T.closedTube := by
    rw [T.closedTube_eq]
    exact subset_union_left
  refine Subset.antisymm ?_ (interior_maximal hsub T.isOpen_openTube)
  intro x hx
  obtain ⟨i, ⟨t, w⟩, -, rfl⟩ :
      ∃ i, ∃ p ∈ (univ ×ˢ closedBall (0 : ℂ) 1 : Set (ℝ × ℂ)), T i p = x := by
    simpa [closedTube] using interior_subset hx
  rw [T.apply_mem_openTube_iff]
  by_contra hw
  -- points `T i (t, (1 + δ) w)` with small `δ > 0` lie in the interior, but outside the tube
  have hc : Continuous fun δ : ℝ => T i (t, (1 + δ) • w) := (T.continuous i).comp (by fun_prop)
  have hmem : (0 : ℝ) ∈ (fun δ : ℝ => T i (t, (1 + δ) • w)) ⁻¹' interior T.closedTube := by
    simpa using hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_interior.preimage hc) 0 hmem
  have hδ : (ε / 2 : ℝ) ∈ ball (0 : ℝ) ε := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have h1 : ‖(1 + ε / 2) • w‖ ≤ 1 := T.apply_mem_closedTube_iff.1 (interior_subset (hball hδ))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at h1
  have h2 : 1 ≤ ‖w‖ := not_lt.1 hw
  nlinarith

/-- In a compact manifold, the exterior of a link with respect to a tube is compact. -/
theorem isCompact_exterior [CompactSpace M] (T : Tube L) : IsCompact T.exterior :=
  T.isClosed_exterior.isCompact

/-- The exterior is the closure of the complement of the closed tubular neighbourhood. -/
theorem closure_compl_closedTube (T : Tube L) : closure T.closedTubeᶜ = T.exterior := by
  rw [closure_compl, T.interior_closedTube, exterior]

section Hausdorff

variable [T2Space M]

/-- In a Hausdorff manifold, the closed tubular neighbourhood given by a tube is closed. -/
theorem isClosed_closedTube (T : Tube L) : IsClosed T.closedTube :=
  T.isCompact_closedTube.isClosed

/-- The closed tubular neighbourhood is the closure of the open one. -/
theorem closure_openTube (T : Tube L) : closure T.openTube = T.closedTube := by
  have hsub : T.openTube ⊆ T.closedTube := by
    rw [T.closedTube_eq]
    exact subset_union_left
  refine Subset.antisymm (closure_minimal hsub T.isClosed_closedTube) ?_
  intro x hx
  obtain ⟨i, p, hp, rfl⟩ : ∃ i, ∃ p ∈ (univ ×ˢ closedBall (0 : ℂ) 1 : Set (ℝ × ℂ)), T i p = x := by
    simpa [closedTube] using hx
  have h1 : p ∈ closure (univ ×ˢ ball (0 : ℂ) 1 : Set (ℝ × ℂ)) := by
    rw [closure_prod_eq, closure_univ, closure_ball (0 : ℂ) one_ne_zero]
    exact hp
  have h2 : T i p ∈ closure (T i '' (univ ×ˢ ball (0 : ℂ) 1)) :=
    image_closure_subset_closure_image (T.continuous i) (mem_image_of_mem _ h1)
  exact closure_mono (subset_iUnion (fun i => T i '' (univ ×ˢ ball (0 : ℂ) 1)) i) h2

/-- The interior of the exterior is the complement of the closed tubular neighbourhood. -/
theorem interior_exterior (T : Tube L) : interior T.exterior = T.closedTubeᶜ := by
  rw [exterior, interior_compl, T.closure_openTube]

/-- The topological boundary of the open tubular neighbourhood is the union of the boundary
tori. -/
theorem frontier_openTube (T : Tube L) : frontier T.openTube = ⋃ i, T.boundaryTorus i := by
  rw [frontier, T.closure_openTube, T.isOpen_openTube.interior_eq, ← T.exterior_inter_closedTube,
    exterior, inter_comm]
  rfl

/-- The topological boundary of the closed tubular neighbourhood is the union of the boundary
tori. -/
theorem frontier_closedTube (T : Tube L) : frontier T.closedTube = ⋃ i, T.boundaryTorus i := by
  rw [frontier, T.isClosed_closedTube.closure_eq, T.interior_closedTube,
    ← T.exterior_inter_closedTube, exterior, inter_comm]
  rfl

/-- The topological boundary of the exterior is the union of the boundary tori. -/
theorem frontier_exterior (T : Tube L) : frontier T.exterior = ⋃ i, T.boundaryTorus i := by
  rw [exterior, frontier_compl, T.frontier_openTube]

/-- Each boundary torus of a tube is homeomorphic to the torus `S¹ × S¹`. -/
theorem nonempty_homeomorph_boundaryTorus (T : Tube L) (i : Fin n) :
    Nonempty (T.boundaryTorus i ≃ₜ Circle × Circle) := by
  have hc' : Continuous fun x : Circle × Circle => (x.2, (x.1 : ℂ)) := by fun_prop
  have hc : Continuous fun x : Circle × Circle =>
      T i ((1 : ℤ) * Complex.arg (x.2 : ℂ), (x.1 : ℂ)) :=
    (T.continuous_apply_int_mul_arg i 1).comp hc'
  have hinj : Function.Injective fun x : Circle × Circle =>
      T i ((1 : ℤ) * Complex.arg (x.2 : ℂ), (x.1 : ℂ)) := by
    intro x y h
    obtain ⟨-, h2, m, hm⟩ := T.injective h
    refine Prod.ext (Circle.ext h2) ?_
    rw [← Circle.exp_arg x.2, ← Circle.exp_arg y.2]
    exact Circle.exp_eq_exp.2 ⟨m, by simp only [Int.cast_one, one_mul] at hm; linarith⟩
  have hrange : range (fun x : Circle × Circle =>
      T i ((1 : ℤ) * Complex.arg (x.2 : ℂ), (x.1 : ℂ))) = T.boundaryTorus i := by
    ext x
    constructor
    · rintro ⟨⟨u, v⟩, rfl⟩
      exact T.apply_mem_boundaryTorus_iff.2 ⟨rfl, Circle.norm_coe u⟩
    · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
      have hw' : ‖w‖ = 1 := by simpa using hw
      refine ⟨(⟨w, mem_sphere_zero_iff_norm.2 hw'⟩, Circle.exp t), ?_⟩
      simpa using T.apply_arg_exp i t w
  exact ⟨((hc.isClosedEmbedding hinj).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hrange)).symm⟩

end Hausdorff

/-! ### The complement is homeomorphic to the interior of the exterior -/

/-- The radial map of the plane with profile `ρ`: the point `w` is moved along its ray to the
point of norm `ρ ‖w‖`; the origin is fixed. -/
noncomputable def radial (ρ : ℝ → ℝ) (w : ℂ) : ℂ := (ρ ‖w‖ / ‖w‖) • w

/-- The radial map with profile `ρ` sends a point `w ≠ 0` to a point of norm `ρ ‖w‖`. -/
theorem norm_radial {ρ : ℝ → ℝ} {w : ℂ} (hw : w ≠ 0) (hρ : 0 ≤ ρ ‖w‖) :
    ‖radial ρ w‖ = ρ ‖w‖ := by
  have h : 0 < ‖w‖ := norm_pos_iff.2 hw
  rw [radial, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hρ h.le),
    div_mul_cancel₀ _ h.ne']

/-- A radial map whose profile is the identity at `‖w‖` fixes `w`. -/
theorem radial_of_eq {ρ : ℝ → ℝ} {w : ℂ} (h : ρ ‖w‖ = ‖w‖) : radial ρ w = w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [radial]
  · rw [radial, h, div_self (norm_ne_zero_iff.2 hw), one_smul]

/-- The composition of two radial maps at a point `w ≠ 0` is the point of the ray of `w` of
norm `σ (ρ ‖w‖)`. -/
theorem radial_radial {ρ σ : ℝ → ℝ} {w : ℂ} (hw : w ≠ 0) (hρ : 0 < ρ ‖w‖) :
    radial σ (radial ρ w) = (σ (ρ ‖w‖) / ‖w‖) • w := by
  have h : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h1 : ‖radial ρ w‖ = ρ ‖w‖ := norm_radial hw hρ.le
  have h2 : radial σ (radial ρ w) = (σ (ρ ‖w‖) / ρ ‖w‖) • radial ρ w := by
    rw [radial, h1]
  rw [h2, radial, smul_smul]
  congr 1
  field_simp

/-- A radial map with continuous profile is continuous away from the origin. -/
theorem continuousAt_radial {ρ : ℝ → ℝ} (hρ : Continuous ρ) {w : ℂ} (hw : w ≠ 0) :
    ContinuousAt (radial ρ) w :=
  (((hρ.comp continuous_norm).continuousAt).div continuous_norm.continuousAt
    (norm_ne_zero_iff.2 hw)).smul continuousAt_id

/-- The map of `M` obtained from a tube and a map `φ` of the plane: a point `T i (t, w)` of the
tube goes to `T i (t, φ w)`, and the points outside the image of the tube are fixed. -/
noncomputable def push (T : Tube L) (φ : ℂ → ℂ) (x : M) : M :=
  @dite M (∃ i, ∃ p : ℝ × ℂ, T i p = x) (Classical.propDecidable _)
    (fun h => T h.choose (h.choose_spec.choose.1, φ h.choose_spec.choose.2)) (fun _ => x)

/-- The push of a tube by `φ` sends `T i (t, w)` to `T i (t, φ w)`. -/
theorem push_apply (T : Tube L) (φ : ℂ → ℂ) (i : Fin n) (t : ℝ) (w : ℂ) :
    T.push φ (T i (t, w)) = T i (t, φ w) := by
  have h : ∃ j, ∃ p : ℝ × ℂ, T j p = T i (t, w) := ⟨i, (t, w), rfl⟩
  have hs : T h.choose (h.choose_spec.choose.1, h.choose_spec.choose.2) = T i (t, w) :=
    h.choose_spec.choose_spec
  obtain ⟨h1, h2, k, hk⟩ := T.injective hs
  rw [push, dif_pos h, T.apply_eq_iff]
  exact ⟨h1, by rw [h2], k, hk⟩

/-- The push of a tube fixes the points outside the image of the tube. -/
theorem push_of_forall_ne (T : Tube L) (φ : ℂ → ℂ) {x : M} (hx : ∀ i, ∀ p : ℝ × ℂ, T i p ≠ x) :
    T.push φ x = x := by
  have h : ¬ ∃ i, ∃ p : ℝ × ℂ, T i p = x := by
    rintro ⟨i, p, hp⟩
    exact hx i p hp
  rw [push, dif_neg h]

/-- The push of a tube by `φ` is continuous at the point `T i (t, w)` if `φ` is continuous
at `w`. -/
theorem continuousAt_push_apply (T : Tube L) {φ : ℂ → ℂ} (i : Fin n) (t : ℝ) {w : ℂ}
    (hφ : ContinuousAt φ w) : ContinuousAt (T.push φ) (T i (t, w)) := by
  have h1 : ContinuousAt (fun p : ℝ × ℂ => T i (p.1, φ p.2)) (t, w) := by
    have h2 : ContinuousAt (fun p : ℝ × ℂ => (p.1, φ p.2)) (t, w) :=
      continuousAt_fst.prodMk (ContinuousAt.comp (f := Prod.snd) (x := ((t, w) : ℝ × ℂ)) hφ
        continuousAt_snd)
    exact ContinuousAt.comp (f := fun p : ℝ × ℂ => (p.1, φ p.2)) (x := ((t, w) : ℝ × ℂ))
      (T.continuous i).continuousAt h2
  have h3 : T.push φ ∘ T i = fun p : ℝ × ℂ => T i (p.1, φ p.2) :=
    funext fun p => T.push_apply φ i p.1 p.2
  rw [ContinuousAt]
  refine Filter.Tendsto.mono_left ?_ ((T.isOpenMap i).nhds_le (t, w))
  rw [Filter.tendsto_map'_iff, h3, T.push_apply]
  exact h1

/-- The push of a tube by a map `φ` that is the identity outside the disc of radius `R` is
continuous at every point that does not lie over that disc. -/
theorem continuousAt_push_of_forall_ne [T2Space M] (T : Tube L) {φ : ℂ → ℂ} {R : ℝ}
    (hφ : ∀ w, R < ‖w‖ → φ w = w) {x : M} (hx : ∀ i t w, ‖w‖ ≤ R → T i (t, w) ≠ x) :
    ContinuousAt (T.push φ) x := by
  have hC : IsClosed (⋃ i, T i '' (univ ×ˢ closedBall (0 : ℂ) R)) :=
    (isCompact_iUnion fun i => T.isCompact_image_closedBall i R).isClosed
  have hxC : x ∈ (⋃ i, T i '' (univ ×ˢ closedBall (0 : ℂ) R))ᶜ := by
    rw [mem_compl_iff, mem_iUnion]
    rintro ⟨i, ⟨t, w⟩, ⟨-, hw⟩, h⟩
    exact hx i t w (mem_closedBall_zero_iff.1 hw) h
  have heq : ∀ y ∈ (⋃ i, T i '' (univ ×ˢ closedBall (0 : ℂ) R))ᶜ, y = T.push φ y := by
    intro y hy
    by_cases h : ∃ i, ∃ p : ℝ × ℂ, T i p = y
    · obtain ⟨i, ⟨t, w⟩, rfl⟩ := h
      rw [T.push_apply, hφ w]
      by_contra hw
      exact hy (mem_iUnion.2 ⟨i, (t, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 (not_lt.1 hw)⟩,
        rfl⟩)
    · exact (T.push_of_forall_ne φ fun i p hp => h ⟨i, p, hp⟩).symm
  exact continuousAt_id.congr (Filter.eventuallyEq_of_mem (hC.isOpen_compl.mem_nhds hxC) heq)

/-- The complement of a link is homeomorphic to the interior of its exterior with respect to any
tube. -/
theorem nonempty_complement_homeomorph_interior_exterior [T2Space M] (T : Tube L) :
    Nonempty (L.complement ≃ₜ interior T.exterior) := by
  rw [T.interior_exterior]
  -- the profiles of the radial maps pushing outwards and inwards
  set ρ : ℝ → ℝ := fun r => max r (1 + r / 2) with hρdef
  set σ : ℝ → ℝ := fun s => min s (2 * (s - 1)) with hσdef
  have hρc : Continuous ρ := by fun_prop
  have hσc : Continuous σ := by fun_prop
  have hρ1 : ∀ r : ℝ, 0 < r → 1 < ρ r := fun r hr =>
    lt_max_of_lt_right (by linarith)
  have hρ2 : ∀ r : ℝ, 2 ≤ r → ρ r = r := fun r hr => max_eq_left (by linarith)
  have hσ1 : ∀ s : ℝ, 1 < s → 0 < σ s := fun s hs => lt_min (by linarith) (by linarith)
  have hσ2 : ∀ s : ℝ, 2 ≤ s → σ s = s := fun s hs => min_eq_left (by linarith)
  have hσρ : ∀ r : ℝ, 0 < r → σ (ρ r) = r := by
    intro r hr
    rcases le_total 2 r with h | h
    · rw [hρ2 r h, hσ2 r h]
    · have h1 : ρ r = 1 + r / 2 := max_eq_right (by linarith)
      rw [h1]
      exact (min_eq_right (by linarith)).trans (by ring)
  have hρσ : ∀ s : ℝ, 1 < s → ρ (σ s) = s := by
    intro s hs
    rcases le_total 2 s with h | h
    · rw [hσ2 s h, hρ2 s h]
    · have h1 : σ s = 2 * (s - 1) := min_eq_right (by linarith)
      rw [h1]
      exact (max_eq_right (by linarith)).trans (by ring)
  -- points of the link and of the closed tube in terms of the disc coordinate
  have hmem : ∀ i t, T i (t, 0) ∈ L.carrier := fun i t => by
    rw [T.core i t]
    exact mem_iUnion.2 ⟨i, mem_range_self t⟩
  have hcar : ∀ i t w, T i (t, w) ∈ L.carrierᶜ → w ≠ 0 := by
    rintro i t w h rfl
    exact h (hmem i t)
  have hout : ∀ x ∈ L.carrierᶜ, T.push (radial ρ) x ∈ T.closedTubeᶜ := by
    intro x hx
    by_cases h : ∃ i, ∃ p : ℝ × ℂ, T i p = x
    · obtain ⟨i, ⟨t, w⟩, rfl⟩ := h
      have hw : w ≠ 0 := hcar i t w hx
      have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
      rw [T.push_apply, mem_compl_iff, T.apply_mem_closedTube_iff,
        norm_radial hw (zero_le_one.trans (hρ1 _ hw').le), not_le]
      exact hρ1 _ hw'
    · rw [T.push_of_forall_ne _ fun i p hp => h ⟨i, p, hp⟩]
      intro hx'
      obtain ⟨i, p, -, hp⟩ : ∃ i, ∃ p ∈ (univ ×ˢ closedBall (0 : ℂ) 1 : Set (ℝ × ℂ)),
          T i p = x := by
        simpa [closedTube] using hx'
      exact h ⟨i, p, hp⟩
  have hin : ∀ x ∈ T.closedTubeᶜ, T.push (radial σ) x ∈ L.carrierᶜ := by
    intro x hx
    by_cases h : ∃ i, ∃ p : ℝ × ℂ, T i p = x
    · obtain ⟨i, ⟨t, w⟩, rfl⟩ := h
      have hw1 : 1 < ‖w‖ := not_le.1 fun hle => hx (T.apply_mem_closedTube_iff.2 hle)
      have hw : w ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans hw1)
      rw [T.push_apply]
      intro hmem
      obtain ⟨j, s, hjs⟩ : ∃ j s, L j s = T i (t, radial σ w) := by
        simpa [Link.carrier] using hmem
      rw [← T.core j s] at hjs
      have h0 : radial σ w = 0 := (T.injective hjs).2.1.symm
      have h1 : ‖radial σ w‖ = σ ‖w‖ := norm_radial hw (hσ1 _ hw1).le
      rw [h0, norm_zero] at h1
      exact (hσ1 _ hw1).ne h1
    · rw [T.push_of_forall_ne _ fun i p hp => h ⟨i, p, hp⟩]
      intro hmem
      obtain ⟨j, s, hjs⟩ : ∃ j s, L j s = x := by simpa [Link.carrier] using hmem
      exact h ⟨j, (s, 0), (T.core j s).trans hjs⟩
  have hleft : ∀ x ∈ L.carrierᶜ, T.push (radial σ) (T.push (radial ρ) x) = x := by
    intro x hx
    by_cases h : ∃ i, ∃ p : ℝ × ℂ, T i p = x
    · obtain ⟨i, ⟨t, w⟩, rfl⟩ := h
      have hw : w ≠ 0 := hcar i t w hx
      have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
      rw [T.push_apply, T.push_apply, radial_radial hw (zero_lt_one.trans (hρ1 _ hw')),
        hσρ _ hw', div_self hw'.ne', one_smul]
    · rw [T.push_of_forall_ne _ fun i p hp => h ⟨i, p, hp⟩,
        T.push_of_forall_ne _ fun i p hp => h ⟨i, p, hp⟩]
  have hright : ∀ x ∈ T.closedTubeᶜ, T.push (radial ρ) (T.push (radial σ) x) = x := by
    intro x hx
    by_cases h : ∃ i, ∃ p : ℝ × ℂ, T i p = x
    · obtain ⟨i, ⟨t, w⟩, rfl⟩ := h
      have hw1 : 1 < ‖w‖ := not_le.1 fun hle => hx (T.apply_mem_closedTube_iff.2 hle)
      have hw' : 0 < ‖w‖ := zero_lt_one.trans hw1
      have hw : w ≠ 0 := norm_pos_iff.1 hw'
      rw [T.push_apply, T.push_apply, radial_radial hw (hσ1 _ hw1), hρσ _ hw1,
        div_self hw'.ne', one_smul]
    · rw [T.push_of_forall_ne _ fun i p hp => h ⟨i, p, hp⟩,
        T.push_of_forall_ne _ fun i p hp => h ⟨i, p, hp⟩]
  -- continuity of the two pushes
  have hcont : ∀ {τ : ℝ → ℝ}, Continuous τ → (∀ r : ℝ, 2 ≤ r → τ r = r) → ∀ x : M,
      (∀ i t, T i (t, 0) ≠ x) → ContinuousAt (T.push (radial τ)) x := by
    intro τ hτ hτ2 x hx
    by_cases h : ∃ i, ∃ p : ℝ × ℂ, T i p = x
    · obtain ⟨i, ⟨t, w⟩, rfl⟩ := h
      have hw : w ≠ 0 := by
        rintro rfl
        exact hx i t rfl
      exact T.continuousAt_push_apply i t (continuousAt_radial hτ hw)
    · exact T.continuousAt_push_of_forall_ne (R := 2)
        (fun w hw => radial_of_eq (hτ2 _ hw.le)) fun i t w _ hp => h ⟨i, (t, w), hp⟩
  have hcout : ∀ x ∈ L.carrierᶜ, ContinuousAt (T.push (radial ρ)) x := fun x hx =>
    hcont hρc hρ2 x fun i t h => hx (h ▸ hmem i t)
  have hcin : ∀ x ∈ T.closedTubeᶜ, ContinuousAt (T.push (radial σ)) x := fun x hx =>
    hcont hσc hσ2 x fun i t h => hx (h ▸ T.apply_mem_closedTube_iff.2 (by simp))
  exact ⟨{
    toFun := fun x => ⟨T.push (radial ρ) x.1, hout x.1 x.2⟩
    invFun := fun x => ⟨T.push (radial σ) x.1, hin x.1 x.2⟩
    left_inv := fun x => Subtype.ext (hleft x.1 x.2)
    right_inv := fun x => Subtype.ext (hright x.1 x.2)
    continuous_toFun := Continuous.subtype_mk (continuous_iff_continuousAt.2 fun x =>
      (hcout x.1 x.2).comp continuous_subtype_val.continuousAt) _
    continuous_invFun := Continuous.subtype_mk (continuous_iff_continuousAt.2 fun x =>
      (hcin x.1 x.2).comp continuous_subtype_val.continuousAt) _ }⟩

end Knot.Tube

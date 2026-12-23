/-
The two maps of a trace into a smooth manifold.
-/
import Canon.Kirby.ZeroTrace
import Canon.Lemmas.Kirby.TraceBoundaryPoints

/-!
# The maps of the ball and of the handle of a 0-trace

A smooth manifold `W` that is the trace of a tube `T` of a knot comes with a map of the closed
ball and a map of the bidisc, smooth with bijective differential off the torus where the corner
was rounded.  They are bundled here, with their elementary properties.

## Main definitions and results

* `Kirby.TraceGluing T W`: the maps.
* `Kirby.IsZeroTrace.exists_traceGluing`: a 0-trace has them.
* `Kirby.TraceGluing.interior_cases`: an interior point comes from the open ball, from the open
  attaching region or from the open bidisc.
-/

open Set Metric Function
open scoped Manifold ContDiff Topology

namespace Kirby

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The point `T (arg a, b)` of `ℝ⁴`. -/
noncomputable def tubePoint (T : Knot.Tube K) (q : Circle × ℂ) : EuclideanSpace ℝ (Fin 4) :=
  T 0 (Complex.arg (q.1 : ℂ), q.2)

/-- The points `T (t, b)` with `‖b‖ ≤ r`, in `ℝ⁴`. -/
noncomputable def seamSet (T : Knot.Tube K) (r : ℝ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  tubePoint T '' (univ ×ˢ closedBall (0 : ℂ) r)

variable (T : Knot.Tube K)

/-- The point of the tube depends continuously on its coordinates. -/
theorem continuous_tubePoint : Continuous (tubePoint T) := by
  have h := T.continuous_apply_int_mul_arg 0 1
  simp only [Int.cast_one, one_mul] at h
  exact continuous_subtype_val.comp h

/-- The points of the tube lie on the unit sphere. -/
theorem norm_tubePoint (q : Circle × ℂ) : ‖tubePoint T q‖ = 1 :=
  mem_sphere_zero_iff_norm.1 (T 0 _).2

/-- At the angle `θ` the point of the tube is `T (θ, b)`. -/
theorem tubePoint_exp (θ : ℝ) (b : ℂ) : tubePoint T (Circle.exp θ, b) = T 0 (θ, b) :=
  congrArg Subtype.val (T.apply_arg_exp 0 θ b)

/-- Different coordinates give different points of the tube. -/
theorem injective_tubePoint : Injective (tubePoint T) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  obtain ⟨-, hb, k, hk⟩ := T.injective (Subtype.ext h)
  refine Prod.ext ?_ hb
  rw [← Circle.exp_arg a, ← Circle.exp_arg a', Circle.exp_eq_exp]
  exact ⟨k, by linarith⟩

/-- The closed tube of radius `r` is compact. -/
theorem isCompact_seamSet (r : ℝ) : IsCompact (seamSet T r) :=
  (isCompact_univ.prod (isCompact_closedBall 0 r)).image (continuous_tubePoint T)

/-- A point of the tube lies on the torus exactly when its disc coordinate has norm one. -/
theorem tubePoint_mem_boundaryTorus_iff (q : Circle × ℂ) :
    tubePoint T q ∈ Subtype.val '' T.boundaryTorus 0 ↔ ‖q.2‖ = 1 := by
  constructor
  · rintro ⟨_, ⟨⟨s, w⟩, ⟨-, hw⟩, rfl⟩, e⟩
    rw [← mem_sphere_zero_iff_norm.1 hw]
    exact congrArg norm (T.injective (Subtype.ext e)).2.1.symm
  · intro h
    exact ⟨_, ⟨(Complex.arg (q.1 : ℂ), q.2), ⟨mem_univ _, mem_sphere_zero_iff_norm.2 h⟩, rfl⟩, rfl⟩

/-- The maps of the ball and of the handle into a manifold that is the trace of the tube `T`. -/
structure TraceGluing (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    where
  /-- The manifold is the trace. -/
  toHomeomorph : Trace (attachingMap T) ≃ₜ W
  /-- The map of the ball. -/
  ball : EuclideanSpace ℝ (Fin 4) → W
  /-- The map of the handle. -/
  handle : ℂ × ℂ → W
  /-- The map of the ball is that of the trace. -/
  ball_eq : ∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
    ball p = toHomeomorph (Trace.ball (attachingMap T) p)
  /-- The map of the handle is that of the trace. -/
  handle_eq : ∀ q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1,
    handle ((q.1 : ℂ), (q.2 : ℂ)) = toHomeomorph (Trace.handle (attachingMap T) 0 q)
  /-- The map of the ball is a local diffeomorphism off the torus. -/
  ball_diffeo : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 \
      Subtype.val '' T.boundaryTorus 0,
    IsLocalDiffeomorphWithinAt (𝓡∂ 4) ball (closedBall 0 1) p
  /-- The map of the handle is a local diffeomorphism off the torus. -/
  handle_diffeo : ∀ q ∈ (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) \
      (sphere (0 : ℂ) 1 ×ˢ sphere (0 : ℂ) 1),
    IsLocalDiffeomorphWithinAt (𝓡∂ 4) handle (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) q

variable {T} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]

/-- A 0-trace is glued from the ball and one handle along a tube of zero framing. -/
theorem IsZeroTrace.exists_traceGluing [IsManifold (𝓡∂ 4) 1 W]
    {o : Manifold.Orientation (𝓡∂ 4) W} (h : IsZeroTrace K W o) :
    ∃ T : Knot.Tube K, (T.corePair 0).sphereLinkingNumber 0 1 = 0 ∧
      Nonempty (TraceGluing T W) := by
  obtain ⟨-, T, hlk, φ, g, η, hg, hη, hgd, hηd, -⟩ := h
  exact ⟨T, hlk, ⟨⟨φ, g, η, hg, hη, hgd, hηd⟩⟩⟩

namespace TraceGluing

variable (G : TraceGluing T W)

include G

/-- A trace is compact. -/
theorem compactSpace : CompactSpace W := by
  have : CompactSpace (Trace (attachingMap T)) := ⟨by
    rw [← (Trace.surjective_mk (attachingMap T)).range_eq]
    exact isCompact_range (Trace.continuous_mk _)⟩
  exact G.toHomeomorph.compactSpace

/-- A trace is Hausdorff. -/
theorem t2Space : T2Space W :=
  have := Trace.t2Space (attachingMap T) (continuous_attachingMap T)
  G.toHomeomorph.t2Space

/-- Every point of the trace comes from the closed ball or from the closed handle. -/
theorem exists_ball_or_handle (x : W) :
    (∃ p, ‖p‖ ≤ 1 ∧ G.ball p = x) ∨ ∃ q : ℂ × ℂ, ‖q.1‖ ≤ 1 ∧ ‖q.2‖ ≤ 1 ∧ G.handle q = x := by
  rcases Trace.exists_ball_or_handle (attachingMap T) (G.toHomeomorph.symm x) with
    ⟨p, hp⟩ | ⟨i, q, hq⟩
  · exact Or.inl ⟨p, mem_closedBall_zero_iff.1 p.2,
      by rw [G.ball_eq, hp, Homeomorph.apply_symm_apply]⟩
  · obtain rfl := Subsingleton.elim i 0
    exact Or.inr ⟨(q.1, q.2), mem_closedBall_zero_iff.1 q.1.2, mem_closedBall_zero_iff.1 q.2.2,
      by rw [G.handle_eq, hq, Homeomorph.apply_symm_apply]⟩

/-- The map of the ball is injective on the closed ball. -/
theorem injOn_ball : InjOn G.ball (closedBall 0 1) := fun p hp p' hp' e => by
  rw [G.ball_eq ⟨p, hp⟩, G.ball_eq ⟨p', hp'⟩] at e
  exact congrArg Subtype.val (Trace.ball_injective _ (G.toHomeomorph.injective e))

/-- The map of the handle is injective on the closed handle. -/
theorem injOn_handle : InjOn G.handle (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) := by
  intro q hq q' hq' e
  have e1 := G.handle_eq (⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩)
  have e2 := G.handle_eq (⟨q'.1, hq'.1⟩, ⟨q'.2, hq'.2⟩)
  have h := (Trace.handle_injective (attachingMap T) (attachingMap_injective T)
    (G.toHomeomorph.injective (e1.symm.trans (e.trans e2)))).2
  exact Prod.ext (congrArg (fun z => (z.1 : ℂ)) h) (congrArg (fun z => (z.2 : ℂ)) h)

/-- The map of the ball is continuous on the closed ball. -/
theorem continuousOn_ball : ContinuousOn G.ball (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (G.toHomeomorph.continuous.comp (Trace.continuous_ball _)).congr fun p => (G.ball_eq p).symm

/-- The map of the handle is continuous on the closed handle. -/
theorem continuousOn_handle :
    ContinuousOn G.handle (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : Continuous fun q : ↥(closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) =>
      G.toHomeomorph (Trace.handle (attachingMap T) 0
        (⟨(q : ℂ × ℂ).1, q.2.1⟩, ⟨(q : ℂ × ℂ).2, q.2.2⟩)) :=
    G.toHomeomorph.continuous.comp ((Trace.continuous_handle _ 0).comp (by fun_prop))
  exact h.congr fun q => (G.handle_eq (⟨(q : ℂ × ℂ).1, q.2.1⟩, ⟨(q : ℂ × ℂ).2, q.2.2⟩)).symm

/-- A point of the ball is identified with one of the handle exactly along the attaching tube. -/
theorem ball_eq_handle_iff {p : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ ≤ 1) {q : ℂ × ℂ}
    (h1 : ‖q.1‖ ≤ 1) (h2 : ‖q.2‖ ≤ 1) :
    G.ball p = G.handle q ↔ ∃ a : Circle, (a : ℂ) = q.1 ∧ p = tubePoint T (a, q.2) := by
  have e1 := G.ball_eq ⟨p, mem_closedBall_zero_iff.2 hp⟩
  have e2 := G.handle_eq (⟨q.1, mem_closedBall_zero_iff.2 h1⟩, ⟨q.2, mem_closedBall_zero_iff.2 h2⟩)
  rw [e1, e2, G.toHomeomorph.injective.eq_iff, Trace.ball_eq_handle_iff_exists]
  constructor
  · rintro ⟨h, e⟩
    exact ⟨⟨q.1, mem_sphere_zero_iff_norm.2 h⟩, rfl, e⟩
  · rintro ⟨a, ha, rfl⟩
    have hn : ‖q.1‖ = 1 := by rw [← ha]; exact a.norm_coe
    refine ⟨hn, ?_⟩
    simp only [tubePoint, attachingMap, ha]

/-- The attaching tube is glued to the attaching region of the handle. -/
theorem ball_tubePoint {a : Circle} {b : ℂ} (hb : ‖b‖ ≤ 1) :
    G.ball (tubePoint T (a, b)) = G.handle ((a : ℂ), b) :=
  (G.ball_eq_handle_iff (norm_tubePoint T _).le a.norm_coe.le hb).2 ⟨a, rfl, rfl⟩

/-- No point of the ball is identified with a handle point whose first coordinate is interior. -/
theorem ball_ne_handle {p : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ ≤ 1) {q : ℂ × ℂ}
    (h1 : ‖q.1‖ < 1) (h2 : ‖q.2‖ ≤ 1) : G.ball p ≠ G.handle q := fun e => by
  obtain ⟨a, ha, -⟩ := (G.ball_eq_handle_iff hp h1.le h2).1 e
  rw [← ha, a.norm_coe] at h1
  exact lt_irrefl _ h1

variable [IsManifold (𝓡∂ 4) ∞ W]

/-- The surgered sphere lies in the boundary of the trace. -/
theorem surgeredSphere_subset_boundary :
    G.toHomeomorph '' Trace.surgeredSphere (attachingMap T) ⊆ (𝓡∂ 4).boundary W :=
  (image_surgeredSphere_subset_closure_boundary T G.toHomeomorph).trans <| by
    rw [TopManifold.boundary_eq_modelBoundary]
    exact (((𝓡∂ 4)).isClosed_boundary (n := ∞) (by simp)).closure_subset

/-- The free side of the handle lies in the boundary of the trace. -/
theorem handle_mem_boundary {q : ℂ × ℂ} (h1 : ‖q.1‖ ≤ 1) (h2 : ‖q.2‖ = 1) :
    G.handle q ∈ (𝓡∂ 4).boundary W :=
  G.surgeredSphere_subset_boundary ⟨_, Or.inr (mem_iUnion.2 ⟨0, (⟨q.1,
    mem_closedBall_zero_iff.2 h1⟩, ⟨q.2, mem_closedBall_zero_iff.2 h2.le⟩), h2, rfl⟩),
    (G.handle_eq _).symm⟩

/-- A trace has boundary points. -/
theorem boundary_nonempty : ((𝓡∂ 4).boundary W).Nonempty :=
  ⟨_, G.handle_mem_boundary (q := (0, 1)) (by simp) (by simp)⟩

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- A point off the surgered sphere comes from the open ball, the open attaching region or the
open bidisc. -/
theorem cases_of_notMem_surgeredSphere {x : W}
    (hx : x ∉ G.toHomeomorph '' Trace.surgeredSphere (attachingMap T)) :
    (∃ p, ‖p‖ < 1 ∧ G.ball p = x) ∨
      (∃ (a : Circle) (b : ℂ), ‖b‖ < 1 ∧ G.ball (tubePoint T (a, b)) = x) ∨
      ∃ q : ℂ × ℂ, ‖q.1‖ < 1 ∧ ‖q.2‖ < 1 ∧ G.handle q = x := by
  rcases G.exists_ball_or_handle x with ⟨p, hp, rfl⟩ | ⟨q, h1, h2, rfl⟩
  · rcases hp.lt_or_eq with hlt | heq
    · exact Or.inl ⟨p, hlt, rfl⟩
    · by_cases hext : (⟨p, mem_sphere_zero_iff_norm.2 heq⟩ :
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ Trace.exterior (attachingMap T)
      · exact absurd ⟨_, Or.inl ⟨_, hext, rfl⟩, (G.ball_eq ⟨p, mem_closedBall_zero_iff.2 hp⟩).symm⟩ hx
      · simp only [Trace.exterior, mem_ofPred_eq, not_forall, not_not] at hext
        obtain ⟨i, a, b, hb, e⟩ := hext
        obtain rfl := Subsingleton.elim i 0
        refine Or.inr (Or.inl ⟨a, b, hb, ?_⟩)
        have e' : tubePoint T (a, (b : ℂ)) = p := congrArg Subtype.val e
        rw [e']
  · rcases h2.lt_or_eq with hlt | heq
    · rcases h1.lt_or_eq with hlt1 | heq1
      · exact Or.inr (Or.inr ⟨q, hlt1, hlt, rfl⟩)
      · exact Or.inr (Or.inl ⟨⟨q.1, mem_sphere_zero_iff_norm.2 heq1⟩, q.2, hlt,
          G.ball_tubePoint h2⟩)
    · exact absurd ⟨_, Or.inr (mem_iUnion.2 ⟨0, (⟨q.1, mem_closedBall_zero_iff.2 h1⟩,
      ⟨q.2, mem_closedBall_zero_iff.2 heq.le⟩), heq, rfl⟩), (G.handle_eq _).symm⟩ hx

/-- An interior point comes from the open ball, the open attaching region or the open bidisc. -/
theorem interior_cases {x : W} (hx : x ∈ (𝓡∂ 4).interior W) :
    (∃ p, ‖p‖ < 1 ∧ G.ball p = x) ∨
      (∃ (a : Circle) (b : ℂ), ‖b‖ < 1 ∧ G.ball (tubePoint T (a, b)) = x) ∨
      ∃ q : ℂ × ℂ, ‖q.1‖ < 1 ∧ ‖q.2‖ < 1 ∧ G.handle q = x := by
  refine G.cases_of_notMem_surgeredSphere fun h => ?_
  rw [← ModelWithCorners.compl_boundary] at hx
  exact hx (G.surgeredSphere_subset_boundary h)

end TraceGluing

end Kirby

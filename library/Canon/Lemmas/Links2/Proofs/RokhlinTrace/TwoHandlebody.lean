import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Kirby.TwoHandlebody
import Canon.Lemmas.Kirby.TraceBoundary
import Canon.Lemmas.Links2.Proofs.Knot.TubeFramings
import Canon.Lemmas.Links2.Proofs.RokhlinTrace.Orientation
import Canon.Lemmas.Links2.Proofs.RokhlinTrace.Union
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Double

/-!
# The trace of integral surgery, in the proofs and officially

In the proofs the trace of integral surgery on a link of `ℝ³` along open tubes is a filling of the
surgered manifold, `Canon.RokhlinTrace.traceBordism`: an open ball with open handles,
`Canon.RokhlinTrace.TraceInterior`, to which a collar of the surgered manifold is glued.  Officially
`Kirby.IsTwoHandlebody` says that an oriented 4-manifold is the closed 4-ball with a 2-handle
attached to each component of a framed link of the 3-sphere.  Here the trace of the proofs is shown
to be this handlebody, for the link seen in the 3-sphere, and the open manifold to be its interior.

## Main results

* `Published2.Links.RokhlinTrace.exists_homeomorph`: the pieces of the trace.
* `Published2.Links.RokhlinTrace.isTwoHandlebody_traceBordism`: the trace.
* `Published2.Links.RokhlinTrace.exists_isTwoHandlebody_traceInterior`: its interior.
-/

noncomputable section

open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Published2.Links.RokhlinTrace

open Canon (SphereThree OpenGluing ClosedOrientedManifold)
open Canon.Manifold Canon.RokhlinTrace
open Canon.SpinBall (V)
open Canon.SpinBall.Ball (direction coe_direction)
open Canon.Link.IsOpenTubeFamily (sphereTube)

variable {L : Canon.Link} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  [NeZero L.numComponents] {M : ClosedOrientedManifold 3} {ψ : SphereThree → M.carrier}
  {σ : Fin L.numComponents → ℝ × ℂ → M.carrier} (g : L.IsSurgeryGluing M.orientation τ ψ σ)

variable {n : ℕ} {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Knot.Tube K}
  {e : Fin n ≃ Fin L.numComponents}

/-- The trace of a tube of the official link is homeomorphic to the trace of the proofs, if the
tubes agree. -/
theorem exists_homeomorph (hT : ∀ i (u : Circle) (z : closedBall (0 : ℂ) 1),
    Kirby.attachingMap T i (u, z) = sphereTube τ (e i) (u, (z : ℂ))) :
    ∃ φ : Kirby.Trace (Kirby.attachingMap T) ≃ₜ (traceBordism g).carrier,
      (∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
        ballMap g p = φ (Kirby.Trace.ball (Kirby.attachingMap T) p)) ∧
      ∀ i q, handleMap g (e i) ((q.1 : ℂ), (q.2 : ℂ)) =
        φ (Kirby.Trace.handle (Kirby.attachingMap T) i q) := by
  let F : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕
      Fin n × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 → (traceBordism g).carrier :=
    Sum.elim (fun p => ballMap g p) fun q => handleMap g (e q.1) ((q.2.1 : ℂ), (q.2.2 : ℂ))
  have hbd : ∀ q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1,
      ((q.1 : ℂ), (q.2 : ℂ)) ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 :=
    fun q => ⟨q.1.2, q.2.2⟩
  let φ : Kirby.Trace (Kirby.attachingMap T) → (traceBordism g).carrier := Quot.lift F (by
    rintro _ _ ⟨i, a, z, rfl, rfl⟩
    exact (congrArg (fun y : SphereThree => ballMap g y) (hT i a z)).trans
      (ballMap_sphereTube g (e i) a (mem_closedBall_zero_iff.1 z.2)))
  have hc : Continuous φ := by
    refine (Kirby.Trace.isQuotientMap_mk _).continuous_iff.2 (Continuous.sumElim ?_ ?_)
    · exact (continuousOn_ballMap g).comp_continuous continuous_subtype_val fun p => p.2
    · exact continuous_prod_of_discrete_left.2 fun i => ContinuousOn.comp_continuous
        (fun q hq => (isLocalDiffeomorphWithinAt_handleMap g (e i) hq).1.continuousWithinAt)
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)) hbd
  have key : ∀ (p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) i
      (q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1),
        ballMap g p = handleMap g (e i) ((q.1 : ℂ), (q.2 : ℂ)) →
          Kirby.Trace.ball (Kirby.attachingMap T) p =
            Kirby.Trace.handle (Kirby.attachingMap T) i q := by
    intro p i q h
    have h1 := norm_eq_one_of_ballMap_eq g (mem_closedBall_zero_iff.1 p.2) (hbd q) h
    let u : Circle := ⟨q.1, mem_sphere_zero_iff_norm.2 h1⟩
    exact (Kirby.Trace.ball_eq_handle_iff_exists _).2 ⟨h1, (injOn_ballMap g p.2
      (sphere_subset_closedBall (Subtype.prop _)) (h.trans (ballMap_sphereTube g (e i) u
        (mem_closedBall_zero_iff.1 q.2.2)).symm)).trans (congrArg Subtype.val (hT i u q.2).symm)⟩
  have hi : Injective φ := by
    intro x y h
    obtain ⟨p, rfl⟩ | ⟨i, q, rfl⟩ := Kirby.Trace.exists_ball_or_handle _ x <;>
      obtain ⟨p', rfl⟩ | ⟨j, q', rfl⟩ := Kirby.Trace.exists_ball_or_handle _ y
    · exact congrArg _ (Subtype.ext (injOn_ballMap g p.2 p'.2 h))
    · exact key p j q' h
    · exact (key p' i q h.symm).symm
    · obtain ⟨h1, h2⟩ := handleMap_inj g (hbd q) (hbd q') h
      obtain rfl := e.injective h1
      exact congrArg _ (Prod.ext (Subtype.ext (congrArg Prod.fst h2))
        (Subtype.ext (congrArg Prod.snd h2)))
  have hs : Surjective φ := by
    intro x
    rcases exists_eq g x with ⟨p, hp, rfl⟩ | ⟨i, q, hq, rfl⟩
    · exact ⟨Kirby.Trace.ball _ ⟨p, hp⟩, rfl⟩
    · obtain ⟨i, rfl⟩ := e.surjective i
      exact ⟨Kirby.Trace.handle _ i (⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩), rfl⟩
  have : CompactSpace (Kirby.Trace (Kirby.attachingMap T)) := ⟨by
    rw [← (Kirby.Trace.surjective_mk (Kirby.attachingMap T)).range_eq]
    exact isCompact_range (Kirby.Trace.continuous_mk _)⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ ⟨hi, hs⟩) hc, fun _ => rfl,
    fun _ _ => rfl⟩

/-! ### Orientations -/

/-- The push preserves orientation. -/
theorem preservesOrientationAt_push {c : SphereThree → ℝ} (h1 : ∀ y, c y ≤ 1)
    (hc : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ c) {x : V} (hx : ‖x‖ < 1) : Canon.PreservesOrientationAt
      (Canon.standardOrientation 4) (Canon.standardOrientation 4) (push c) x := by
  refine Canon.PreservesOrientationAt.of_isPreconnected (x := 0) (s := ball (0 : V) 1)
    (convex_ball _ _).isPreconnected (fun y hy => ?_) (fun y hy => ?_) (mem_ball_self one_pos) ?_
      (mem_ball_zero_iff.2 hx)
  · exact (contDiffAt_push hc (mem_ball_zero_iff.1 hy).le
      (.inl (mem_ball_zero_iff.1 hy))).contMDiffAt.of_le (by simp)
  · rw [show Canon.differential 𝓘(ℝ, V) 𝓘(ℝ, V) (push c) y = fderiv ℝ (push c) y from
      mfderiv_eq_fderiv]
    exact bijective_fderiv_push h1 hc (mem_ball_zero_iff.1 hy).le (.inl (mem_ball_zero_iff.1 hy))
  · have h2 : push c =ᶠ[𝓝 0] fun x => Real.exp (-2) • x := by
      filter_upwards [continuous_norm.continuousAt.eventually_lt_const
        (show ‖(0 : V)‖ < 1 / 2 by norm_num)] with y hy
      rw [push, lift, Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg y]), zero_mul,
        zero_sub]
    refine Canon.PreservesOrientationAt.congr ?_ h2
    have h3 : HasFDerivAt (fun x : V => Real.exp (-2) • x)
        (Real.exp (-2) • ContinuousLinearMap.id ℝ V) 0 :=
      (hasFDerivAt_id (0 : V)).const_smul (Real.exp (-2))
    show Canon.PreservesOrientation _ _ _
    rw [show Canon.differential 𝓘(ℝ, V) 𝓘(ℝ, V) (fun x : V => Real.exp (-2) • x) 0 =
      Real.exp (-2) • ContinuousLinearMap.id ℝ V from mfderiv_eq_fderiv.trans h3.fderiv]
    refine (Canon.preservesOrientation_self_iff_det_pos _ _).2 ?_
    simp [LinearMap.det_smul, Real.exp_pos]

/-- In the open ball, its map preserves orientation. -/
theorem preservesOrientationAt_ballMap {x : V} (hx : ‖x‖ < 1) :
    Canon.PreservesOrientationAt (Canon.standardOrientation 4) (traceBordism g).orientation
      (ballMap g) x := by
  have h1 := push_mem_ballPart g.tubes hx.le
  have h2 : Subtype.val ∘ toPiece L =ᶠ[𝓝 (push (cap τ) x)] id := by
    filter_upwards [(ballPart L).isOpen.mem_nhds h1] with y hy using coe_toPiece hy
  have h3 : Canon.PreservesOrientationAt (Canon.standardOrientation 4)
      ((Canon.standardOrientation 4).restrict (ballPart L)) (toPiece L) (push (cap τ) x) :=
    Canon.PreservesOrientationAt.of_comp_left (g := Subtype.val)
      ((Canon.standardOrientation 4).isOrientationPreserving_restrict (ballPart L) _)
      (Canon.PreservesOrientationAt.congr (Canon.isOrientationPreserving_id _ _) h2)
      (((ballPart L).isLocalDiffeomorph_val _).mdifferentiableAt (n := ∞) (by simp))
      ((isLocalDiffeomorphAt_toPiece h1).mdifferentiableAt (by simp))
  have h4 : Canon.PreservesOrientationAt (Canon.standardOrientation 4) (traceBordism g).orientation
      (spaceMap g) (push (cap τ) x) :=
    Canon.PreservesOrientationAt.comp (f := toPiece L)
      (g := fun a => intoTrace g (OpenGluing.left _ a))
      (Canon.PreservesOrientationAt.comp (f := OpenGluing.left _) (g := intoTrace g)
        (isOrientationPreserving_intoTrace g _)
        (OpenGluing.isOrientationPreserving_left (preservesOrientationAt_gluingMap g.tubes) _)
        ((isLocalDiffeomorph_intoTrace g _).mdifferentiableAt (by simp))
        ((OpenGluing.isLocalDiffeomorph_left _).mdifferentiableAt (by simp))) h3
      (((OpenGluing.isLocalDiffeomorph_left _).comp _ _
        (isLocalDiffeomorph_intoTrace g _)).mdifferentiableAt (by simp))
      ((isLocalDiffeomorphAt_toPiece h1).mdifferentiableAt (by simp))
  refine Canon.PreservesOrientationAt.congr (Canon.PreservesOrientationAt.comp (f := push (cap τ))
    (g := spaceMap g) h4
    (preservesOrientationAt_push (cap_le_one g.tubes) (contMDiff_cap g.tubes) hx)
    ((isLocalDiffeomorphAt_spaceMap g h1).mdifferentiableAt (by simp))
    ((contDiffAt_push (contMDiff_cap g.tubes) hx.le (.inl hx)).differentiableAt
      (by simp)).mdifferentiableAt) ?_
  filter_upwards [continuous_norm.continuousAt.eventually_lt_const hx] with y hy
    using ballMap_eq g (.inl hy)

/-! ### The handlebody -/

variable {f : Fin L.numComponents → ℤ}

/-- **The trace of integral surgery.**  For all open tubes of a link of `ℝ³` that realise the
integers `f`, every surgery along these tubes and every numbering `e` of the components: the trace
of the surgery in the proofs, with its orientation, is the official 2-handlebody of the link in the
3-sphere with the framings `f`. -/
theorem isTwoHandlebody_traceBordism (hf : L.HasTubeFramings τ f)
    (e : Fin n ≃ Fin L.numComponents) :
    Kirby.IsTwoHandlebody (Knot.IntFramedLink.toSphere ⟨Knot.Link.ofPeriodOne L e, f ∘ e⟩)
      (traceBordism g).carrier (Manifold.Orientation.ofOther (traceBordism g).orientation) := by
  obtain ⟨T, hT, hfr⟩ := (Published2.Links.OpenTubeFamily.hasTubeFramings_iff e).1 hf
  have hT' (i) (u : Circle) (z : closedBall (0 : ℂ) 1) :
      Kirby.attachingMap T.toSphere i (u, z) = sphereTube τ (e i) (u, (z : ℂ)) := by
    show Knot.stereoInv (T i (Complex.arg u, (z : ℂ))) =
      Canon.toSphereThree (τ (e i) (Complex.arg u / (2 * Real.pi), (z : ℂ)))
    rw [hT, mul_div_cancel₀ _ Real.two_pi_pos.ne', Knot.toSphereThree_eq_stereoInv]
  obtain ⟨φ, hφ, hφ'⟩ := exists_homeomorph g hT'
  refine ⟨inferInstance, T.toSphere, hfr, φ, ballMap g, fun i => handleMap g (e i), hφ, hφ',
    fun p hp => isLocalDiffeomorphWithinAt_ballMap g (mem_closedBall_zero_iff.1 hp.1) ?_,
    fun i q hq => isLocalDiffeomorphWithinAt_handleMap g (e i) hq.1, fun p hp => ?_⟩
  · by_contra! h
    have h1 := (mem_closedBall_zero_iff.1 hp.1).antisymm h.1
    obtain ⟨i, ⟨u, z⟩, h2, h3⟩ := exists_sphereTube_eq g.tubes h.2.ge
    obtain ⟨i, rfl⟩ := e.surjective i
    have h4 : ‖z‖ = 1 := by
      have h4 := h.2
      rw [← h2, cap_sphereTube g.tubes h3] at h4
      exact h3.antisymm (by nlinarith [norm_nonneg z])
    have h5 := hT' i u ⟨z, mem_closedBall_zero_iff.2 h4.le⟩
    refine hp.2 (mem_iUnion.2 ⟨i, direction p, ⟨(Complex.arg u, z), ⟨mem_univ _,
      mem_sphere_zero_iff_norm.2 h4⟩, h5.trans h2⟩, ?_⟩)
    rw [coe_direction (norm_ne_zero_iff.1 (by rw [h1]; exact one_ne_zero)), h1, inv_one, one_smul]
  · refine (Manifold.Orientation.preservesAt_iff_other _ _ _ _).2 ?_
    have h1 := preservesOrientationAt_ballMap g (mem_ball_zero_iff.1 hp)
    rwa [← Manifold.Orientation.toOther_euclidean] at h1

/-- **The interior of the trace.**  For all open tubes of a link of `ℝ³` that realise the integers
`f` and every numbering `e` of the components: the glued manifold of the proofs with its
orientation, the open ball with open handles, is diffeomorphic to the interior of an official
2-handlebody of the link in the 3-sphere with the framings `f`, by a diffeomorphism that preserves
orientation. -/
theorem exists_isTwoHandlebody_traceInterior (hf : L.HasTubeFramings τ f)
    (e : Fin n ≃ Fin L.numComponents) :
    ∃ (M : ClosedOrientedManifold 3) (W : Canon.Bordism M (ClosedOrientedManifold.empty 3))
      (ι : TraceInterior hf.1 → W.carrier),
      Kirby.IsTwoHandlebody (Knot.IntFramedLink.toSphere ⟨Knot.Link.ofPeriodOne L e, f ∘ e⟩)
        W.carrier (Manifold.Orientation.ofOther W.orientation) ∧
      IsOpenEmbedding ι ∧ range ι = (Canon.collarModel 3).interior W.carrier ∧
      IsLocalDiffeomorph 𝓘(ℝ, V) (Canon.collarModel 3) ∞ ι ∧
      (Manifold.Orientation.ofOther (traceOrientation hf.1)).Preserves
        (Manifold.Orientation.ofOther W.orientation) ι := by
  obtain ⟨M, ψ, σ, g⟩ := hf.1.exists_isSurgeryGluing
  refine ⟨M, traceBordism g, intoTrace g, isTwoHandlebody_traceBordism g hf e,
    isOpenEmbedding_intoTrace g, ?_, isLocalDiffeomorph_intoTrace g,
    (Manifold.Orientation.preserves_ofOther_iff _ _ _).2 (isOrientationPreserving_intoTrace g)⟩
  rw [range_intoTrace, ← ModelWithCorners.compl_boundary,
    (traceBordism g).boundary_eq_inBoundary_of_empty]

end Published2.Links.RokhlinTrace

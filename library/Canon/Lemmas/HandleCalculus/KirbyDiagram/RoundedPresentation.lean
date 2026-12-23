/-
A framed knot without a dot presents its rounded trace.
-/
import Canon.Kirby.Dotted
import Canon.Lemmas.Kirby.DottedBasic
import Canon.Lemmas.Kirby.TraceUnique
import Canon.Lemmas.Kirby.ZeroTrace.Boundary
import Canon.Lemmas.Kirby.ZeroTrace.RoundedTrace
import Canon.Manifold.OrientedManifold

/-!
# The rounded trace as a presented handlebody

The maps of the ball and of the handle into the rounded trace are defined on a neighbourhood of
the open attaching region and are smooth there, so the trace of a framed knot is presented by it
in the sense of `Kirby.IsDottedPresentation`, with the surgered sphere as boundary.

## Main results

* `HandleCalculus.exists_isDottedPresentation_trace`: every framed knot presents a manifold whose
  boundary is the result of surgery on it.
-/

open Set Metric Filter Function Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace HandleCalculus

open Kirby Kirby.HandleRounding

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K)

/-- Near a point of the open attaching region every point rounds into the region. -/
theorem eventually_roundCorner_mem_region {q : ℂ × ℂ} (h1 : ‖q.1‖ = 1) (h2 : ‖q.2‖ < 1) :
    ∀ᶠ x in 𝓝 q, roundCorner x ∈ region := by
  have ha : ∀ᶠ x : ℂ × ℂ in 𝓝 q, ‖x.1‖ < 5 / 4 :=
    (continuous_fst.norm.tendsto q).eventually (eventually_lt_nhds (by rw [h1]; norm_num))
  have hb : ∀ᶠ x : ℂ × ℂ in 𝓝 q, ‖x.2‖ < 1 :=
    (continuous_snd.norm.tendsto q).eventually (eventually_lt_nhds h2)
  filter_upwards [ha, hb] with x hx hx' using (roundCorner_mem_region_iff x).2 ⟨hx, Or.inr hx'.le⟩

/-- The map of the handle is a local diffeomorphism on a neighbourhood of the open attaching
region. -/
theorem isLocalDiffeomorphWithinAt_univ_roundedHandle {q : ℂ × ℂ} (h1 : ‖q.1‖ = 1)
    (h2 : ‖q.2‖ < 1) :
    IsLocalDiffeomorphWithinAt (𝓡∂ 4) (roundedHandle T 0) univ q := by
  have hqt : ¬(‖q.1‖ = 1 ∧ ‖q.2‖ = 1) := fun h => h2.ne h.2
  have hev := eventually_roundCorner_mem_region h1 h2
  refine isLocalDiffeomorphWithinAt_of_factor exists_domainChart
    (by rw [finrank_prod, Complex.finrank_real_complex])
    (isLocalDiffeomorphAt_inl_roundedGluing T 0) (G := fun x => toRegion (roundCorner x))
    (F := roundCorner) uniqueDiffWithinAt_univ (Eventually.of_forall fun _ => rfl) rfl ?_
    (val_toRegion hev.self_of_nhds) (contDiffAt_roundCorner hqt)
    (bijective_fderiv_roundCorner hqt).1
  rw [nhdsWithin_univ]
  filter_upwards [hev] with x hx using val_toRegion hx

/-- The map of the ball is a local diffeomorphism on a neighbourhood of the open attaching
region. -/
theorem isLocalDiffeomorphWithinAt_univ_roundedBall {q : ℂ × ℂ} (h1 : ‖q.1‖ = 1)
    (h2 : ‖q.2‖ < 1) :
    IsLocalDiffeomorphWithinAt (𝓡∂ 4) (roundedBall T) univ (collarMap T 0 q) := by
  have hq := mem_shell_of_norm_eq_one h1
  have hqt : ¬(‖q.1‖ = 1 ∧ ‖q.2‖ = 1) := fun h => h2.ne h.2
  have himg := (isOpen_image_collarMap T 0).mem_nhds (mem_image_of_mem (collarMap T 0) hq)
  set τ := invFunOn (collarMap T 0) shell with hτ
  have hτq : τ (collarMap T 0 q) = q := invFunOn_collarMap T 0 hq
  have hτd := contDiffAt_invFunOn_collarMap T 0 (mem_image_of_mem (collarMap T 0) hq)
  have hev : ∀ᶠ x in 𝓝[univ] collarMap T 0 q,
      x ∈ collarMap T 0 '' shell ∧ roundCorner (τ x) ∈ region := by
    rw [nhdsWithin_univ]
    refine Eventually.and himg ?_
    have ht : Tendsto τ (𝓝 (collarMap T 0 q)) (𝓝 q) := by
      have h := hτd.continuousAt.tendsto
      rwa [invFunOn_collarMap T 0 hq] at h
    exact ht.eventually (eventually_roundCorner_mem_region h1 h2)
  refine isLocalDiffeomorphWithinAt_of_factor exists_domainChart finrank_euclideanSpace_fin
    (isLocalDiffeomorphAt_inl_roundedGluing T 0) (G := fun x => toRegion (roundCorner (τ x)))
    (F := roundCorner ∘ τ) uniqueDiffWithinAt_univ ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hev] with x ⟨⟨q', hq', hqx⟩, _⟩
    subst hqx
    have e' : τ (collarMap T 0 q') = q' := invFunOn_collarMap T 0 hq'
    rw [roundedBall_collarMap T 0 hq']
    show roundedHandle T 0 q' = (roundedGluing T).inl (0, toRegion (roundCorner (τ _)))
    rw [e']
    rfl
  · rw [roundedBall_collarMap T 0 hq, hτq]
    rfl
  · filter_upwards [hev] with x hx using val_toRegion hx.2
  · simp only [comp_apply, hτq]
    exact val_toRegion (eventually_roundCorner_mem_region h1 h2).self_of_nhds
  · exact ContDiffAt.comp _ (hτq.symm ▸ contDiffAt_roundCorner hqt) hτd
  · have hr := ((contDiffAt_roundCorner hqt).differentiableAt (by simp)).hasFDerivAt
    rw [← hτq] at hr
    rw [(hr.comp _ (hτd.differentiableAt (by simp)).hasFDerivAt).fderiv, hτq]
    have hid : collarMap T 0 ∘ τ =ᶠ[𝓝 (collarMap T 0 q)] id := by
      filter_upwards [himg] with y hy using invFunOn_eq hy
    have hf := ((contDiffAt_collarMap T 0 (ne_zero_of_mem_shell hq)).differentiableAt
      (by simp)).hasFDerivAt
    rw [← hτq] at hf
    have he := ((hf.comp _ (hτd.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq
      hid.symm).unique (hasFDerivAt_id _)
    intro v w hvw
    have h := (bijective_fderiv_roundCorner hqt).1 hvw
    rw [← ContinuousLinearMap.id_apply (R₁ := ℝ) v, ← ContinuousLinearMap.id_apply (R₁ := ℝ) w,
      ← he]
    exact congrArg (fderiv ℝ (collarMap T 0) (τ (collarMap T 0 q))) h

/-- The boundary of the rounded trace is the surgered sphere. -/
theorem boundary_roundedGluing :
    (𝓡∂ 4).boundary (roundedGluing T).Space =
      roundedTraceHomeomorph T '' Trace.surgeredSphere (attachingMap T) := by
  let G : TraceGluing T (roundedGluing T).Space :=
    { toHomeomorph := roundedTraceHomeomorph T
      ball := roundedBall T
      handle := roundedHandle T 0
      ball_eq := fun _ => rfl
      handle_eq := fun _ => rfl
      ball_diffeo := fun p hp => isLocalDiffeomorphWithinAt_roundedBall T hp.1
        (by simpa [mem_iUnion, Fin.exists_fin_one] using hp.2)
      handle_diffeo := fun q hq => isLocalDiffeomorphWithinAt_roundedHandle T 0 hq.1 fun h =>
        hq.2 ⟨mem_sphere_zero_iff_norm.2 h.1, mem_sphere_zero_iff_norm.2 h.2⟩ }
  exact G.boundary_eq

/-- The points of the surgered sphere do not go to interior points. -/
theorem not_isInteriorPoint_roundedTraceHomeomorph {x : Trace (attachingMap T)}
    (hx : x ∈ Trace.surgeredSphere (attachingMap T)) :
    ¬(𝓡∂ 4).IsInteriorPoint (roundedTraceHomeomorph T x) := fun h => by
  have hb : roundedTraceHomeomorph T x ∈ (𝓡∂ 4).boundary (roundedGluing T).Space := by
    rw [boundary_roundedGluing T]
    exact mem_image_of_mem _ hx
  exact ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).1 h hb

/-- At a point of the closed ball inside or going to the interior of the rounded trace, the map of
the ball is smooth with bijective differential. -/
theorem contMDiffAt_roundedBall {p : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ ≤ 1)
    (h : ‖p‖ < 1 ∨ (𝓡∂ 4).IsInteriorPoint (roundedBall T p)) :
    ContMDiffAt (𝓡 4) (𝓡∂ 4) ∞ (roundedBall T) p ∧
      Bijective (mfderiv (𝓡 4) (𝓡∂ 4) (roundedBall T) p) := by
  rcases hp.lt_or_eq with hn | hn
  · have hs : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ∈ 𝓝 p :=
      mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hn)) ball_subset_closedBall
    obtain ⟨h', A, hA, hb⟩ := isLocalDiffeomorphWithinAt_roundedBall T
      (mem_closedBall_zero_iff.2 hp) fun hu => by
        obtain ⟨i, x, -, hx⟩ := mem_iUnion.1 hu
        rw [← hx, mem_sphere_zero_iff_norm.1 x.2] at hn
        exact lt_irrefl _ hn
    refine ⟨h'.contMDiffAt hs, ?_⟩
    rw [(hA.hasMFDerivAt hs).mfderiv]
    exact hb
  · have hi := h.resolve_left hn.not_lt
    by_cases he : (⟨p, mem_sphere_zero_iff_norm.2 hn⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
        Trace.exterior (attachingMap T)
    · exact absurd hi (not_isInteriorPoint_roundedTraceHomeomorph T
        (x := Trace.ball _ ⟨p, mem_closedBall_zero_iff.2 hp⟩) (Or.inl ⟨_, he, rfl⟩))
    · obtain ⟨i, a, b, hb, e⟩ : ∃ (i : Fin 1) (a : Circle) (b : closedBall (0 : ℂ) 1),
          ‖(b : ℂ)‖ < 1 ∧ attachingMap T i (a, b) = ⟨p, mem_sphere_zero_iff_norm.2 hn⟩ := by
        simpa [Trace.exterior] using he
      obtain rfl := Subsingleton.elim i 0
      have hq : collarMap T 0 ((a : ℂ), (b : ℂ)) = p := by
        rw [collarMap, a.norm_coe, show (2 : ℝ) - 1 = 1 by norm_num, one_smul]
        exact congrArg Subtype.val e
      subst hq
      obtain ⟨h', A, hA, hA'⟩ :=
        isLocalDiffeomorphWithinAt_univ_roundedBall T (q := ((a : ℂ), (b : ℂ))) a.norm_coe hb
      refine ⟨h'.contMDiffAt univ_mem, ?_⟩
      rw [(hA.hasMFDerivAt univ_mem).mfderiv]
      exact hA'

/-- At a point of the bidisc inside or going to the interior of the rounded trace, the map of the
handle is smooth with bijective differential. -/
theorem contMDiffAt_roundedHandle {q : ℂ × ℂ}
    (hq : q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1)
    (h : q ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1 ∨
      (𝓡∂ 4).IsInteriorPoint (roundedHandle T 0 q)) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (roundedHandle T 0) q ∧
      Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (roundedHandle T 0) q) := by
  have h2 : ‖q.2‖ < 1 := by
    rcases h with h | h
    · exact mem_ball_zero_iff.1 h.2
    · refine (mem_closedBall_zero_iff.1 hq.2).lt_of_ne fun h2 => ?_
      exact not_isInteriorPoint_roundedTraceHomeomorph T
        (x := Trace.handle _ 0 (⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩))
        (Or.inr (mem_iUnion.2 ⟨0, _, h2, rfl⟩)) h
  rcases (mem_closedBall_zero_iff.1 hq.1).lt_or_eq with h1 | h1
  · have hs : closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 ∈ 𝓝 q :=
      mem_of_superset ((isOpen_ball.prod isOpen_ball).mem_nhds
        ⟨mem_ball_zero_iff.2 h1, mem_ball_zero_iff.2 h2⟩)
        (prod_mono ball_subset_closedBall ball_subset_closedBall)
    obtain ⟨h', A, hA, hb⟩ :=
      isLocalDiffeomorphWithinAt_roundedHandle T 0 hq fun h => h1.ne h.1
    refine ⟨h'.contMDiffAt hs, ?_⟩
    rw [(hA.hasMFDerivAt hs).mfderiv]
    exact hb
  · obtain ⟨h', A, hA, hb⟩ := isLocalDiffeomorphWithinAt_univ_roundedHandle T h1 h2
    refine ⟨h'.contMDiffAt univ_mem, ?_⟩
    rw [(hA.hasMFDerivAt univ_mem).mfderiv]
    exact hb

/-- An orientation that the map of the ball preserves in the open ball is preserved at the points
of the sphere that go to interior points. -/
theorem preservesAt_roundedBall {o : Manifold.Orientation (𝓡∂ 4) (roundedGluing T).Space}
    (ho : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.Orientation.euclidean 4).PreservesAt o (roundedBall T) p)
    {p : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ ≤ 1)
    (h : ‖p‖ < 1 ∨ (𝓡∂ 4).IsInteriorPoint (roundedBall T p)) :
    (Manifold.Orientation.euclidean 4).PreservesAt o (roundedBall T) p := by
  have hU : ∀ x ∈ insert p (ball (0 : EuclideanSpace ℝ (Fin 4)) 1),
      ContMDiffAt (𝓡 4) (𝓡∂ 4) ∞ (roundedBall T) x ∧
        Bijective (mfderiv (𝓡 4) (𝓡∂ 4) (roundedBall T) x) := fun x hx => by
    rcases hx with rfl | hx
    · exact contMDiffAt_roundedBall T hp h
    · exact contMDiffAt_roundedBall T (mem_ball_zero_iff.1 hx).le
        (Or.inl (mem_ball_zero_iff.1 hx))
  refine (ho 0 (mem_ball_self one_pos)).of_isPreconnected
    ((convex_ball _ _).isPreconnected.subset_closure (subset_insert _ _) ?_)
    (fun x hx => (hU x hx).1.of_le (by simp)) (fun x hx => (hU x hx).2)
    (mem_insert_of_mem _ (mem_ball_self one_pos)) (mem_insert _ _)
  rw [closure_ball _ one_ne_zero]
  exact insert_subset (mem_closedBall_zero_iff.2 hp) ball_subset_closedBall

/-- A framed knot presents its rounded trace, whose boundary is the surgered sphere of a tube
with that framing. -/
theorem exists_isDottedPresentation_roundedTrace
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (f : ℤ) :
    ∃ (W : Manifold.OrientedManifold.{0} (𝓡∂ 4)) (T : Knot.Tube K),
      (T.corePair 0).sphereLinkingNumber 0 1 = f ∧
        IsDottedPresentation (⟨K, fun _ => f⟩ :
          Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) ∅
          W.carrier W.orientation ∧
        Nonempty (Trace.surgeredSphere (attachingMap T) ≃ₜ (𝓡∂ 4).boundary W.carrier) := by
  obtain ⟨T, -, hlk⟩ := Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq K fun _ => f
  obtain ⟨o, ho⟩ := exists_orientation_roundedBall T
  have := t2Space_roundedGluing T
  have : CompactSpace (Trace (attachingMap T)) := ⟨by
    rw [← (Trace.surjective_mk (attachingMap T)).range_eq]
    exact isCompact_range (Trace.continuous_mk _)⟩
  have : CompactSpace (roundedGluing T).Space := (roundedTraceHomeomorph T).compactSpace
  have : SecondCountableTopology (EuclideanHalfSpace 4) :=
    inferInstanceAs (SecondCountableTopology { x : EuclideanSpace ℝ (Fin 4) // 0 ≤ x 0 })
  have : SecondCountableTopology (roundedGluing T).Space :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 4) _
  refine ⟨⟨(roundedGluing T).Space, o⟩, T, hlk 0, ?_,
    ⟨((roundedTraceHomeomorph T).image _).trans
      (Homeomorph.setCongr (boundary_roundedGluing T).symm)⟩⟩
  have hempty : (fun _ : Fin 1 => (0 : ℂ)) '' (∅ : Set (Fin 1)) = ∅ := image_empty _
  have hb : hollowBall (∅ : Set ℂ) 1 = closedBall 0 1 := by
    ext x
    simp [hollowBall]
  refine ⟨isManifold_roundedGluing T, T, fun _ => 0, 1, 1, Embedding.refl _,
    ⟨hempty ▸ finite_empty, one_pos, by simp [hempty], by simp [hempty]⟩,
    (compl_empty (α := Fin 1)).symm ▸ range_id,
    fun i hi => hi.elim, fun i _ => hlk i, ?_⟩
  rw [hempty]
  have hall : ∀ x : Trace (attachingMap T), x ∈ Trace.hollow (attachingMap T) ∅ 1 := fun x p _ =>
    ⟨mem_closedBall_zero_iff.1 p.2, fun a ha => ha.elim⟩
  have hin : ∀ p ∈ hollowBall (∅ : Set ℂ) 1,
      p ∈ interior (hollowBall (∅ : Set ℂ) 1) ∨ (𝓡∂ 4).IsInteriorPoint (roundedBall T p) →
        ‖p‖ < 1 ∨ (𝓡∂ 4).IsInteriorPoint (roundedBall T p) := fun p _ h =>
    h.imp_left fun h => mem_ball_zero_iff.1 (interior_hollowBall_subset_ball _ _ h)
  refine ⟨fun x => roundedTraceHomeomorph T x.1, roundedBall T, fun _ => roundedHandle T 0,
    (roundedTraceHomeomorph T).isClosedEmbedding.comp
      ((eq_univ_of_forall hall ▸ isClosed_univ).isClosedEmbedding_subtypeVal),
    fun p x hx => (congrArg (roundedTraceHomeomorph T) hx).symm,
    fun p hp h => (contMDiffAt_roundedBall T hp.1 (hin p hp h)).1,
    fun p hp h => preservesAt_roundedBall T ho hp.1 (hin p hp h),
    fun j q x hx => ?_, fun _ q hq h => (contMDiffAt_roundedHandle T hq h).1,
    fun _ q hq h => (contMDiffAt_roundedHandle T hq h).2,
    Or.inl ⟨?_, ?_, fun p hp hT => ?_, fun _ q hq h => ?_⟩⟩
  · obtain rfl := Subsingleton.elim j 0
    exact (congrArg (roundedTraceHomeomorph T) hx).symm
  · exact eq_univ_of_forall fun y =>
      ⟨⟨(roundedTraceHomeomorph T).symm y, hall _⟩, (roundedTraceHomeomorph T).apply_symm_apply y⟩
  · refine (boundary_roundedGluing T).trans ?_
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hall x⟩, ⟨hall x, Or.inl hx⟩, rfl⟩
    · rintro ⟨x, ⟨-, hx | ⟨p, ⟨a, ha, -⟩, -⟩⟩, rfl⟩
      · exact ⟨_, hx, rfl⟩
      · exact ha.elim
  · rw [hb] at hp ⊢
    refine isLocalDiffeomorphWithinAt_roundedBall T hp fun hu => ?_
    obtain ⟨i, hx⟩ := mem_iUnion.1 hu
    exact hT i hx
  · exact isLocalDiffeomorphWithinAt_roundedHandle T 0 hq fun h' =>
      h.elim (fun h => h.ne h'.1) fun h => h.ne h'.2

/-- A framed knot presents a manifold whose boundary is the result of surgery on it. -/
theorem exists_isDottedPresentation_trace {L : Knot.IntFramedLink (𝓡 3)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] {o : Manifold.Orientation I M} (hM : IsSurgery L M o) :
    ∃ W : Manifold.OrientedManifold.{0} (𝓡∂ 4),
      IsDottedPresentation L ∅ W.carrier W.orientation ∧
        Nonempty (M ≃ₜ (𝓡∂ 4).boundary W.carrier) := by
  obtain ⟨W, T, hlk, hW, ⟨e⟩⟩ := exists_isDottedPresentation_roundedTrace L.toLink (L.framing 0)
  have hL : (⟨L.toLink, fun _ => L.framing 0⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) = L := by
    rw [show (fun _ : Fin 1 => L.framing 0) = L.framing from
      funext fun i => by rw [Subsingleton.elim i 0]]
  rw [hL] at hW
  obtain ⟨-, T₀, hT₀, e₀, -⟩ := hM
  obtain ⟨e₁⟩ := Trace.nonempty_homeomorph_boundary_of_sphereLinkingNumber_eq T₀ T fun i => by
    rw [Subsingleton.elim i 0, hT₀, hlk]
  exact ⟨W, hW, ⟨e₀.trans (e₁.trans e)⟩⟩

end HandleCalculus

end

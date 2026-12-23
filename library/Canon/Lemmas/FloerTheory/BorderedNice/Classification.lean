/-
The curves whose domain is a cell.
-/
import Canon.Lemmas.BorderedFloer.CurveLocalDegree
import Canon.Lemmas.BorderedFloer.Strips.Transversality.Continuation
import Canon.Lemmas.BorderedFloer.Strips.Transversality.TrivialComponent
import Canon.Lemmas.FloerTheory.BorderedNice.CellGeometry

/-!
# The curves of a cell

Let a curve, for any structure that is split over a set, have a cell for its domain.  The points
that the surface projection takes to the closed disc of the cell form a connected open and closed
part; the others form trivial strips over the common points of the two generators.  On this part
the interior goes bijectively to the open disc, as the coefficients are one, and the boundary to
the edges: a boundary point sent to a lower curve inside the disc would have, above and below it,
further ones up to east infinity, where there is one point at most.

## Main results

* `FloerTheory.BorderedNice.Cell.isClopen_preimage`, `FloerTheory.BorderedNice.Cell.trivial_of_notMem`:
  the two parts.
* `FloerTheory.BorderedNice.Cell.bijOn_interior`: the interior goes to the open disc.
* `FloerTheory.BorderedNice.Cell.boundary_mem_edges`: the boundary goes to the edges.
* `FloerTheory.BorderedNice.Cell.bijOn_punctures`: the punctures at the two ends.
* `FloerTheory.BorderedNice.Cell.isPreconnected_preimage`: the part is connected.
-/

open Set Filter Metric HeegaardFloer BorderedFloer StripCover DiscBranchedCover
open scoped Real Topology Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedNice

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- Near a boundary point that is no puncture a map to the strip has boundary points over the same
line that are higher, and others that are lower. -/
theorem exists_boundary_higher_lower [BorderedRiemannSurface X] {v : X → ℂ} {P Q : Set X}
    (hv : IsStripMap v P Q) {q : X} (hb : q ∈ (𝓡∂ 2).boundary X) (hq : q ∉ P ∪ Q) {N : Set X}
    (hN : N ∈ 𝓝 q) :
    (∃ r ∈ N, (v r).re = (v q).re ∧ (v q).im < (v r).im) ∧
      ∃ r ∈ N, (v r).re = (v q).re ∧ (v r).im < (v q).im := by
  set e := chartAt (EuclideanHalfSpace 2) q
  have he : e ∈ atlas (EuclideanHalfSpace 2) X := chart_mem_atlas _ _
  have hqe : q ∈ e.source := mem_chart_source _ _
  obtain ⟨δ, hδ, hmono⟩ := hv.exists_strictMonoOn_boundary he hqe hb hq
  set p : ℝ → X := fun t => param e (coord e q + t) with hp
  have hp0 : p 0 = q := by simp [hp, param_coord e hqe]
  have hq0 : (coord e q).im = 0 := (coord_im_eq_zero_iff he hqe).2 hb
  have hline : Continuous fun t : ℝ => coord e q + (t : ℂ) := by fun_prop
  have hpc : ContinuousAt p 0 :=
    ((continuousOn_param e).continuousAt ((isOpen_preimage_target e).mem_nhds
      (coord_mem_half e hqe).2)).comp_of_eq hline.continuousAt (by simp)
  have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), p t ∈ N ∧ (v (p t)).re = (v q).re ∧ t ∈ Ioo (-δ) δ := by
    have hopen : IsOpen (P ∪ Q)ᶜ := hv.finite.isClosed.isOpen_compl
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), p t ∈ (P ∪ Q)ᶜ :=
      hpc.eventually (eventually_mem_set.2 (by rw [hp0]; exact hopen.mem_nhds hq))
    have hvc : ContinuousAt (fun t => (v (p t)).re) 0 :=
      Complex.continuous_re.continuousAt.comp
        ((hv.continuousOn.continuousAt (hopen.mem_nhds hq)).comp_of_eq hpc hp0)
    have hh : ∀ᶠ t : ℝ in 𝓝 0, coord e q + (t : ℂ) ∈ half e := by
      have : ∀ᶠ t : ℝ in 𝓝 0, coord e q + (t : ℂ) ∈
          EuclideanHalfSpace.ofComplex ⁻¹' e.target :=
        hline.continuousAt.eventually (eventually_mem_set.2 ((isOpen_preimage_target e).mem_nhds
          (by simpa using (coord_mem_half e hqe).2)))
      exact this.mono fun t ht => ⟨by simp [hq0], ht⟩
    filter_upwards [hpc.eventually (eventually_mem_set.2 (by rwa [hp0])), h1, hh,
      hvc.eventually (eventually_mem_set.2
        (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 2))),
      Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ] with t htN htP hth htv htI
    refine ⟨htN, ?_, htI⟩
    rw [hp0, mem_ball, Real.dist_eq] at htv
    have hpb : p t ∈ (𝓡∂ 2).boundary X :=
      (coord_im_eq_zero_iff he (param_mem_source e hth)).1 (by rw [coord_param e hth]; simp [hq0])
    rcases hv.boundary _ hpb htP with h | h <;> rcases hv.boundary q hb hq with h' | h' <;>
      rw [h, h'] at htv ⊢ <;> norm_num at htv
  obtain ⟨η, hη, hηs⟩ := Metric.eventually_nhds_iff.1 hmem
  have hin : ∀ t : ℝ, |t| < η → p t ∈ N ∧ (v (p t)).re = (v q).re ∧ t ∈ Ioo (-δ) δ :=
    fun t ht => hηs (by simpa [Real.dist_eq] using ht)
  obtain ⟨hpN, hpre, hpI⟩ := hin (η / 2) (by rw [abs_of_pos (half_pos hη)]; linarith)
  obtain ⟨hmN, hmre, hmI⟩ := hin (-(η / 2)) (by rw [abs_neg, abs_of_pos (half_pos hη)]; linarith)
  have h1 := hmono ⟨neg_lt_zero.2 hδ, hδ⟩ hpI (half_pos hη)
  have h2 := hmono hmI ⟨neg_lt_zero.2 hδ, hδ⟩ (neg_lt_zero.2 (half_pos hη))
  simp only [Complex.ofReal_zero, add_zero, param_coord e hqe] at h1 h2
  change (2 * (v q).re - 1) * (v q).im < (2 * (v q).re - 1) * (v (p (η / 2))).im at h1
  change (2 * (v q).re - 1) * (v (p (-(η / 2)))).im < (2 * (v q).re - 1) * (v q).im at h2
  rcases hv.boundary q hb hq with h | h <;> rw [h] at h1 h2 <;> norm_num at h1 h2
  · exact ⟨⟨_, hmN, hmre, by simpa [hp] using h2⟩, _, hpN, hpre, h1⟩
  · exact ⟨⟨_, hpN, hpre, h1⟩, _, hmN, hmre, by simpa [hp] using h2⟩

/-- A non-empty open set of the surface has a point off the curves and off a countable set. -/
theorem exists_notMem_curves_union {k : ℕ} {Z : PointedMatchedCircle k}
    {H : AnalyticBorderedDiagram Z} {O : Set H.Surface} (hO : IsOpen O) (hne : O.Nonempty)
    {B : Set H.Surface} (hB : B.Countable) :
    ∃ b ∈ O, b ∉ H.alphaSet ∪ H.betaSet ∪ B := by
  obtain ⟨a, haO, ha⟩ : ∃ a ∈ O, a ∉ H.alphaSet ∪ H.betaSet := by
    by_contra! hs
    obtain ⟨a, ha⟩ := hne
    simpa [Strips.interior_curves_eq_empty] using interior_maximal hs hO ha
  have hO' : IsOpen (O \ (H.alphaSet ∪ H.betaSet)) := hO.sdiff
    ((DomainFiniteness.isClosed_alphaSet H).union (DomainFiniteness.isClosed_betaSet H))
  set φ := chartAt ℂ a
  have himg := φ.isOpen_image_of_subset_source (hO'.inter φ.open_source) inter_subset_right
  obtain ⟨z, ⟨b, ⟨hb, -⟩, rfl⟩, hbB⟩ :=
    ((hB.image φ).dense_compl ℝ).inter_open_nonempty _ himg
      ⟨_, a, ⟨⟨haO, ha⟩, mem_chart_source ℂ a⟩, rfl⟩
  exact ⟨b, hb.1, fun h => h.elim hb.2 fun h' => hbB (mem_image_of_mem φ h')⟩

namespace Cell

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {n : H.Surface → ℤ} (C : Cell H x y ρs n)
  {J : H.StructureFamily} {V : Set H.Surface} {Pm Pp E : Set X} {u : X → H.Surface} {v : X → ℂ}
include C

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] in
/-- The corners at the lower end are different. -/
theorem injOn_bot : InjOn (fun i => C.param (circlePoint (C.corner (2 * i)))) (Iio C.sides) ∧
    InjOn (fun i => C.param (circlePoint (C.corner (2 * i + 1)))) (Iio C.sides) := by
  have key : ∀ i < 2 * C.sides, ∀ j < 2 * C.sides,
      C.param (circlePoint (C.corner i)) = C.param (circlePoint (C.corner j)) → i = j := by
    intro i hi j hj e
    have hlt : ∀ {a b}, a < b → b < 2 * C.sides → C.corner a < C.corner b := fun {a b} hab hb =>
      (C.corner_lt a (by omega)).trans_le (C.corner_mono hab hb.le)
    have hlast : C.corner (2 * C.sides - 1) < C.corner 0 + 2 * π := by
      rw [← C.corner_last]
      have := C.corner_lt (2 * C.sides - 1) (by omega)
      rwa [show 2 * C.sides - 1 + 1 = 2 * C.sides by have := C.sides_pos; omega] at this
    have h := circlePoint_injOn hlast
      ⟨C.corner_mono (Nat.zero_le i) hi.le, C.corner_mono (j := 2 * C.sides - 1) (by omega)
        (by omega)⟩
      ⟨C.corner_mono (Nat.zero_le j) hj.le, C.corner_mono (j := 2 * C.sides - 1) (by omega)
        (by omega)⟩ (C.injOn (circlePoint_mem _) (circlePoint_mem _) e)
    rcases lt_trichotomy i j with h' | h' | h'
    exacts [absurd h (hlt h' hj).ne, h', absurd h (hlt h' hi).ne']
  constructor <;> intro i hi j hj e
  · have := key (2 * i) (by simp at hi; omega) (2 * j) (by simp at hj; omega) e; omega
  · have := key (2 * i + 1) (by simp at hi; omega) (2 * j + 1) (by simp at hj; omega) e; omega

/-- The corners of both kinds are on both families of edges. -/
theorem corners_subset_edges : x.1 \ y.1 ∪ y.1 \ x.1 ⊆ C.alphaEdges ∩ C.betaEdges := by
  rw [← C.bot_eq, ← C.top_eq]
  rintro _ (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
  · have hs := C.sides_pos
    refine ⟨mem_biUnion hi ⟨_, left_mem_Icc.2 (C.corner_lt _ (by simp at hi; omega)).le, rfl⟩, ?_⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · refine mem_biUnion (show C.sides - 1 ∈ Iio C.sides from mem_Iio.2 (by omega))
        ⟨C.corner (2 * C.sides), ?_, ?_⟩
      · rw [show 2 * (C.sides - 1) + 2 = 2 * C.sides by omega]
        exact right_mem_Icc.2 (C.corner_mono (by omega) le_rfl)
      · simp only [Nat.mul_zero, C.corner_last]
        unfold circlePoint
        rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
          Complex.exp_two_pi_mul_I, mul_one]
    · refine mem_biUnion (show i - 1 ∈ Iio C.sides from mem_Iio.2 (by simp at hi; omega))
        ⟨C.corner (2 * i), ?_, rfl⟩
      rw [show 2 * (i - 1) + 2 = 2 * i by omega]
      exact right_mem_Icc.2 (C.corner_mono (by omega) (by simp at hi; omega))
  · exact ⟨mem_biUnion hi ⟨_, right_mem_Icc.2 (C.corner_lt _ (by simp at hi; omega)).le, rfl⟩,
      mem_biUnion hi ⟨_, left_mem_Icc.2 (C.corner_lt _ (by simp at hi; omega)).le, rfl⟩⟩

/-- The edges are on the closed disc. -/
theorem edges_subset : C.alphaEdges ∪ C.betaEdges ⊆ C.param '' closedBall 0 1 := by
  simp only [alphaEdges, betaEdges, union_subset_iff, iUnion_subset_iff, image_subset_iff]
  exact ⟨fun i _ t _ => mem_image_of_mem _ (circlePoint_mem t),
    fun i _ t _ => mem_image_of_mem _ (circlePoint_mem t)⟩

variable (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) (hn : H.IsDomain u n)
include h

/-- There is at most one puncture at east infinity. -/
theorem subsingleton_east : E.Subsingleton := by
  obtain ⟨t, lab, -, hbij, -⟩ := h.chords
  intro p hp q hq
  refine congrArg Subtype.val (hbij.injOn (mem_univ (⟨p, hp⟩ : E)) (mem_univ (⟨q, hq⟩ : E)) ?_)
  have h1 := hbij.mapsTo (mem_univ (⟨p, hp⟩ : E))
  have h2 := hbij.mapsTo (mem_univ (⟨q, hq⟩ : E))
  rcases C.chords_eq with e | ⟨c, -, e⟩
  · exact absurd (lab ⟨p, hp⟩).1.2 (by simp [e])
  · subst e
    simp only [List.getElem_singleton, Finset.mem_singleton, mem_ofPred_eq] at h1 h2
    exact Prod.ext (Subsingleton.elim (α := Fin 1) _ _) (h1.trans h2.symm)

/-- **The punctures at the two ends** over the closed disc go one to one to the points of each
generator off the other. -/
theorem bijOn_punctures :
    BijOn u (Pm ∩ u ⁻¹' (C.param '' closedBall 0 1)) (x.1 \ y.1) ∧
      BijOn u (Pp ∩ u ⁻¹' (C.param '' closedBall 0 1)) (y.1 \ x.1) := by
  obtain ⟨⟨him, hxm⟩, hip, hyp⟩ := h.asymptotic
  have hc : ∀ a ∈ x.1 \ y.1 ∪ y.1 \ x.1, a ∈ C.param '' closedBall 0 1 := fun a ha =>
    C.edges_subset (.inl (C.corners_subset_edges ha).1)
  refine ⟨⟨fun q hq => ?_, him.mono inter_subset_left, fun a ha => ?_⟩,
    ⟨fun q hq => ?_, hip.mono inter_subset_left, fun a ha => ?_⟩⟩
  · have hx : u q ∈ x.1 := hxm ▸ mem_image_of_mem u hq.1
    exact ⟨hx, fun hy => C.common _ ⟨hx, hy⟩ hq.2⟩
  · obtain ⟨q, hq, rfl⟩ := hxm.symm.subset ha.1
    exact ⟨q, ⟨hq, hc _ (.inl ha)⟩, rfl⟩
  · have hy : u q ∈ y.1 := hyp ▸ mem_image_of_mem u hq.1
    exact ⟨hy, fun hx => C.common _ ⟨hx, hy⟩ hq.2⟩
  · obtain ⟨q, hq, rfl⟩ := hyp.symm.subset ha.1
    exact ⟨q, ⟨hq, hc _ (.inr ha)⟩, rfl⟩

variable [CompactSpace X] [BorderedRiemannSurface X]
  (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
include hn hJ

/-- Where the surface projection is not constant it takes an interior point into the closed
disc. -/
theorem mem_closedDisc_of_interior {q : X} (hq : q ∉ (𝓡∂ 2).boundary X)
    (hnc : ¬ ∀ᶠ r in 𝓝 q, u r = u q) : u q ∈ C.param '' closedBall 0 1 := by
  obtain ⟨-, hopen, -⟩ := (CurveLocalDegree.local_cases hJ h hq).resolve_left hnc
  obtain ⟨-, B, hB, hnB⟩ := hn
  by_contra hD
  have hN := hopen univ univ_mem
  obtain ⟨O, hOs, hOo, hqO⟩ := _root_.mem_nhds_iff.1
    (inter_mem hN (C.isClosed_closedDisc.isOpen_compl.mem_nhds hD))
  obtain ⟨b, hbO, hb⟩ := exists_notMem_curves_union hOo ⟨_, hqO⟩ hB
  obtain ⟨⟨r, -, hr⟩, hbD⟩ := hOs hbO
  have h0 : n b = 0 := by
    rw [C.domain_eq b fun h' => hb (.inl h')]
    exact indicator_of_notMem (fun h' => hbD (image_mono ball_subset_closedBall h')) _
  have hfin := CurveLocalDegree.finite_fibre hJ h (fun h' => hb (.inl h'))
  rw [hnB b hb, Nat.cast_eq_zero, ncard_eq_zero hfin] at h0
  exact notMem_empty r (h0 ▸ hr)

/-- **Each component is trivial or goes into the closed disc.** -/
theorem trivial_or_mem (q : X) :
    (∃ a ∈ x.1 ∩ y.1, EqOn u (fun _ => a) (connectedComponent q) ∧
        BijOn v (connectedComponent q \ (Pm ∪ Pp)) StripCover.closedStrip) ∨
      MapsTo u (connectedComponent q) (C.param '' closedBall 0 1) := by
  have hs := Strips.isSimpleCurve_of_isCurve h
  by_cases hex : ∃ r ∈ connectedComponent q, ∀ᶠ r' in 𝓝 r, u r' = u r
  · obtain ⟨r, hr, hev⟩ := hex
    have hconst := hs.eqOn_component_of_eventually_eq hJ hr hev
    obtain ⟨q₀, hq₀, hq₀m⟩ := h.branchedCover.1 q
    have hev₀ : ∀ᶠ p in 𝓝 q₀, u p = u q₀ := mem_of_superset
      ((BorderedRiemannSurface.isOpen_connectedComponent q).mem_nhds hq₀)
      fun p hp => (hconst hp).trans (hconst hq₀).symm
    obtain ⟨hu, -, ⟨q₁, hq₁⟩, -, hbij⟩ := hs.trivial_component hJ hq₀m hev₀
    rw [← connectedComponent_eq hq₀] at hu hq₁ hbij
    obtain ⟨hq₁c, hq₁p⟩ : q₁ ∈ connectedComponent q ∩ Pp := hq₁.symm.subset rfl
    refine .inl ⟨u q₀, ⟨?_, ?_⟩, hu, hbij⟩
    · exact h.asymptotic.1.2 ▸ mem_image_of_mem u hq₀m
    · rw [show u q₀ = u q₁ from (hu hq₁c).symm]
      exact h.asymptotic.2.2 ▸ mem_image_of_mem u hq₁p
  · refine .inr fun r hr => ?_
    obtain ⟨U, -, hrU, hUC, -, hdense⟩ :=
      BorderedRiemannSurface.exists_nhds_connected_inter_interior hr
    refine closure_minimal (fun p hp => ?_) (C.isClosed_closedDisc.preimage h.continuous.1)
      (hdense hrU)
    exact C.mem_closedDisc_of_interior h hn hJ
      (fun hb => (𝓡∂ 2).disjoint_interior_boundary.le_bot ⟨hp.2, hb⟩)
      fun he => hex ⟨p, hUC hp.1, he⟩

/-- **The part over the closed disc is open and closed.** -/
theorem isClopen_preimage : IsClopen (u ⁻¹' (C.param '' closedBall 0 1)) := by
  refine ⟨C.isClosed_closedDisc.preimage h.continuous.1, isOpen_iff_mem_nhds.2 fun q hq => ?_⟩
  refine mem_of_superset ((BorderedRiemannSurface.isOpen_connectedComponent q).mem_nhds
    mem_connectedComponent) ?_
  rcases C.trivial_or_mem h hn hJ q with ⟨a, ha, hu, -⟩ | hm
  · rw [mem_preimage, hu mem_connectedComponent] at hq
    exact absurd hq (C.common a ha)
  · exact hm

/-- **The other components are trivial strips** over common points of the two generators. -/
theorem trivial_of_notMem {q : X} (hq : u q ∉ C.param '' closedBall 0 1) :
    ∃ a ∈ x.1 ∩ y.1, EqOn u (fun _ => a) (connectedComponent q) ∧
      BijOn v (connectedComponent q \ (Pm ∪ Pp)) StripCover.closedStrip :=
  (C.trivial_or_mem h hn hJ q).resolve_right fun hm => hq (hm mem_connectedComponent)

/-- Over the closed disc the surface projection is constant near no interior point and is open
there, and takes it into the open disc. -/
theorem mem_disc_of_interior {q : X} (hq : u q ∈ C.param '' closedBall 0 1)
    (hb : q ∉ (𝓡∂ 2).boundary X) :
    u q ∈ C.param '' ball 0 1 ∧ ∀ N ∈ 𝓝 q, u '' N ∈ 𝓝 (u q) := by
  have hnc : ¬ ∀ᶠ r in 𝓝 q, u r = u q := fun hev => by
    have hconst := (Strips.isSimpleCurve_of_isCurve h).eqOn_component_of_eventually_eq hJ
      mem_connectedComponent hev
    obtain ⟨q₀, hq₀, hq₀m⟩ := h.branchedCover.1 q
    have hev₀ : ∀ᶠ p in 𝓝 q₀, u p = u q₀ := mem_of_superset
      ((BorderedRiemannSurface.isOpen_connectedComponent q).mem_nhds hq₀)
      fun p hp => (hconst hp).trans (hconst hq₀).symm
    obtain ⟨hu, -, ⟨q₁, hq₁⟩, -, -⟩ :=
      (Strips.isSimpleCurve_of_isCurve h).trivial_component hJ hq₀m hev₀
    obtain ⟨hq₁c, hq₁p⟩ : q₁ ∈ connectedComponent q₀ ∩ Pp := hq₁.symm.subset rfl
    refine C.common (u q) ⟨?_, ?_⟩ hq
    · rw [show u q = u q₀ from (hconst hq₀).symm]
      exact h.asymptotic.1.2 ▸ mem_image_of_mem u hq₀m
    · rw [show u q = u q₁ from (hconst hq₀).symm.trans (hu hq₁c).symm]
      exact h.asymptotic.2.2 ▸ mem_image_of_mem u hq₁p
  obtain ⟨-, hopen, -⟩ := (CurveLocalDegree.local_cases hJ h hb).resolve_left hnc
  refine ⟨?_, hopen⟩
  rw [← C.interior_closedDisc, mem_interior_iff_mem_nhds]
  exact mem_of_superset (hopen _ ((C.isClopen_preimage h hn hJ).isOpen.mem_nhds hq))
    (image_preimage_subset _ _)

/-- The boundary points over one line on a family of curves, whose points in the closed disc near
the edges of that family are on the edges, go to the edges. -/
theorem mem_edges_of_line {A Ed : Set H.Surface} {b : ℝ}
    (hEd : IsClosed Ed) (hcorner : x.1 \ y.1 ∪ y.1 \ x.1 ⊆ Ed)
    (hA : ∀ r ∈ (𝓡∂ 2).boundary X, r ∉ Pm ∪ Pp ∪ E → (v r).re = b → u r ∈ A)
    (hiso : ∀ a ∈ Ed, a ≠ H.puncture →
      ∀ᶠ c in 𝓝 a, c ∈ A → c ∈ C.param '' closedBall 0 1 → c ∈ Ed)
    {q : X} (hq : u q ∈ C.param '' closedBall 0 1) (hqP : q ∉ Pm ∪ Pp ∪ E)
    (hb : q ∈ (𝓡∂ 2).boundary X) (hre : (v q).re = b) : u q ∈ Ed := by
  by_contra hqe
  have hv := CurveProjection.isStripMap h
  set S := {r | u r ∈ C.param '' closedBall 0 1 ∧ r ∈ (𝓡∂ 2).boundary X ∧ r ∉ Pm ∪ Pp ∪ E ∧
    (v r).re = b ∧ u r ∉ Ed} with hS
  have hopen : IsOpen (Pm ∪ Pp)ᶜ := hv.finite.isClosed.isOpen_compl
  have hbd : IsClosed ((𝓡∂ 2).boundary X) := (𝓡∂ 2).isClosed_boundary (M := X) (n := ∞) (by simp)
  have hcl : ∀ p ∈ closure S, p ∉ Pm ∪ Pp ∧ (p ∈ E ∨ p ∈ S) := fun p hp => by
    have hpD : u p ∈ C.param '' closedBall 0 1 :=
      closure_minimal (fun r hr => hr.1) (C.isClosed_closedDisc.preimage h.continuous.1) hp
    have hpb : p ∈ (𝓡∂ 2).boundary X := closure_minimal (fun r hr => hr.2.1) hbd hp
    by_cases hpE : p ∈ E
    · exact ⟨fun h' => disjoint_left.1 h.punctures.2.2.2 h' hpE, .inl hpE⟩
    have hne : u p ≠ H.puncture := fun e => hpE ((h.eq_puncture_iff p).1 e)
    have hpe : u p ∉ Ed := fun he => by
      obtain ⟨r, hr, hrS⟩ := mem_closure_iff_nhds.1 hp _
        (h.continuous.1.continuousAt.eventually (hiso _ he hne))
      exact hrS.2.2.2.2 (hr (hA r hrS.2.1 hrS.2.2.1 hrS.2.2.2.1) hrS.1)
    have hpP : p ∉ Pm ∪ Pp := by
      rintro (hm | hm)
      · exact hpe (hcorner (.inl ((C.bijOn_punctures h).1.mapsTo ⟨hm, hpD⟩)))
      · exact hpe (hcorner (.inr ((C.bijOn_punctures h).2.mapsTo ⟨hm, hpD⟩)))
    have hre' : (v p).re = b := by
      by_contra hne'
      obtain ⟨r, hr, hrS⟩ := mem_closure_iff_nhds.1 hp _
        ((Complex.continuous_re.continuousAt.comp
          (hv.continuousOn.continuousAt (hopen.mem_nhds hpP))).preimage_mem_nhds
            (isOpen_ne.mem_nhds hne'))
      exact hr hrS.2.2.2.1
    exact ⟨hpP, .inr ⟨hpD, hpb, fun h' => h'.elim hpP hpE, hre', hpe⟩⟩
  have hqS : q ∈ S := ⟨hq, hb, hqP, hre, hqe⟩
  have himc : ContinuousOn (fun r => (v r).im) (closure S) :=
    Complex.continuous_im.comp_continuousOn (hv.continuousOn.mono fun r hr => (hcl r hr).1)
  obtain ⟨p₁, hp₁, hmax⟩ := isClosed_closure.isCompact.exists_isMaxOn
    ⟨q, subset_closure hqS⟩ himc
  obtain ⟨p₂, hp₂, hmin⟩ := isClosed_closure.isCompact.exists_isMinOn
    ⟨q, subset_closure hqS⟩ himc
  have hnear : ∀ p ∈ S, (∃ r ∈ S, (v p).im < (v r).im) ∧ ∃ r ∈ S, (v r).im < (v p).im := by
    intro p hp
    have hpP : p ∉ Pm ∪ Pp := fun h' => hp.2.2.1 (.inl h')
    have hN : {r | u r ∈ C.param '' closedBall 0 1 ∧ r ∉ Pm ∪ Pp ∪ E ∧ u r ∉ Ed} ∈ 𝓝 p :=
      inter_mem ((C.isClopen_preimage h hn hJ).isOpen.mem_nhds hp.1) (inter_mem
        (h.punctures.1.isClosed.isOpen_compl.mem_nhds hp.2.2.1)
        ((hEd.preimage h.continuous.1).isOpen_compl.mem_nhds hp.2.2.2.2))
    have hre01 : b = 0 ∨ b = 1 := hp.2.2.2.1 ▸ hv.boundary p hp.2.1 hpP
    have hbdry : ∀ r, r ∉ Pm ∪ Pp → (v r).re = b → r ∈ (𝓡∂ 2).boundary X := fun r hr e => by
      by_contra hr'
      have := hv.re_mem_Ioo hr'
      rw [e] at this
      rcases hre01 with rfl | rfl
      exacts [lt_irrefl _ this.1, lt_irrefl _ this.2]
    obtain ⟨⟨r₁, hr₁, e₁, hlt₁⟩, r₂, hr₂, e₂, hlt₂⟩ :=
      exists_boundary_higher_lower hv hp.2.1 hpP hN
    rw [hp.2.2.2.1] at e₁ e₂
    exact ⟨⟨r₁, ⟨hr₁.1, hbdry r₁ (fun h' => hr₁.2.1 (.inl h')) e₁, hr₁.2.1, e₁, hr₁.2.2⟩, hlt₁⟩,
      r₂, ⟨hr₂.1, hbdry r₂ (fun h' => hr₂.2.1 (.inl h')) e₂, hr₂.2.1, e₂, hr₂.2.2⟩, hlt₂⟩
  have hp₁E : p₁ ∈ E := (hcl p₁ hp₁).2.resolve_right fun hp => by
    obtain ⟨r, hr, hlt⟩ := (hnear p₁ hp).1
    exact hlt.not_ge (hmax (subset_closure hr))
  have hp₂E : p₂ ∈ E := (hcl p₂ hp₂).2.resolve_right fun hp => by
    obtain ⟨r, hr, hlt⟩ := (hnear p₂ hp).2
    exact hlt.not_ge (hmin (subset_closure hr))
  obtain ⟨r, hr, hlt⟩ := (hnear q hqS).1
  have h1 := hmax (subset_closure hr)
  have h2 := hmin (subset_closure hqS)
  rw [C.subsingleton_east h hp₂E hp₁E] at h2
  exact hlt.not_ge (h1.trans h2)

/-- **The boundary goes to the edges**: over the line at one to the lower ones, with the point at
east infinity, over the line at zero to the upper ones. -/
theorem boundary_mem_edges {q : X} (hq : u q ∈ C.param '' closedBall 0 1) (hqP : q ∉ Pm ∪ Pp)
    (hb : q ∈ (𝓡∂ 2).boundary X) :
    ((v q).re = 1 ∧ u q ∈ C.alphaEdges) ∨ ((v q).re = 0 ∧ u q ∈ C.betaEdges) := by
  by_cases hE : q ∈ E
  · refine .inl ⟨CurveProjection.re_east h hE, ?_⟩
    rw [(h.eq_puncture_iff q).2 hE]
    rcases C.east with ⟨-, hp⟩ | ⟨c, -, -, -, ⟨t, ht, htp⟩, -⟩
    · exact absurd ((h.eq_puncture_iff q).2 hE ▸ hq) hp
    · exact mem_biUnion (mem_Iio.2 C.sides_pos) ⟨t, Ioo_subset_Icc_self (by simpa using ht), htp⟩
  have hqE : q ∉ Pm ∪ Pp ∪ E := fun h' => h'.elim hqP hE
  rcases (CurveProjection.isStripMap h).boundary q hb hqP with h0 | h1
  · refine .inr ⟨h0, C.mem_edges_of_line h hn hJ C.betaEdges_spec.1
      (fun a ha => (C.corners_subset_edges ha).2) (fun r hr hrP hre => ?_)
      (fun a ha _ => C.eventually_mem_betaEdges hn.1 ha) hq hqE hb h0⟩
    exact ((h.boundary r ⟨hr, hrP⟩).resolve_left fun h' => by simp [hre] at h').2
  · refine .inl ⟨h1, C.mem_edges_of_line h hn hJ C.alphaEdges_spec.1
      (fun a ha => (C.corners_subset_edges ha).1) (fun r hr hrP hre => ?_)
      (fun a ha hne => C.eventually_mem_alphaEdges hn.1 ha hne) hq hqE hb h1⟩
    exact ((h.boundary r ⟨hr, hrP⟩).resolve_right fun h' => by simp [hre] at h').2

/-- **A point is interior over the closed disc exactly if it goes to the open disc.** -/
theorem mem_disc_iff {q : X} :
    u q ∈ C.param '' ball 0 1 ↔ u q ∈ C.param '' closedBall 0 1 ∧ q ∉ (𝓡∂ 2).boundary X := by
  refine ⟨fun hq => ⟨image_mono ball_subset_closedBall hq, fun hb => ?_⟩,
    fun hq => (C.mem_disc_of_interior h hn hJ hq.1 hq.2).1⟩
  have hD := image_mono ball_subset_closedBall hq
  refine C.notMem_disc_of_mem_edges ?_ hq
  by_cases hP : q ∈ Pm ∪ Pp
  · rcases hP with hP | hP
    · exact .inl (C.corners_subset_edges (.inl ((C.bijOn_punctures h).1.mapsTo ⟨hP, hD⟩))).1
    · exact .inl (C.corners_subset_edges (.inr ((C.bijOn_punctures h).2.mapsTo ⟨hP, hD⟩))).1
  · rcases C.boundary_mem_edges h hn hJ hD hP hb with h' | h'
    exacts [.inl h'.2, .inr h'.2]

/-- **The interior goes bijectively to the open disc.** -/
theorem bijOn_interior :
    BijOn u (u ⁻¹' (C.param '' ball 0 1)) (C.param '' ball 0 1) := by
  have hn' := hn
  obtain ⟨-, B, hB, hnB⟩ := hn
  refine ⟨fun q hq => hq, fun q hq q' hq' e => ?_, ?_⟩
  · by_contra hne
    obtain ⟨N, N', hNo, hN'o, hqN, hqN', hdisj⟩ := t2_separation hne
    have hint : ∀ {r}, u r ∈ C.param '' ball 0 1 → ∀ N ∈ 𝓝 r, u '' N ∈ 𝓝 (u r) := fun hr =>
      (C.mem_disc_of_interior h hn' hJ ((C.mem_disc_iff h hn' hJ).1 hr).1
        ((C.mem_disc_iff h hn' hJ).1 hr).2).2
    obtain ⟨O, hOs, hOo, hO⟩ := _root_.mem_nhds_iff.1 (inter_mem
      (inter_mem (hint hq N (hNo.mem_nhds hqN)) (e ▸ hint hq' N' (hN'o.mem_nhds hqN')))
      (C.isOpen_image.mem_nhds hq))
    obtain ⟨b, hbO, hb⟩ := exists_notMem_curves_union hOo ⟨_, hO⟩ hB
    obtain ⟨⟨⟨r, hr, hrb⟩, r', hr', hrb'⟩, hbW⟩ := hOs hbO
    have h1 : n b = 1 := (C.eq_one_iff fun h' => hb (.inl h')).2 hbW
    rw [hnB b hb, Nat.cast_eq_one, ncard_eq_one] at h1
    obtain ⟨r₀, hr₀⟩ := h1
    have e₁ : r = r₀ := hr₀.subset (show r ∈ u ⁻¹' {b} from hrb)
    have e₂ : r' = r₀ := hr₀.subset (show r' ∈ u ⁻¹' {b} from hrb')
    exact disjoint_left.1 hdisj hr (e₁.trans e₂.symm ▸ hr')
  · intro a ha
    have hsub : C.param '' ball 0 1 ⊆ range u := by
      refine C.isPreconnected_disc.subset_of_closure_inter_subset
        (u := interior (range u) ∩ C.param '' ball 0 1)
        (isOpen_interior.inter C.isOpen_image) ?_ ?_ |>.trans
        (inter_subset_left.trans interior_subset)
      · obtain ⟨a₀, ha₀⟩ : (x.1 \ y.1).Nonempty := by
          rw [← C.bot_eq]
          exact Set.Nonempty.image _ ⟨0, mem_Iio.2 C.sides_pos⟩
        obtain ⟨q₀, ⟨-, hq₀⟩, -⟩ := (C.bijOn_punctures h).1.surjOn ha₀
        obtain ⟨U, hUo, hqU, -, -, hdense⟩ :=
          BorderedRiemannSurface.exists_nhds_connected_inter_interior
            (p := q₀) mem_connectedComponent
        obtain ⟨r, hrD, hrU, hri⟩ := mem_closure_iff_nhds.1 (hdense hqU) _
          ((C.isClopen_preimage h hn' hJ).isOpen.mem_nhds hq₀)
        have hr := C.mem_disc_of_interior h hn' hJ hrD
          fun hb => (𝓡∂ 2).disjoint_interior_boundary.le_bot ⟨hri, hb⟩
        exact ⟨u r, hr.1, mem_interior_iff_mem_nhds.2 (image_univ ▸ hr.2 univ univ_mem), hr.1⟩
      · rintro a ⟨ha, haW⟩
        obtain ⟨r, rfl⟩ : a ∈ range u := closure_minimal
          (inter_subset_left.trans interior_subset)
          (isCompact_range h.continuous.1).isClosed ha
        obtain ⟨hrD, hrb⟩ := (C.mem_disc_iff h hn' hJ).1 haW
        exact ⟨mem_interior_iff_mem_nhds.2 (image_univ ▸
          (C.mem_disc_of_interior h hn' hJ hrD hrb).2 univ univ_mem), haW⟩
    obtain ⟨r, rfl⟩ := hsub ha
    exact ⟨r, ha, rfl⟩

/-- The inverse of the projection on the open disc is continuous. -/
theorem continuousOn_inverse {g : H.Surface → X}
    (hg : ∀ a ∈ C.param '' ball 0 1, u (g a) = a) : ContinuousOn g (C.param '' ball 0 1) := by
  refine fun a ha => ContinuousAt.continuousWithinAt (fun N hN => ?_)
  have hga : u (g a) ∈ C.param '' ball 0 1 := by rwa [hg a ha]
  obtain ⟨hD, hb⟩ := (C.mem_disc_iff h hn hJ).1 hga
  have himg := (C.mem_disc_of_interior h hn hJ hD hb).2 _
    (inter_mem hN ((h.continuous.1.isOpen_preimage _ C.isOpen_image).mem_nhds hga))
  rw [hg a ha] at himg
  refine mem_map.2 (mem_of_superset himg ?_)
  rintro _ ⟨r, ⟨hrN, hrW⟩, rfl⟩
  show g (u r) ∈ N
  rwa [(C.bijOn_interior h hn hJ).injOn
    (show u (g (u r)) ∈ C.param '' ball 0 1 by rwa [hg _ hrW]) hrW (hg _ hrW)]

/-- **The part over the closed disc is connected.** -/
theorem isPreconnected_preimage : IsPreconnected (u ⁻¹' (C.param '' closedBall 0 1)) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact Set.Subsingleton.isPreconnected fun p _ => isEmptyElim p
  set W := C.param '' ball 0 1
  have hW := C.bijOn_interior h hn hJ
  set g := Function.invFunOn u (u ⁻¹' W)
  have hg : ∀ a ∈ W, u (g a) = a := fun a ha => Function.invFunOn_eq (hW.surjOn ha)
  have himg : g '' W = u ⁻¹' W := subset_antisymm
    (image_subset_iff.2 fun a ha => Function.invFunOn_mem (hW.surjOn ha))
    fun r hr => ⟨u r, hr, hW.injOn.leftInvOn_invFunOn hr⟩
  refine (himg ▸ C.isPreconnected_disc.image g (C.continuousOn_inverse h hn hJ hg)).subset_closure
    (preimage_mono (image_mono ball_subset_closedBall)) fun q hq => ?_
  obtain ⟨U, hUo, hqU, -, -, hdense⟩ :=
    BorderedRiemannSurface.exists_nhds_connected_inter_interior (p := q) mem_connectedComponent
  refine mem_closure_iff_nhds.2 fun N hN => ?_
  obtain ⟨r, ⟨hrN, hrD⟩, hrU, hri⟩ := mem_closure_iff_nhds.1 (hdense hqU) _
    (inter_mem hN ((C.isClopen_preimage h hn hJ).isOpen.mem_nhds hq))
  exact ⟨r, hrN, (C.mem_disc_of_interior h hn hJ hrD
    fun hb => (𝓡∂ 2).disjoint_interior_boundary.le_bot ⟨hri, hb⟩).1⟩

end Cell

end FloerTheory.BorderedNice

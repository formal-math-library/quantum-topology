/-
The movie of a link cobordism, its events, and general position.
-/
import Canon.Bridge.Proofs.Lasagna.CableBraid.Sweep.LinksFamily
import Canon.Lemmas.Links3.Knot.EventTimeChange
import Canon.Lemmas.Links3.LinkCobordism.MovingSlice
import Canon.Lemmas.Links3.Proofs.Knot.LinkFamily
import Canon.Lemmas.Links3.Proofs.Knot.MovingLinkEvents
import Canon.Lemmas.Links3.Proofs.Knot.TimeIndex
import Canon.Lemmas.Links3.Proofs.Knot.TurnedFamily
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.ImageFamily
import Canon.Published3.LinkCobordism.GeneralPosition

/-!
# Movies of link cobordisms and general position

Two descriptions of the movie of a link cobordism agree.  The proofs take the cobordism to be a
surface in the slab `ℝ³ × [0, 1]` (`Knot.LinkCobordism.toSlab`), whose slices are oriented links.
The official surfaces are prolonged by cylinders beyond the slab, and the moving links of their
movies may have any directions.

## Main results

* `Published3.Links.MovieEvents.isMovie_linkFamily_iff`: movies agree up to the directions of the
  components.
* `Published3.Links.MovieEvents.isEventTime_iff`: event times inside the slab.
* `Published3.Links.MovieEvents.isFine_iff`: general position.
-/

noncomputable section

open Canon Set
open Published3.Links.TurnedFamily
open scoped ContDiff Manifold Topology

namespace Published3.Links.MovieEvents

/-! ### The slices as a moving link -/

section Families

variable {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {a b : ℝ} {F : CurveFamily}

open Canon.LinkCobordism in
/-- A basis of a tangent plane that is not positive becomes so when its second vector is replaced by
the opposite one. -/
theorem isPositiveFrame_neg {p u v : SpaceTime} (hp : p ∈ T.carrier)
    (hu : u ∈ tangentSpan T.carrier p) (hv : v ∈ tangentSpan T.carrier p)
    (hind : LinearIndependent ℝ ![u, v]) (h : ¬ T.IsPositiveFrame p u v) :
    T.IsPositiveFrame p u (-v) := by
  obtain ⟨form, -, halt, -, hiff⟩ := T.exists_form
  have h1 := ((hiff _ _ _).1 ((T.isPositiveFrame_or_swap hp hu hv hind).resolve_left h)).2.2.2
  have h2 := halt p hp (u + v)
  simp [halt p hp u, halt p hp v] at h2
  exact (hiff _ _ _).2 ⟨hp, hu, Submodule.neg_mem _ hv, by rw [map_neg]; linarith⟩

/-- A moving link turned round in some components covers the same points. -/
theorem image_link_turned {r : Fin F.numComponents → Bool} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ((turned F r).link hs).image = (F.link hs).image := by
  refine iUnion_congr fun i => ?_
  have h : Function.Surjective fun u : ℝ => turn (r i) * u :=
    mul_left_surjective₀ (turn_ne_zero _)
  exact h.range_comp ((F.link hs).curve i)

open Canon.LinkCobordism in
/-- If a moving link covers the slices of a cobordism during a stretch of time, then it is their
family once some of its components are turned round. -/
theorem exists_isSliceFamily_turned (hab : a < b)
    (h : ∀ s (hs : s ∈ Icc (0 : ℝ) 1),
      {x | (x, a + s * (b - a)) ∈ T.carrier} = (F.link hs).image) :
    ∃ r, T.IsSliceFamily a b (turned F r) := by
  classical
  set P := F.spaceTimePoint a b with hPdef
  have hP : ∀ i, ContDiff ℝ ∞ (P i) := F.contDiff_spaceTimePoint a b
  have hin : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u, P i (s, u) ∈ T.carrier := fun i s hs u =>
    (h s hs).ge (mem_iUnion.2 ⟨i, u, rfl⟩)
  have htime : ∀ i q, HasDerivAt (fun v => P i (v, q.2)) (partialTime (P i) q) q.1 ∧
      (partialTime (P i) q).2 = b - a := fun i q => by
    have h1 := hasDerivAt_along (f := P i) (τ := q.1) (hasDerivAt_const q.1 q.2)
      ((hP i).differentiable (by simp) _)
    rw [zero_smul, add_zero] at h1
    have h2 : HasDerivAt (fun v => a + v * (b - a)) (partialTime (P i) q).2 q.1 :=
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).hasFDerivAt.comp_hasDerivAt q.1 h1
    exact ⟨h1, h2.unique (by simpa using ((hasDerivAt_id q.1).mul_const (b - a)).const_add a)⟩
  have hmem : ∀ i, ∀ q : ℝ × ℝ, q.1 ∈ Icc (0 : ℝ) 1 → P i q ∈ T.carrier ∧
      partialTime (P i) q ∈ tangentSpan T.carrier (P i q) ∧
      partialParam (P i) q ∈ tangentSpan T.carrier (P i q) ∧
      LinearIndependent ℝ ![partialTime (P i) q, partialParam (P i) q] := by
    rintro i ⟨s, u⟩ hs
    refine ⟨hin i s hs u, ?_, ?_, ?_⟩
    · exact mem_tangentSpan_of_hasDerivWithinAt (γ := fun v => P i (v, u)) (A := Icc 0 1)
        (htime i (s, u)).1.hasDerivWithinAt (uniqueDiffOn_Icc one_pos s hs).accPt
        fun v hv => hin i v hv u
    · exact mem_tangentSpan_of_eventually (γ := fun v => P i (s, v))
        (hasDerivAt_param ((hP i).differentiable (by simp) _))
        (Filter.Eventually.of_forall (hin i s hs))
    · rw [F.partialParam_spaceTimePoint a b hs, LinearIndependent.pair_iff]
      intro c d hcd
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hcd
      have hc : c = 0 := by simpa [(htime i (s, u)).2, (sub_pos.2 hab).ne'] using h₂
      subst hc
      exact ⟨rfl, by simpa [(F.link hs).deriv_ne_zero i u] using h₁⟩
  have hconst : ∀ i, ∀ q : ℝ × ℝ, q.1 ∈ Icc (0 : ℝ) 1 →
      (T.IsPositiveFrame (P i 0) (partialTime (P i) 0) (partialParam (P i) 0) ↔
        T.IsPositiveFrame (P i q) (partialTime (P i) q) (partialParam (P i) q)) := by
    intro i q hq
    have hl : Continuous fun t : ℝ => t • q := continuous_id.smul continuous_const
    have := T.isPositiveFrame_iff_of_path zero_le_one ((hP i).continuous.comp hl).continuousOn
      ((contDiff_partialTime (hP i)).continuous.comp hl).continuousOn
      ((contDiff_partialParam (hP i)).continuous.comp hl).continuousOn
      fun t ht => hmem i (t • q) ⟨mul_nonneg ht.1 hq.1, mul_le_one₀ ht.2 hq.1 hq.2⟩
    simpa using this
  let r : Fin F.numComponents → Bool := fun i =>
    decide (¬ T.IsPositiveFrame (P i 0) (partialTime (P i) 0) (partialParam (P i) 0))
  refine ⟨r, hab, fun s hs => ⟨(h s hs).trans (image_link_turned hs).symm,
    fun (i : Fin F.numComponents) u => ?_⟩⟩
  have hd : (deriv (((turned F r).link hs).curve i) u, (0 : ℝ)) =
      turn (r i) • partialParam (P i) (s, turn (r i) * u) := by
    rw [F.partialParam_spaceTimePoint a b hs, Prod.smul_mk, smul_zero]
    refine congrArg (·, (0 : ℝ)) ?_
    have h1 := HasDerivAt.scomp (g₁ := (F.link hs).curve i) u
      (((F.link hs).smooth i).differentiable (by simp) (turn (r i) * u)).hasDerivAt
      ((hasDerivAt_id u).const_mul (turn (r i)))
    rw [mul_one] at h1
    exact h1.deriv
  obtain ⟨h1, h2, h3, h4⟩ := hmem i (s, turn (r i) * u) hs
  refine ⟨partialTime (P i) (s, turn (r i) * u), by rw [(htime i _).2]; exact sub_pos.2 hab, ?_⟩
  rw [hd]
  change T.IsPositiveFrame (P i (s, turn (r i) * u)) _ _
  by_cases hpos : T.IsPositiveFrame (P i 0) (partialTime (P i) 0) (partialParam (P i) 0)
  · have hr : turn (r i) = 1 := by simp [r, hpos, turn]
    rw [show turn (r i) • partialParam (P i) (s, turn (r i) * u) =
      partialParam (P i) (s, turn (r i) * u) by rw [hr, one_smul]]
    exact (hconst i _ hs).1 hpos
  · have hr : turn (r i) = -1 := by simp [r, hpos, turn]
    have := isPositiveFrame_neg h1 h2 h3 h4 fun h5 => hpos ((hconst i _ hs).2 h5)
    rwa [← neg_one_smul ℝ, ← hr] at this

end Families

/-! ### Movies and events -/

variable {n₀ n₁ : ℕ}
  {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {S : Knot.LinkCobordism L₀ L₁} {a b e : ℝ} {F : CurveFamily}

/-- The points of a moving link at a time. -/
theorem iUnion_range_linkFamily {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ⋃ i, range ((LinkFamilies.linkFamily F).toFun s i) = (F.link hs).image := by
  refine iUnion_congr fun i => ?_
  have h : Function.Surjective fun u : ℝ => (2 * Real.pi)⁻¹ * u :=
    mul_left_surjective₀ (by positivity)
  exact h.range_comp ((F.link hs).curve i)

/-- The slices in the slab are those of the cobordism. -/
theorem slice_toSlab {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    {x | (x, t) ∈ S.toSlab.carrier} = LinkCobordism.timeSlice S t :=
  Set.ext fun _ => and_iff_left ht

/-- The times of a stretch are between its ends. -/
theorem mem_Icc_of_mem {s : ℝ} (hab : a < b) (ha : 0 ≤ a) (hb : b ≤ 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    a + s * (b - a) ∈ Icc (0 : ℝ) 1 :=
  ⟨add_nonneg ha (mul_nonneg hs.1 (sub_pos.2 hab).le), by nlinarith [hs.2]⟩

/-- A moving link is the movie during a stretch of time exactly when it covers the slices. -/
theorem isMovie_linkFamily_iff_image (ha : 0 ≤ a) (hb : b ≤ 1) :
    LinkCobordism.IsMovie S a b (LinkFamilies.linkFamily F) ↔ a < b ∧
      ∀ s (hs : s ∈ Icc (0 : ℝ) 1),
        {x | (x, a + s * (b - a)) ∈ S.toSlab.carrier} = (F.link hs).image :=
  and_congr_right fun hab => forall₂_congr fun s hs => by
    rw [slice_toSlab (mem_Icc_of_mem hab ha hb hs), iUnion_range_linkFamily hs]

/-- **Movies agree up to the directions of the components**: during a stretch of time in the slab,
the movie of a cobordism is a moving link exactly when its oriented slices are this moving link with
some components turned round. -/
theorem isMovie_linkFamily_iff (ha : 0 ≤ a) (hb : b ≤ 1) :
    LinkCobordism.IsMovie S a b (LinkFamilies.linkFamily F) ↔
      ∃ r, S.toSlab.IsSliceFamily a b (turned F r) := by
  rw [isMovie_linkFamily_iff_image ha hb]
  constructor
  · rintro ⟨hab, h⟩
    exact exists_isSliceFamily_turned hab h
  · rintro ⟨r, hab, h⟩
    exact ⟨hab, fun s hs => (h s hs).1.trans (image_link_turned hs)⟩

/-- Morse events agree. -/
theorem exists_isMorseEvent_iff (he : e ∈ Ioo (0 : ℝ) 1) :
    (∃ x, LinkCobordism.IsMorseEvent S e x) ↔
      ∃ p, p.2 = e ∧ S.toSlab.IsNondegenerateCriticalPoint p ∧ S.toSlab.HasNoVerticalTangent p ∧
        (∀ q ∈ S.toSlab.carrier, q.2 = e → shadowPoint q = shadowPoint p → q = p) ∧
        S.toSlab.IsGenericOver e {shadowPoint p}ᶜ := by
  have hI := Ioo_subset_Icc_self he
  have hU : ∀ x : EuclideanSpace ℝ (Fin 3), {p : EuclideanSpace ℝ (Fin 2) |
      (p 0, p 1) ∈ ({shadowPoint (x, e)}ᶜ : Set (ℝ × ℝ))} = {Diagram.vertProj x}ᶜ := fun x => by
    ext p
    simp [shadowPoint, Diagram.vertProj, PiLp.ext_iff, Prod.ext_iff]
  constructor
  · rintro ⟨x, ⟨k, hk⟩, h1, h2, h3⟩
    have hc := TimeIndex.isNondegenerateCriticalPoint_toSlab_iff.2 ⟨he, k, hk⟩
    have hx : x ∈ LinkCobordism.timeSlice S e := hc.1.1.1
    refine ⟨(x, e), rfl, hc, ?_, ?_, (RegularSlice.isGenericOver_iff hI).2 (by rwa [hU])⟩
    · rintro ⟨v, _⟩ hv rfl h0
      by_contra hv0
      refine h1 v ((RegularSlice.mem_sliceTangent_iff hI hx).2 hv)
        (fun h => hv0 (by rw [h]; rfl)) ?_
      simpa [Diagram.vertProj, shadowPoint, PiLp.ext_iff] using h0
    · rintro ⟨y, _⟩ hy rfl hxy
      rw [h2 y hy.1 (RegularSlice.vertProj_eq_iff.2 hxy)]
  · rintro ⟨⟨x, _⟩, rfl, hc, h1, h2, h3⟩
    have hx := hc.1.1.1
    refine ⟨x, (TimeIndex.isNondegenerateCriticalPoint_toSlab_iff.1 hc).2, fun v hv hv0 h0 => ?_,
      fun y hy hxy => ?_, hU x ▸ (RegularSlice.isGenericOver_iff hI).1 h3⟩
    · refine hv0 (congrArg Prod.fst (h1 (v, 0) ((RegularSlice.mem_sliceTangent_iff hI hx).1 hv) rfl
        ?_))
      simpa [Diagram.vertProj, shadowPoint, PiLp.ext_iff] using h0
    · exact congrArg Prod.fst (h2 (y, _) ⟨hy, hI⟩ rfl (RegularSlice.vertProj_eq_iff.1 hxy))


/-- The projections of a moving link, in the two notations. -/
theorem vertProj_linkFamily (F : CurveFamily) :
    (fun u i s => Diagram.vertProj ((LinkFamilies.linkFamily F).toFun u i s)) =
      MovingLink.curves F := by
  funext u i s
  ext k
  fin_cases k <;> rfl

/-- The three events of a moving link, in the two notations. -/
theorem event_iff {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (PlaneHomotopy.IsCuspAt (MovingLink.curves F) u ∨
        PlaneHomotopy.IsTangencyAt (MovingLink.curves F) u ∨
        PlaneHomotopy.IsTripleAt (MovingLink.curves F) u) ↔
      (∃ x, F.IsCuspAt u x) ∨ (∃ x y, F.IsTangencyAt u x y) ∨ ∃ x y z, F.IsTripleAt u x y z := by
  rw [MovingLink.isCuspAt_iff, MovingLink.isTangencyAt_iff, MovingLink.isTripleAt_iff hu]

/-- Near a Reidemeister event inside the slab the oriented slices are a moving link with a cusp, a
tangency or a triple point. -/
theorem exists_isSliceFamily_of_isReidemeisterEvent (he : e ∈ Ioo (0 : ℝ) 1)
    (h : LinkCobordism.IsReidemeisterEvent S e) :
    ∃ (a b : ℝ) (F : CurveFamily) (s : ℝ), S.toSlab.IsSliceFamily a b F ∧ s ∈ Ioo (0 : ℝ) 1 ∧
      a + s * (b - a) = e ∧
      ((∃ x, F.IsCuspAt s x) ∨ (∃ x y, F.IsTangencyAt s x y) ∨ ∃ x y z, F.IsTripleAt s x y z) := by
  obtain ⟨n, L, a, b, u, ⟨hab, hL⟩, hu, rfl, hev⟩ := h
  have hc : Continuous fun x : ℝ => a + x * (b - a) := by fun_prop
  obtain ⟨δ, hδ, hδu⟩ := Metric.isOpen_iff.1 isOpen_Ioo u hu
  obtain ⟨σ, hσ, hσδ, hσu⟩ := PlaneHomotopy.exists_contDiff_eventuallyEq_id u hδ
  obtain ⟨η, hη, hηu⟩ := Metric.eventually_nhds_iff_ball.1
    (hσu.and (hc.continuousAt.eventually (isOpen_Ioo.mem_nhds he)))
  -- the time of the moving link near the event
  let l : ℝ → ℝ := fun v => u + (2 * v - 1) * (η / 2)
  have hl : ∀ v ∈ Icc (0 : ℝ) 1, l v ∈ Metric.ball u η := fun v hv => by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_lt]
    constructor <;> nlinarith [hv.1, hv.2]
  have hl2 : l (1 / 2) = u := by simp [l]
  have hlc : ContDiff ℝ ∞ l := by fun_prop
  have hσl : ∀ v, σ (l v) ∈ Icc (0 : ℝ) 1 := fun v => Ioo_subset_Icc_self (hδu (hσδ _))
  choose K hK using L.exists_link'
  let Φ : ℝ → Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n := fun v => K (σ (l v)) (hσl v)
  have hΦ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Φ q.1 i q.2 := fun i => by
    have h1 := L.contMDiff' i
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h1
    have h2 := h1.contDiff.comp (((hσ.comp hlc).comp contDiff_fst).prodMk contDiff_snd)
    refine (congrArg (ContDiff ℝ ∞) (funext fun q => ?_)).mpr h2
    exact congrFun (congrFun (hK _ (hσl q.1)) i) q.2
  let F := CurveFamily.ofLinks hΦ
  have hF : ∀ v i s, Φ v i s = L.toFun (σ (l v)) i s := fun v i s =>
    congrFun (congrFun (hK _ (hσl v)) i) s
  have hcur : MovingLink.curves F =
      fun v i s => Diagram.vertProj (L.toFun (σ (l v)) i s) := by
    have h1 : ∀ v (i : Fin n) s, MovingLink.planeCoord (Diagram.coordPairL (Diagram.vertProj
        (Φ v i (2 * Real.pi * ((2 * Real.pi)⁻¹ * s))))) =
          Diagram.vertProj (L.toFun (σ (l v)) i s) := fun v i s => by
      rw [mul_inv_cancel_left₀ (by positivity), ← hF]
      ext k
      fin_cases k <;> rfl
    exact funext fun v => funext fun i => funext (h1 v i)
  have hd : deriv (σ ∘ l) (1 / 2) ≠ 0 := by
    have h1 : σ ∘ l =ᶠ[𝓝 (1 / 2)] l :=
      (hlc.continuous.tendsto' _ _ hl2).eventually hσu
    have h2 : HasDerivAt l (2 * (η / 2)) (1 / 2) := by
      simpa [l] using ((((hasDerivAt_id (1 / 2 : ℝ)).const_mul 2).sub_const 1).mul_const
        (η / 2)).const_add u
    rw [h1.deriv_eq, h2.deriv]
    positivity
  have hev' : (∃ x, F.IsCuspAt (1 / 2) x) ∨ (∃ x y, F.IsTangencyAt (1 / 2) x y) ∨
      ∃ x y z, F.IsTripleAt (1 / 2) x y z := by
    have hu' : (σ ∘ l) (1 / 2) = u := by
      rw [Function.comp_apply, hl2]
      exact hσu.self_of_nhds
    rw [← hu'] at hev
    rw [← event_iff ⟨by norm_num, by norm_num⟩, hcur]
    exact hev.imp (fun h => h.comp_time (hσ.comp hlc) hd)
      (Or.imp (fun h => h.comp_time (hσ.comp hlc) hd) fun h => h.comp_time (hσ.comp hlc) hd)
  have hI : ∀ v ∈ Icc (0 : ℝ) 1, a + l v * (b - a) ∈ Icc (0 : ℝ) 1 := fun v hv =>
    Ioo_subset_Icc_self (hηu _ (hl v hv)).2
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨r, hr⟩ := exists_isSliceFamily_turned (T := S.toSlab) (a := a + l 0 * (b - a))
    (b := a + l 1 * (b - a)) (F := F) (by simp only [l]; nlinarith) fun v hv => by
      rw [show a + l 0 * (b - a) + v * (a + l 1 * (b - a) - (a + l 0 * (b - a))) =
        a + l v * (b - a) by simp only [l]; ring, slice_toSlab (hI v hv), CurveFamily.link_ofLinks,
        Knot.Link.image_toPeriodOne, ← (hηu _ (hl v hv)).1, hL _ (hσl v), ← hK _ (hσl v)]
      rfl
  refine ⟨_, _, turned F r, 1 / 2, hr, ⟨by norm_num, by norm_num⟩, by simp only [l]; ring, ?_⟩
  exact hev'.imp (fun ⟨_, h⟩ => ⟨_, isCuspAt_turned h⟩)
    (Or.imp (fun ⟨_, _, h⟩ => ⟨_, _, isTangencyAt_turned h⟩)
      fun ⟨_, _, _, h⟩ => ⟨_, _, _, isTripleAt_turned h⟩)

/-- **Reidemeister events agree** at the times inside the slab. -/
theorem isReidemeisterEvent_iff (he : e ∈ Ioo (0 : ℝ) 1) :
    LinkCobordism.IsReidemeisterEvent S e ↔
      ∃ (a b : ℝ) (F : CurveFamily) (s : ℝ), S.toSlab.IsSliceFamily a b F ∧ s ∈ Ioo (0 : ℝ) 1 ∧
        a + s * (b - a) = e ∧ ((∃ x, F.IsCuspAt s x) ∨ (∃ x y, F.IsTangencyAt s x y) ∨
          ∃ x y z, F.IsTripleAt s x y z) := by
  refine ⟨exists_isSliceFamily_of_isReidemeisterEvent he, ?_⟩
  rintro ⟨a, b, F, s, hF, hs, rfl, hev⟩
  have hi : Nonempty (Fin F.numComponents) := by
    rcases hev with ⟨x, -⟩ | ⟨x, -, -⟩ | ⟨x, -, -, -⟩
    exacts [⟨x.1⟩, ⟨x.1⟩, ⟨x.1⟩]
  obtain ⟨i⟩ := hi
  have hI : ∀ u ∈ Icc (0 : ℝ) 1, a + u * (b - a) ∈ Icc (0 : ℝ) 1 := fun u hu =>
    ((hF.2 u hu).1.ge (mem_iUnion.2 ⟨i, 0, rfl⟩)).2
  have h0 := hI 0 ⟨le_rfl, zero_le_one⟩
  have h1 := hI 1 ⟨zero_le_one, le_rfl⟩
  rw [zero_mul, add_zero] at h0
  rw [one_mul, add_sub_cancel] at h1
  refine ⟨_, LinkFamilies.linkFamily F, a, b, s, (isMovie_linkFamily_iff_image h0.1 h1.2).2
    ⟨hF.1, fun u hu => (hF.2 u hu).1⟩, hs, rfl, ?_⟩
  rw [vertProj_linkFamily]
  exact (event_iff (Ioo_subset_Icc_self hs)).2 hev

/-- **Event times agree** inside the slab. -/
theorem isEventTime_iff (he : e ∈ Ioo (0 : ℝ) 1) :
    S.toSlab.IsEventTime e ↔ LinkCobordism.IsEventTime S e :=
  or_congr (exists_isMorseEvent_iff he).symm (isReidemeisterEvent_iff he).symm

/-- While the surface is a cylinder over a link, its slices have a regular projection exactly when
the link does. -/
theorem hasRegularProjectionOver_iff_of_cylinder {n : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {U : Set ℝ}
    (hU : IsOpen U) (h : ∀ t ∈ U, ∀ x, (x, t) ∈ S.carrier ↔ x ∈ L.carrier) {t : ℝ} (ht : t ∈ U) :
    LinkCobordism.HasRegularProjectionOver S t univ ↔
      Reidemeister.IsGeneric (2 * Real.pi) fun i s => Diagram.vertProj (L i s) := by
  refine LinkCobordism.hasRegularProjectionOver_univ_iff_isGeneric (Set.ext (h t ht)) fun x hx => ?_
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU t ht
  have h1 := LinkCobordism.exists_ne_zero_of_family (S := S) (a := t - δ / 2) (b := t + δ / 2)
    (by linarith) (c := fun _ _ => x) contDiff_const (fun u hu _ => (h _ (hδU (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> nlinarith [hu.1, hu.2])) x).2 hx) (u := 1 / 2) ⟨by norm_num, by norm_num⟩ 0
  rwa [show t - δ / 2 + 1 / 2 * (t + δ / 2 - (t - δ / 2)) = t by ring] at h1

/-- At the times of the slab the picture of the whole slice is in general position exactly when the
slice has a regular projection. -/
theorem isGenericOver_univ_iff {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    S.toSlab.IsGenericOver t univ ↔ LinkCobordism.HasRegularProjectionOver S t univ :=
  RegularSlice.isGenericOver_iff ht

/-- **General position agrees**: a cobordism is in general position with respect to the time and to
the projection exactly when its part in the slab is. -/
theorem isFine_iff : S.toSlab.IsFine ↔ LinkCobordism.IsInGeneralPosition S := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨ε, hε, hb⟩ := S.bottom'
  obtain ⟨ε', hε', ht⟩ := S.top'
  have hbot : ∀ t ≤ 0, LinkCobordism.HasRegularProjectionOver S t univ ↔
      LinkCobordism.HasRegularProjectionOver S 0 univ := fun t ht' =>
    (hasRegularProjectionOver_iff_of_cylinder isOpen_Iio (fun t ht => (hb t ht).1)
      (ht'.trans_lt hε)).trans
      (hasRegularProjectionOver_iff_of_cylinder isOpen_Iio (fun t ht => (hb t ht).1) hε).symm
  have htop : ∀ t ≥ 1, LinkCobordism.HasRegularProjectionOver S t univ ↔
      LinkCobordism.HasRegularProjectionOver S 1 univ := fun t ht' =>
    (hasRegularProjectionOver_iff_of_cylinder isOpen_Ioi (fun t h => (ht t h).1)
      (show 1 - ε' < t by linarith)).trans
      (hasRegularProjectionOver_iff_of_cylinder isOpen_Ioi (fun t h => (ht t h).1)
        (show 1 - ε' < 1 by linarith)).symm
  constructor
  · intro h
    refine ⟨h.finite.toFinset, fun e he => ?_, fun t ht => ?_⟩
    · obtain ⟨heI, hne⟩ := (Set.Finite.mem_toFinset _).1 he
      exact (isEventTime_iff ⟨heI.1.lt_of_ne fun h' => hne (h' ▸ h.generic_zero),
        heI.2.lt_of_ne fun h' => hne (h' ▸ h.generic_one)⟩).1 (h.event e heI hne)
    · rcases le_total t 0 with h2 | h2
      · exact (hbot t h2).2 ((isGenericOver_univ_iff h0).1 h.generic_zero)
      rcases le_total 1 t with h3 | h3
      · exact (htop t h3).2 ((isGenericOver_univ_iff h1).1 h.generic_one)
      by_contra hne
      exact ht ((Set.Finite.mem_toFinset _).2
        ⟨⟨h2, h3⟩, fun h' => hne ((isGenericOver_univ_iff ⟨h2, h3⟩).1 h')⟩)
  · rintro ⟨T, hT, hreg⟩
    obtain ⟨t, ht0, htT⟩ := (Iic_infinite (0 : ℝ)).exists_notMem_finset T
    obtain ⟨t', ht1, htT'⟩ := (Ici_infinite (1 : ℝ)).exists_notMem_finset T
    have hg0 := (isGenericOver_univ_iff h0).2 ((hbot t ht0).1 (hreg t htT))
    have hg1 := (isGenericOver_univ_iff h1).2 ((htop t' ht1).1 (hreg t' htT'))
    have hmem : ∀ e ∈ Icc (0 : ℝ) 1, ¬ S.toSlab.IsGenericOver e univ → e ∈ T := fun e he hne => by
      by_contra h
      exact hne ((isGenericOver_univ_iff he).2 (hreg e h))
    exact
      { generic_zero := hg0
        generic_one := hg1
        finite := T.finite_toSet.subset fun e he => hmem e he.1 he.2
        event := fun e he hne => (isEventTime_iff ⟨he.1.lt_of_ne fun h' => hne (h' ▸ hg0),
          he.2.lt_of_ne fun h' => hne (h' ▸ hg1)⟩).2 (hT e (hmem e he hne)) }

end Published3.Links.MovieEvents

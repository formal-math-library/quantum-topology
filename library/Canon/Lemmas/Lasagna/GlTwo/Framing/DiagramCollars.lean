/-
The collars of a lasagna diagram at the ends of its surface.
-/
import Canon.Lemmas.Lasagna.GlTwo.Framing.Number
import Canon.Lemmas.Lasagna.GlTwo.Framing.PolarCoordinates
import Canon.Lemmas.Lasagna.GlTwo.Framing.Separation
import Canon.Lemmas.Lasagna.GlTwo.Reading.Insertion
import Canon.Lemmas.Manifold.OutwardHalfSpace

/-!
# The collars of a diagram

The ends of the surface of a lasagna diagram are the spheres of the inner balls and the unit
sphere.  Near each, polar coordinates from a pole off the links give a collar with the surface at
non-negative heights: outward from an inner ball, and turned over, so negative, at the unit
sphere.  The links lift to loops round the boundary of the surface; their signs are those of the
boundary orientation, `-1` at the inner balls and `1` outside.  So the surface is capped, and at
each end the seen curves with their seen fields have the framing number as linking number.

## Main definitions

* `Lasagna.GlTwo.endBall`, `Lasagna.GlTwo.endLink`, `Lasagna.GlTwo.endSign`,
  `Lasagna.GlTwo.endCollar`: the ends and their collars.
* `Lasagna.GlTwo.FramedLoops.seen`, `Lasagna.GlTwo.FramedLoops.seenField`: a framed link seen
  from a pole.

## Main results

* `Lasagna.GlTwo.FramedLoops.eventually_sum_linkingIntegral_eq`: the framing number in the view.
* `Lasagna.GlTwo.isBoundaryLoops_ends`: the lifted links go round the boundary.
* `Lasagna.GlTwo.isCapped_ends`: the surface of a diagram is capped.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Metric Set Function Filter Module Knot

noncomputable section

namespace Lasagna.GlTwo

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The plane. -/
private abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- A function with a local minimum at a point does not increase in the outward directions. -/
theorem mfderiv_nonpos_of_isLocalMin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {f : M → ℝ} {p : M} (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f p)
    (hmin : IsLocalMin f p) {v : TangentSpace I p} (hv : Manifold.IsOutwardPointing I p v) :
    @id ℝ (mfderiv I 𝓘(ℝ, ℝ) f p v) ≤ 0 := by
  obtain ⟨-, ε, hε, hin⟩ := hv
  have hu : ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt I p p + t • (-@id E v) ∈ range I := by
    filter_upwards [Ioo_mem_nhdsGT hε] with t ht
    rw [smul_neg, ← sub_eq_add_neg]
    exact interior_subset (hin t ht.1 ht.2)
  obtain ⟨-, hlim⟩ := Manifold.tendsto_slope_writtenInExtChartAt hf (-@id E v) hu
  have hline : Tendsto (fun t : ℝ => extChartAt I p p + t • (-@id E v)) (𝓝 0)
      (𝓝 (extChartAt I p p)) := by
    have h0 : Tendsto (fun t : ℝ => extChartAt I p p + t • (-@id E v)) (𝓝 0)
        (𝓝 (extChartAt I p p + (0 : ℝ) • (-@id E v))) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
    rwa [zero_smul, add_zero] at h0
  have hev := ((map_extChartAt_symm_nhdsWithin_range (I := I) p).le.trans' (map_mono
    (tendsto_nhdsWithin_iff.2 ⟨hline.mono_left nhdsWithin_le_nhds, hu⟩))) hmin
  have h0 : 0 ≤ @id ℝ (mfderiv I 𝓘(ℝ, ℝ) f p (-@id E v : E)) := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin, hev] with t (ht : 0 < t) hmt
    refine smul_nonneg (inv_nonneg.2 ht.le) (sub_nonneg.2 ?_)
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, id_eq]
    exact hmt
  have h1 : @id ℝ (mfderiv I 𝓘(ℝ, ℝ) f p (-@id E v : E)) =
      -@id ℝ (mfderiv I 𝓘(ℝ, ℝ) f p v) := map_neg (mfderiv I 𝓘(ℝ, ℝ) f p) v
  rw [h1] at h0
  linarith

/-- A basis of the plane with first vector to the left is oriented as one with the same vertical
second vector exactly when that has its first vector to the left too. -/
theorem orientation_eq_iff_apply_zero_neg (b b' : Basis (Fin 2) ℝ Plane) (h1 : b 1 = b' 1)
    (hV : b' 1 0 = 0) (hb : b 0 0 < 0) : b.orientation = b'.orientation ↔ b' 0 0 < 0 := by
  rw [eq_comm, Basis.orientation_eq_iff_det_pos]
  have hupd : (b : Fin 2 → Plane) = Function.update b' 0 (b 0) := by
    funext i
    fin_cases i
    · simp
    · simpa using h1
  rw [hupd, Basis.det_update_self, Basis.coord_apply]
  have hsum : b 0 0 = b'.repr (b 0) 0 * b' 0 0 := by
    have h := congrArg (fun z : Plane => z 0) (b'.sum_repr (b 0))
    simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hV, mul_zero,
      add_zero] at h
    exact h.symm
  constructor
  · intro h
    by_contra h'
    nlinarith [mul_nonneg h.le (not_lt.1 h')]
  · intro h
    by_contra h'
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (not_lt.1 h') h.le]

/-- The first vector of a basis with vertical second vector is not vertical. -/
theorem apply_zero_ne_zero (b : Basis (Fin 2) ℝ Plane) (hV : b 1 0 = 0) : b 0 0 ≠ 0 := fun h => by
  have h' := congrArg (fun z : Plane => z 0)
    (b.sum_repr (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
  simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h, hV, mul_zero,
    add_zero, PiLp.single_apply] at h'
  norm_num at h'

namespace FramedLoops

variable {K : SphereLink} (P : FramedLoops K) {c : Space3}

/-- A component seen from the turned pole of `c`. -/
def seen (c : Space3) (i : Fin P.n) : ℝ → Space3 := seenCurve c (P.link i)

/-- The field seen from the turned pole of `c`. -/
def seenField (c : Space3) (i : Fin P.n) (t : ℝ) : Space3 :=
  fderiv ℝ stereoProj ((poleTurn c).symm (P.curve i t)) ((poleTurn c).symm (P.vec i t))

theorem periodic_seenField (i : Fin P.n) : Periodic (P.seenField c i) (2 * Real.pi) := fun t => by
  simp only [seenField, P.periodic_curve i t, P.periodic_vec i t]

/-- The pushes that are straight in the view. -/
def seenPush (c : Space3) (j : Fin P.n) (e t : ℝ) : sphere (0 : R4) 1 :=
  Manifold.sphereEquiv (poleTurn c) (stereoInv (P.seen c j t + e • P.seenField c j t))

theorem seenPush_ne (j : Fin P.n) (e t : ℝ) : P.seenPush c j e t ≠ turnedPole c := by
  rw [← poleTurn_spherePole]
  exact (Equiv.injective _).ne (stereoInv_ne_spherePole _)

theorem seenCurve_seenPush (j : Fin P.n) (e : ℝ) :
    seenCurve c (P.seenPush c j e) = fun t => P.seen c j t + e • P.seenField c j t := by
  funext t
  simp [seenCurve, seenPush, stereoProj_stereoInv]

variable (hc : ∀ i t, P.link i t ≠ turnedPole c)
include hc

theorem view_apply_three_ne_one (i : Fin P.n) (t : ℝ) :
    ((poleTurn c).symm (P.curve i t)) 3 ≠ 1 :=
  apply_three_ne_one_of_ne_spherePole (turn_symm_ne_spherePole (hc i t))

theorem contDiff_seenField (i : Fin P.n) : ContDiff ℝ ∞ (P.seenField c i) :=
  ((contDiffOn_stereoProj.fderiv_of_isOpen (isOpen_ne.preimage (continuous_coord 3)) (m := ∞)
    (by simp)).comp_contDiff
      ((poleTurn c).symm.toContinuousLinearEquiv.contDiff.comp (P.contDiff_curve i))
      (P.view_apply_three_ne_one hc i)).clm_apply
    ((poleTurn c).symm.toContinuousLinearEquiv.contDiff.comp (P.contDiff_vec i))

/-- In the polar coordinates the seen field is the field. -/
theorem fderiv_polarMap_seenField (i : Fin P.n) (t : ℝ) :
    fderiv ℝ (polarMap c) (point4 0 (P.seen c i t)) (point4 0 (P.seenField c i t)) =
      P.vec i t := by
  obtain ⟨w, hwdef⟩ : ∃ w : ℝ → R4, w = fun e => (P.push e i t : R4) := ⟨_, rfl⟩
  have hw : HasDerivAt w (P.vec i t) 0 := by
    rw [hwdef, ← P.deriv_push i t]
    exact (((P.isPush_push.contDiff_coe P i).comp (f := fun e : ℝ => (e, t))
      (contDiff_id.prodMk contDiff_const)).differentiable (by simp) 0).hasDerivAt
  have hw0 : w 0 = P.curve i t := by
    rw [hwdef]
    exact congrArg Subtype.val (P.isPush_push.start i t)
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ → R4, g = fun e => point4 0 (stereoProj ((poleTurn c).symm (w e))) :=
    ⟨_, rfl⟩
  have hg0 : g 0 = point4 0 (P.seen c i t) := by
    simp only [hgdef, hw0]
    rfl
  have hg : HasDerivAt g (point4 0 (P.seenField c i t)) 0 := by
    rw [hgdef]
    refine hasDerivAt_point4_zero ?_
    have h := (differentiableAt_stereoProj (P.view_apply_three_ne_one hc i t)).hasFDerivAt
    rw [← hw0] at h
    have := h.comp_hasDerivAt 0
      ((poleTurn c).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt 0 hw)
    rw [hw0] at this
    simp only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv] at this
    rw [seenField]
    exact this
  have heq : (fun e => polarMap c (g e)) =ᶠ[𝓝 0] w := by
    have hcont : Continuous fun e : ℝ => P.push e i t :=
      (P.isPush_push.contMDiff i).continuous.comp (f := fun e : ℝ => (e, t))
        (continuous_id.prodMk continuous_const)
    filter_upwards [(isOpen_ne.preimage hcont).mem_nhds
      (show P.push 0 i t ≠ turnedPole c by rw [P.isPush_push.start]; exact hc i t)] with e he
    have h := polarMap_seenCurve (c := c) (a := fun _ => P.push e i t) (s := t) he
    simp only [seenCurve, Manifold.coe_sphereEquiv] at h
    simp only [hgdef, hwdef]
    exact h
  have h1 : HasDerivAt (fun e => polarMap c (g e))
      (fderiv ℝ (polarMap c) (g 0) (point4 0 (P.seenField c i t))) 0 :=
    ((contDiff_polarMap c).differentiable (by simp) (g 0)).hasFDerivAt.comp_hasDerivAt 0 hg
  have h := h1.unique (hw.congr_of_eventuallyEq heq)
  rwa [hg0] at h

theorem isPush_seenPush : P.IsPush (P.seenPush c) where
  contMDiff j := by
    have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => P.seen c j p.2 + p.1 • P.seenField c j p.2 :=
      ((contDiff_seenCurve (P.isSphereLoop j) (hc j)).comp contDiff_snd).add
        (contDiff_fst.smul ((P.contDiff_seenField hc j).comp contDiff_snd))
    exact ((Manifold.contMDiff_sphereEquiv (n := 3) (poleTurn c)).of_le le_top).comp
      (contMDiff_stereoInv.comp h.contMDiff)
  periodic j e t := by
    simp only [seenPush, seen, P.periodic_seenField j t, periodic_seenCurve (P.isSphereLoop j) t]
  start j t := by
    simp only [seenPush, zero_smul, add_zero]
    exact turn_stereoInv_seenCurve (hc j t)
  velocity j t := by
    refine ⟨1, one_pos, 0, ?_⟩
    rw [one_smul, zero_smul, add_zero]
    have hl : HasDerivAt (fun e : ℝ => P.seen c j t + e • P.seenField c j t)
        (P.seenField c j t) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (P.seenField c j t)).const_add (P.seen c j t)
    have h := ((contDiff_polarMap c).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_point4_zero hl)
    have he : (fun e => (P.seenPush c j e t : R4)) =
        polarMap c ∘ fun e => point4 0 (P.seen c j t + e • P.seenField c j t) :=
      funext fun e => (polarMap_point4_zero c _).symm
    rw [he, h.deriv]
    simpa using P.fderiv_polarMap_seenField hc j t

/-- **The framing number in the view from a pole.** -/
theorem eventually_sum_linkingIntegral_eq :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∑ i, ∑ j, linkingIntegral (P.seen c i)
      (fun t => P.seen c j t + a • P.seenField c j t) / (4 * Real.pi) = framingNumber K := by
  filter_upwards [eventually_linkingSum_eq_framingNumber P (P.isPush_seenPush hc)] with a ha
  rw [← ha.2, linkingSum]
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [curvesLinking_eq_linkingIntegral (P.isSphereLoop i)
    ((P.isPush_seenPush hc).isSphereLoop P j a) (ha.1 i j)
    fun s => ⟨hc i s, P.seenPush_ne j a s⟩, seenCurve_seenPush]
  rfl

end FramedLoops

variable {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink} (D : Lasagna.Diagram L T)

/-- The balls at the ends: the inner ones and the standard one. -/
def endBall (e : Option ι) : Ball (Manifold.Orientation.euclidean 4) :=
  e.elim Ball.standard D.ball

omit [Finite ι] in
/-- The links at the ends. -/
abbrev endLink (L : ι → SphereLink) (T : SphereLink) (e : Option ι) : SphereLink := e.elim T L

omit [Finite ι] in
/-- The signs of the collars: positive at the inner balls, negative outside. -/
def endSign (e : Option ι) : ℝ := e.elim (-1) fun _ => 1

/-- The collars. -/
def endCollar (c : Space3) (e : Option ι) (z : R4) : R4 :=
  (endBall D e).toFun (polarMap c (flipHeight (endSign e) z))

omit [Finite ι] in
theorem endSign_cases (e : Option ι) : endSign e = 1 ∨ endSign e = -1 := by
  cases e
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem crosses_end (e : Option ι) : D.surface.Crosses (endBall D e) (endLink L T e) := by
  cases e with
  | none => exact D.crosses_standard'
  | some i => exact D.crosses' i

theorem boundary_eq_iUnion :
    D.surface.boundary = ⋃ e, (endBall D e).sphereMap '' (endLink L T e).carrier := by
  rw [D.boundary_eq', iUnion_option]
  rfl

/-- Points of different ends are different. -/
theorem eq_of_end_eq {e e' : Option ι} {q q' : sphere (0 : R4) 1}
    (h : (endBall D e).sphereMap q = (endBall D e').sphereMap q') : e = e' ∧ q = q' := by
  have hin : ∀ i (r : sphere (0 : R4) 1), (D.ball i).sphereMap r ∈ (D.ball i).image := fun i r =>
    mem_image_of_mem _ (sphere_subset_closedBall r.2)
  have hno : ∀ i (r r' : sphere (0 : R4) 1), (D.ball i).sphereMap r ≠ Ball.standard.sphereMap r' :=
    fun i r r' he => by
      have := mem_ball_zero_iff.1 (D.image_subset' i (hin i r))
      rw [he] at this
      exact this.ne (norm_eq_of_mem_sphere r')
  rcases e with _ | i <;> rcases e' with _ | i'
  · exact ⟨rfl, Subtype.ext h⟩
  · exact absurd h.symm (hno i' q' q)
  · exact absurd h (hno i q q')
  · obtain rfl : i = i' := by
      by_contra hne
      exact Set.disjoint_left.1 (D.disjoint' hne) (hin i q) (h ▸ hin i' q')
    exact ⟨rfl, Subtype.ext (eq_of_ball_eq _ (sphere_subset_closedBall q.2)
      (sphere_subset_closedBall q'.2) h)⟩

/-- The surface is on the positive side of each end. -/
theorem sign_le_norm (e : Option ι) {y : R4} (h : (endBall D e).toFun y ∈ D.surface.carrier) :
    endSign e ≤ endSign e * ‖y‖ := by
  cases e with
  | none =>
    have : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.1 (D.carrier_subset' h)
    show (-1 : ℝ) ≤ -1 * ‖y‖
    linarith
  | some i =>
    show (1 : ℝ) ≤ 1 * ‖y‖
    by_contra hlt
    rw [one_mul, not_le] at hlt
    exact (carrier_subset_diagramRegion D h).2
      (mem_iUnion.2 ⟨i, mem_image_of_mem _ (mem_ball_zero_iff.2 hlt)⟩)

omit [Finite ι] in
theorem norm_polarMap_flip (c : Space3) (e : Option ι) (h : ℝ) (x : Space3) :
    ‖polarMap c (flipHeight (endSign e) (point4 h x))‖ = Real.exp (endSign e * h) := by
  rw [norm_polarMap, flipHeight_point4, point4_zero]

/-- A collar has room: it stays where the parametrisation of its ball is an embedding. -/
theorem exists_width (c : Space3) (e : Option ι) : ∃ η > 0, ∃ U : Set R4, IsOpen U ∧
    ContDiffOn ℝ ∞ (endBall D e).toFun U ∧ InjOn (endBall D e).toFun U ∧
    (∀ y ∈ U, 0 < LinearMap.det (fderiv ℝ (endBall D e).toFun y).toLinearMap) ∧
    MapsTo (fun z => polarMap c (flipHeight (endSign e) z)) (slab η) U := by
  cases e with
  | none =>
    refine ⟨1, one_pos, univ, isOpen_univ, contDiffOn_id, injOn_id _, fun y _ => ?_,
      mapsTo_univ _ _⟩
    rw [show (endBall D none).toFun = id from rfl, fderiv_id]
    simp
  | some i =>
    obtain ⟨U, hU, hUc, hB, hinj, hdet⟩ := det_fderiv_ball_pos (D.ball i)
    obtain ⟨R, hR, hRU⟩ := exists_ball_subset hU hUc
    refine ⟨Real.log R, Real.log_pos hR, U, hU, hB, hinj, hdet, fun z hz => hRU ?_⟩
    rw [mem_ball_zero_iff, ← point4_spatial z, norm_polarMap_flip]
    show Real.exp (1 * z 0) < R
    rw [one_mul, ← Real.exp_log (zero_lt_one.trans hR)]
    exact Real.exp_lt_exp.2 hz.2

/-- Tangent vectors of a sphere in its ball. -/
theorem vec_tangentMap_sphereMap (b : Ball (Manifold.Orientation.euclidean 4))
    (v : TangentBundle (𝓡 3) (sphere (0 : R4) 1)) :
    vec (tangentMap (𝓡 3) (𝓡 4) b.sphereMap v) = fderiv ℝ b.toFun v.proj (sphereVec v) := by
  obtain ⟨U, hU, hUc, hb, -, -⟩ := det_fderiv_ball_pos b
  have hd : DifferentiableAt ℝ b.toFun (v.proj : R4) :=
    (hb.contDiffAt (hU.mem_nhds (hUc (sphere_subset_closedBall v.proj.2)))).differentiableAt
      (by simp)
  show mfderiv (𝓡 3) (𝓡 4) (b.toFun ∘ Subtype.val) v.proj v.2 = _
  rw [mfderiv_comp v.proj hd.mdifferentiableAt
    ((contMDiff_coe_sphere (m := ∞)).mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  rfl

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {oS : Manifold.Orientation (𝓡∂ 2) S} {f : S → R4}
  {P : ∀ e : Option ι, FramedLoops (endLink L T e)} {m : ℕ}
  {φ : Fin m ≃ Σ e, Fin (P e).n} {G : Fin m → ℝ → S}

/-- A component of the link of an end, in four-space. -/
def endLoop (k : Σ e, Fin (P e).n) (t : ℝ) : R4 :=
  (endBall D k.1).toFun ((P k.1).curve k.2 t)

omit [TopologicalSpace S] [T2Space S] [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] in
theorem endLoop_injective {k l : Σ e, Fin (P e).n} {t u : ℝ}
    (h : endLoop D k t = endLoop D l u) : k = l ∧ ∃ n : ℤ, u = t + n * (2 * Real.pi) := by
  obtain ⟨e, i⟩ := k
  obtain ⟨e', i'⟩ := l
  obtain ⟨rfl, hq⟩ := eq_of_end_eq D (q := (P e).link i t) (q' := (P e').link i' u) h
  obtain ⟨rfl, n, hn⟩ := (P e).link.injective hq
  exact ⟨rfl, -n, by push_cast; linarith⟩

/-- The loops lie in the boundary of the surface. -/
theorem endLoop_mem_boundary (k : Σ e, Fin (P e).n) (t : ℝ) :
    endLoop D k t ∈ D.surface.boundary := by
  rw [boundary_eq_iUnion]
  refine mem_iUnion.2 ⟨k.1, mem_image_of_mem _ ?_⟩
  rw [OrientedFramedLink.carrier, (P k.1).tangents_eq, RoundLink.proj_image_tangents]
  exact mem_iUnion.2 ⟨k.2, mem_range_self t⟩

theorem contDiff_endLoop (k : Σ e, Fin (P e).n) : ContDiff ℝ ∞ (endLoop D k) := by
  obtain ⟨U, -, hUc, hb, -, -⟩ := det_fderiv_ball_pos (endBall D k.1)
  exact hb.comp_contDiff ((P k.1).contDiff_curve k.2) fun t =>
    hUc (sphere_subset_closedBall ((P k.1).link k.2 t).2)

section Lifts

variable (hf : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ f) (hinj : Injective f)
  (hd : ∀ s, Injective (mfderiv (𝓡∂ 2) (𝓡 4) f s)) (hG : ∀ k t, f (G k t) = endLoop D (φ k) t)

include hf hinj hd hG

omit [T2Space S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- A lifted loop and its velocity. -/
theorem mfderiv_lift (k : Fin m) (t : ℝ) :
    MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (G k) t ∧
      (mfderiv (𝓡∂ 2) (𝓡 4) f (G k t) (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (G k) t (1 : ℝ)) : R4) =
        fderiv ℝ (endBall D (φ k).1).toFun ((P (φ k).1).curve (φ k).2 t)
          (deriv ((P (φ k).1).curve (φ k).2) t) := by
  have hc : Continuous (G k) := by
    rw [(hf.continuous.isClosedEmbedding hinj).isEmbedding.continuous_iff,
      show f ∘ G k = endLoop D (φ k) from funext (hG k)]
    exact (contDiff_endLoop D _).continuous
  obtain ⟨h1, h2⟩ := Manifold.mdifferentiableAt_of_comp_eventuallyEq (g := endLoop D (φ k))
    hc.continuousAt (hf.mdifferentiableAt (by simp))
    ((contDiff_endLoop D (φ k)).differentiable (by simp) t).mdifferentiableAt (hd _)
    (Eventually.of_forall (hG k))
  refine ⟨h1, (h2 1).trans ?_⟩
  obtain ⟨U, hU, hUc, hb, -, -⟩ := det_fderiv_ball_pos (endBall D (φ k).1)
  have hB := ((hb.contDiffAt (hU.mem_nhds (hUc (sphere_subset_closedBall
    ((P (φ k).1).link (φ k).2 t).2)))).differentiableAt (by simp)).hasFDerivAt
  have h3 : HasDerivAt (endLoop D (φ k)) (fderiv ℝ (endBall D (φ k).1).toFun
      ((P (φ k).1).curve (φ k).2 t) (deriv ((P (φ k).1).curve (φ k).2) t)) t :=
    hB.comp_hasDerivAt t ((((P (φ k).1).contDiff_curve (φ k).2).differentiable
      (by simp)) t).hasDerivAt
  rw [mfderiv_eq_fderiv]
  exact (fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := endLoop D (φ k))).trans h3.deriv

variable (hcar : D.surface.carrier = range f) (hbd : D.surface.boundary = f '' (𝓡∂ 2).boundary S)
  (hfr : D.surface.frames = {p | ∃ (s : S) (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)),
    b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oS.toFun s) ∧
    p = (⟨f s, mfderiv (𝓡∂ 2) (𝓡 4) f s (b 0)⟩, ⟨f s, mfderiv (𝓡∂ 2) (𝓡 4) f s (b 1)⟩)})

include hbd

omit [T2Space S] [CompactSpace S] [IsManifold (𝓡∂ 2) ∞ S] hd hf in
theorem lift_mem_boundary (k : Fin m) (t : ℝ) : G k t ∈ (𝓡∂ 2).boundary S := by
  obtain ⟨s, hs, he⟩ := hbd ▸ endLoop_mem_boundary D (φ k) t
  rwa [hinj (he.trans (hG k t).symm)] at hs

include hcar hfr

omit [T2Space S] in
/-- **The lifted links go round the boundary**, against it at the inner balls. -/
theorem isBoundaryLoops_ends : IsBoundaryLoops oS G fun k => -endSign (φ k).1 where
  velocity k t := by
    obtain ⟨h1, h2⟩ := mfderiv_lift D hf hinj hd hG k t
    refine ⟨h1, fun h0 => ?_⟩
    obtain ⟨U, V, g, hU, hUc, -, -, -, -, -, -, hleft, -⟩ :=
      exists_ballInverse (endBall D (φ k).1)
    have hv := hleft _ (hUc (sphere_subset_closedBall ((P (φ k).1).link (φ k).2 t).2))
      (deriv ((P (φ k).1).curve (φ k).2) t)
    rw [show ((P (φ k).1).link (φ k).2 t : R4) = (P (φ k).1).curve (φ k).2 t from rfl] at hv
    rw [← h2, show (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (G k) t (1 : ℝ) : Plane) = 0 from h0] at hv
    refine Manifold.deriv_coe_ne_zero_of_mfderiv_sphere_ne_zero
      (((P (φ k).1).link.contMDiff (φ k).2).mdifferentiableAt (by simp))
      ((P (φ k).1).link.mfderiv_ne_zero (φ k).2 t) ?_
    refine hv.symm.trans ?_
    exact (congrArg _ (map_zero _)).trans (map_zero _)
  periodic k t := hinj ((hG k _).trans <| (show endLoop D (φ k) (t + 2 * Real.pi) =
    endLoop D (φ k) t by simp [endLoop, (P (φ k).1).periodic_curve (φ k).2 t]).trans (hG k t).symm)
  range_eq := by
    refine Subset.antisymm (iUnion_subset fun k => ?_) fun s hs => ?_
    · rintro _ ⟨t, rfl⟩
      exact lift_mem_boundary D hinj hG hbd k t
    · have hs' : f s ∈ D.surface.boundary := hbd ▸ mem_image_of_mem f hs
      rw [boundary_eq_iUnion] at hs'
      obtain ⟨e, q, hq, he⟩ := mem_iUnion.1 hs'
      rw [OrientedFramedLink.carrier, (P e).tangents_eq, RoundLink.proj_image_tangents] at hq
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hq
      refine mem_iUnion.2 ⟨φ.symm ⟨e, i⟩, t, hinj ?_⟩
      rw [hG, Equiv.apply_symm_apply]
      exact he
  injective k l t u h := by
    obtain ⟨h1, h2⟩ := endLoop_injective D
      ((hG k t).symm.trans ((congrArg f h).trans (hG l u)))
    exact ⟨φ.injective h1, h2⟩
  sign_cases k := by
    rcases endSign_cases (φ k).1 with h | h
    · exact Or.inr (by rw [h])
    · exact Or.inl (by rw [h, neg_neg])
  orientation k t b hout hb1 := by
    obtain ⟨hdiff, hvel⟩ := mfderiv_lift D hf hinj hd hG k t
    set e := (φ k).1
    set i := (φ k).2
    set y := (P e).curve i t
    set B := (endBall D e).toFun
    -- the frame of the crossing
    obtain ⟨a, ha, hframe⟩ := (crosses_end D e).2.1
      ⟨(P e).link i t, (1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ((P e).link i) t (1 : ℝ)⟩
      (by rw [(P e).tangents_eq]; exact ⟨i, t, 1, one_pos, rfl⟩)
    rw [hfr] at hframe
    obtain ⟨s, b', hb', hp⟩ := hframe
    obtain rfl : s = G k t :=
      hinj ((congrArg (fun p => p.1.proj) hp).symm.trans (hG k t).symm)
    have e1 : fderiv ℝ B y a = (mfderiv (𝓡∂ 2) (𝓡 4) f (G k t) (b' 0) : R4) := by
      rw [← mfderiv_eq_fderiv]
      exact congrArg (fun p => vec p.1) hp
    have e2 : b' 1 = b 1 := by
      refine hd (G k t) (Eq.trans ?_ ((congrArg _ hb1).trans hvel).symm)
      have h := (congrArg (fun p => vec p.2) hp).symm
      rw [vec_tangentMap_sphereMap, (P e).sphereVec_velocity] at h
      simp only [one_smul] at h
      exact h
    rw [← hb']
    have hmem : G k t ∈ (𝓡∂ 2).boundary S := lift_mem_boundary D hinj hG hbd k t
    have hV : @id Plane (b' 1) 0 = 0 := by
      rw [e2, hb1]
      exact Manifold.mfderiv_apply_zero_eq_zero hdiff BoundarylessManifold.isInteriorPoint hmem _
    have hneg : @id Plane (b 0) 0 < 0 :=
      ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 hout).2
    refine (orientation_eq_iff_apply_zero_neg b b' e2.symm hV hneg).trans ?_
    have hne : @id Plane (b' 0) 0 ≠ 0 := apply_zero_ne_zero b' hV
    -- the signed square of the distance from the origin in the ball
    obtain ⟨U, V, g, -, hUc, hV', hVU, hB, hg, hgB, hBg, hleft, -⟩ :=
      exists_ballInverse (endBall D e)
    have hyU : y ∈ U := hUc (sphere_subset_closedBall ((P e).link i t).2)
    have hzV : f (G k t) ∈ V := by
      rw [hG, hVU]
      exact mem_image_of_mem _ hyU
    have hy1 : ‖y‖ = 1 := (P e).norm_curve i t
    set ρ : R4 → ℝ := fun z => endSign e * ‖g z‖ ^ 2 with hρ
    have hgd : HasFDerivAt g (fderiv ℝ g (B y)) (B y) :=
      ((hg.contDiffAt (hV'.mem_nhds (by rw [hG] at hzV; exact hzV))).differentiableAt
        (by simp)).hasFDerivAt
    have hρd : HasFDerivAt ρ (endSign e • (2 • (innerSL ℝ (g (B y))).comp (fderiv ℝ g (B y))))
        (B y) := (hgd.norm_sq).const_mul (endSign e)
    have hfd : MDifferentiableAt (𝓡∂ 2) (𝓡 4) f (G k t) := hf.mdifferentiableAt (by simp)
    have hρd' : DifferentiableAt ℝ ρ (f (G k t)) := by
      rw [hG]
      exact hρd.differentiableAt
    have hh : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) (ρ ∘ f) (G k t) :=
      hρd'.mdifferentiableAt.comp _ hfd
    have hmin : IsLocalMin (ρ ∘ f) (G k t) := by
      filter_upwards [(hV'.preimage hf.continuous).mem_nhds hzV] with s' hs'
      have hle := sign_le_norm D e (y := g (f s')) (by
        rw [hBg _ hs', show D.surface.carrier = range f from hcar]
        exact mem_range_self s')
      have h0 : (ρ ∘ f) (G k t) = endSign e := by
        show endSign e * ‖g (f (G k t))‖ ^ 2 = endSign e
        rw [hG]
        show endSign e * ‖g (B y)‖ ^ 2 = endSign e
        rw [hgB y hyU, hy1]
        ring
      rw [h0]
      show endSign e ≤ endSign e * ‖g (f s')‖ ^ 2
      rcases endSign_cases e with hs | hs <;> rw [hs] at hle ⊢ <;>
        nlinarith [norm_nonneg (g (f s'))]
    set Λ : Plane →L[ℝ] ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (ρ ∘ f) (G k t) with hΛ
    have hval : Λ (b' 0) = endSign e * (2 * ⟪y, a⟫) := by
      have h1 : Λ (b' 0) = fderiv ℝ ρ (f (G k t))
          (mfderiv (𝓡∂ 2) (𝓡 4) f (G k t) (b' 0) : R4) := by
        rw [hΛ]
        exact (mfderiv_comp_apply _ hρd'.mdifferentiableAt hfd _).trans
          (by rw [mfderiv_eq_fderiv]; rfl)
      rw [h1, ← e1, hG]
      show fderiv ℝ ρ (B y) (fderiv ℝ B y a) = _
      rw [hρd.fderiv]
      simp [hgB y hyU, hleft y hyU a, B]
    have hpos : 0 < ⟪y, a⟫ := by
      rw [real_inner_comm]
      exact ha
    have hrule : ∀ w : Plane, w 0 < 0 → Λ w ≤ 0 := fun w hw =>
      mfderiv_nonpos_of_isLocalMin hh hmin
        ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).2 ⟨hmem, hw⟩)
    rcases endSign_cases e with hs | hs <;> rw [hs] at hval ⊢
    · refine iff_of_false (fun hn => ?_) (by norm_num)
      have h := hrule (b' 0) hn
      rw [hval] at h
      linarith
    · refine iff_of_true (lt_of_not_ge fun hn => ?_) (by norm_num)
      have hlt : 0 < @id Plane (b' 0) 0 := lt_of_le_of_ne hn (Ne.symm hne)
      have h := hrule (-@id Plane (b' 0)) (by
        simp only [PiLp.neg_apply]
        linarith)
      have h' : Λ (-@id Plane (b' 0)) = -Λ (b' 0) := map_neg Λ _
      rw [h', hval] at h
      linarith

end Lifts

omit [T2Space S] in
/-- **The surface of a diagram is capped** by its collars and the links seen from a free pole. -/
theorem isCapped_ends {ν : S → TangentBundle (𝓡 4) R4} (hf : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ f)
    (hinj : Injective f) (hd : ∀ s, Injective (mfderiv (𝓡∂ 2) (𝓡 4) f s))
    (hν : ContMDiff (𝓡∂ 2) (𝓡 4).tangent ∞ ν) (hproj : ∀ s, (ν s).proj = f s)
    (hne : ∀ s (w : TangentSpace (𝓡∂ 2) s), ν s ≠ ⟨f s, mfderiv (𝓡∂ 2) (𝓡 4) f s w⟩)
    (hcar : D.surface.carrier = range f)
    (hbd : D.surface.boundary = f '' (𝓡∂ 2).boundary S)
    (hfr : D.surface.frames = {p | ∃ (s : S) (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)),
      b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oS.toFun s) ∧
      p = (⟨f s, mfderiv (𝓡∂ 2) (𝓡 4) f s (b 0)⟩, ⟨f s, mfderiv (𝓡∂ 2) (𝓡 4) f s (b 1)⟩)})
    (hnor : D.surface.normal = range ν) (hG : ∀ k t, f (G k t) = endLoop D (φ k) t)
    {c : Space3} (hc : ∀ e i t, (P e).link i t ≠ turnedPole c) {η : Option ι → ℝ}
    (hη : ∀ e, 0 < η e) {U : Option ι → Set R4}
    (hU : ∀ e, IsOpen (U e) ∧ ContDiffOn ℝ ∞ (endBall D e).toFun (U e) ∧
      InjOn (endBall D e).toFun (U e) ∧
      (∀ y ∈ U e, 0 < LinearMap.det (fderiv ℝ (endBall D e).toFun y).toLinearMap) ∧
      MapsTo (fun z => polarMap c (flipHeight (endSign e) z)) (slab (η e)) (U e)) :
    IsCapped oS f (fun s => vec (ν s)) (fun k => (φ k).1) (endCollar D c) η endSign
      (fun e => -endSign e) G (fun k => (P (φ k).1).seen c (φ k).2)
      (fun k => (P (φ k).1).seenField c (φ k).2) := by
  have hflip : ∀ e : Option ι, Injective (flipHeight (endSign e)) := fun e =>
    matrixMap_injective (by
      rcases endSign_cases e with h | h <;> simp [h, Matrix.det_diagonal, Fin.prod_univ_four])
  have hchart : ∀ e : Option ι, ContDiff ℝ ∞ fun z => polarMap c (flipHeight (endSign e) z) :=
    fun e =>
    (contDiff_polarMap c).comp (flipHeight (endSign e)).contDiff
  have hcurve : ∀ k t, endCollar D c (φ k).1 (point4 0 ((P (φ k).1).seen c (φ k).2 t)) =
      endLoop D (φ k) t := fun k t => by
    rw [endCollar, flipHeight_point4, mul_zero, FramedLoops.seen, polarMap_seenCurve (hc _ _ _)]
    rfl
  refine ⟨hf, hinj, hd, (contMDiff_snd_tangentBundle_modelSpace R4 (𝓡 4)).comp hν,
    fun s w h => hne s w ?_, hη,
    fun e => (hU e).2.1.comp (hchart e).contDiffOn (hU e).2.2.2.2,
    fun e z hz z' hz' h => hflip e (injective_polarMap c
      ((hU e).2.2.1 ((hU e).2.2.2.2 hz) ((hU e).2.2.2.2 hz') h)),
    endSign_cases, fun e z hz => ?_, isBoundaryLoops_ends D hf hinj hd hG hcar hbd hfr,
    fun k => ⟨contDiff_seenCurve ((P _).isSphereLoop _) (hc _ _),
      (P _).contDiff_seenField (hc _) _⟩,
    fun k => ⟨periodic_seenCurve ((P _).isSphereLoop _), (P _).periodic_seenField _⟩,
    fun k t => (hcurve k t).trans (hG k t).symm, fun k t => ?_,
    fun k l hkl h hh h' hh' u u' he => ?_,
    fun k s h u hh he => ?_⟩
  · refine Bundle.TotalSpace.ext (hproj s) (heq_of_eq h)
  · -- the Jacobian
    have hm := (hU e).2.2.2.2 hz
    have h1 : HasFDerivAt (fun z => polarMap c (flipHeight (endSign e) z))
        ((fderiv ℝ (polarMap c) (flipHeight (endSign e) z)).comp (flipHeight (endSign e))) z :=
      ((contDiff_polarMap c).differentiable (by simp) _).hasFDerivAt.comp z
        (flipHeight (endSign e)).hasFDerivAt
    have h2 := (((hU e).2.1.contDiffAt ((hU e).1.mem_nhds hm)).differentiableAt
      (by simp)).hasFDerivAt.comp z h1
    rw [show endCollar D c e = (endBall D e).toFun ∘
      fun z => polarMap c (flipHeight (endSign e) z) from rfl, h2.fderiv]
    simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, det_flipHeight]
    have hd := mul_pos ((hU e).2.2.2.1 _ hm)
      (det_fderiv_polarMap_pos c (flipHeight (endSign e) z))
    rcases endSign_cases e with hs | hs <;> simp only [hs] at hd ⊢ <;>
      simpa only [one_mul, mul_one, neg_mul, mul_neg, neg_neg] using hd
  · -- the field
    set e := (φ k).1
    set i := (φ k).2
    have hz : point4 0 ((P e).seen c i t) ∈ slab (η e) := ⟨by simp [point4], hη e⟩
    have hm := (hU e).2.2.2.2 hz
    have h1 : HasFDerivAt (fun z => polarMap c (flipHeight (endSign e) z))
        ((fderiv ℝ (polarMap c) (flipHeight (endSign e) (point4 0 ((P e).seen c i t)))).comp
          (flipHeight (endSign e))) (point4 0 ((P e).seen c i t)) :=
      ((contDiff_polarMap c).differentiable (by simp) _).hasFDerivAt.comp _
        (flipHeight (endSign e)).hasFDerivAt
    have h2 := (((hU e).2.1.contDiffAt ((hU e).1.mem_nhds hm)).differentiableAt
      (by simp)).hasFDerivAt.comp (f := fun z => polarMap c (flipHeight (endSign e) z)) _ h1
    rw [show endCollar D c e = (endBall D e).toFun ∘
      fun z => polarMap c (flipHeight (endSign e) z) from rfl, h2.fderiv]
    simp only [ContinuousLinearMap.comp_apply, flipHeight_point4, mul_zero]
    rw [(P e).fderiv_polarMap_seenField (hc e) i t, FramedLoops.seen,
      polarMap_seenCurve (hc e i t)]
    obtain ⟨s, hs⟩ : tangentMap (𝓡 3) (𝓡 4) (endBall D e).sphereMap ((P e).field i t) ∈ range ν :=
      hnor ▸ (crosses_end D e).2.2
        (mem_image_of_mem _ (by rw [(P e).framing_eq]; exact ⟨i, t, rfl⟩))
    obtain rfl : s = G k t := hinj (by
      rw [← hproj, hs, hG]
      show (endBall D e).sphereMap ((P e).field i t).proj = _
      rw [(P e).proj_field]
      rfl)
    rw [hs, vec_tangentMap_sphereMap, (P e).proj_field]
    rfl
  · -- different ends
    revert hkl he
    generalize (φ k).1 = e
    generalize (φ l).1 = e'
    intro hkl he
    have hin : ∀ (i : ι) (r : ℝ) (w : Space3), r ≤ 0 →
        endCollar D c (some i) (point4 r w) ∈ (D.ball i).image := fun i r w hr =>
      mem_image_of_mem _ (mem_closedBall_zero_iff.2 (by
        rw [norm_polarMap_flip]
        exact Real.exp_le_one_iff.2 (by simpa [endSign] using hr)))
    have hout : ∀ (r : ℝ) (w : Space3), r ≤ 0 → 1 ≤ ‖endCollar D c none (point4 r w)‖ :=
      fun r w hr => by
        show 1 ≤ ‖polarMap c (flipHeight (endSign none) (point4 r w))‖
        rw [norm_polarMap_flip]
        exact Real.one_le_exp (by simpa [endSign] using hr)
    rcases e with _ | i <;> rcases e' with _ | i'
    · exact hkl rfl
    · exact absurd (mem_ball_zero_iff.1 (D.image_subset' i' (hin i' h' u' hh'.2)))
        (not_lt.2 (he ▸ hout h u hh.2))
    · exact absurd (mem_ball_zero_iff.1 (D.image_subset' i (hin i h u hh.2)))
        (not_lt.2 (he.symm ▸ hout h' u' hh'.2))
    · exact Set.disjoint_left.1 (D.disjoint' fun q => hkl (congrArg some q)) (hin i h u hh.2)
        (he ▸ hin i' h' u' hh'.2)
  · -- the surface is above
    have hle := sign_le_norm D (φ k).1 (y := polarMap c (flipHeight (endSign (φ k).1) (point4 h u)))
      (by rw [hcar]; exact ⟨s, he⟩)
    rw [norm_polarMap_flip] at hle
    refine le_antisymm hh.2 ?_
    rcases endSign_cases (φ k).1 with hs | hs <;> rw [hs] at hle
    · exact Real.one_le_exp_iff.1 (by simpa using hle)
    · have : Real.exp (-h) ≤ 1 := by simpa using hle
      linarith [Real.exp_le_one_iff.1 this]

end Lasagna.GlTwo

end

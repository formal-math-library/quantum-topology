/-
Agreement of the domains of a flow across a side with the domains along trajectories.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.RegularSet
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Existence
import Canon.Published3.Dynamics.FlowDomain

/-!
# Domains of a flow across a side

The domains of a flow across a compact side are the domains along the trajectories, where the
surfaces are the discs out of the zeros of index one and the discs into the zeros of index two.
-/

noncomputable section

open Set Filter Topology Module Canon Canon.Sutured Published3.Dynamics
open scoped Manifold ContDiff

namespace Published3.Links.FlowDomain

/-- Space. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {p : N}
  {e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))}

/-- The derivative of the chart at the point, as a linear map of space. -/
def frame (e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))) (p : N) : Space →L[ℝ] Space :=
  mfderiv (𝓡 3) (𝓡 3) e p

omit [IsManifold (𝓡 3) ∞ N] in
/-- A chart of the maximal atlas is differentiable. -/
theorem mdifferentiable (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N) :
    e.MDifferentiable (𝓡 3) (𝓡 3) :=
  ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
    (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩

omit [IsManifold (𝓡 3) ∞ N] in
/-- A coordinate of the chart changes along the points near `p` with the derivative of the chart. -/
theorem hasDerivAt_pointNear (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N) (hp : p ∈ e.source)
    (w : Space) (l : Fin 3) :
    HasDerivAt (fun r : ℝ => e (pointNear (I := 𝓡 3) (c := p) (r • w)) l) (frame e p w l) 0 := by
  have h1 : MDifferentiableAt (𝓡 3) (𝓡 3) e p := (mdifferentiable he).mdifferentiableAt hp
  have h2 : HasFDerivAt (e ∘ (extChartAt (𝓡 3) p).symm) (frame e p) (extChartAt (𝓡 3) p p) := by
    have := h1.hasMFDerivAt.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      modelWithCornersSelf_coe, range_id, Function.id_comp] at this
    exact hasFDerivWithinAt_univ.1 this
  have h3 : HasDerivAt (fun r : ℝ => extChartAt (𝓡 3) p p + r • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (extChartAt (𝓡 3) p p)
  have h4 := h2.comp_hasDerivAt_of_eq (0 : ℝ) h3 (by simp)
  exact ((EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt).comp_hasDerivAt 0 h4

/-- A function of time that vanishes at zero has soon the sign of its derivative. -/
theorem eventually_sign {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 0) (h0 : f 0 = 0) (hd : d ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), f r ≠ 0 ∧ (0 < f r ↔ 0 < d) := by
  have h1 := hf.tendsto_slope_zero_right
  rcases lt_or_gt_of_ne hd with h | h
  · filter_upwards [h1.eventually (eventually_lt_nhds h), self_mem_nhdsWithin] with r hr hr0
    rw [zero_add, h0, sub_zero, smul_eq_mul] at hr
    have : f r < 0 := neg_of_mul_neg_right hr (inv_nonneg.2 (le_of_lt hr0))
    exact ⟨this.ne, iff_of_false this.not_gt h.not_gt⟩
  · filter_upwards [h1.eventually (eventually_gt_nhds h), self_mem_nhdsWithin] with r hr hr0
    rw [zero_add, h0, sub_zero, smul_eq_mul] at hr
    have : 0 < f r := pos_of_mul_pos_right hr (inv_nonneg.2 (le_of_lt hr0))
    exact ⟨this.ne', iff_of_true this h⟩

omit [IsManifold (𝓡 3) ∞ N] in
/-- The velocity of a curve in a set on which a coordinate of the chart vanishes has no such
coordinate. -/
theorem frame_eq_zero_of_isTangentTo (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N)
    (hp : p ∈ e.source) {A : Set N} {l : Fin 3} (hA : ∀ᶠ q in 𝓝 p, q ∈ A → e q l = 0) {w : Space}
    (hw : IsTangentTo (I := 𝓡 3) (c := p) A w) : frame e p w l = 0 := by
  obtain ⟨γ, rfl, h1, h2⟩ := hw
  have h3 : MDifferentiableAt (𝓡 3) (𝓡 3) e (γ 0) := (mdifferentiable he).mdifferentiableAt hp
  have h4 : HasFDerivAt (e ∘ γ) ((frame e (γ 0)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight w)) 0 :=
    hasMFDerivAt_iff_hasFDerivAt.1 (h3.hasMFDerivAt.comp 0 h2)
  have h5 : HasDerivAt (fun t => e (γ t) l) (frame e (γ 0) w l) 0 := by
    have h6 := h4.hasDerivAt
    rw [show ((frame e (γ 0)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight w)) 1 = frame e (γ 0) w by simp] at h6
    exact ((EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt).comp_hasDerivAt 0 h6
  refine h5.unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq ?_)
  filter_upwards [h1, h2.continuousAt.eventually hA] with t ht1 ht2 using ht2 ht1

/-- The chart is positive at the point, and the third vector of its frame is given. -/
structure IsFlowFrame (o : Manifold.Orientation (𝓡 3) N)
    (e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))) (p : N) (X : Space) : Prop where
  /-- The chart belongs to the atlas. -/
  mem_maximalAtlas : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N
  /-- The point belongs to the chart. -/
  mem_source : p ∈ e.source
  /-- The chart is centred at the point. -/
  map_self : e p = 0
  /-- The chart is positive. -/
  exists_basis : ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) p),
    (∀ k, mfderiv (𝓡 3) (𝓡 3) e p (b k) =
      EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ)) ∧
    b.orientation = o.toFun p
  /-- The vector is vertical. -/
  frame_eq : frame e p X = EuclideanSpace.single 2 (1 : ℝ)

/-- A triple whose first vector is vertical is positive exactly when the other two have a positive
determinant in the horizontal plane. -/
theorem isPositiveTriple_iff {X : Space} (h : IsFlowFrame o e p X) (a b : Space) :
    IsPositiveTriple (I := 𝓡 3) (c := p) o X a b ↔
      0 < frame e p a 0 * frame e p b 1 - frame e p a 1 * frame e p b 0 := by
  obtain ⟨b', hb, hbo⟩ := h.exists_basis
  set b₁ : Basis (Fin (finrank ℝ Space)) ℝ Space := b'
  have hb₁ : ∀ k, frame e p (b₁ k) =
    EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ) := hb
  set b₃ : Basis (Fin 3) ℝ Space := b₁.reindex (finCongr finrank_euclideanSpace_fin)
  have hrepr : ∀ (x : Space) (l : Fin 3), b₃.repr x l = frame e p x l := by
    intro x l
    have : b₃.coord l = ((EuclideanSpace.proj (𝕜 := ℝ) l).comp (frame e p)).toLinearMap := by
      refine b₃.ext fun k => ?_
      have hk : frame e p (b₃ k) = EuclideanSpace.single k (1 : ℝ) := by
        have := hb₁ ((finCongr finrank_euclideanSpace_fin).symm k)
        rw [Basis.reindex_apply]
        simpa using this
      simp [hk, Finsupp.single_apply, eq_comm]
    exact DFunLike.congr_fun this x
  have key : b₃.det ![X, a, b] =
      frame e p a 0 * frame e p b 1 - frame e p a 1 * frame e p b 0 := by
    rw [Basis.det_apply, Matrix.det_fin_three]
    simp only [Basis.toMatrix_apply, hrepr]
    simp [h.frame_eq]
    ring
  have ho : b₃.orientation = Orientation.reindex ℝ Space (finCongr finrank_euclideanSpace_fin)
      (o.toFun p) := by
    rw [← hbo]
    exact Basis.orientation_reindex _ _
  have h3 : 3 = finrank ℝ Space := finrank_euclideanSpace_fin.symm
  have ho' : Orientation.reindex ℝ Space (finCongr h3) b₃.orientation = o.toFun p := by
    rw [ho]
    exact (Orientation.reindex ℝ Space (finCongr h3)).apply_symm_apply (o.toFun p)
  rw [← key]
  constructor
  · rintro ⟨e', h4, he', h5⟩
    have h6 : e'.orientation = b₃.orientation :=
      (Orientation.reindex ℝ Space (finCongr h3)).injective (h5.trans ho'.symm)
    exact ((b₃.orientation_eq_iff_det_pos e').1 h6.symm).trans_eq (congrArg b₃.det he')
  · intro h4
    obtain ⟨h5, h6⟩ := (Basis.is_basis_iff_det b₃).2 h4.ne'.isUnit
    refine ⟨Basis.mk h5 h6.ge, h3, Basis.coe_mk _ _, ?_⟩
    have h7 : (Basis.mk h5 h6.ge).orientation = b₃.orientation := by
      refine ((b₃.orientation_eq_iff_det_pos _).2 ?_).symm
      rwa [Basis.coe_mk]
    rw [← ho', ← h7]
    rfl

/-- **The corner in a chart.**  If near `p` the function depends on the signs of the first two
coordinates, then for every positive pair of tangent vectors its corner is the alternating sum over
the four quadrants. -/
theorem eventually_corner {X : Space} (h : IsFlowFrame o e p X) {A B : Set N}
    (hA : ∀ᶠ q in 𝓝 p, q ∈ A → e q 1 = 0) (hB : ∀ᶠ q in 𝓝 p, q ∈ B → e q 0 = 0) {D : N → ℤ}
    {v : Bool → Bool → ℤ} (hv : ∀ᶠ q in 𝓝 p, e q 0 ≠ 0 → e q 1 ≠ 0 →
      D q = v (decide (0 < e q 0)) (decide (0 < e q 1))) {a b : Space}
    (ha : IsTangentTo (I := 𝓡 3) (c := p) A a) (hb : IsTangentTo (I := 𝓡 3) (c := p) B b)
    (hpos : IsPositiveTriple (I := 𝓡 3) (c := p) o X a b) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, D (pointNear (I := 𝓡 3) (c := p) (r • (a + b))) -
      D (pointNear (I := 𝓡 3) (c := p) (r • (b - a))) +
      D (pointNear (I := 𝓡 3) (c := p) (-(r • (a + b)))) -
      D (pointNear (I := 𝓡 3) (c := p) (r • (a - b))) =
        v true true - v false true - v true false + v false false := by
  have ha1 := frame_eq_zero_of_isTangentTo h.mem_maximalAtlas h.mem_source hA ha
  have hb0 := frame_eq_zero_of_isTangentTo h.mem_maximalAtlas h.mem_source hB hb
  have hdet := (isPositiveTriple_iff h a b).1 hpos
  rw [ha1, zero_mul, sub_zero] at hdet
  have key : ∀ w : Space, frame e p w 0 ≠ 0 → frame e p w 1 ≠ 0 → ∀ᶠ r : ℝ in 𝓝[>] 0,
      D (pointNear (I := 𝓡 3) (c := p) (r • w)) =
        v (decide (0 < frame e p w 0)) (decide (0 < frame e p w 1)) := by
    intro w h0 h1
    have hd := hasDerivAt_pointNear h.mem_maximalAtlas h.mem_source w
    have hc : ∀ l, e (pointNear (I := 𝓡 3) (c := p) ((0 : ℝ) • w)) l = 0 := fun l => by
      have : pointNear (I := 𝓡 3) (c := p) ((0 : ℝ) • w) = p := by
        simp [pointNear]
      rw [this, h.map_self]
      rfl
    have ht : Tendsto (fun r : ℝ => pointNear (I := 𝓡 3) (c := p) (r • w)) (𝓝 0) (𝓝 p) := by
      have h2 : Tendsto (fun r : ℝ => extChartAt (𝓡 3) p p + r • w) (𝓝 0)
          (𝓝 (extChartAt (𝓡 3) p p)) := by
        have : Continuous fun r : ℝ => extChartAt (𝓡 3) p p + r • w := by fun_prop
        simpa using this.tendsto 0
      have h3 := (continuousAt_extChartAt_symm (I := 𝓡 3) p).tendsto.comp h2
      rwa [extChartAt_to_inv] at h3
    filter_upwards [eventually_sign (hd 0) (hc 0) h0, eventually_sign (hd 1) (hc 1) h1,
      (ht.eventually hv).filter_mono nhdsWithin_le_nhds] with r h2 h3 h4
    rw [h4 h2.1 h3.1]
    simp only [h2.2, h3.2]
  have hne := mul_ne_zero_iff.1 hdet.ne'
  have k0 := key (a + b) (by simpa [hb0] using hne.1) (by simpa [ha1] using hne.2)
  have k1 := key (b - a) (by simpa [hb0] using hne.1) (by simpa [ha1] using hne.2)
  have k2 := key (-(a + b)) (by simpa [hb0] using hne.1) (by simpa [ha1] using hne.2)
  have k3 := key (a - b) (by simpa [hb0] using hne.1) (by simpa [ha1] using hne.2)
  filter_upwards [k0, k1, k2, k3] with r h0 h1 h2 h3
  rw [smul_neg] at h2
  rw [h0, h1, h2, h3]
  simp only [map_add, map_sub, map_neg, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, ha1, hb0,
    add_zero, zero_add, sub_zero, zero_sub, Left.neg_pos_iff]
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hdet with ⟨h4, h5⟩ | ⟨h4, h5⟩
  · rw [decide_eq_true h4, decide_eq_true h5, decide_eq_false h4.not_gt, decide_eq_false h5.not_gt]
    ring
  · rw [decide_eq_true h4, decide_eq_true h5, decide_eq_false h4.not_gt, decide_eq_false h5.not_gt]
    ring

omit [IsManifold (𝓡 3) ∞ N] in
/-- The vectors of the frame are tangent to the coordinate planes. -/
theorem isTangentTo_of_frame (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N) (hp : p ∈ e.source)
    (h0 : e p = 0) {A : Set N} {k l : Fin 3} (hkl : k ≠ l)
    (hA : ∀ᶠ q in 𝓝 p, e q k = 0 → q ∈ A) {w : Space}
    (hw : frame e p w = EuclideanSpace.single l (1 : ℝ)) :
    IsTangentTo (I := 𝓡 3) (c := p) A w := by
  have hd := mdifferentiable he
  have ht : (0 : Space) ∈ e.target := h0 ▸ e.map_source hp
  have hs0 : e.symm 0 = p := by rw [← h0, e.left_inv hp]
  set g : ℝ →L[ℝ] Space := (1 : ℝ →L[ℝ] ℝ).smulRight (EuclideanSpace.single l (1 : ℝ))
  have h2 : HasMFDerivAt (𝓡 3) (𝓡 3) e.symm (g 0) (mfderiv (𝓡 3) (𝓡 3) e.symm (e p)) := by
    rw [map_zero, h0]
    exact (hd.symm.mdifferentiableAt ht).hasMFDerivAt
  have h3 := h2.comp 0 g.hasMFDerivAt
  refine ⟨e.symm ∘ g, by simp [hs0], ?_, ?_⟩
  · have h4 : Tendsto g (𝓝 0) (𝓝 0) := by simpa using g.continuous.tendsto 0
    have h5 : Tendsto (e.symm ∘ g) (𝓝 0) (𝓝 p) := by
      have := (e.continuousAt_symm ht).tendsto.comp h4
      rwa [hs0] at this
    filter_upwards [h5.eventually hA, h4.eventually (e.open_target.mem_nhds ht)] with t h6 h7
    refine h6 ?_
    rw [Function.comp_apply, e.right_inv h7]
    simp [g, hkl]
  · let L : Space →L[ℝ] Space := mfderiv (𝓡 3) (𝓡 3) e.symm (e p)
    have h4 : L (frame e p w) = w := DFunLike.congr_fun (hd.symm_comp_deriv hp) w
    have h5 : L.comp g = (1 : ℝ →L[ℝ] ℝ).smulRight w := by
      refine ContinuousLinearMap.ext_ring ?_
      rw [hw] at h4
      simpa [g] using h4
    exact h3.congr_mfderiv h5

/-- There is a positive pair of vectors tangent to the two coordinate planes. -/
theorem exists_tangent_pair {X : Space} (h : IsFlowFrame o e p X) {A B : Set N}
    (hA : ∀ᶠ q in 𝓝 p, e q 1 = 0 → q ∈ A) (hB : ∀ᶠ q in 𝓝 p, e q 0 = 0 → q ∈ B) :
    ∃ a b : Space, IsTangentTo (I := 𝓡 3) (c := p) A a ∧ IsTangentTo (I := 𝓡 3) (c := p) B b ∧
      IsPositiveTriple (I := 𝓡 3) (c := p) o X a b := by
  obtain ⟨b', hb, -⟩ := h.exists_basis
  have hw : ∀ l : Fin 3, ∃ w, frame e p w = EuclideanSpace.single l (1 : ℝ) := fun l =>
    ⟨b' (Fin.cast finrank_euclideanSpace_fin.symm l), hb _⟩
  obtain ⟨a, ha⟩ := hw 0
  obtain ⟨b, hb⟩ := hw 1
  refine ⟨a, b, isTangentTo_of_frame h.mem_maximalAtlas h.mem_source h.map_self
    (by decide) hA ha, isTangentTo_of_frame h.mem_maximalAtlas h.mem_source h.map_self
    (by decide) hB hb, (isPositiveTriple_iff h a b).2 ?_⟩
  simp [ha, hb]

variable {h s : N → ℝ} (F : SideFlow o h s)

/-- The points of the open side on no orbit into a zero of index one or out of one of index two. -/
def region : Set N :=
  {x | 0 < h x} \
    ((⋃ i, stableIn h F.field (F.low i)) ∪ ⋃ j, unstableIn h F.field (F.high j))

/-- The discs out of the zeros of index one. -/
def lowDiscs : Set N := ⋃ i, unstableIn h F.field (F.low i)

/-- The discs into the zeros of index two. -/
def highDiscs : Set N := ⋃ j, stableIn h F.field (F.high j)

/-- Off the discs the region is the set of regular points. -/
theorem region_diff : region F \ (lowDiscs F ∪ highDiscs F) = F.regular := by
  ext x
  simp only [region, lowDiscs, highDiscs, SideFlow.regular, Set.mem_sdiff, mem_union, mem_iUnion,
    mem_ofPred_eq, not_or, not_exists]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩
    exact ⟨h1, fun i => ⟨h4 i, h2 i⟩, fun j => ⟨h3 j, h5 j⟩⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, fun i => (h2 i).2, fun j => (h3 j).1⟩, fun i => (h2 i).1, fun j => (h3 j).2⟩

variable [T2Space N] {φ : ℝ → N → N}

/-- A point on an orbit between two zeros belongs to the region and to both kinds of discs. -/
theorem mem_of_connection (hφ : IsFlowOf φ F.field) {i j : Fin F.size}
    (hp : p ∈ F.connection i j) : p ∈ region F ∩ (lowDiscs F ∩ highDiscs F) := by
  have h1 := (mem_unstableIn_iff F.contMDiff_field hφ).1 hp.1
  have h2 := (mem_stableIn_iff F.contMDiff_field hφ).1 hp.2
  refine ⟨⟨?_, ?_⟩, mem_iUnion.2 ⟨i, hp.1⟩, mem_iUnion.2 ⟨j, hp.2⟩⟩
  · simpa [hφ.map_zero] using h1.1 0 le_rfl
  · rintro (hm | hm) <;> obtain ⟨k, hk⟩ := mem_iUnion.1 hm
    · have h3 := ((mem_stableIn_iff F.contMDiff_field hφ).1 hk).2
      have := F.injective (a₁ := Sum.inl k) (a₂ := Sum.inr j) (tendsto_nhds_unique h3 h2.2)
      simp at this
    · have h3 := ((mem_unstableIn_iff F.contMDiff_field hφ).1 hk).2
      have := F.injective (a₁ := Sum.inr k) (a₂ := Sum.inl i) (tendsto_nhds_unique h3 h1.2)
      simp at this

variable [CompactSpace N]

/-- Near a point on an orbit between two zeros the discs are the two coordinate planes of a chart
in which the discs of these zeros are. -/
theorem eventually_planes (hh : Chartwise.IsCompactSide h) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
    (hφ : IsFlowOf φ F.field) {i j : Fin F.size} (hp : p ∈ F.connection i j) (hpe : p ∈ e.source)
    (hdisc : ∀ q ∈ e.source, (q ∈ unstableIn h F.field (F.low i) ↔ e q 1 = 0) ∧
      (q ∈ stableIn h F.field (F.high j) ↔ e q 0 = 0)) :
    ∀ᶠ q in 𝓝 p, (q ∈ lowDiscs F ↔ e q 1 = 0) ∧ (q ∈ highDiscs F ↔ e q 0 = 0) ∧
      (q ∈ F.regular ↔ e q 0 ≠ 0 ∧ e q 1 ≠ 0) := by
  obtain ⟨e', -, hpe', -, -, -, hoth⟩ := F.transverse i j p hp
  have hne : p ≠ F.low i := fun e => by
    have h1 := (mem_stableIn_iff F.contMDiff_field hφ).1 hp.2
    simp only [e, F.flow_low hφ i] at h1
    have h2 := F.injective (a₁ := Sum.inl i) (a₂ := Sum.inr j)
      (tendsto_nhds_unique tendsto_const_nhds h1.2)
    simp at h2
  obtain ⟨f, -, -, hev⟩ := F.exists_disc_chart hh hs hφ hp.1
  filter_upwards [e.open_source.mem_nhds hpe, e'.open_source.mem_nhds hpe', hev,
    (F.eventually_notMem_stableIn_low hh hs hφ hp.1 hne).1] with z hz hz' ⟨hh0, _, huni⟩ hnl
  obtain ⟨h1, h2⟩ := hdisc z hz
  obtain ⟨-, -, hol, hoh⟩ := hoth z hz'
  have h3 : z ∈ lowDiscs F ↔ e z 1 = 0 := by
    rw [← h1]
    refine ⟨fun hm => ?_, fun hm => mem_iUnion.2 ⟨i, hm⟩⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 hm
    exact huni _ hk ▸ hk
  have h4 : z ∈ highDiscs F ↔ e z 0 = 0 := by
    rw [← h2]
    refine ⟨fun hm => ?_, fun hm => mem_iUnion.2 ⟨j, hm⟩⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 hm
    obtain rfl : k = j := by_contra fun hkj => hoh k hkj hk
    exact hk
  refine ⟨h3, h4, ?_⟩
  rw [← region_diff, Set.mem_sdiff, mem_union, not_or, h3, h4, and_comm (a := ¬ e z 1 = 0)]
  refine and_iff_right ⟨hh0, ?_⟩
  rintro (hm | hm) <;> obtain ⟨k, hk⟩ := mem_iUnion.1 hm
  · exact hnl k hk
  · have := F.injective (a₁ := Sum.inr k) (a₂ := Sum.inl i) (huni _ hk)
    simp at this

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
  [CompactSpace N] in
/-- A function that is locally constant on the regular points has near `p` one value on each of the
four quadrants, if the regular points are the points off two coordinate planes. -/
theorem exists_quadrant_values (hpe : p ∈ e.source) (h0 : e p = 0) {R : Set N}
    (hR : ∀ᶠ q in 𝓝 p, q ∈ R ↔ e q 0 ≠ 0 ∧ e q 1 ≠ 0) {D : N → ℤ}
    (hD : ∀ q ∈ R, ∀ᶠ r in 𝓝 q, D r = D q) :
    ∃ v : Bool → Bool → ℤ, ∃ δ > 0, ∀ q ∈ e.source ∩ e ⁻¹' Metric.ball 0 δ, e q 0 ≠ 0 →
      e q 1 ≠ 0 → D q = v (decide (0 < e q 0)) (decide (0 < e q 1)) := by
  have ht : (0 : Space) ∈ e.target := h0 ▸ e.map_source hpe
  have hs0 : e.symm 0 = p := by rw [← h0, e.left_inv hpe]
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((show ∀ᶠ z in 𝓝 (0 : Space), z ∈ e.target from e.open_target.mem_nhds ht).and
      ((e.continuousAt_symm ht).eventually (by rwa [hs0])))
  let sg : Bool → ℝ := fun b => bif b then 1 else -1
  have hsg : ∀ a : ℝ, a ≠ 0 → 0 < sg (decide (0 < a)) * a := fun a ha => by
    rcases lt_or_gt_of_ne ha with h | h
    · rw [decide_eq_false h.not_gt]
      simpa [sg] using h
    · rw [decide_eq_true h]
      simpa [sg] using h
  let pt : Bool → Bool → Space := fun a b =>
    EuclideanSpace.single 0 (sg a * (δ / 3)) + EuclideanSpace.single 1 (sg b * (δ / 3))
  have hpt : ∀ a b, pt a b ∈ Metric.ball (0 : Space) δ := fun a b => by
    rw [mem_ball_zero_iff]
    refine (norm_add_le _ _).trans_lt ?_
    have h3 : 0 ≤ δ / 3 := by positivity
    have h1 : ∀ a, |sg a * (δ / 3)| = δ / 3 := fun a => by
      cases a <;> simp [sg, h3]
    rw [PiLp.norm_single, PiLp.norm_single, Real.norm_eq_abs, Real.norm_eq_abs, h1, h1]
    linarith
  refine ⟨fun a b => D (e.symm (pt a b)), δ, hδ, fun q hq hq0 hq1 => ?_⟩
  set a := decide (0 < e q 0)
  set b := decide (0 < e q 1)
  have hconv : Convex ℝ
      (Metric.ball (0 : Space) δ ∩ ({u | 0 < sg a * u 0} ∩ {u | 0 < sg b * u 1})) :=
    (convex_ball 0 δ).inter ((convex_halfSpace_gt (f := fun u : Space => sg a * u 0)
      ⟨fun u v => by simp [mul_add], fun r u => by simp; ring⟩ 0).inter
      (convex_halfSpace_gt (f := fun u : Space => sg b * u 1)
        ⟨fun u v => by simp [mul_add], fun r u => by simp; ring⟩ 0))
  have hpre := hconv.isPreconnected.image e.symm
    (e.continuousOn_symm.mono fun u hu => (hball u hu.1).1)
  have hsub : e.symm '' (Metric.ball (0 : Space) δ ∩
      ({u | 0 < sg a * u 0} ∩ {u | 0 < sg b * u 1})) ⊆ R := by
    rintro _ ⟨u, ⟨hu, hu0, hu1⟩, rfl⟩
    obtain ⟨h1, h2⟩ := hball u hu
    rw [h2, e.right_inv h1]
    exact ⟨fun h => by simp [h] at hu0, fun h => by simp [h] at hu1⟩
  have hsq : ∀ c : Bool, sg c * (sg c * (δ / 3)) = δ / 3 := fun c => by cases c <;> simp [sg]
  refine hpre.constant (fun r hr => tendsto_nhds_of_eventually_eq
    ((hD r (hsub hr)).filter_mono nhdsWithin_le_nhds))
    ⟨e q, ⟨hq.2, hsg _ hq0, hsg _ hq1⟩, e.left_inv hq.1⟩
    ⟨pt a b, ⟨hpt a b, ?_, ?_⟩, rfl⟩
  · show 0 < sg a * pt a b 0
    simp only [pt, PiLp.add_apply, PiLp.single_apply]
    simp [hsq, hδ]
  · show 0 < sg b * pt a b 1
    simp only [pt, PiLp.add_apply, PiLp.single_apply]
    simp [hsq, hδ]

open Classical in
/-- **The domains of a flow across a side** are the domains along the trajectories of its field for
the discs at its zeros, which vanish next to the sutures. -/
theorem isDomain_iff_isFlowDomain (hh : Chartwise.IsCompactSide h)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (x y : Set N) (D : N → ℤ) :
    F.IsDomain x y D ↔ IsFlowDomain o (fun q => F.field q) (region F) (lowDiscs F) (highDiscs F)
      {q | h q = 0 ∧ s q = 0} x y D := by
  obtain ⟨φ, hφ⟩ := exists_isFlowOf F.contMDiff_field
  have hopen := F.isOpen_regular hh hs hφ
  have hind : ∀ (S : Set N) (q : N), S.indicator (1 : N → ℤ) q = if q ∈ S then 1 else 0 :=
    fun S q => by rw [indicator_apply]; rfl
  constructor
  · intro hD
    refine ⟨fun q hq => ?_, fun q hq => ?_, fun c hc a b ha hb hpos => ?_⟩
    · rw [region_diff] at hq
      have := hD.1 q hq
      rwa [hopen.nhdsWithin_eq hq] at this
    · rw [region_diff]
      exact eventually_nhdsWithin_iff.1 (hD.2.1 q hq.1 hq.2)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hc.2.1
      obtain ⟨j, hj⟩ := mem_iUnion.1 hc.2.2
      obtain ⟨e, he, hce, he0, hbas, hdisc, v, hv, hcor⟩ := hD.2.2 i j c ⟨hi, hj⟩
      have hfr : IsFlowFrame o e c (F.field c) := ⟨he, hce, he0, hbas, (hdisc c hce).1⟩
      have hpl := eventually_planes F hh hs hφ ⟨hi, hj⟩ hce fun q hq => (hdisc q hq).2
      have := eventually_corner hfr (hpl.mono fun q hq => hq.1.1) (hpl.mono fun q hq => hq.2.1.1)
        (D := D) (v := v) ?_ ha hb hpos
      · filter_upwards [this] with r hr
        rw [hind, hind, ← hcor]
        exact hr
      · filter_upwards [hpl, e.open_source.mem_nhds hce] with q hq hqe h0 h1
        exact hv q ⟨hqe, hq.2.2.2 ⟨h0, h1⟩⟩ h0 h1
  · intro hD
    have h1 : ∀ q ∈ F.regular, ∀ᶠ r in 𝓝 q, D r = D q := fun q hq =>
      hD.eventually_eq q (by rwa [region_diff])
    refine ⟨fun q hq => (h1 q hq).filter_mono nhdsWithin_le_nhds, fun q hq hsq => ?_,
      fun i j p hp => ?_⟩
    · have := hD.eventually_eq_zero q ⟨hq, hsq⟩
      rw [region_diff] at this
      exact eventually_nhdsWithin_iff.2 this
    · obtain ⟨e, he, hpe, he0, hbas, hfield, hdisc⟩ := F.transverse i j p hp
      have hfr : IsFlowFrame o e p (F.field p) := ⟨he, hpe, he0, hbas, (hfield p hpe).2⟩
      have hpl := eventually_planes F hh hs hφ hp hpe fun q hq =>
        ⟨(hdisc q hq).1, (hdisc q hq).2.1⟩
      obtain ⟨v, δ, hδ, hv⟩ := exists_quadrant_values hpe he0 (hpl.mono fun q hq => hq.2.2) h1
      set W := e.source ∩ e ⁻¹' Metric.ball 0 δ
      have hW : IsOpen W := e.isOpen_inter_preimage Metric.isOpen_ball
      have hpW : p ∈ W := ⟨hpe, by simp [he0, hδ]⟩
      obtain ⟨a, b, ha, hb, hpos⟩ := exists_tangent_pair hfr (hpl.mono fun q hq => hq.1.2)
        (hpl.mono fun q hq => hq.2.1.2)
      have h2 := eventually_corner hfr (hpl.mono fun q hq => hq.1.1)
        (hpl.mono fun q hq => hq.2.1.1) (D := D) (v := v)
        (by filter_upwards [hW.mem_nhds hpW] with q hq using hv q hq) ha hb hpos
      obtain ⟨r, h3, h4⟩ := (h2.and (hD.corner p (mem_of_connection F hφ hp) a b ha hb hpos)).exists
      refine ⟨e.restr W, restr_mem_maximalAtlas _ he hW, ?_, he0, hbas, fun q hq => ?_, v,
        fun q hq => ?_, ?_⟩
      · rw [e.restr_source' _ hW]
        exact ⟨hpe, hpW⟩
      · rw [e.restr_source' _ hW] at hq
        exact ⟨(hfield q hq.1).2, (hdisc q hq.1).1, (hdisc q hq.1).2.1⟩
      · rw [e.restr_source' _ hW] at hq
        exact hv q hq.1.2
      · rw [← hind, ← hind]
        exact h3.symm.trans h4

end Published3.Links.FlowDomain

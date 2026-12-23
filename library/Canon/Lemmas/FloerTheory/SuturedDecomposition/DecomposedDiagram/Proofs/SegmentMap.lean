/-
The segments carried into the cut.
-/
import Canon.Bridge.Proofs.Sutured.DecomposedDiagram.TubeStretch
import Canon.Lemmas.FloerTheory.SuturedDecomposition.DecomposedDiagram.Proofs.EndSegments
import Canon.Lemmas.Sutured.Decomposition.DecomposedDiagram.SegmentStretch

/-!
# Segments in the cut

A stretch of the complement of the surface onto the cut, with the two limits at the surface, is
extended to segments, with the side of their ends.  The point of a segment at a relative height
depends continuously on the segment, also at the ends, and the point carried into the cut
determines the point of `M` and, on the surface, the side.

## Main definitions and results

* `FarFloer.Sutured.IsCutStretch`: the stretch, and `FarFloer.Sutured.exists_cutStretch`.
* `FarFloer.Sutured.IsCutStretch.eq_of_extendAcross_eq`
* `FarFloer.Sutured.CutData.exists_segmentMap`
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.Sutured

open _root_.Sutured _root_.Sutured.BalancedDiagram

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {C : SurfaceCut D.Surface}
  {S : DecomposingSurface γ}

/-- The map `G` identifies the complement of the surface with the cut without its sides, keeps the
parts of the boundary and tends to the sides at the surface. -/
structure IsCutStretch (S : DecomposingSurface γ) (G : M → M) : Prop where
  /-- It is continuous. -/
  continuousOn : ContinuousOn G S.carrierᶜ
  /-- It is injective. -/
  injOn : InjOn G S.carrierᶜ
  /-- Its image is the cut without the sides. -/
  image_eq : G '' S.carrierᶜ = S.cut \ (S.side 1 ∪ S.side (-1))
  /-- The image of the interior is dense in the cut. -/
  closure_image : closure (G '' ((𝓡∂ 3).interior M \ S.carrier)) = S.cut
  /-- It keeps the boundary. -/
  mem_boundary_iff : ∀ q ∉ S.carrier, G q ∈ (𝓡∂ 3).boundary M ↔ q ∈ (𝓡∂ 3).boundary M
  /-- It keeps the parts of the boundary. -/
  parts : ∀ q ∈ (𝓡∂ 3).boundary M \ S.carrier, (G q ∈ γ.rPlus ↔ q ∈ γ.rPlus) ∧
    (G q ∈ γ.rMinus ↔ q ∈ γ.rMinus) ∧ (G q ∈ γ.annuli ↔ q ∈ γ.annuli)
  /-- The limit from the positive side. -/
  tendsto_pos : ∀ x,
    Tendsto G (𝓝[S.tube '' {p | 0 < p.2}] S.tube (x, 0)) (𝓝 (S.tube (x, 1)))
  /-- The limit from the negative side. -/
  tendsto_neg : ∀ x,
    Tendsto G (𝓝[S.tube '' {p | p.2 < 0}] S.tube (x, 0)) (𝓝 (S.tube (x, -1)))

/-- A stretch that agrees with a positive local diffeomorphism on a compact set. -/
theorem exists_cutStretch (hT : γ.tori = ∅) {Y : Set M} (hY : IsCompact Y)
    (hYU : Y ⊆ (𝓡∂ 3).interior M \ S.carrier) :
    ∃ G ι : M → M, IsCutStretch S G ∧
      ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ ι ((𝓡∂ 3).interior M \ S.carrier) ∧
      (∀ q ∈ (𝓡∂ 3).interior M \ S.carrier, ∀ v, IsPositiveFrame o q v →
        IsPositiveFrame o (ι q) fun k => mfderiv (𝓡∂ 3) (𝓡∂ 3) ι q (v k)) ∧
      EqOn G ι Y := by
  obtain ⟨G, ι, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := S.exists_tubeStretch hT hY hYU
  exact ⟨G, ι, ⟨h3, h4, h5, h6, h7, h8, h9, h10⟩, h1, h2, h11⟩

namespace IsCutStretch

variable {G : M → M} (hG : IsCutStretch S G)

include hG

theorem apply_mem {q : M} (hq : q ∉ S.carrier) :
    G q ∈ S.cut ∧ ∀ x : S.Surface, ∀ σ : ℝ, σ = 1 ∨ σ = -1 → G q ≠ S.tube (x, σ) := by
  obtain ⟨hc, hs⟩ := hG.image_eq.subset (mem_image_of_mem G hq)
  refine ⟨hc, fun x σ hσ he => hs ?_⟩
  rcases hσ with rfl | rfl
  · exact Or.inr (S.mem_side_iff.2 ⟨x, by rw [he]; norm_num⟩)
  · exact Or.inl (S.mem_side_iff.2 ⟨x, by rw [he]; norm_num⟩)

/-- **The point carried into the cut determines the point, and the side on the surface.** -/
theorem eq_of_extendAcross_eq {p p' : M} {σ σ' : ℝ} (hσ : p ∈ S.carrier → σ = 1 ∨ σ = -1)
    (hσ' : p' ∈ S.carrier → σ' = 1 ∨ σ' = -1)
    (h : S.extendAcross G σ p = S.extendAcross G σ' p') :
    p = p' ∧ (p ∈ S.carrier → σ = σ') := by
  by_cases hp : p ∈ S.carrier <;> by_cases hp' : p' ∈ S.carrier
  · obtain ⟨⟨x, t⟩, (rfl : t = 0), rfl⟩ := id hp
    obtain ⟨⟨x', t⟩, (rfl : t = 0), rfl⟩ := id hp'
    rw [S.extendAcross_tube, S.extendAcross_tube] at h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (S.injective_tube h)
    have h1 : x = x' := h1
    exact ⟨by rw [h1], fun _ => h2⟩
  · obtain ⟨⟨x, t⟩, (rfl : t = 0), rfl⟩ := id hp
    rw [S.extendAcross_tube, S.extendAcross_of_notMem hp'] at h
    exact absurd h.symm ((hG.apply_mem hp').2 x σ (hσ hp))
  · obtain ⟨⟨x, t⟩, (rfl : t = 0), rfl⟩ := id hp'
    rw [S.extendAcross_tube, S.extendAcross_of_notMem hp] at h
    exact absurd h ((hG.apply_mem hp).2 x σ' (hσ' hp'))
  · rw [S.extendAcross_of_notMem hp, S.extendAcross_of_notMem hp'] at h
    exact ⟨hG.injOn hp hp' h, fun h' => absurd h' hp⟩

theorem extendAcross_mem_cut {p : M} {σ : ℝ} (hσ : p ∈ S.carrier → σ = 1 ∨ σ = -1) :
    S.extendAcross G σ p ∈ S.cut := by
  by_cases hp : p ∈ S.carrier
  · obtain ⟨⟨x, t⟩, (rfl : t = 0), rfl⟩ := id hp
    rw [S.extendAcross_tube, S.tube_mem_cut_iff]
    rcases hσ hp with rfl | rfl <;> simp
  · rw [S.extendAcross_of_notMem hp]
    exact (hG.apply_mem hp).1

end IsCutStretch

/-- Of two points with the same exit, the farther reaches the nearer. -/
theorem IsExit.between {σ t t' : ℝ} {x x' y : M} (h : IsExit D S σ x t y) (hσ : σ = 1 ∨ σ = -1)
    (h' : IsExit D S σ x' t' y) (hle : σ * t' ≤ σ * t) :
    t - t' ∈ uIcc 0 t ∧ t - t' ≠ t ∧ CurveReaches D.field x (t - t') x' := by
  refine ⟨(mem_uIcc_zero_iff hσ h.mul_pos.le).2 ?_, fun he => h'.time_ne_zero (by linarith),
    by simpa [sub_eq_add_neg] using h.reaches.trans D.isGradientLike.1 h'.reaches.symm⟩
  rw [mul_sub]
  constructor <;> linarith [h'.mul_pos]

namespace CutData

variable (K : CutData D C S)

/-- The lower end of a segment. -/
def lowerEnd (b : C.Decomposed × ℝ) : M := (K.endTimes b).2.1

/-- The upper end of a segment. -/
def upperEnd (b : C.Decomposed × ℝ) : M := (K.endTimes b).2.2

/-- The time of the lower end. -/
def lowerTime (b : C.Decomposed × ℝ) : ℝ := (K.endTimes b).1.1

/-- The time of the upper end. -/
def upperTime (b : C.Decomposed × ℝ) : ℝ := (K.endTimes b).1.2

/-- The height at a relative height on a segment. -/
def segmentHeight (b : C.Decomposed × ℝ) (u : ℝ) : ℝ :=
  (1 - u) * D.height (K.lowerEnd b) + u * D.height (K.upperEnd b)

/-- The difference of the heights of the ends of a segment. -/
def segmentLength (b : C.Decomposed × ℝ) : ℝ :=
  D.height (K.upperEnd b) - D.height (K.lowerEnd b)

theorem reaches_ends {b : C.Decomposed × ℝ} (hb : b ∈ K.endParams) :
    CurveReaches D.field (K.base b) (K.lowerTime b) (K.lowerEnd b) ∧
      CurveReaches D.field (K.base b) (K.upperTime b) (K.upperEnd b) ∧
      K.lowerTime b ≤ K.upperTime b :=
  ⟨(K.endTimes_spec hb).1, (K.endTimes_spec hb).2.1, (K.endTimes_spec hb).2.2.1⟩

/-- An end on the surface has the side of that end, with a segment that is not a point. -/
theorem side_spec {b : C.Decomposed × ℝ} (hb : b ∈ K.endParams) :
    (K.side b = -1 ∧ K.upperEnd b ∈ S.carrier ∧ D.height (K.lowerEnd b) = -1) ∨
      (K.side b = 1 ∧ K.lowerEnd b ∈ S.carrier ∧ D.height (K.upperEnd b) = 1) ∨
      (K.side b = 0 ∧ D.height (K.lowerEnd b) = -1 ∧ D.height (K.upperEnd b) = 1 ∧
        ∀ r p, CurveReaches D.field (K.base b) r p → p ∉ S.carrier) :=
  (K.endTimes_spec hb).2.2.2

theorem side_of_upper_mem {b : C.Decomposed × ℝ} (hb : b ∈ K.endParams)
    (hlt : K.lowerTime b < K.upperTime b) (h : K.upperEnd b ∈ S.carrier) : K.side b = -1 := by
  obtain ⟨h0, h1, -⟩ := K.reaches_ends hb
  rcases K.side_spec hb with ⟨hs, -⟩ | ⟨-, hl, -⟩ | ⟨-, -, -, hno⟩
  · exact hs
  · exact absurd (K.adapted.crossing_unique hl h h0 h1).1 hlt.ne
  · exact absurd h (hno _ _ h1)

theorem side_of_lower_mem {b : C.Decomposed × ℝ} (hb : b ∈ K.endParams)
    (hlt : K.lowerTime b < K.upperTime b) (h : K.lowerEnd b ∈ S.carrier) : K.side b = 1 := by
  obtain ⟨h0, h1, -⟩ := K.reaches_ends hb
  rcases K.side_spec hb with ⟨-, hu, -⟩ | ⟨hs, -⟩ | ⟨-, -, -, hno⟩
  · exact absurd (K.adapted.crossing_unique h hu h0 h1).1 hlt.ne
  · exact hs
  · exact absurd h (hno _ _ h0)

/-- Between the ends a segment is off the surface. -/
theorem notMem_carrier_of_mem_Ioo {b : C.Decomposed × ℝ} (hb : b ∈ K.endParams) {r : ℝ}
    (hr : r ∈ Ioo (K.lowerTime b) (K.upperTime b)) {p : M}
    (hp : CurveReaches D.field (K.base b) r p) : p ∉ S.carrier := fun hS => by
  obtain ⟨h0, h1, -⟩ := K.reaches_ends hb
  rcases K.side_spec hb with ⟨-, hu, -⟩ | ⟨-, hl, -⟩ | ⟨-, -, -, hno⟩
  · exact hr.2.ne (K.adapted.crossing_unique hS hu hp h1).1
  · exact hr.1.ne' (K.adapted.crossing_unique hS hl hp h0).1
  · exact hno _ _ hp hS

theorem side_eq_of_mem {b : C.Decomposed × ℝ} (hb : b ∈ K.endParams) {s : ℝ} {p : M}
    (hp : CurveReaches D.field (K.base b) s p) (hS : p ∈ S.carrier) :
    K.side b = 1 ∨ K.side b = -1 := by
  rcases K.side_spec hb with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, -, hno⟩
  · exact Or.inr h
  · exact Or.inl h
  · exact absurd hS (hno _ _ hp)

theorem segmentLength_nonneg {b : C.Decomposed × ℝ} (hb : b ∈ K.endParams) :
    0 ≤ K.segmentLength b := by
  obtain ⟨h0, h1, hle⟩ := K.reaches_ends hb
  rcases hle.eq_or_lt with h | h
  · have he : K.lowerEnd b = K.upperEnd b := by
      refine h0.eq D.isGradientLike.1 ?_
      rw [h]
      exact h1
    rw [segmentLength, he, sub_self]
  · exact sub_nonneg.2 (height_lt_of_reaches_of_lt (K.field_base_ne_zero hb) h h0 h1).le

theorem segmentLength_eq_zero {b : C.Decomposed × ℝ} (hb : b ∈ K.endParams)
    (h : K.segmentLength b = 0) :
    K.lowerTime b = K.upperTime b ∧ K.lowerEnd b = K.upperEnd b := by
  obtain ⟨h0, h1, -⟩ := K.reaches_ends hb
  exact eq_of_reaches_height (K.field_base_ne_zero hb) h0 h1 (sub_eq_zero.1 h).symm

theorem segmentLength_pos_of_pos {b : C.Decomposed × ℝ} (hb : b ∈ K.lineParams) :
    0 < K.segmentLength b :=
  sub_pos.2 (K.isSegment_endTimes hb).height_lt

theorem continuousOn_ends :
    ContinuousOn K.lowerTime K.endParams ∧ ContinuousOn K.upperTime K.endParams ∧
      ContinuousOn K.lowerEnd K.endParams ∧ ContinuousOn K.upperEnd K.endParams :=
  ⟨K.continuousOn_endTimes.fst.fst, K.continuousOn_endTimes.fst.snd,
    K.continuousOn_endTimes.snd.fst, K.continuousOn_endTimes.snd.snd⟩

theorem continuousOn_segmentLength : ContinuousOn K.segmentLength K.endParams :=
  (D.isGradientLike.2.1.continuous.comp_continuousOn K.continuousOn_ends.2.2.2).sub
    (D.isGradientLike.2.1.continuous.comp_continuousOn K.continuousOn_ends.2.2.1)

/-- The point `p` at the relative height `u` on a segment. -/
def IsSegmentPoint (b : C.Decomposed × ℝ) (u : ℝ) (p : M) : Prop :=
  ∃ s ∈ Icc (K.lowerTime b) (K.upperTime b),
    CurveReaches D.field (K.base b) s p ∧ D.height p = K.segmentHeight b u

theorem IsSegmentPoint.unique {K : CutData D C S} {b : C.Decomposed × ℝ} (hb : b ∈ K.endParams)
    {u : ℝ} {p p' : M} (h : K.IsSegmentPoint b u p) (h' : K.IsSegmentPoint b u p') : p = p' := by
  obtain ⟨s, -, hr, hh⟩ := h
  obtain ⟨s', -, hr', hh'⟩ := h'
  exact (eq_of_reaches_height (K.field_base_ne_zero hb) hr hr' (hh.trans hh'.symm)).2

/-- **The points of the segments in the cut.** -/
theorem exists_segmentMap {G : M → M} (hG : IsCutStretch S G) :
    ∃ Q : (C.Decomposed × ℝ) × ℝ → M, ContinuousOn Q (K.endParams ×ˢ Icc 0 1) ∧
      ∀ b ∈ K.endParams, ∀ u ∈ Icc (0 : ℝ) 1, ∃ p, K.IsSegmentPoint b u p ∧
        Q (b, u) = S.extendAcross G (K.side b) p := by
  classical
  let X := ↥K.endParams
  have hbase : ContinuousOn K.base K.endParams := K.continuousOn_base.mono fun b hb =>
    K.mem_domain_of_mem hb
  obtain ⟨hσ, hτ, -, -⟩ := K.continuousOn_ends
  obtain ⟨-, -, s, P, hs, hP, hsP⟩ := exists_heightPoint (X := X) (q := fun a => K.base a)
    (σ := fun a => K.lowerTime a) (τ := fun a => K.upperTime a) (y₀ := fun a => K.lowerEnd a)
    (y₁ := fun a => K.upperEnd a) hbase.domRestrict hσ.domRestrict hτ.domRestrict
    (fun a => (K.reaches_ends a.2).2.2) (fun a => K.field_base_ne_zero a.2)
    (fun a => (K.reaches_ends a.2).1) fun a => (K.reaches_ends a.2).2.1
  have hΦ := K.adapted.continuousOn_extendAcross (X := X) (q := fun a => K.base a)
    (σ := fun a => K.lowerTime a) (τ := fun a => K.upperTime a) (y₀ := fun a => K.lowerEnd a)
    (y₁ := fun a => K.upperEnd a) (sd := fun a => K.side a) hσ.domRestrict hτ.domRestrict
    (fun a => (K.reaches_ends a.2).1) (fun a => (K.reaches_ends a.2).2.1) hs hP
    (fun a u hu => ⟨(hsP a u hu).1, (hsP a u hu).2.1⟩)
    (fun a r hr p hp => K.notMem_carrier_of_mem_Ioo a.2 hr hp)
    (fun a h h' => K.side_of_upper_mem a.2 h h') (fun a h h' => K.side_of_lower_mem a.2 h h')
    (fun a h => by
      rcases K.side_spec a.2 with ⟨-, hu, -⟩ | ⟨h', -⟩ | ⟨h', -⟩
      · exact hu
      all_goals rw [h'] at h; norm_num at h)
    (fun a h => by
      rcases K.side_spec a.2 with ⟨h', -⟩ | ⟨-, hl, -⟩ | ⟨h', -⟩
      · rw [h'] at h; norm_num at h
      · exact hl
      · rw [h'] at h; norm_num at h)
    (fun a he hy => by
      obtain ⟨h0, h1, -⟩ := K.reaches_ends a.2
      have hye : K.lowerEnd a = K.upperEnd a := by
        refine h0.eq D.isGradientLike.1 ?_
        rw [show K.lowerTime a = K.upperTime a from he]
        exact h1
      have hc := K.continuousOn_ends
      rcases K.side_spec a.2 with ⟨hs', -, hl⟩ | ⟨hs', -, hu⟩ | ⟨-, hl, hu, -⟩
      · refine ⟨Or.inr hs', ?_⟩
        filter_upwards [((D.isGradientLike.2.1.continuous.comp hc.2.2.2.domRestrict).tendsto
          a).eventually
          (eventually_lt_nhds (show D.height (K.upperEnd a) < 0 by rw [← hye, hl]; norm_num))]
          with b hb
        rcases K.side_spec b.2 with ⟨hb', -⟩ | ⟨-, -, hb'⟩ | ⟨-, -, hb', -⟩
        · rw [hb', hs']
        all_goals exact absurd (show D.height (K.upperEnd b) < 0 from hb) (by rw [hb']; norm_num)
      · refine ⟨Or.inl hs', ?_⟩
        filter_upwards [((D.isGradientLike.2.1.continuous.comp hc.2.2.1.domRestrict).tendsto
          a).eventually
          (eventually_gt_nhds (show 0 < D.height (K.lowerEnd a) by rw [hye, hu]; norm_num))]
          with b hb
        rcases K.side_spec b.2 with ⟨-, -, hb'⟩ | ⟨hb', -⟩ | ⟨-, hb', -, -⟩
        · exact absurd (show 0 < D.height (K.lowerEnd b) from hb) (by rw [hb']; norm_num)
        · rw [hb', hs']
        · exact absurd (show 0 < D.height (K.lowerEnd b) from hb) (by rw [hb']; norm_num)
      · rw [hye, hu] at hl
        norm_num at hl)
    hG.continuousOn hG.tendsto_pos hG.tendsto_neg
  let Q : (C.Decomposed × ℝ) × ℝ → M := fun c =>
    if h : c.1 ∈ K.endParams then S.extendAcross G (K.side c.1) (P (⟨c.1, h⟩, c.2)) else K.base c.1
  refine ⟨Q, ?_, fun b hb u hu => ⟨P (⟨b, hb⟩, u), ⟨s (⟨b, hb⟩, u), (hsP ⟨b, hb⟩ u hu).1,
    (hsP ⟨b, hb⟩ u hu).2.1, (hsP ⟨b, hb⟩ u hu).2.2⟩, dif_pos hb⟩⟩
  have he : K.endParams ×ˢ Icc (0 : ℝ) 1 =
      Prod.map Subtype.val id '' ((univ : Set X) ×ˢ Icc (0 : ℝ) 1) := by
    rw [Set.prodMap_image_prod, image_univ, Subtype.range_coe, image_id]
  rw [he, (Topology.IsInducing.subtypeVal.prodMap Topology.IsInducing.id).continuousOn_image_iff]
  refine hΦ.congr fun c hc => ?_
  show Q ((c.1 : C.Decomposed × ℝ), c.2) = _
  exact dif_pos c.1.2

/-- Where a segment is a point the map is constant. -/
theorem segmentMap_eq_of_length_zero {G : M → M} {Q : (C.Decomposed × ℝ) × ℝ → M}
    (hQ : ∀ b ∈ K.endParams, ∀ u ∈ Icc (0 : ℝ) 1, ∃ p, K.IsSegmentPoint b u p ∧
      Q (b, u) = S.extendAcross G (K.side b) p)
    {b : C.Decomposed × ℝ} (hb : b ∈ K.endParams) (h : K.segmentLength b = 0)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : Q (b, u) = S.extendAcross G (K.side b) (K.lowerEnd b) := by
  obtain ⟨p, ⟨s, hs, hr, -⟩, hp⟩ := hQ b hb u hu
  obtain ⟨ht, -⟩ := K.segmentLength_eq_zero hb h
  rw [hp, hr.eq D.isGradientLike.1
    (show CurveReaches D.field (K.base b) s (K.lowerEnd b) by
      rw [show s = K.lowerTime b from le_antisymm (hs.2.trans ht.ge) hs.1]
      exact (K.reaches_ends hb).1)]

end CutData

end FarFloer.Sutured

end

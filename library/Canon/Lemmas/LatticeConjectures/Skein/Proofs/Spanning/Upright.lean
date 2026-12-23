/-
Squares at the vertices of a thickened graph set upright in the content boxes.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.Moves
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.UprightFamily
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.VertexRow
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.SingleLane

/-!
# Upright squares in the content boxes

Single lanes along the edges whose further data lie in the vertex pieces below the level `19 / 16`
are, for suitable profiles, in the lower halves of the content boxes there and on the middle
lines. An isotopy supported in these halves sets their squares upright in the coordinates of the
boxes and keeps the lanes.

## Main definitions

* `LatticeConjectures.Skein.contentLow`: the lower half of the open cube.

## Main results

* `LatticeConjectures.Skein.exists_contentProfile`: content boxes around a compact set.
* `LatticeConjectures.Skein.exists_upright`: all squares upright in the content boxes.
* `LatticeConjectures.Skein.bandMap_mem_contentBox`: the lanes near the ends of an edge.
* `LatticeConjectures.Skein.subset_openCube_union_lanes`: where the data then lie.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set Function Filter RibbonGraphB
  RibbonGraphB.Exists
open scoped ContDiff Manifold Topology

universe v w u

noncomputable section

namespace LatticeConjectures.Skein

/-- The lower half of the open cube. -/
def contentLow : Set (ℝ × ℝ × ℝ) :=
  Ioo 0 1 ×ˢ Ioo 0 1 ×ˢ Ioo 0 (1 / 2)

/-- The lower half of the cube is open. -/
theorem isOpen_contentLow : IsOpen contentLow :=
  isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)

/-- The lower half lies in the open cube. -/
theorem contentLow_subset_openCube : contentLow ⊆ openCube := fun _ ⟨h1, h2, h3⟩ =>
  ⟨⟨h1, h2⟩, h3.1, h3.2.trans (by norm_num)⟩

/-- **Profiles around a compact set** of the core of a vertex, with the standard lanes at the top
of the content box. -/
theorem exists_contentProfile {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K)
    (hsub : K ⊆ vertexCoreDom) :
    ∃ P : BoxProfile, P.across (1 / 4) = -1 ∧ P.across (5 / 8) = 0 ∧ P.across (7 / 8) = 1 ∧
      P.height 2 = 39 / 32 ∧ ∀ p ∈ K, p.1 ∈ Ioo (P.across 0) (P.across 1) ∧
        P.height 0 < p.2.1 ∧ p.2.2 ∈ Ioo (P.depth 0) (P.depth 1) := by
  set K' := insert (0 : ℝ × ℝ × ℝ) K
  have hK' : IsCompact K' := hK.insert 0
  have hne : K'.Nonempty := insert_nonempty _ _
  have hsub' : K' ⊆ vertexCoreDom := insert_subset
    ⟨by norm_num [vertexCoreDom], by norm_num [vertexCoreDom], by norm_num [vertexCoreDom]⟩ hsub
  obtain ⟨a, ha, hamax⟩ := hK'.exists_isMaxOn hne (continuous_fst.abs.continuousOn)
  obtain ⟨b, hb, hbmin⟩ := hK'.exists_isMinOn hne (continuous_snd.fst.continuousOn)
  obtain ⟨c, hc, hcmax⟩ := hK'.exists_isMaxOn hne (continuous_snd.snd.abs.continuousOn)
  obtain ⟨X, hX, hX'⟩ := exists_between (show max |a.1| 1 < 3 / 2 from
    max_lt (abs_lt.2 ⟨(hsub' ha).1.1, (hsub' ha).1.2⟩) (by norm_num))
  obtain ⟨y₀, hy, hy'⟩ := exists_between (show (-(1 / 2) : ℝ) < min b.2.1 (1 / 4) from
    lt_min (hsub' hb).2.1.1 (by norm_num))
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (show max |c.2.2| (1 / 8) < 1 / 4 from
    max_lt (abs_lt.2 ⟨(hsub' hc).2.2.1, (hsub' hc).2.2.2⟩) (by norm_num))
  obtain ⟨hXa, hX1⟩ := max_lt_iff.1 hX
  obtain ⟨hyb, hy4⟩ := lt_min_iff.1 hy'
  obtain ⟨hδc, hδ8⟩ := max_lt_iff.1 hδ
  obtain ⟨f, hf, hf', hfm, hfl⟩ := exists_bounded_interpolation
    (lo := -(3 / 2)) (hi := 3 / 2) (by norm_num)
    [(0, -X), (1 / 4, -1), (5 / 8, 0), (7 / 8, 1), (1, X)]
    (by norm_num; repeat' constructor
        all_goals linarith)
    (by simp only [one_div, List.mem_cons, List.not_mem_nil, or_false, mem_Ioo, forall_eq_or_imp,
      neg_lt_neg_iff, Left.neg_neg_iff, Nat.ofNat_pos, div_pos_iff_of_pos_left, and_self, forall_eq,
      true_and]; norm_num; repeat' constructor
        all_goals linarith)
  obtain ⟨g, hg, hg', hgm, hgl⟩ := exists_bounded_interpolation
    (lo := -(1 / 2)) (hi := 5 / 4) (by norm_num)
    [(0, y₀), (1 / 3, 1 / 4), (2 / 3, 3 / 4), (1, 19 / 16), (2, 39 / 32)]
    (by norm_num; repeat' constructor
        all_goals linarith)
    (by simp only [one_div, List.mem_cons, List.not_mem_nil, or_false, mem_Ioo, forall_eq_or_imp,
      forall_eq]; norm_num; repeat' constructor
        all_goals linarith)
  obtain ⟨k, hk, hk', hkm, hkl⟩ := exists_bounded_interpolation
    (lo := -(1 / 4)) (hi := 1 / 4) (by norm_num) [(0, -δ), (1 / 2, 0), (1, δ)]
    (by norm_num; linarith)
    (by simp only [one_div, List.mem_cons, List.not_mem_nil, or_false, mem_Ioo, forall_eq_or_imp,
      neg_lt_neg_iff, Left.neg_neg_iff, inv_pos, Nat.ofNat_pos, and_self, forall_eq,
      true_and]; norm_num; repeat' constructor
        all_goals linarith)
  let P : BoxProfile := ⟨f, g, k, hf, hg, hk, hf', hg', hk', hfm, hgm, hkm,
    hgl (1 / 3, 1 / 4) (by simp), hgl (2 / 3, 3 / 4) (by simp), hgl (1, 19 / 16) (by simp),
    hkl (1 / 2, 0) (by simp)⟩
  refine ⟨P, hfl (1 / 4, -1) (by simp), hfl (5 / 8, 0) (by simp), hfl (7 / 8, 1) (by simp),
    hgl (2, 39 / 32) (by simp), fun p hp => ?_⟩
  have h1 : |p.1| ≤ |a.1| := hamax (mem_insert_of_mem _ hp)
  have h2 : b.2.1 ≤ p.2.1 := hbmin (mem_insert_of_mem _ hp)
  have h3 : |p.2.2| ≤ |c.2.2| := hcmax (mem_insert_of_mem _ hp)
  refine ⟨?_, ?_, ?_⟩
  · change p.1 ∈ Ioo (f 0) (f 1)
    rw [hfl (0, -X) (by simp), hfl (1, X) (by simp)]
    exact abs_lt.1 (h1.trans_lt hXa)
  · change g 0 < p.2.1
    rw [hgl (0, y₀) (by simp)]
    linarith
  · change p.2.2 ∈ Ioo (k 0) (k 1)
    rw [hkl (0, -δ) (by simp), hkl (1, δ) (by simp)]
    exact abs_lt.1 (h3.trans_lt hδc)

/-- The points between the sides of a content box are images of points of the open cube. -/
theorem BoxProfile.exists_coords_heightMap_eq (P : BoxProfile) {p : ℝ × ℝ × ℝ}
    (hx : p.1 ∈ Ioo (P.across 0) (P.across 1)) (hy : p.2.1 ∈ Ioo (P.height 0) (P.height 2))
    (hz : p.2.2 ∈ Ioo (P.depth 0) (P.depth 1)) :
    ∃ w ∈ openCube, P.coords (heightMap (fun t => 2 * t) w) = p := by
  obtain ⟨u, hu, hu'⟩ := intermediate_value_Ioo zero_le_one
    P.contDiff_across.continuous.continuousOn hx
  obtain ⟨h, hh, hh'⟩ := intermediate_value_Ioo zero_le_two
    P.contDiff_height.continuous.continuousOn hy
  obtain ⟨d, hd, hd'⟩ := intermediate_value_Ioo zero_le_one
    P.contDiff_depth.continuous.continuousOn hz
  set k := bendWeight h with hk
  have hk0 : 0 ≤ k := by
    have := smoothStep_le_one (1 / 3) (2 / 3) (3 * h - 2)
    simp only [hk, bendWeight]
    linarith
  have hk1 : k ≤ 1 := by
    have := smoothStep_nonneg (1 / 3) (2 / 3) (3 * h - 2)
    simp only [hk, bendWeight]
    linarith
  refine ⟨(d, u * (1 - k / 2) + k / 4, h / 2), ⟨⟨hd, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · change (0 : ℝ) < u * (1 - k / 2) + k / 4
    nlinarith [hu.1]
  · change u * (1 - k / 2) + k / 4 < 1
    nlinarith [hu.2, hu.1]
  · change (0 : ℝ) < h / 2
    linarith [hh.1]
  · change h / 2 < 1
    linarith [hh.2]
  · have h2 : 2 * (h / 2) = h := by ring
    simp only [heightMap, BoxProfile.coords, unbend, h2, ← hk, add_sub_cancel_right]
    rw [mul_div_cancel_right₀ _ (one_sub_bendWeight_pos h).ne', hu', hh', hd']

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F} {G : ThickGraph Γ}

namespace BoxProfile

variable (P : BoxProfile)

/-- The content boxes of a vertex land in its chart. -/
theorem contentBox_mem_vertexDom (v : V) (p : ℝ × ℝ × ℝ) :
    P.contentBox G v p ∈ G.vertexMap v '' vertexDom :=
  mem_image_of_mem _ (vertexCoreDom_subset (P.coords_mem _))

/-- The lower half of a content box is open. -/
theorem isOpen_image_contentLow (v : V) : IsOpen (P.contentBox G v '' contentLow) :=
  (P.isPositiveMap_contentBox G v).isOpen_image isOpen_univ isOpen_contentLow (subset_univ _)

/-- The lower half of a content box misses the middle of the edges. -/
theorem contentBox_notMem_slab (v : V) {p : ℝ × ℝ × ℝ} (hp : p ∈ contentLow) {e : E}
    {J : Set ℝ} (hJ : J ⊆ Icc (3 / 64) (61 / 64)) :
    P.contentBox G v p ∉ G.bandMap e '' (J ×ˢ crossSection) := by
  rintro ⟨q, ⟨hqJ, hqc⟩, hq⟩
  obtain ⟨ht0, ht1⟩ := hJ hqJ
  have hqd : q ∈ bandDom := bandCoreDom_subset ⟨⟨by linarith, by linarith⟩, hqc⟩
  have hy : (P.coords (heightMap (fun t => 2 * t) p)).2.1 < 19 / 16 := by
    rw [← P.height_one]
    exact strictMono_of_deriv_pos P.deriv_height_pos (by
      change 2 * p.2.2 < 1
      linarith [hp.2.2.2])
  have hq' : G.bandMap e q = G.vertexMap v (P.coords (heightMap (fun t => 2 * t) p)) := hq
  have hends : q.1 < 1 / 4 ∨ 3 / 4 < q.1 :=
    (G.overlap e q hqd v _ (vertexCoreDom_subset (P.coords_mem _)) hq').imp And.left And.left
  obtain ⟨w, p', hp', he, hy', -, -⟩ := G.exists_vertexMap_eq hqd hends
  obtain rfl : w = v := by
    by_contra hne
    exact disjoint_left.1 (G.vertexMap_disjoint hne) (mem_image_of_mem _ hp')
      (by rw [← he, hq']; exact mem_image_of_mem _ (vertexCoreDom_subset (P.coords_mem _)))
  obtain rfl := (G.vertexMap_positive w).injOn hp' (vertexCoreDom_subset (P.coords_mem _))
    (he.symm.trans hq')
  have : (3 / 64 : ℝ) ≤ min q.1 (1 - q.1) := le_min ht0 (by linarith)
  linarith

/-- The lower halves of content boxes of different vertices are disjoint. -/
theorem disjoint_image_contentLow (P' : BoxProfile) {v v' : V} (h : v ≠ v') :
    Disjoint (P.contentBox G v '' contentLow) (P'.contentBox G v' '' contentLow) :=
  (G.vertexMap_disjoint h).mono
    (by rintro _ ⟨p, -, rfl⟩; exact P.contentBox_mem_vertexDom v p)
    (by rintro _ ⟨p, -, rfl⟩; exact P'.contentBox_mem_vertexDom v' p)

end BoxProfile

/-- **The lanes near the ends of an edge** lie in the content boxes with standard lanes. -/
theorem bandMap_mem_contentBox (G : ThickGraph Γ) {P : V → BoxProfile}
    (hP : ∀ v, (P v).across (1 / 4) = -1 ∧ (P v).across (5 / 8) = 0 ∧
      (P v).across (7 / 8) = 1 ∧ (P v).height 2 = 39 / 32) {e : E} {t : ℝ}
    (ht : t ∈ Ioo 0 (7 / 128) ∪ Ioo (121 / 128) 1) :
    ∃ v, G.bandMap e (t, 0, 0) ∈ (P v).contentBox G v '' openCube := by
  have hq : ((t, 0, 0) : ℝ × ℝ × ℝ) ∈ bandDom :=
    ⟨⟨by rcases ht with h | h <;> linarith [h.1], by rcases ht with h | h <;> linarith [h.2]⟩,
      by norm_num⟩
  obtain ⟨v, l, hl, hle, hlt⟩ : ∃ v l, l ∈ Icc (-1 : ℝ) 1 ∧
      G.bandMap e (t, 0, 0) = G.vertexMap v (l, 1 + 4 * min t (1 - t), 0) ∧
      min t (1 - t) ∈ Ioo 0 (7 / 128) := by
    rcases ht with h | h
    · refine ⟨Γ.vert (G.tail e), _, legPosition_mem Γ G.base (G.tail e), ?_, ?_⟩
      · rw [G.bandMap_start e _ hq (by linarith [h.2] : t < 1 / 4),
          min_eq_left (by linarith [h.2])]
        simp
      · rw [min_eq_left (by linarith [h.2])]
        exact h
    · refine ⟨Γ.vert (Γ.flip (G.tail e)), _,
        legPosition_mem Γ G.base (Γ.flip (G.tail e)), ?_, ?_⟩
      · rw [G.bandMap_end e _ hq (by linarith [h.1] : 3 / 4 < t),
          min_eq_right (by linarith [h.1])]
        simp
      · rw [min_eq_right (by linarith [h.1])]
        exact ⟨by linarith [h.2], by linarith [h.1]⟩
  obtain ⟨h1, -, h3, h4⟩ := hP v
  have hma := strictMono_of_deriv_pos (P v).deriv_across_pos
  have hmh := strictMono_of_deriv_pos (P v).deriv_height_pos
  have hmd := strictMono_of_deriv_pos (P v).deriv_depth_pos
  have ha0 := hma (show (0 : ℝ) < 1 / 4 by norm_num)
  have ha1 := hma (show (7 / 8 : ℝ) < 1 by norm_num)
  have hh := hmh (show (0 : ℝ) < 1 / 3 by norm_num)
  have hd0 := hmd (show (0 : ℝ) < 1 / 2 by norm_num)
  have hd1 := hmd (show (1 / 2 : ℝ) < 1 by norm_num)
  rw [h1] at ha0
  rw [h3] at ha1
  rw [(P v).height_third] at hh
  rw [(P v).depth_half] at hd0 hd1
  obtain ⟨w, hw, hwe⟩ := (P v).exists_coords_heightMap_eq
    (p := (l, 1 + 4 * min t (1 - t), 0)) ⟨by linarith [hl.1], by linarith [hl.2]⟩
    ⟨by linarith [hlt.1], by rw [h4]; linarith [hlt.2]⟩ ⟨hd0, hd1⟩
  exact ⟨v, w, hw, (congrArg (G.vertexMap v) hwe).trans hle.symm⟩

variable {C : Type w} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {T : InManifold C (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)}
  {S : Shape C} {c : E → C × Bool}

/-- The boxes of an edge over the middle lie in the middle of the edge. -/
theorem BandProfile.image_collaredCube_subset_slab (P : BandProfile) (e : E) {η : ℝ} {J : Set ℝ}
    (hη : MapsTo P.along (Icc (-η) (1 + η)) J) :
    P.bandBox G e '' collaredCube η ⊆ G.bandMap e '' (J ×ˢ crossSection) := by
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨P.coords p, ⟨hη hp.2.2, (P.coords_mem p).2⟩, rfl⟩

/-- The squares of single lanes miss the middle lines. -/
theorem IsSingleLanes.plaque_notMem_middleLines (h : IsSingleLanes G c S)
    (k : Fin S.graph.coupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    S.plaque k q ∉ middleLines G := by
  intro hm
  simp only [middleLines, mem_iUnion, mem_image] at hm
  obtain ⟨e, t, ht, he⟩ := hm
  have hu : StrictAnti fun _ : Fin 1 => (0 : ℝ) := fun i j hij =>
    absurd hij (by rw [Subsingleton.elim i j]; exact lt_irrefl _)
  obtain ⟨P, hP, hP'⟩ := exists_bandProfile [(1 / 2, t)] (List.pairwise_singleton _ _)
    (fun p hp => by
      rw [List.mem_singleton] at hp
      subst hp
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩) hu fun _ => by norm_num
  have h0 : P.across (1 / 2) = 0 := by simpa [laneY] using hP' 0
  have ht' : P.along (1 / 2) = t := hP (1 / 2, t) (List.mem_singleton_self _)
  have hmaps : MapsTo P.along (Icc (-(-1 / 2 : ℝ)) (1 + (-1 / 2))) (Icc (3 / 64) (61 / 64)) := by
    intro x hx
    obtain rfl : x = 1 / 2 := le_antisymm (by linarith [hx.2]) (by linarith [hx.1])
    exact ht'.symm ▸ ht
  refine (h.straight e P (-1 / 2) h0 hmaps).square _ (mem_range_self k) ⟨q, hq⟩
    ⟨(1 / 2, 1 / 2, 1 / 2), ⟨by norm_num, by norm_num, by norm_num⟩, ?_⟩
  rw [BandProfile.bandBox, Function.comp_apply, P.coords_middle h0, ht', he]
  rfl

/-- Single lanes are kept by maps that fix the middle of the edges and move no further point
there. -/
theorem IsSingleLanes.move (h : IsSingleLanes G c S) {R : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hR : Differentiable ℝ R) (hloose : (S.move R).IsLoose)
    (hfix : ∀ e, ∀ x ∈ G.bandMap e '' (Icc (3 / 64) (61 / 64) ×ˢ crossSection), R =ᶠ[𝓝 x] id)
    (hback : ∀ e x, R x ∈ G.bandMap e '' (Icc (3 / 64) (61 / 64) ×ˢ crossSection) → R x = x) :
    IsSingleLanes G c (S.move R) := by
  refine ⟨hloose, fun e P η h0 hη => ⟨?_, ?_⟩⟩
  · rintro _ ⟨k, rfl⟩ q hq
    have hx : R (S.plaque k q) = S.plaque k q :=
      hback e _ (P.image_collaredCube_subset_slab e hη hq)
    have hq' : R (S.plaque k q) ∈ P.bandBox G e '' collaredCube η := hq
    rw [hx] at hq'
    exact (h.straight e P η h0 hη).square _ (mem_range_self k) q hq'
  · rw [← (h.straight e P η h0 hη).line, shapeFigure_move R
      (fun r => (h.isLoose.strand_contDiff r).differentiable (by simp)) fun r s _ => hR _]
    have hid : ∀ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C,
        z.1 ∈ P.bandBox G e '' collaredCube η →
        (R z.1, fderiv ℝ R z.1 z.2.1, fderiv ℝ R z.1 z.2.2.1, z.2.2.2) = z := fun z hz => by
      have hz' := P.image_collaredCube_subset_slab e hη hz
      rw [(hfix e _ hz').fderiv_eq, (hfix e _ hz').self_of_nhds, fderiv_id]
      rfl
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨z, hz, rfl⟩, hm⟩
      have hm' : R z.1 ∈ P.bandBox G e '' collaredCube η := hm
      have hx : R z.1 = z.1 := hback e _ (P.image_collaredCube_subset_slab e hη hm')
      rw [hx] at hm'
      change (R z.1, fderiv ℝ R z.1 z.2.1, fderiv ℝ R z.1 z.2.2.1, z.2.2.2) ∈ _
      rw [hid z hm']
      exact ⟨hz, hm'⟩
    · rintro z ⟨hz, hm⟩
      exact ⟨⟨z, hz, hid z hm⟩, hm⟩

/-- Loose data below the level `19 / 16` or on the middle lines lie in the lower halves of content
boxes with standard lanes or on the middle lines. -/
theorem exists_contentProfiles (G : ThickGraph Γ) (hS : S.IsLoose)
    (hsub : shapePoints S ⊆ lowPieces G ∪ middleLines G) :
    ∃ P : V → BoxProfile, (∀ v, (P v).across (1 / 4) = -1 ∧ (P v).across (5 / 8) = 0 ∧
        (P v).across (7 / 8) = 1 ∧ (P v).height 2 = 39 / 32) ∧
      shapePoints S ⊆ (⋃ v, (P v).contentBox G v '' contentLow) ∪ middleLines G := by
  set L : Set (ℝ × ℝ × ℝ) :=
    Icc (-(3 / 2)) (3 / 2) ×ˢ (Icc (-(1 / 2)) (19 / 16) ×ˢ Icc (-(1 / 4)) (1 / 4))
  have hL : L ⊆ vertexDom := fun p ⟨⟨a0, a1⟩, ⟨b0, b1⟩, c0, c1⟩ =>
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hLc : IsCompact L := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have key : ∀ v, IsCompact (L ∩ G.vertexMap v ⁻¹' shapePoints S) ∧
      L ∩ G.vertexMap v ⁻¹' shapePoints S ⊆ vertexCoreDom := by
    intro v
    refine ⟨hLc.of_isClosed_subset (((G.vertexMap_positive v).contDiffOn.continuousOn.mono
      hL).preimage_isClosed_of_isClosed hLc.isClosed (isCompact_shapePoints hS).isClosed)
      inter_subset_left, ?_⟩
    rintro p ⟨hp, hpS⟩
    rcases hsub hpS with h | h
    · obtain ⟨x, q, hq, he⟩ := mem_iUnion.1 h
      obtain rfl : x = v := by
        by_contra hne
        exact disjoint_left.1 (G.vertexMap_disjoint hne)
          (mem_image_of_mem _ (vertexCoreDom_subset hq.1)) (he ▸ mem_image_of_mem _ (hL hp))
      exact (G.vertexMap_positive x).injOn (vertexCoreDom_subset hq.1) (hL hp) he ▸ hq.1
    · obtain ⟨x, t, ⟨ht0, ht1⟩, he⟩ := mem_iUnion.1 h
      have hqd : ((t, 0, 0) : ℝ × ℝ × ℝ) ∈ bandDom :=
        ⟨⟨by linarith, by linarith⟩, by norm_num⟩
      have hends : t < 1 / 4 ∨ 3 / 4 < t :=
        (G.overlap x _ hqd v p (hL hp) he).imp And.left And.left
      obtain ⟨w, p', hp', he', hy, hz, hx⟩ := G.exists_vertexMap_eq hqd hends
      obtain rfl : w = v := by
        by_contra hne
        exact disjoint_left.1 (G.vertexMap_disjoint hne) (mem_image_of_mem _ hp')
          (he'.symm.trans he ▸ mem_image_of_mem _ (hL hp))
      obtain rfl := (G.vertexMap_positive w).injOn hp' (hL hp) (he'.symm.trans he)
      refine ⟨hx (by norm_num), ⟨?_, ?_⟩, by rw [hz]; norm_num⟩
      · have : (3 / 64 : ℝ) ≤ min t (1 - t) := le_min ht0 (by linarith)
        linarith
      · linarith [hp.2.1.2]
  choose P h1 h2 h3 h4 hbox using fun v => exists_contentProfile (key v).1 (key v).2
  refine ⟨P, fun v => ⟨h1 v, h2 v, h3 v, h4 v⟩, fun x hx => ?_⟩
  rcases hsub hx with h | h
  · obtain ⟨v, p, ⟨hp, hp'⟩, rfl⟩ := mem_iUnion.1 h
    have hp16 : p.2.1 < 19 / 16 := hp'
    obtain ⟨hpx, hpy, hpz⟩ := hbox v p
      ⟨⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.1.le, hp16.le⟩, hp.2.2.1.le, hp.2.2.2.le⟩, hx⟩
    obtain ⟨w, ⟨⟨hw1, hw2⟩, hw3, -⟩, hwe⟩ := (P v).exists_coords_heightMap_eq hpx
      ⟨hpy, by rw [h4 v]; linarith⟩ hpz
    have hlow : 2 * w.2.2 < 1 := by
      refine (strictMono_of_deriv_pos (P v).deriv_height_pos).lt_iff_lt.1 ?_
      rw [(P v).height_one]
      exact lt_of_eq_of_lt (congrArg (fun y => y.2.1) hwe) hp16
    exact Or.inl (mem_iUnion.2 ⟨v, w, ⟨hw1, hw2, hw3, by linarith⟩,
      congrArg (G.vertexMap v) hwe⟩)
  · exact Or.inr h

/-- A square of single lanes in content boxes lies in one box. -/
theorem IsSingleLanes.exists_square_mem_contentLow {P : V → BoxProfile}
    (h : IsSingleLanes G c S)
    (hsub : shapePoints S ⊆ (⋃ v, (P v).contentBox G v '' contentLow) ∪ middleLines G)
    (k : Fin S.graph.coupons) :
    ∃ v, ∀ q ∈ unitSquare, S.plaque k q ∈ (P v).contentBox G v '' contentLow := by
  classical
  have hin : ∀ q ∈ unitSquare, ∃ v, S.plaque k q ∈ (P v).contentBox G v '' contentLow := by
    intro q hq
    rcases hsub (plaque_mem_shapePoints k hq) with hm | hm
    · exact mem_iUnion.1 hm
    · exact absurd hm (h.plaque_notMem_middleLines k hq)
  have h0 : ((0, 0) : ℝ × ℝ) ∈ unitSquare := ⟨by simp, by simp⟩
  obtain ⟨v, hv⟩ := hin _ h0
  refine ⟨v, fun q hq => ?_⟩
  have hs := IsPreconnected.subset_left_of_subset_union ((P v).isOpen_image_contentLow (G := G) v)
    (isOpen_iUnion fun x : {x // x ≠ v} => (P x.1).isOpen_image_contentLow (G := G) x.1)
    (disjoint_iUnion_right.2 fun x => (P v).disjoint_image_contentLow (P x.1) (Ne.symm x.2))
    (s := S.plaque k '' unitSquare) (by
      rintro _ ⟨q', hq', rfl⟩
      obtain ⟨x, hx⟩ := hin q' hq'
      by_cases hxv : x = v
      · exact Or.inl (hxv ▸ hx)
      · exact Or.inr (mem_iUnion.2 ⟨⟨x, hxv⟩, hx⟩))
    ⟨_, mem_image_of_mem _ h0, hv⟩
    (isPreconnected_unitSquare.image _ (h.isLoose.plaque_contDiff k).continuous.continuousOn)
  exact hs (mem_image_of_mem _ hq)

/-- Points in the lower halves of content boxes or on the middle lines lie in the open content
boxes or on the middle lines between the levels `7 / 128` and `121 / 128`. -/
theorem subset_openCube_union_lanes {P : V → BoxProfile}
    (hP : ∀ v, (P v).across (1 / 4) = -1 ∧ (P v).across (5 / 8) = 0 ∧
      (P v).across (7 / 8) = 1 ∧ (P v).height 2 = 39 / 32)
    {A : Set (ℝ × ℝ × ℝ)}
    (hA : A ⊆ (⋃ v, (P v).contentBox G v '' contentLow) ∪ middleLines G) :
    A ⊆ (⋃ v, (P v).contentBox G v '' openCube) ∪
      ⋃ e, (fun t => G.bandMap e (t, 0, 0)) '' Icc (7 / 128 : ℝ) (121 / 128) := by
  intro x hx
  rcases hA hx with h | h
  · exact Or.inl (iUnion_mono (fun v => image_mono contentLow_subset_openCube) h)
  obtain ⟨e, t, ⟨ht0, ht1⟩, rfl⟩ := mem_iUnion.1 h
  by_cases ht : t ∈ Icc (7 / 128 : ℝ) (121 / 128)
  · exact Or.inr (mem_iUnion.2 ⟨e, t, ht, rfl⟩)
  · exact Or.inl (mem_iUnion.2 (bandMap_mem_contentBox G hP
      ((not_and_or.1 ht).imp (fun h' => ⟨by linarith, not_le.1 h'⟩)
        fun h' => ⟨not_le.1 h', by linarith⟩)))

/-- **Upright squares.** Single lanes whose further data lie below the level `19 / 16` are
isotopic in the core to single lanes whose squares are upright in the coordinates of content
boxes. -/
theorem exists_upright (hS : IsSpaceShape G.core T S) (h : IsSingleLanes G c S)
    (hlow : shapePoints S ⊆ lowPieces G ∪ middleLines G) :
    ∃ (P : V → BoxProfile) (T' : InManifold C
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)) (S' : Shape C),
      IsLooseIsotopic G.core T T' ∧ IsSpaceShape G.core T' S' ∧
      (∀ v, (P v).across (1 / 4) = -1 ∧ (P v).across (5 / 8) = 0 ∧ (P v).across (7 / 8) = 1 ∧
        (P v).height 2 = 39 / 32) ∧
      IsSingleLanes G c S' ∧
      shapePoints S' ⊆ (⋃ v, (P v).contentBox G v '' contentLow) ∪ middleLines G ∧
      ∀ k, ∃ v, ∃ w : ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ w ∧ IsUpright w ∧
        ∀ q ∈ unitSquare, w q ∈ contentLow ∧ S'.plaque k q = (P v).contentBox G v (w q) := by
  classical
  have : Finite V := Finite.of_surjective Γ.vert fun v => ⟨G.base v, G.vert_base v⟩
  have := Fintype.ofFinite V
  obtain ⟨P, hP, hsubP⟩ := exists_contentProfiles G hS.isLoose hlow
  suffices key : ∀ s : Finset V, ∃ T' S', IsLooseIsotopic G.core T T' ∧
      IsSpaceShape G.core T' S' ∧ IsSingleLanes G c S' ∧
      shapePoints S' ⊆ (⋃ v, (P v).contentBox G v '' contentLow) ∪ middleLines G ∧
      ∀ k, ∀ v ∈ s, (∀ q ∈ unitSquare, S'.plaque k q ∈ (P v).contentBox G v '' contentLow) →
        ∃ w : ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ w ∧ IsUpright w ∧
          ∀ q ∈ unitSquare, w q ∈ contentLow ∧ S'.plaque k q = (P v).contentBox G v (w q) by
    obtain ⟨T', S', hT, hS', hlanes, hsub', hup⟩ := key Finset.univ
    refine ⟨P, T', S', hT, hS', hP, hlanes, hsub', fun k => ?_⟩
    obtain ⟨v, hv⟩ := hlanes.exists_square_mem_contentLow hsub' k
    exact ⟨v, hup k v (Finset.mem_univ v) hv⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨T, S, .refl _, hS, h, hsubP, by simp⟩
  | insert a s ha ih =>
    obtain ⟨T₁, S₁, hT₁, hS₁, hlanes, hsub₁, hup₁⟩ := ih
    obtain ⟨R, hR, hupa⟩ := exists_uprightFamily_image hS₁.isLoose
      ((P a).isPositiveMap_contentBox G a) isOpen_contentLow
    obtain ⟨T₂, hT₂, hS₂⟩ := hS₁.exists_movedFamily hR
      (by rintro _ ⟨p, -, rfl⟩; exact (P a).contentBox_mem_core G a p)
    have hfixed : ∀ x, x ∉ (P a).contentBox G a '' contentLow → R 1 x = x :=
      fun x => hR.eq_of_notMem 1
    have hback : ∀ x, R 1 x ∉ (P a).contentBox G a '' contentLow → R 1 x = x :=
      fun x hx => (hR.bijective 1).1 (hfixed _ hx)
    have hsub₂ : shapePoints (S₁.move (R 1)) ⊆
        (⋃ v, (P v).contentBox G v '' contentLow) ∪ middleLines G := by
      rw [shapePoints_move]
      rintro _ ⟨x, hx, rfl⟩
      by_cases hxa : x ∈ (P a).contentBox G a '' contentLow
      · exact Or.inl (mem_iUnion.2 ⟨a, hR.mapsTo 1 hxa⟩)
      · rw [hfixed x hxa]
        exact hsub₁ hx
    refine ⟨T₂, S₁.move (R 1), hT₁.trans _ _ _ hT₂, hS₂,
      hlanes.move ((hR.contDiff 1).differentiable (by simp)) hS₂.isLoose
        (fun e x hx => ?_) fun e x hx => ?_, hsub₂, fun k v hv hc => ?_⟩
    · obtain ⟨-, -, -, K, hK, hKB, hid⟩ := id hR
      have hxK : x ∉ K := fun hk => by
        obtain ⟨p, hp, rfl⟩ := hKB hk
        exact (P a).contentBox_notMem_slab a hp Subset.rfl hx
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy using hid 1 y hy
    · exact hback x fun ⟨p, hp, he⟩ =>
        (P a).contentBox_notMem_slab a hp Subset.rfl (he ▸ hx)
    · rcases eq_or_ne v a with rfl | hne
      · exact hupa k fun q hq => (hR.mem_iff 1 _).1 (hc q hq)
      · have hsame : ∀ q ∈ unitSquare, R 1 (S₁.plaque k q) = S₁.plaque k q := fun q hq =>
          hback _ fun hm =>
            disjoint_left.1 ((P v).disjoint_image_contentLow (P a) hne) (hc q hq) hm
        have hc' : ∀ q ∈ unitSquare, S₁.plaque k q ∈ (P v).contentBox G v '' contentLow :=
          fun q hq => hsame q hq ▸ hc q hq
        obtain ⟨w, hw, hwu, hw'⟩ := hup₁ k v (Finset.mem_of_mem_insert_of_ne hv hne) hc'
        exact ⟨w, hw, hwu, fun q hq =>
          ⟨(hw' q hq).1, (hsame q hq).trans (hw' q hq).2⟩⟩

end LatticeConjectures.Skein

/-
Two flat structures on one universal cover agree up to bounded error.
-/
import Canon.Lemmas.FurtherTheorems.PseudoAnosov.Height
import Canon.Lemmas.Surface.FlatCover.StepSet

/-!
# Coarse comparison of two flat covers

Two flat covers with the same deck group have the same cusps, since the surface is compact away
from them.  So the quarters of one are bounded for the vertical distance of the other, and by
compactness the vertical distance of the one is at most linear in the length of the segments of
the other, and a homeomorphism which commutes with the deck group moves all points by a bounded
distance.

* `FurtherTheorems.PseudoAnosov.exists_vdist_hseg_le`, `exists_vdist_vseg_le`: segments.
* `FurtherTheorems.PseudoAnosov.exists_displacement_le`, `exists_homeomorph_displacement_le`: maps
  which commute with the deck group.
* `FurtherTheorems.PseudoAnosov.exists_vdist_apply_symm_le`: maps which act on it in the same way.
-/

open Complex Filter Topology Set Metric Surface Surface.FlatCover

namespace FurtherTheorems.PseudoAnosov

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] [MulAction G X]

/-- The odd quarters of a star lie in its interior away from their ends. -/
private theorem star_mem_nhds_odd (D : FlatCover G X) (q : D.Special) (j : ℤ) {ρ : ℝ}
    (hρ : ρ ≤ D.radius) {z : ℂ} (hz : z ∈ quarterDisc ρ) (hre : 0 < z.re) :
    ⋃ k, D.quarter q k '' quarterDisc ρ ∈ 𝓝 (D.quarter q (2 * j + 1) z) := by
  have hU : IsOpen {w : ℂ | 0 < w.im ∧ ‖w‖ < ρ} :=
    (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_norm continuous_const)
  have hsub : {w : ℂ | 0 < w.im ∧ ‖w‖ < ρ} ⊆ halfDisc D.radius := fun w hw =>
    ⟨hw.1.le, fun h => by simp [h] at hw, hw.2.trans_le hρ⟩
  have hzI : z * I ∈ {w : ℂ | 0 < w.im ∧ ‖w‖ < ρ} := ⟨by simpa using hre, by simpa using hz.2.2.2⟩
  have h := D.map_nhds_eq ((D.isNatural_halfMap q j).mono hsub) hU hzI
  rw [D.halfMap_of_re_nonpos (hsub hzI) (by simpa using hz.2.1),
    mul_div_cancel_right₀ _ I_ne_zero] at h
  rw [← h]
  refine mem_of_superset (image_mem_map (hU.mem_nhds hzI)) (image_subset_iff.2 fun w hw => ?_)
  obtain ⟨k, z', hz', hn, e⟩ := exists_halfMap_eq_quarter q j (hsub hw)
  have := e 1 one_pos le_rfl
  rw [ofReal_one, one_mul, one_mul] at this
  exact mem_iUnion.2 ⟨k, z', ⟨hz'.1, hz'.2.1, hz'.2.2.1, hn ▸ hw.2⟩, this.symm⟩

/-- A star without its centre is open. -/
theorem isOpen_puncturedStar (D : FlatCover G X) (q : D.Special) {ρ : ℝ} (hρ : ρ ≤ D.radius) :
    IsOpen (⋃ k, D.quarter q k '' quarterDisc ρ) := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  obtain ⟨k, z, hz, rfl⟩ := mem_iUnion.1 hx
  obtain ⟨i, w, -, hw, hre, e⟩ := exists_re_pos_succ q k (quarterDisc_mono hρ hz)
  have hn : ‖w‖ = ‖z‖ := (quarter_eq_quarter hw (quarterDisc_mono hρ hz) e).2
  have hwρ : w ∈ quarterDisc ρ := ⟨hw.1, hw.2.1, hw.2.2.1, hn ▸ hz.2.2.2⟩
  rw [← e]
  obtain ⟨j, hj⟩ | ⟨j, hj⟩ := Int.even_or_odd (k + i)
  · have h := star_mem_nhds_odd D.rotate q j hρ hwρ hre
    have h1 : D.rotate.quarter q (2 * j + 1) w = D.quarter q (k + i) w := by
      rw [hj, ← two_mul]
      exact congrArg (D.quarter q · w) (by ring)
    rw [h1] at h
    refine mem_of_superset h (iUnion_subset fun l => subset_iUnion_of_subset (l - 1) Subset.rfl)
  · rw [hj]
    exact star_mem_nhds_odd D q j hρ hwρ hre

/-- **Small stars of cusps miss compact sets.** -/
theorem exists_forall_cusp_notMem [T2Space X] (D : FlatCover G X) {K : Set X} (hK : IsCompact K) :
    ∃ s > 0, s ≤ D.radius ∧ ∀ q, D.point q = none → ∀ k, ∀ z ∈ quarterDisc s, ∀ γ : G,
      γ • D.quarter q k z ∉ K := by
  obtain ⟨s, hs, hsr, h⟩ : ∃ s > 0, s ≤ D.radius ∧ ∀ y ∈ K, ∀ q, D.point q = none → ∀ k,
      ∀ z ∈ quarterDisc s, D.quarter q k z ≠ y := by
    refine hK.induction_on (p := fun S => ∃ s > 0, s ≤ D.radius ∧ ∀ y ∈ S, ∀ q, D.point q = none →
      ∀ k, ∀ z ∈ quarterDisc s, D.quarter q k z ≠ y) ⟨_, D.radius_pos, le_rfl, by simp⟩
      (fun S S' hS ⟨s, hs, hsr, h⟩ => ⟨s, hs, hsr, fun y hy => h y (hS hy)⟩)
      (fun S S' ⟨s, hs, hsr, h⟩ ⟨s', hs', hsr', h'⟩ => ⟨min s s', lt_min hs hs',
        (min_le_left _ _).trans hsr, fun y hy q hq k z hz => hy.elim
          (fun hy => h y hy q hq k z (quarterDisc_mono (min_le_left _ _) hz))
          fun hy => h' y hy q hq k z (quarterDisc_mono (min_le_right _ _) hz)⟩) fun y _ => ?_
    by_cases hy : ∀ q, D.point q ≠ some y
    · obtain ⟨e, he, hye⟩ := D.exists_chart y hy
      obtain ⟨r, hr, hre⟩ := Metric.mem_nhds_iff.1 (e.open_target.mem_nhds (e.map_source hye))
      refine ⟨e.source ∩ e ⁻¹' ball (e y) (r / 2), mem_nhdsWithin_of_mem_nhds
        ((e.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hye, mem_ball_self (half_pos hr)⟩),
        min (r / 2) D.radius, lt_min (half_pos hr) D.radius_pos, min_le_right _ _,
        fun y' hy' q _ k z hz => ?_⟩
      have h := outsideStars_of_isNatural ((D.isNatural_symm he).mono (((ball_subset_ball'
        (by linarith [mem_ball.1 hy'.2])).trans hre : ball (e y') (r / 2) ⊆ e.target)))
        (half_pos hr) (min_le_left _ _) (min_le_right _ _)
      rw [e.left_inv hy'.1] at h
      exact h.2 q k z hz
    · push Not at hy
      obtain ⟨q₀, hq₀⟩ := hy
      refine ⟨_, mem_nhdsWithin_of_mem_nhds (D.mem_nhds_point q₀ y hq₀ (D.radius / 2)
        ⟨half_pos D.radius_pos, half_lt_self D.radius_pos⟩), _, D.radius_pos, le_rfl,
        fun y' hy' q hq k z hz e => ?_⟩
      rcases hy' with rfl | hy'
      · exact D.quarter_ne_point q k hz hq₀ e
      · obtain ⟨k₀, z₀, hz₀, e₀⟩ := mem_iUnion.1 hy'
        obtain ⟨rfl, -⟩ := quarter_eq_quarter hz
          (quarterDisc_mono (half_le_self D.radius_pos.le) hz₀) (e.trans e₀.symm)
        rw [hq₀] at hq
        exact Option.some_ne_none y hq
  refine ⟨s, hs, hsr, fun q hq k z hz γ hK => ?_⟩
  obtain ⟨q', n, -, hq', e⟩ := D.smul_quarter γ q
  exact h _ hK q' (by rw [hq', hq]; rfl) (k + n) z hz (e k z (quarterDisc_mono hsr hz)).symm

/-- In one quarter the vertical distance is at most the distance. -/
private theorem vdist_quarter_le_norm (D : FlatCover G X) (q : D.Special) (k : ℤ) {z w : ℂ}
    (hz : z ∈ quarterDisc D.radius) (hw : w ∈ quarterDisc D.radius) :
    vdist D (D.quarter q k z) (D.quarter q k w) ≤ ‖z - w‖ := by
  have hI : ∀ w : ℂ, I ^ k * w / I ^ k = w := fun w =>
    mul_div_cancel_left₀ _ (zpow_ne_zero _ I_ne_zero)
  have h := vdist_le_of_isNatural (D.quarter_natural q k)
    ((convex_quarterDisc D.radius).linear_image (LinearMap.mulLeft ℝ (I ^ k : ℂ)))
    (mem_image_of_mem _ hz) (mem_image_of_mem _ hw)
  simp only [hI] at h
  rw [← sub_im, ← mul_sub] at h
  refine h.trans ((abs_im_le_norm _).trans_eq ?_)
  rw [norm_mul, norm_zpow, norm_I, one_zpow, one_mul]

/-- **A small star is small for the vertical distance**, also at a cusp. -/
theorem vdist_quarter_le [PreconnectedSpace X] (D : FlatCover G X) (q : D.Special) (k k' : ℤ)
    {z z' : ℂ} (hz : z ∈ quarterDisc D.radius) (hz' : z' ∈ quarterDisc D.radius) :
    vdist D (D.quarter q k z) (D.quarter q k' z') ≤ ‖z‖ + ‖z'‖ := by
  wlog hkk : k ≤ k' generalizing k k' z z'
  · rw [vdist_comm, add_comm]
    exact this k' k hz' hz (le_of_not_ge hkk)
  obtain ⟨n, rfl⟩ := Int.le.dest hkk
  -- neighbouring quarters near the centre
  have hε : ∀ ε ∈ Ioo 0 D.radius, ∀ n : ℕ,
      vdist D (D.quarter q k ε) (D.quarter q (k + n) ε) ≤ n * (2 * ε) := fun ε hε n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := vdist_quarter_le_norm D q (k + n) (ofReal_mem_quarterDisc hε)
        (ofReal_mul_I_mem_quarterDisc hε.1 hε.2)
      rw [D.quarter_glue q (k + n) ε hε.1 hε.2] at h1
      have h2 : ‖(ε : ℂ) - ε * I‖ ≤ 2 * ε := (norm_sub_le _ _).trans_eq (by
        rw [norm_mul, norm_I, norm_real, Real.norm_of_nonneg hε.1.le]; ring)
      have h3 := vdist_triangle D (D.quarter q k ε) (D.quarter q (k + n) ε)
        (D.quarter q (k + n + 1) ε)
      push_cast
      rw [← add_assoc]
      linarith
  have hlim : Tendsto (fun ε : ℝ => ‖z - ε‖ + n * (2 * ε) + ‖(ε : ℂ) - z'‖) (𝓝[>] 0)
      (𝓝 (‖z‖ + ‖z'‖)) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT D.radius_pos] with ε hε'
  have h1 := vdist_quarter_le_norm D q k hz (ofReal_mem_quarterDisc hε')
  have h2 := vdist_quarter_le_norm D q (k + n) (ofReal_mem_quarterDisc hε') hz'
  have h3 := vdist_triangle D (D.quarter q k z) (D.quarter q k ε) (D.quarter q (k + n) z')
  have h4 := vdist_triangle D (D.quarter q k ε) (D.quarter q (k + n) ε) (D.quarter q (k + n) z')
  linarith [hε ε hε' n]

variable [PreconnectedSpace X]

/-- Compact sets are bounded for the vertical distance. -/
theorem exists_vdist_le_of_isCompact (D : FlatCover G X) {K : Set X} (hK : IsCompact K) :
    ∃ C, ∀ x ∈ K, ∀ y ∈ K, vdist D x y ≤ C := by
  obtain ⟨C, hC⟩ := (hK.prod hK).bddAbove_image (continuous_vdist D).continuousOn
  exact ⟨C, fun x hx y hy => hC (mem_image_of_mem _ (mk_mem_prod hx hy))⟩

/-- **The small quarters of one structure are bounded for another**, also after a homeomorphism
which commutes with the deck group. -/
theorem exists_vdist_quarter_le_of_small [T2Space X] (D D' : FlatCover G X) {T : X ≃ₜ X}
    (hT : ∀ (γ : G) x, T (γ • x) = γ • T x) (q : D'.Special) (k : ℤ) :
    ∃ s > 0, s ≤ D'.radius / 2 ∧ ∃ C, ∀ z ∈ quarterDisc s, ∀ z' ∈ quarterDisc s,
      vdist D (T (D'.quarter q k z)) (T (D'.quarter q k z')) ≤ C := by
  have hr := half_pos D'.radius_pos
  have hrr := half_le_self D'.radius_pos.le
  rcases hq : D'.point q with _ | x
  · obtain ⟨K, hK, hKs⟩ := D.exists_compact (D.radius / 2) (half_pos D.radius_pos)
    obtain ⟨s, hs, hsr, h⟩ := exists_forall_cusp_notMem D' (T.isCompact_preimage.2 hK)
    set t := min s (D'.radius / 2)
    have htr : t ≤ D'.radius := (min_le_left _ _).trans hsr
    refine ⟨t, lt_min hs hr, min_le_right _ _, D.radius + D.radius, fun z hz z' hz' => ?_⟩
    set S := (fun z => T (D'.quarter q k z)) '' quarterDisc t
    have hS : IsPreconnected S := (convex_quarterDisc t).isPreconnected.image _
      (T.continuous.comp_continuousOn ((continuousOn_quarter q k).mono (quarterDisc_mono htr)))
    -- the image lies in the stars of the cusps of the other structure
    have hcov : ∀ y ∈ S, ∃ q', ∃ k', ∃ w ∈ quarterDisc (D.radius / 2), D.quarter q' k' w = y := by
      rintro _ ⟨w, hw, rfl⟩
      rcases hKs (T (D'.quarter q k w)) with ⟨γ, hγ⟩ | ⟨q', k', w', -, hw', e⟩
      · rw [← hT] at hγ
        exact absurd hγ (h q hq k w (quarterDisc_mono (min_le_left _ _) hw) γ)
      · exact ⟨q', k', w', hw', e⟩
    have hDr := half_le_self D.radius_pos.le
    obtain ⟨q', k₀, w₀, hw₀, e₀⟩ := hcov _ (mem_image_of_mem _ hz)
    have hsub : S ⊆ ⋃ k, D.quarter q' k '' quarterDisc (D.radius / 2) := by
      refine hS.subset_left_of_subset_union (isOpen_puncturedStar D q' hDr)
        (v := ⋃ q'' ∈ ({q'}ᶜ : Set D.Special), ⋃ k, D.quarter q'' k '' quarterDisc (D.radius / 2))
        (isOpen_biUnion fun q'' _ => isOpen_puncturedStar D q'' hDr) ?_ (fun y hy => ?_)
        ⟨_, mem_image_of_mem _ hz, mem_iUnion.2 ⟨k₀, w₀, hw₀, e₀⟩⟩
      · refine disjoint_left.2 fun y hy hy' => ?_
        obtain ⟨k₁, w₁, hw₁, rfl⟩ := mem_iUnion.1 hy
        obtain ⟨q'', hne, hy'⟩ := mem_iUnion₂.1 hy'
        obtain ⟨k₂, w₂, hw₂, e⟩ := mem_iUnion.1 hy'
        exact hne (quarter_eq_quarter (quarterDisc_mono hDr hw₂) (quarterDisc_mono hDr hw₁) e).1
      · obtain ⟨q'', k₁, w₁, hw₁, e⟩ := hcov y hy
        by_cases hqq : q'' = q'
        · exact Or.inl (mem_iUnion.2 ⟨k₁, w₁, hw₁, hqq ▸ e⟩)
        · exact Or.inr (mem_biUnion hqq (mem_iUnion.2 ⟨k₁, w₁, hw₁, e⟩))
    obtain ⟨k₁, w₁, hw₁, e₁⟩ := mem_iUnion.1 (hsub (mem_image_of_mem _ hz'))
    have := vdist_quarter_le D q' k₀ k₁ (quarterDisc_mono hDr hw₀) (quarterDisc_mono hDr hw₁)
    rw [e₀, e₁] at this
    linarith [hw₀.2.2.2, hw₁.2.2.2]
  · have h1 := ((T.continuous.tendsto x).comp (D'.tendsto_point q x hq k)).eventually
      (eventually_vdist_le D (T x) one_pos)
    obtain ⟨s, hs, h⟩ := Metric.mem_nhdsWithin_iff.1 h1
    set t := min s (D'.radius / 2)
    have hmem : ∀ z ∈ quarterDisc t, vdist D (T (D'.quarter q k z)) (T x) ≤ 1 := fun z hz =>
      h ⟨mem_ball_zero_iff.2 (hz.2.2.2.trans_le (min_le_left _ _)),
        quarterDisc_mono ((min_le_right _ _).trans hrr) hz⟩
    refine ⟨t, lt_min hs hr, min_le_right _ _, 1 + 1, fun z hz z' hz' => ?_⟩
    have h2 := hmem z' hz'
    rw [vdist_comm] at h2
    exact (vdist_triangle D _ (T x) _).trans (add_le_add (hmem z hz) h2)

/-- **The quarters of one structure are bounded for another**, also after a homeomorphism which
commutes with the deck group. -/
theorem exists_vdist_quarter_le [T2Space X] (D D' : FlatCover G X) {T : X ≃ₜ X}
    (hT : ∀ (γ : G) x, T (γ • x) = γ • T x) (q : D'.Special) (k : ℤ) :
    ∃ C, ∀ z ∈ quarterDisc (D'.radius / 2), ∀ z' ∈ quarterDisc (D'.radius / 2),
      vdist D (T (D'.quarter q k z)) (T (D'.quarter q k z')) ≤ C := by
  obtain ⟨s, hs, hsr, C, hC⟩ := exists_vdist_quarter_le_of_small D D' hT q k
  set A : Set ℂ := {z | 0 ≤ z.re ∧ 0 ≤ z.im ∧ s / 2 ≤ ‖z‖} ∩ closedBall 0 (D'.radius / 2)
  have hA : IsCompact A := (isCompact_closedBall _ _).inter_left
    ((isClosed_le continuous_const continuous_re).inter
      ((isClosed_le continuous_const continuous_im).inter
        (isClosed_le continuous_const continuous_norm)))
  have hAq : A ⊆ quarterDisc D'.radius := fun z hz => ⟨hz.1.1, hz.1.2.1,
    norm_pos_iff.1 ((half_pos hs).trans_le hz.1.2.2), (mem_closedBall_zero_iff.1 hz.2).trans_lt
      (half_lt_self D'.radius_pos)⟩
  obtain ⟨C', hC'⟩ := exists_vdist_le_of_isCompact D (hA.image_of_continuousOn
    (T.continuous.comp_continuousOn ((continuousOn_quarter q k).mono hAq)))
  -- a point in both parts
  have hn : ‖((3 * s / 4 : ℝ) : ℂ)‖ = 3 * s / 4 := by
    rw [norm_real, Real.norm_of_nonneg (by positivity)]
  have h₁ : ((3 * s / 4 : ℝ) : ℂ) ∈ quarterDisc s :=
    ofReal_mem_quarterDisc ⟨by positivity, by linarith⟩
  have h₂ : ((3 * s / 4 : ℝ) : ℂ) ∈ A :=
    ⟨⟨h₁.1, h₁.2.1, by linarith⟩, mem_closedBall_zero_iff.2 (by linarith)⟩
  have key : ∀ z ∈ quarterDisc (D'.radius / 2), vdist D (T (D'.quarter q k z))
      (T (D'.quarter q k (3 * s / 4 : ℝ))) ≤ max C C' := fun z hz => by
    rcases lt_or_ge ‖z‖ s with h | h
    · exact (hC z ⟨hz.1, hz.2.1, hz.2.2.1, h⟩ _ h₁).trans (le_max_left _ _)
    · exact (hC' _ (mem_image_of_mem _ ⟨⟨hz.1, hz.2.1, by linarith⟩,
        mem_closedBall_zero_iff.2 hz.2.2.2.le⟩) _ (mem_image_of_mem _ h₂)).trans (le_max_right _ _)
  refine ⟨max C C' + max C C', fun z hz z' hz' => ?_⟩
  have h := key z' hz'
  rw [vdist_comm] at h
  exact (vdist_triangle D _ _ _).trans (add_le_add (key z hz) h)

/-- **The vertical distance of one structure is at most linear in the length of the horizontal
segments of another.** -/
theorem exists_vdist_hseg_le [T2Space X] [ContinuousConstSMul G X] (D D' : FlatCover G X) :
    ∃ C > 0, ∀ g a, 0 ≤ a → D'.IsHSeg g (Icc 0 a) → vdist D (g 0) (g a) ≤ C * (a + 1) := by
  obtain ⟨P, K, η, hP, hK, hη, hreg⟩ := D'.exists_horizontal_region
  have hr := D'.radius_pos
  -- the region is bounded
  obtain ⟨C, hC0, hC⟩ : ∃ C ≥ 0, ∀ x ∈ D'.stepRegion P K (D'.radius / 8) (D'.radius / 2),
      ∀ y ∈ D'.stepRegion P K (D'.radius / 8) (D'.radius / 2), vdist D x y ≤ C := by
    rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
    · exact ⟨0, le_rfl, fun x => hX.elim x⟩
    have hquarter : ∀ p : D'.Special × ℤ, ∃ C, ∀ z ∈ quarterDisc (D'.radius / 2),
        vdist D (D'.quarter p.1 p.2 z) x₀ ≤ C := fun p => by
      obtain ⟨C, hC⟩ := exists_vdist_quarter_le D D' (T := .refl X) (fun _ _ => rfl) p.1 p.2
      exact ⟨C + vdist D (D'.quarter p.1 p.2 (D'.radius / 4 : ℝ)) x₀, fun z hz =>
        (vdist_triangle D _ (D'.quarter p.1 p.2 (D'.radius / 4 : ℝ)) _).trans (add_le_add_left
          (hC z hz _ (ofReal_mem_quarterDisc ⟨by linarith, by linarith⟩)) _)⟩
    choose C₁ hC₁ using hquarter
    obtain ⟨M₁, hM₁⟩ := (hP.image C₁).bddAbove
    obtain ⟨M₂, hM₂⟩ := exists_vdist_le_of_isCompact D (hK.insert x₀)
    have key : ∀ x ∈ D'.stepRegion P K (D'.radius / 8) (D'.radius / 2),
        vdist D x x₀ ≤ max M₁ M₂ := fun x hx => by
      rcases hx with hx | hx
      · obtain ⟨p, hp, z, hz, rfl⟩ := mem_iUnion₂.1 hx
        exact (hC₁ p z hz).trans ((hM₁ (mem_image_of_mem _ hp)).trans (le_max_left _ _))
      · exact (hM₂ x (mem_insert_of_mem _ hx.1) x₀ (mem_insert _ _)).trans (le_max_right _ _)
    refine ⟨max M₁ M₂ + max M₁ M₂, ?_, fun x hx y hy => ?_⟩
    · have : 0 ≤ max M₁ M₂ := ((vdist_nonneg D x₀ x₀).trans
        (hM₂ x₀ (mem_insert _ _) x₀ (mem_insert _ _))).trans (le_max_right _ _)
      exact add_nonneg this this
    · exact (vdist_triangle D x x₀ y).trans (add_le_add (key x hx)
        ((vdist_comm D x₀ y).trans_le (key y hy)))
  have hshort : ∀ g a, 0 ≤ a → a ≤ η → D'.IsHSeg g (Icc 0 a) → vdist D (g 0) (g a) ≤ C :=
    fun g a ha haη hg => by
      obtain ⟨γ, h1, h2⟩ := hreg g a ha haη hg
      rw [← vdist_smul D γ]
      exact hC _ h1 _ h2
  have key : ∀ n : ℕ, ∀ g a, 0 ≤ a → a ≤ n * η → D'.IsHSeg g (Icc 0 a) →
      vdist D (g 0) (g a) ≤ n * C := fun n => by
    induction n with
    | zero =>
      intro g a ha ha' _
      rw [le_antisymm (by simpa using ha') ha]
      simp
    | succ n ih =>
      intro g a ha ha' hg
      push_cast at ha' ⊢
      rcases le_total a η with h | h
      · refine (hshort g a ha h hg).trans ?_
        nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      · have h1 := ih g (a - η) (by linarith) (by linarith)
          (hg.mono (Icc_subset_Icc_right (by linarith)))
        have h2 := hshort _ η hη.le le_rfl (hg.comp_add_const (a - η) (s' := Icc 0 η)
          fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        rw [zero_add, add_sub_cancel] at h2
        linarith [vdist_triangle D (g 0) (g (a - η)) (g a)]
  refine ⟨C * (1 / η + 1) + 1, by positivity, fun g a ha hg => ?_⟩
  refine (key ⌈a / η⌉₊ g a ha ((div_le_iff₀ hη).1 (Nat.le_ceil _)) hg).trans ?_
  have h1 := (Nat.ceil_lt_add_one (div_nonneg ha hη.le)).le
  have h2 : a / η = 1 / η * a := by ring
  have h3 : 0 ≤ 1 / η := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h1 hC0, mul_nonneg hC0 h3, mul_nonneg hC0 ha]

/-- **The vertical distance of one structure is at most linear in the length of the vertical
segments of another.** -/
theorem exists_vdist_vseg_le [T2Space X] [ContinuousConstSMul G X] (D D' : FlatCover G X) :
    ∃ C > 0, ∀ g a, 0 ≤ a → D'.IsVSeg g (Icc 0 a) → vdist D (g 0) (g a) ≤ C * (a + 1) := by
  obtain ⟨C, hC, h⟩ := exists_vdist_hseg_le D D'.rotate
  refine ⟨C, hC, fun g a ha hg => ?_⟩
  have hv : D'.IsVSeg (fun t => g (a - -t)) (-Icc 0 a) := by
    simpa [add_comm] using hg.comp_add_const a (s' := -Icc 0 a) fun t ht =>
      ⟨by linarith [(mem_neg.1 ht).2], by linarith [(mem_neg.1 ht).1]⟩
  simpa [vdist_comm] using h (fun t => g (a - t)) a ha (isHSeg_rotate.2 hv)

/-- **Maps which commute with the deck group move points by a bounded distance**, if they are
continuous at the regular points of a second structure and bounded on its quarters. -/
theorem exists_displacement_le [T2Space X] [ContinuousConstSMul G X] (D D' : FlatCover G X)
    {T : X → X} (hT : ∀ (γ : G) x, T (γ • x) = γ • T x)
    (hc : ContinuousOn T {x | ∀ q, D'.point q ≠ some x})
    (hq : ∀ q k, ∃ C, ∀ z ∈ quarterDisc (D'.radius / 2), ∀ z' ∈ quarterDisc (D'.radius / 2),
      vdist D (T (D'.quarter q k z)) (T (D'.quarter q k z')) ≤ C) :
    ∃ K, ∀ x, (∀ q, D'.point q ≠ some x) → vdist D (T x) x ≤ K := by
  have hr := D'.radius_pos
  obtain ⟨F, hF, hFq⟩ := D'.exists_finite_quarters
  obtain ⟨P, e, r, hP, hcov⟩ := D'.exists_finite_cover (s := D'.radius / 4) (by linarith)
    (by linarith) one_pos
  -- the quarters
  have hquarter : ∀ p : D'.Special × ℤ, ∃ C, ∀ z ∈ quarterDisc (D'.radius / 2),
      vdist D (T (D'.quarter p.1 p.2 z)) (D'.quarter p.1 p.2 z) ≤ C := fun p => by
    obtain ⟨C, hC⟩ := hq p.1 p.2
    obtain ⟨C', hC'⟩ := exists_vdist_quarter_le D D' (T := .refl X) (fun _ _ => rfl) p.1 p.2
    simp only [Homeomorph.refl_apply, id_eq] at hC'
    have h₀ : ((D'.radius / 4 : ℝ) : ℂ) ∈ quarterDisc (D'.radius / 2) :=
      ofReal_mem_quarterDisc ⟨by linarith, by linarith⟩
    refine ⟨C + vdist D (T (D'.quarter p.1 p.2 (D'.radius / 4 : ℝ)))
      (D'.quarter p.1 p.2 (D'.radius / 4 : ℝ)) + C', fun z hz => ?_⟩
    have h1 := vdist_triangle D (T (D'.quarter p.1 p.2 z))
      (T (D'.quarter p.1 p.2 (D'.radius / 4 : ℝ))) (D'.quarter p.1 p.2 z)
    have h2 := vdist_triangle D (T (D'.quarter p.1 p.2 (D'.radius / 4 : ℝ)))
      (D'.quarter p.1 p.2 (D'.radius / 4 : ℝ)) (D'.quarter p.1 p.2 z)
    linarith [hC z hz _ h₀, hC' _ h₀ z hz]
  -- the discs
  have hdisc : ∀ p, ∃ C, p ∈ P → ∀ x ∈ (e p).source, e p x ∈ ball (e p p) (r p) →
      vdist D (T x) x ≤ C := fun p => by
    by_cases hp : p ∈ P
    · obtain ⟨he, -, hrp, -, hball⟩ := hP p hp
      have hsub : closedBall (e p p) (r p) ⊆ (e p).target :=
        (closedBall_subset_ball (by linarith)).trans hball
      have hreg : (e p).symm '' closedBall (e p p) (r p) ⊆ {x | ∀ q, D'.point q ≠ some x} :=
        image_subset_iff.2 fun w hw => point_ne_of_mem_source he ((e p).map_target (hsub hw))
      obtain ⟨C, hC⟩ := ((isCompact_closedBall _ _).image_of_continuousOn
        ((e p).continuousOn_symm.mono hsub)).bddAbove_image
          ((continuous_vdist D).comp_continuousOn ((hc.mono hreg).prodMk continuousOn_id))
      exact ⟨C, fun _ x hx hb => hC ⟨x, ⟨e p x, ball_subset_closedBall hb, (e p).left_inv hx⟩, rfl⟩⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose C₁ hC₁ using hquarter
  choose C₂ hC₂ using hdisc
  obtain ⟨M₁, hM₁⟩ := (hF.image C₁).bddAbove
  obtain ⟨M₂, hM₂⟩ := (P.finite_toSet.image C₂).bddAbove
  refine ⟨max M₁ M₂, fun x hx => ?_⟩
  by_cases hout : D'.OutsideStars (D'.radius / 4) x
  · obtain ⟨p, hp, γ, h1, h2⟩ := hcov x hout
    rw [← vdist_smul D γ, ← hT]
    exact (hC₂ p hp _ h1 h2).trans ((hM₂ (mem_image_of_mem _ hp)).trans (le_max_right _ _))
  · obtain ⟨q, k, z, hz, rfl⟩ : ∃ q k, ∃ z ∈ quarterDisc (D'.radius / 4), D'.quarter q k z = x := by
      by_contra! h
      exact hout ⟨hx, h⟩
    obtain ⟨γ, p, hp, h⟩ := hFq q k
    rw [← vdist_smul D γ, ← hT, h z (quarterDisc_mono (by linarith) hz)]
    exact (hC₁ p z (quarterDisc_mono (by linarith) hz)).trans
      ((hM₁ (mem_image_of_mem _ hp)).trans (le_max_left _ _))

/-- **A homeomorphism which commutes with the deck group moves points by a bounded distance.** -/
theorem exists_homeomorph_displacement_le [T2Space X] [ContinuousConstSMul G X] (D : FlatCover G X)
    {T : X ≃ₜ X} (hT : ∀ (γ : G) x, T (γ • x) = γ • T x) : ∃ K, ∀ x, vdist D (T x) x ≤ K := by
  obtain ⟨K, hK⟩ := exists_displacement_le D D hT T.continuous.continuousOn
    (exists_vdist_quarter_le D D hT)
  refine ⟨K, fun x => ?_⟩
  by_cases hx : ∀ q, D.point q ≠ some x
  · exact hK x hx
  push Not at hx
  obtain ⟨q, hq⟩ := hx
  have hmem : ∀ᶠ ε : ℝ in 𝓝[>] 0, (ε : ℂ) ∈ quarterDisc D.radius := by
    filter_upwards [Ioo_mem_nhdsGT D.radius_pos] with ε hε using ofReal_mem_quarterDisc hε
  have hlim : Tendsto (fun ε : ℝ => D.quarter q 0 ε) (𝓝[>] 0) (𝓝 x) :=
    (D.tendsto_point q x hq 0).comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds) hmem)
  refine le_of_tendsto (((continuous_vdist D).tendsto (T x, x)).comp
    (((T.continuous.tendsto x).comp hlim).prodMk_nhds hlim)) ?_
  filter_upwards [hmem] with ε hε
  exact hK _ fun q' h => D.quarter_ne_point q 0 hε h rfl

/-- **Two homeomorphisms which act in the same way on the deck group** differ by a bounded
distance. -/
theorem exists_vdist_apply_symm_le [T2Space X] [ContinuousConstSMul G X] (D : FlatCover G X)
    {Φ Ψ : X ≃ₜ X} {θ : G ≃* G} (hΦ : ∀ (γ : G) x, Φ (γ • x) = θ γ • Φ x)
    (hΨ : ∀ (γ : G) x, Ψ (γ • x) = θ γ • Ψ x) : ∃ K, ∀ x, vdist D (Φ (Ψ.symm x)) x ≤ K := by
  refine exists_homeomorph_displacement_le D (T := Ψ.symm.trans Φ) fun γ x => ?_
  have h : Ψ.symm (γ • x) = θ.symm γ • Ψ.symm x := by
    rw [Homeomorph.symm_apply_eq, hΨ, θ.apply_symm_apply, Ψ.apply_symm_apply]
  simp [h, hΦ]

end FurtherTheorems.PseudoAnosov

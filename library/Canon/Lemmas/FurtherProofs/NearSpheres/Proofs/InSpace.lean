/-
Closed manifolds made of a ball and a small set are in space but for a point.
-/
import Canon.Lemmas.FurtherProofs.NearSpheres.Proofs.Double
import Canon.Lemmas.FurtherProofs.NearSpheres.Proofs.EndSphere
import Canon.Lemmas.TopManifold.Closed
import Canon.Lemmas.TopManifold.FiniteHomogeneity

/-!
# Closed manifolds in space but for a point

A closed manifold is made of an open ball and of a closed set `K` such that smooth spheres near the
copies of `K` in closed smooth manifolds bound balls.  Then all but a point of the manifold lies in
three-space: take the double along a sphere in the ball, with a smooth structure, and a smooth
sphere near `K`.  The ball that it bounds holds one of the two sides, and each of them holds a copy
of the complement of a ball.

## Main result

* `FurtherProofs.NearSpheres.exists_injOn_of_ballsNear`
-/

open Set Metric Function Topology CassonGordon
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.NearSpheres

variable {X : Type} [TopologicalSpace X] {β : EuclideanSpace ℝ (Fin 3) → X}

/-- A part of a copy in the double that lies in a chart of the double lies in space. -/
private theorem exists_injOn_of_sheet [T2Space X] (hβ : IsOpenEmbedding β) {σ : ℝ} (hσ : |σ| = 1)
    {Φ : OpenPartialHomeomorph (Double β) (EuclideanSpace ℝ (Fin 3))} {S : Set X}
    (hS : ∀ x ∈ S, ∃ h : 0 ≤ rim β x, sheet β hσ ⟨x, h⟩ ∈ Φ.source) :
    ∃ j : X → EuclideanSpace ℝ (Fin 3), ContinuousOn j S ∧ InjOn j S := by
  classical
  refine ⟨fun x => if h : 0 ≤ rim β x then Φ (sheet β hσ ⟨x, h⟩) else 0,
    continuousOn_iff_continuous_domRestrict.2 ?_, fun x hx y hy hxy => ?_⟩
  · have : Continuous fun x : S => Φ (sheet β hσ ⟨x, (hS x x.2).1⟩) :=
      Φ.continuousOn.comp_continuous ((continuous_sheet hβ hσ).comp
        (continuous_subtype_val.subtype_mk _)) fun x => (hS x x.2).2
    exact this.congr fun x => by rw [domRestrict_apply, dif_pos (hS x x.2).1]
  · obtain ⟨hx0, hx⟩ := hS x hx
    obtain ⟨hy0, hy⟩ := hS y hy
    simp only [dif_pos hx0, dif_pos hy0] at hxy
    exact congrArg (fun q : Double β => q.1.1) (Φ.injOn hx hy hxy)

/-- The complement of a large ball lies in space. -/
theorem exists_injOn_compl_closedBall [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (hX : ∀ x : X, ∃ φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)), x ∈ φ.source)
    (hβ : IsOpenEmbedding β)
    (h : ∀ (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
      [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N] (ι : C(↥(range β)ᶜ, N)), Injective ι →
      BallsNear (range ι)) :
    ∃ (R : ℝ) (j : X → EuclideanSpace ℝ (Fin 3)), ContinuousOn j (β '' closedBall 0 R)ᶜ ∧
      InjOn j (β '' closedBall 0 R)ᶜ := by
  have := compactSpace_double hβ
  have := connectedSpace_double hβ
  obtain ⟨_, _⟩ := Bridge.exists_smoothStructure (exists_chart_double hβ hX)
  have h0 : ∀ x : ↥(range β)ᶜ, 0 ≤ rim β x := fun x => (rim_of_notMem x.2).ge.trans' zero_le_one
  let ι : C(↥(range β)ᶜ, Double β) := ⟨fun x => sheet β abs_one ⟨x, h0 x⟩,
    (continuous_sheet hβ abs_one).comp (continuous_subtype_val.subtype_mk _)⟩
  have hι : Injective ι := fun x y hxy =>
    Subtype.ext (congrArg (fun q : Double β => q.1.1) hxy)
  obtain ⟨U, hU, hιU, hb⟩ := h (Double β) ι hι
  have hk := isOpenEmbedding_sheet hβ abs_one
  -- the neighbourhood holds a copy of the outside of a large ball
  obtain ⟨r, hr2, hr⟩ : ∃ r : ℝ, 2 ≤ r ∧ ∀ y, r < ‖y‖ →
      ∃ h : 0 < rim β (β y), sheet β abs_one ⟨β y, h.le⟩ ∈ U := by
    have hO := isOpen_lt continuous_const (continuous_rim hβ)
      |>.isOpenEmbedding_subtypeVal.isOpenMap _ (hU.preimage hk.continuous)
    have hKO : (range β)ᶜ ⊆ Subtype.val ''
        ((fun x : {x // 0 < rim β x} => sheet β abs_one ⟨x, x.2.le⟩) ⁻¹' U) := fun x hx =>
      ⟨⟨x, (rim_of_notMem hx).ge.trans_lt' zero_lt_one⟩, hιU ⟨⟨x, hx⟩, rfl⟩, rfl⟩
    obtain ⟨r, hr⟩ := (hβ.isInducing.isCompact_preimage' hO.isClosed_compl.isCompact
      (compl_subset_comm.1 hKO)).isBounded.subset_closedBall 0
    refine ⟨max r 2, le_max_right _ _, fun y hy => ?_⟩
    have : β y ∈ Subtype.val ''
        ((fun x : {x // 0 < rim β x} => sheet β abs_one ⟨x, x.2.le⟩) ⁻¹' U) := by
      by_contra h
      exact (mem_closedBall_zero_iff.1 (hr h)).not_gt ((le_max_left _ _).trans_lt hy)
    obtain ⟨⟨x, hx0⟩, hx, hxy⟩ := this
    obtain rfl : x = β y := hxy
    exact ⟨hx0, hx⟩
  have hrim : ∀ y, r < ‖y‖ → rim β (β y) = 1 := fun y hy => by
    rw [rim_apply hβ.injective, min_eq_right (by linarith)]
  -- its polar coordinates
  have hrt : ∀ t, r < r + Real.exp t := fun t => lt_add_of_pos_right r (Real.exp_pos t)
  have hnorm : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ,
      ‖(r + Real.exp p.2) • (p.1 : EuclideanSpace ℝ (Fin 3))‖ = r + Real.exp p.2 := fun p => by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (by linarith [hrt p.2])]
  let e : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → Double β := fun p =>
    sheet β abs_one ⟨β ((r + Real.exp p.2) • (p.1 : EuclideanSpace ℝ (Fin 3))),
      (hr _ ((hrt p.2).trans_eq (hnorm p).symm)).1.le⟩
  have he : IsOpenEmbedding e := hk.comp (IsOpenEmbedding.of_comp
    (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ =>
      (⟨β ((r + Real.exp p.2) • (p.1 : EuclideanSpace ℝ (Fin 3))),
        (hr _ ((hrt p.2).trans_eq (hnorm p).symm)).1⟩ : {x // 0 < rim β x}))
    (isOpen_lt continuous_const (continuous_rim hβ)).isOpenEmbedding_subtypeVal
    (hβ.comp (isOpenEmbedding_polar ((Homeomorph.addLeft r).isOpenEmbedding.comp
      isOpenEmbedding_exp) fun t => (by linarith [hrt t] : 0 < r + Real.exp t))))
  have heU : range e ⊆ U := by
    rintro _ ⟨p, rfl⟩
    exact (hr _ ((hrt p.2).trans_eq (hnorm p).symm)).2
  have hsheet : ∀ q : Double β, 0 < q.1.2 → ∀ x (hx : 0 ≤ rim β x), x = q.1.1 →
      sheet β abs_one ⟨x, hx⟩ = q := by
    rintro q hq _ hx rfl
    exact Subtype.ext (Prod.ext rfl (by simp [sheet, ← q.2, abs_of_pos hq]))
  have hmem : ∀ (S : Set ℝ) (q : Double β), q ∈ range ι ∪ e '' univ ×ˢ S ↔
      0 < q.1.2 ∧ ∀ y, β y = q.1.1 → ∃ t ∈ S, r + Real.exp t = ‖y‖ := by
    intro S q
    constructor
    · rintro (⟨x, rfl⟩ | ⟨p, ⟨-, hp⟩, rfl⟩)
      · exact ⟨by simp [ι, sheet, rim_of_notMem x.2], fun y hy => (x.2 ⟨y, hy⟩).elim⟩
      · refine ⟨by simpa [e, sheet] using (hr _ ((hrt p.2).trans_eq (hnorm p).symm)).1,
          fun y hy => ⟨p.2, hp, ?_⟩⟩
        rw [hβ.injective hy, hnorm]
    · rintro ⟨hq, hy⟩
      by_cases hqβ : q.1.1 ∈ range β
      · obtain ⟨y, hyq⟩ := hqβ
        obtain ⟨t, ht, hty⟩ := hy y hyq
        have hy0 : 0 < ‖y‖ := by linarith [hrt t]
        refine .inr ⟨(⟨‖y‖⁻¹ • y, ?_⟩, t), ⟨mem_univ _, ht⟩, hsheet q hq _ _ ?_⟩
        · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy0.ne']
        · show β ((r + Real.exp t) • ‖y‖⁻¹ • y) = _
          rw [hty, smul_inv_smul₀ hy0.ne', hyq]
      · exact .inl ⟨⟨q.1.1, hqβ⟩, hsheet q hq _ _ rfl⟩
  have hone : ∀ (S : Set ℝ) (q : Double β), q ∈ range ι ∪ e '' univ ×ˢ S → q.1.2 = 1 := by
    intro S q hq
    obtain ⟨hq0, hy⟩ := (hmem S q).1 hq
    rw [← abs_of_pos hq0, q.2]
    by_cases hqβ : q.1.1 ∈ range β
    · obtain ⟨y, hyq⟩ := hqβ
      obtain ⟨t, -, ht⟩ := hy y hyq
      rw [← hyq, hrim y (by linarith [hrt t])]
    · exact rim_of_notMem hqβ
  have hlog : ∀ s, r < s → r + Real.exp (Real.log (s - r)) = s := fun s hs => by
    rw [Real.exp_log (sub_pos.2 hs), add_sub_cancel]
  have hA : ∀ R, range ι ∪ e '' univ ×ˢ Ioi R =
      {q | 0 < q.1.2 ∧ q.1.1 ∉ β '' closedBall 0 (r + Real.exp R)} := by
    intro R
    ext q
    refine (hmem _ q).trans (and_congr_right fun _ => ⟨?_, fun hq y hyq => ?_⟩)
    · rintro hy ⟨y, hyR, hyq⟩
      obtain ⟨t, ht, hty⟩ := hy y hyq
      have := Real.exp_lt_exp.2 (mem_Ioi.1 ht)
      linarith [mem_closedBall_zero_iff.1 hyR]
    · have h1 : r + Real.exp R < ‖y‖ := not_le.1 fun h => hq ⟨y, mem_closedBall_zero_iff.2 h, hyq⟩
      have h2 := hlog ‖y‖ ((hrt R).trans h1)
      exact ⟨_, Real.exp_lt_exp.1 (by linarith), h2⟩
  have hB : ∀ R, range ι ∪ e '' univ ×ˢ Ici R =
      {q | 1 ≤ q.1.2 ∧ q.1.1 ∉ β '' ball 0 (r + Real.exp R)} := by
    intro R
    ext q
    refine ⟨fun hq => ⟨(hone _ q hq).ge, ?_⟩, fun ⟨hq0, hq⟩ =>
      (hmem _ q).2 ⟨zero_lt_one.trans_le hq0, fun y hyq => ?_⟩⟩
    · rintro ⟨y, hyR, hyq⟩
      obtain ⟨t, ht, hty⟩ := ((hmem _ q).1 hq).2 y hyq
      have := Real.exp_le_exp.2 (mem_Ici.1 ht)
      linarith [mem_ball_zero_iff.1 hyR]
    · have h1 : r + Real.exp R ≤ ‖y‖ := not_lt.1 fun h => hq ⟨y, mem_ball_zero_iff.2 h, hyq⟩
      have h2 := hlog ‖y‖ ((hrt R).trans_le h1)
      exact ⟨_, Real.exp_le_exp.1 (by linarith), h2⟩
  have hd : Disjoint (range ι) (range e) := disjoint_left.2 (by
    rintro _ ⟨x, rfl⟩ ⟨p, hp⟩
    exact x.2 ⟨_, congrArg (fun q : Double β => q.1.1) hp⟩)
  have hfst : Continuous fun q : Double β => q.1.1 := continuous_fst.comp continuous_subtype_val
  have hsnd : Continuous fun q : Double β => q.1.2 := continuous_snd.comp continuous_subtype_val
  obtain ⟨Φ, hΦ⟩ := exists_chart_of_ballsIn he (hb.mono heU) (A := range ι)
    (B := (range ι ∪ range e)ᶜ) (disjoint_compl_right.mono_left subset_union_left) (by
      rw [compl_union, union_inter_distrib_left, union_compl_self, univ_inter,
        union_eq_self_of_subset_left hd.subset_compl_right])
    (fun R => by
      rw [hA]
      exact (isOpen_lt continuous_const hsnd).inter (((isCompact_closedBall _ _).image
        hβ.continuous).isClosed.isOpen_compl.preimage hfst))
    (fun R => by
      have : (range ι ∪ range e)ᶜ ∪ e '' univ ×ˢ Iio R = (range ι ∪ e '' univ ×ˢ Ici R)ᶜ := by
        ext q
        constructor
        · rintro (hq | ⟨p, ⟨-, hp⟩, rfl⟩) (hq' | ⟨p', ⟨-, hp'⟩, hpp⟩)
          · exact hq (.inl hq')
          · exact hq (.inr ⟨p', hpp⟩)
          · exact disjoint_left.1 hd hq' (mem_range_self p)
          · exact (mem_Iio.1 hp).not_ge (he.injective hpp ▸ hp')
        · intro hq
          by_cases hqe : q ∈ range e
          · obtain ⟨p, rfl⟩ := hqe
            exact .inr ⟨p, ⟨mem_univ _, mem_Iio.2 (not_le.1 fun h =>
              hq (.inr ⟨p, ⟨mem_univ _, h⟩, rfl⟩))⟩, rfl⟩
          · exact .inl fun h => h.elim (fun h => hq (.inl h)) hqe
      rw [this, hB]
      exact ((isClosed_le continuous_const hsnd).inter
        ((hβ.isOpenMap _ isOpen_ball).isClosed_compl.preimage hfst)).isOpen_compl)
  rcases hΦ with ⟨R, hR⟩ | hΦ
  · refine ⟨r + Real.exp R, exists_injOn_of_sheet hβ abs_one (Φ := Φ) fun x hx => ?_⟩
    have hx1 : rim β x = 1 := by
      by_cases hxβ : x ∈ range β
      · obtain ⟨y, rfl⟩ := hxβ
        exact hrim y ((hrt R).trans (not_le.1 fun h =>
          hx (mem_image_of_mem β (mem_closedBall_zero_iff.2 h))))
      · exact rim_of_notMem hxβ
    exact ⟨hx1.ge.trans' zero_le_one, hR ((hA R).ge ⟨by simp [sheet, hx1], hx⟩)⟩
  · refine ⟨1, exists_injOn_of_sheet (σ := -1) hβ (by simp) (Φ := Φ) fun x hx => ?_⟩
    have hx1 : 0 < rim β x := by
      by_cases hxβ : x ∈ range β
      · obtain ⟨y, rfl⟩ := hxβ
        rw [rim_apply hβ.injective, lt_min_iff]
        exact ⟨sub_pos.2 (not_le.1 fun h => hx (mem_image_of_mem β (mem_closedBall_zero_iff.2 h))),
          one_pos⟩
      · exact (rim_of_notMem hxβ).ge.trans_lt' one_pos
    refine ⟨hx1.le, hΦ fun h => ?_⟩
    rw [← image_univ (f := e), ← univ_prod_univ] at h
    have := hone univ _ h
    simp only [sheet] at this
    linarith

/-- The complement of a point of an open copy of space is pushed out of a large ball. -/
private theorem exists_push [T2Space X] (hβ : IsOpenEmbedding β) (R : ℝ) :
    ∃ ψ : X → X, ContinuousOn ψ {β 0}ᶜ ∧ InjOn ψ {β 0}ᶜ ∧
      MapsTo ψ {β 0}ᶜ (β '' closedBall 0 R)ᶜ := by
  classical
  set b := |R| + 1
  have hb : 0 < b := by positivity
  let s : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y =>
    max 1 (1 / 2 + b / ‖y‖) • y
  have hs : ∀ y, y ≠ 0 → ‖s y‖ = max ‖y‖ (‖y‖ / 2 + b) := fun y hy => by
    have h := norm_pos_iff.2 hy
    rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _)),
      max_mul_of_nonneg _ _ h.le, one_mul, add_mul, div_mul_cancel₀ _ h.ne', one_div_mul_eq_div]
  let ψ : X → X := fun x => if x ∈ range β then β (s (invFun β x)) else x
  have hψ : ∀ y, ψ (β y) = β (s y) := fun y => by
    simp only [ψ, if_pos (mem_range_self y), leftInverse_invFun hβ.injective y]
  have hψ' : ∀ x ∉ range β, ψ x = x := fun x hx => if_neg hx
  refine ⟨ψ, fun x hx => ContinuousAt.continuousWithinAt ?_, fun x hx x' hx' h => ?_,
    fun x hx => ?_⟩
  · by_cases hxβ : x ∈ range β
    · obtain ⟨y, rfl⟩ := hxβ
      have hy : y ≠ 0 := fun h => hx (congrArg β h)
      rw [← hβ.continuousAt_iff, show ψ ∘ β = β ∘ s from funext hψ]
      refine hβ.continuous.continuousAt.comp ?_
      have : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
      fun_prop (disch := assumption)
    · have hc : IsClosed (β '' closedBall 0 (2 * b)) :=
        ((isCompact_closedBall _ _).image hβ.continuous).isClosed
      refine continuousAt_id.congr (Filter.eventually_of_mem (hc.isOpen_compl.mem_nhds
        fun h => hxβ (image_subset_range _ _ h)) fun z hz => (?_ : z = ψ z))
      by_cases hz' : z ∈ range β
      · obtain ⟨y, rfl⟩ := hz'
        have hy : 2 * b < ‖y‖ :=
          not_le.1 fun h => hz (mem_image_of_mem β (mem_closedBall_zero_iff.2 h))
        have : b / ‖y‖ ≤ 1 / 2 := by
          rw [div_le_iff₀ (by linarith)]
          linarith
        rw [hψ, show s y = y by
          simp only [s, max_eq_left (show 1 / 2 + b / ‖y‖ ≤ 1 by linarith), one_smul]]
      · exact (hψ' z hz').symm
  · by_cases hxβ : x ∈ range β <;> by_cases hxβ' : x' ∈ range β
    · obtain ⟨y, rfl⟩ := hxβ
      obtain ⟨y', rfl⟩ := hxβ'
      have hy : y ≠ 0 := fun h => hx (congrArg β h)
      have hy' : y' ≠ 0 := fun h => hx' (congrArg β h)
      rw [hψ, hψ] at h
      have h := hβ.injective h
      have hn : ‖y‖ = ‖y'‖ := by
        have hn := congrArg norm h
        rw [hs y hy, hs y' hy'] at hn
        rcases lt_trichotomy ‖y‖ ‖y'‖ with hlt | heq | hlt
        · exact absurd hn (max_lt_max hlt (by linarith)).ne
        · exact heq
        · exact absurd hn (max_lt_max hlt (by linarith)).ne'
      simp only [s, hn] at h
      exact congrArg β (smul_right_injective _ (zero_lt_one.trans_le (le_max_left _ _)).ne' h)
    · obtain ⟨y, rfl⟩ := hxβ
      exact absurd ⟨_, (hψ y).symm.trans (h.trans (hψ' x' hxβ'))⟩ hxβ'
    · obtain ⟨y, rfl⟩ := hxβ'
      exact absurd ⟨_, (hψ y).symm.trans (h.symm.trans (hψ' x hxβ))⟩ hxβ
    · rwa [hψ' x hxβ, hψ' x' hxβ'] at h
  · by_cases hxβ : x ∈ range β
    · obtain ⟨y, rfl⟩ := hxβ
      have hy : y ≠ 0 := fun h => hx (congrArg β h)
      rintro ⟨z, hz, hzx⟩
      rw [hψ] at hzx
      rw [hβ.injective hzx, mem_closedBall_zero_iff, hs y hy] at hz
      linarith [(le_max_right _ _).trans hz, le_abs_self R, norm_nonneg y]
    · rw [hψ' x hxβ]
      exact fun h => hxβ (image_subset_range _ _ h)

/-- **A closed manifold is in space but for a point** if it is made of an open ball and of a set
near the copies of which smooth spheres bound balls. -/
theorem exists_injOn_of_ballsNear [ConnectedSpace X] (hX : TopManifold.IsClosedManifold 3 X)
    {K : Set X} (hK : IsClosed K) (b : (Kᶜ : Set X) ≃ₜ ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (h : ∀ (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
      [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N] (ι : C(K, N)), Injective ι →
      BallsNear (range ι)) {W : Set X} (hW : W ≠ univ) :
    ∃ j : X → EuclideanSpace ℝ (Fin 3), ContinuousOn j W ∧ InjOn j W := by
  have := hX.compactSpace
  have := hX.t2Space
  let _ := hX.chartedSpace
  let β : EuclideanSpace ℝ (Fin 3) → X := fun y => b.symm (Homeomorph.unitBall y)
  have hβ : IsOpenEmbedding β := hK.isOpen_compl.isOpenEmbedding_subtypeVal.comp
    (Homeomorph.unitBall.trans b.symm).isOpenEmbedding
  have hβK : (range β)ᶜ = K := by
    have : range β = Kᶜ := (Homeomorph.unitBall.trans b.symm).surjective.range_comp Subtype.val
      |>.trans Subtype.range_coe
    rw [this, compl_compl]
  obtain ⟨R, j, hj, hj'⟩ := exists_injOn_compl_closedBall hX.exists_chart hβ
    fun N _ _ _ _ _ ι hι => (h N (ι.comp ⟨_, (Homeomorph.setCongr hβK.symm).continuous⟩)
      (hι.comp (Homeomorph.setCongr hβK.symm).injective)).mono fun _ ⟨x, hx⟩ =>
        ⟨Homeomorph.setCongr hβK x, hx⟩
  obtain ⟨ψ, hψ, hψ', hψR⟩ := exists_push hβ R
  obtain ⟨p, hp⟩ := (ne_univ_iff_exists_notMem W).1 hW
  obtain ⟨k, hk, -⟩ := TopManifold.exists_homeomorph_apply_eq_of_finite
    (E := EuclideanSpace ℝ (Fin 3)) (by simp) finite_empty (notMem_empty p) (notMem_empty (β 0))
  have hkW : MapsTo k W {β 0}ᶜ := fun x hx hx0 =>
    hp (k.injective (hk.trans (hx0 : k x = _).symm) ▸ hx)
  exact ⟨j ∘ ψ ∘ k, hj.comp (hψ.comp k.continuous.continuousOn hkW) (hψR.comp hkW),
    hj'.comp (hψ'.comp k.injective.injOn hkW) (hψR.comp hkW)⟩

end FurtherProofs.NearSpheres

end

/-
Two longitudes of a strand differ by a power of its meridian.
-/
import Canon.Lemmas.LinkHomotopy.Milnor.Exists
import Canon.Lemmas.LinkHomotopy.Parallel.Sides

/-!
# Two longitudes of a strand

A parallel of a strand of a smooth string link is a side of the strand.  Near the bottom end two
parallels differ by a power of the meridian, so they do at the top, and so do their longitudes.

## Main definitions and results

* `LinkHomotopy.flatChart`: polar coordinates in the bottom face about the end of a strand.
* `LinkHomotopy.Side.agree_zero`: two parallels at the bottom.
* `LinkHomotopy.longitude_mul_inv_mem_zpowers`: two longitudes differ by a power of the meridian.
-/

open Set Metric Filter
open scoped Topology unitInterval
open DiscStringLink (complement IsSmoothStringLink IsArcSystem)

noncomputable section

namespace LinkHomotopy

variable {n : ℕ} {p : Fin n → ℂ} {L : Fin n → ℝ → ℂ × ℝ} {a : Fin n → C(I, ℂ)}

/-- The points of the bottom face near the end of a strand, in polar coordinates from a given
direction. -/
def flatChart (hL : IsSmoothStringLink p L) (j : Fin n) {r : ℝ}
    (hr : closedBall (p j) r ⊆ closedBall 0 1) (hne : ∀ l, l ≠ j → p l ∉ closedBall (p j) r)
    (ζ : Circle) {R : Set ℝ} (hR : Convex ℝ R) (hRr : R ⊆ Ioc 0 r) :
    PolarChart (complement L) where
  W := {x | x.2 = 0 ∧ ‖x.1 - p j‖ ∈ R}
  levels := {0}
  radii := R
  param := fun w => (p j + ζ * w.2, 0)
  coord := fun x => (0, (ζ⁻¹ : Circle) * (x.1 - p j))
  convex_levels := convex_singleton _
  convex_radii := hR
  radii_pos := fun r hr => (hRr hr).1
  continuousOn_param := by fun_prop
  mapsTo_param := fun w hw => by
    have hn : ‖p j + ζ * w.2 - p j‖ = ‖w.2‖ := by
      rw [add_sub_cancel_left, norm_mul, Circle.norm_coe, one_mul]
    have hw' : ‖p j + ζ * w.2 - p j‖ ∈ R := hn ▸ hw.2
    refine ⟨⟨rfl, hw'⟩, face_mem_complement hL ⟨hr (mem_closedBall_iff_norm.2 (hRr hw').2), ?_⟩
      (Or.inl rfl)⟩
    rintro ⟨l, hl⟩
    rcases eq_or_ne l j with rfl | h
    · rw [← hl, sub_self, norm_zero] at hw'
      exact lt_irrefl _ (hRr hw').1
    · exact hne l h (hl ▸ mem_closedBall_iff_norm.2 (hRr hw').2)
  continuousOn_coord := by fun_prop
  mapsTo_coord := fun x hx => ⟨rfl, by
    show ‖((ζ⁻¹ : Circle) : ℂ) * (x.1 - p j)‖ ∈ R
    rw [norm_mul, Circle.norm_coe, one_mul]
    exact hx.1.2⟩
  param_coord := fun x hx => Prod.ext (by
    show p j + ζ * (((ζ⁻¹ : Circle) : ℂ) * (x.1 - p j)) = x.1
    rw [← mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul, add_sub_cancel])
    hx.1.1.symm

/-- The arc of a string in a face of the cylinder, constant before and after. -/
def faceArc (a : Fin n → C(I, ℂ)) (j : Fin n) (h : ℝ) : C(ℝ, ℂ × ℝ) :=
  ⟨fun t => (a j (projIcc 0 1 zero_le_one t), h), by fun_prop⟩

/-- The arc misses the link before its end. -/
theorem faceArc_mem (hL : IsSmoothStringLink p L) {b : ℂ} (ha : IsArcSystem p b a) (j : Fin n)
    {h : ℝ} (hh : h = 0 ∨ h = 1) {t : ℝ} (ht : t < 1) : faceArc a j h t ∈ complement L :=
  face_mem_complement hL (Plane.arc_mem_puncturedDisc ha j fun e =>
    ht.not_ge ((projIcc_eq_right zero_lt_one).1 e)) hh

section Parallel

variable {G : Type*} [Group G] {Φ : ∀ a b : ℂ × ℝ, Path a b → G} {b : ℂ} {j : Fin n} {τ : I}
  {K : C(I × I, ℂ × ℝ)}

/-- The side of a strand given by a parallel. -/
theorem IsParallel.exists_side (hK : IsParallel L a j τ K)
    (hΦ : VanKampen.IsCocycleOn (complement L) Φ) (c : G) :
    ∃ S : Side L j Φ, S.val (1, 0) = c ∧
      ∀ x, S.map x = K (projIcc 0 1 zero_le_one x.1, projIcc 0 1 zero_le_one x.2) := by
  let κ : C(ℝ × ℝ, ℂ × ℝ) :=
    ⟨fun x => K (projIcc 0 1 zero_le_one x.1, projIcc 0 1 zero_le_one x.2), by fun_prop⟩
  have hκ : ∀ x : ℝ × ℝ, 0 < x.1 → κ x ∈ complement L := fun x hx => hK.mem _ _ fun e =>
    hx.not_ge ((projIcc_eq_left zero_lt_one).1 e)
  obtain ⟨w, hw, hw'⟩ := exists_potential_of_convex hΦ Side.convex_half κ hκ
    (show ((1 : ℝ), (0 : ℝ)) ∈ {x : ℝ × ℝ | 0 < x.1} from zero_lt_one (α := ℝ)) c
  exact ⟨⟨κ, w, hκ, fun s => by
    show K (projIcc 0 1 zero_le_one 0, projIcc 0 1 zero_le_one s) = L j s
    rw [projIcc_left, projIcc_val]
    exact hK.start s, hw'⟩, hw, fun x => rfl⟩

/-- The ends of a parallel run along the arc in the faces. -/
theorem IsParallel.eq_faceArc (hK : IsParallel L a j τ K) {h : ℝ} (hh : h = 0 ∨ h = 1) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    K (projIcc 0 1 zero_le_one u, projIcc 0 1 zero_le_one h) = faceArc a j h (1 - u * (1 - τ)) := by
  obtain ⟨v, hv, h0, h1⟩ := hK.ends ⟨u, hu⟩
  have hv' : projIcc 0 1 zero_le_one (1 - u * (1 - (τ : ℝ))) = v := by
    rw [← hv, projIcc_val]
  rw [projIcc_of_mem _ hu]
  rcases hh with rfl | rfl
  · rw [projIcc_left]
    exact h0.trans (by rw [← hv']; rfl)
  · rw [projIcc_right]
    exact h1.trans (by rw [← hv']; rfl)

/-- The potential of a side along the arc in a face. -/
theorem Side.val_face (hK : IsParallel L a j τ K) (hτ : τ ≠ 1) {S : Side L j Φ}
    (hS : ∀ x, S.map x = K (projIcc 0 1 zero_le_one x.1, projIcc 0 1 zero_le_one x.2))
    {h : ℝ} (hh : h = 0 ∨ h = 1) {B : ℝ → G} (hB : ∀ x y (e : Path x y), (∀ t, e t ∈ Iio (1 : ℝ)) →
      B y = B x * Φ _ _ (e.map (faceArc a j h).continuous)) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    S.val (u, h) = S.val (1, h) * (B τ)⁻¹ * B (1 - u * (1 - τ)) := by
  have hτ' : (τ : ℝ) < 1 := Subtype.coe_lt_coe.2 (unitInterval.lt_one_iff_ne_one.2 hτ)
  have h1 : 1 - u * (1 - (τ : ℝ)) < 1 := by nlinarith [hu.1]
  rw [S.val_eq (1, h) (u, h) (Path.segment _ _) (Path.segment_mem_of_convex Side.convex_half
      (zero_lt_one (α := ℝ)) hu.1), hB τ _ (Path.segment _ _)
        (Path.segment_mem_of_convex (convex_Iio 1) hτ' h1), mul_assoc, inv_mul_cancel_left]
  refine congrArg (S.val (1, h) * ·) (VanKampen.congr_of_forall_eq Φ _ _ fun t => ?_)
  have e1 : Path.segment ((1 : ℝ), h) (u, h) t = (1 - t + t * u, h) := by
    simp only [Path.segment_apply, AffineMap.lineMap_apply_module]
    exact Prod.ext (by simp) (by simp; ring)
  have e2 : Path.segment (τ : ℝ) (1 - u * (1 - τ)) t = 1 - (1 - t + t * u) * (1 - τ) := by
    simp only [Path.segment_apply, AffineMap.lineMap_apply_module, smul_eq_mul]
    ring
  show S.map (Path.segment ((1 : ℝ), h) (u, h) t) = faceArc a j h (Path.segment (τ : ℝ) _ t)
  rw [e1, e2, hS]
  exact hK.eq_faceArc hh ⟨by nlinarith [t.2.1, t.2.2, hu.1], by nlinarith [t.2.1, t.2.2, hu.2]⟩

/-- The ends of two parallels meet at a common point of the arc, as near to its end as wanted. -/
theorem exists_common_param {τ' : I} (hτ : τ ≠ 1) (hτ' : τ' ≠ 1) {δ m : ℝ} (hδ : 0 < δ)
    (hm : m < 1) : ∃ u ∈ Ioc (0 : ℝ) 1, ∃ u' ∈ Ioc (0 : ℝ) 1, u < δ ∧ u' < δ ∧
      m ≤ 1 - u * (1 - τ) ∧ 1 - u * (1 - τ) < 1 ∧ 1 - u' * (1 - τ') = 1 - u * (1 - τ) := by
  have ht : (τ : ℝ) < 1 := Subtype.coe_lt_coe.2 (unitInterval.lt_one_iff_ne_one.2 hτ)
  have ht' : (τ' : ℝ) < 1 := Subtype.coe_lt_coe.2 (unitInterval.lt_one_iff_ne_one.2 hτ')
  obtain ⟨ε, hε, hεm⟩ := exists_between (lt_min zero_lt_one (lt_min hδ (sub_pos.2 hm)))
  obtain ⟨hε1, hεδ, hεm⟩ := (lt_min_iff.1 hεm).imp_right lt_min_iff.1
  have h : (1 - (τ' : ℝ)) * ε * (1 - τ) ≤ ε := by
    nlinarith [τ'.2.1, τ.2.1, mul_nonneg (mul_nonneg (sub_pos.2 ht').le hε.le) τ.2.1]
  refine ⟨(1 - τ') * ε, ⟨mul_pos (sub_pos.2 ht') hε, by nlinarith [τ'.2.1]⟩, (1 - τ) * ε,
    ⟨mul_pos (sub_pos.2 ht) hε, by nlinarith [τ.2.1]⟩, by nlinarith [τ'.2.1], by nlinarith [τ.2.1],
    by linarith, ?_, by ring⟩
  linarith [mul_pos (mul_pos (sub_pos.2 ht') hε) (sub_pos.2 ht)]

/-- The points of the bottom face off the link are not end points of strings. -/
theorem fst_ne_of_mem_complement (hL : IsSmoothStringLink p L) {x : ℂ × ℝ} (hx : x ∈ complement L)
    (h0 : x.2 = 0) (i : Fin n) : x.1 ≠ p i := fun e =>
  hx.2 (mem_iUnion.2 ⟨i, 0, left_mem_Icc.2 zero_le_one, by rw [(hL.2.2.1 i).1, ← e, ← h0]⟩)

/-- **Two parallels agree near the bottom** up to powers of the meridian. -/
theorem Side.agree_zero (hL : IsSmoothStringLink p L) (ha : IsArcSystem p b a)
    (hΦ : VanKampen.IsCocycleOn (complement L) Φ) {τ' : I} {K' : C(I × I, ℂ × ℝ)}
    (hK : IsParallel L a j τ K) (hK' : IsParallel L a j τ' K') (hτ : τ ≠ 1) (hτ' : τ' ≠ 1)
    {S S' : Side L j Φ}
    (hS : ∀ x, S.map x = K (projIcc 0 1 zero_le_one x.1, projIcc 0 1 zero_le_one x.2))
    (hS' : ∀ x, S'.map x = K' (projIcc 0 1 zero_le_one x.1, projIcc 0 1 zero_le_one x.2))
    {B : ℝ → G} (hB : ∀ x y (e : Path x y), (∀ t, e t ∈ Iio (1 : ℝ)) →
      B y = B x * Φ _ _ (e.map (faceArc a j 0).continuous))
    (h1 : S.val (1, 0) = B τ) (h1' : S'.val (1, 0) = B τ') {Z : Subgroup G} {r : ℝ} (hr0 : 0 < r)
    (hr : closedBall (p j) r ⊆ closedBall 0 1) (hne : ∀ l, l ≠ j → p l ∉ closedBall (p j) r)
    {τ₀ : I} (hτ₀ : ‖a j τ₀ - p j‖ = r) (htail : ∀ t, τ₀ ≤ t → a j t ∈ closedBall (p j) r)
    {y : ℂ × ℝ} (c : Path y y)
    (hc : ∀ t : I, c t = (p j + (a j τ₀ - p j) * Circle.exp (2 * Real.pi * t), 0))
    (hZ : B τ₀ * Φ _ _ c * (B τ₀)⁻¹ ∈ Z) : S.Agree S' Z 0 := by
  have hp : ∀ i, ‖p i‖ < 1 := fun i => (ha.2.1 i).2 ▸ ha.2.2.2.1 i 1 one_ne_zero
  obtain ⟨K₀, hK₀r, hK₀, ⟨τc, rc, h, hbot⟩, -, R, hR, hflat⟩ := exists_endChart hL j (hp j) hr0
  obtain ⟨η, hη, hηK⟩ := Metric.mem_nhdsWithin_iff.1 hK₀
  have hev : ∀ᶠ x in 𝓝 ((0 : ℝ), (0 : ℝ)), S.map x ∈ ball (L j 0) η ∧ S'.map x ∈ ball (L j 0) η :=
    (S.map.continuous.continuousAt.eventually
      (by rw [show S.map (0, 0) = L j 0 from S.map_zero 0]; exact ball_mem_nhds _ hη)).and
    (S'.map.continuous.continuousAt.eventually
      (by rw [show S'.map (0, 0) = L j 0 from S'.map_zero 0]; exact ball_mem_nhds _ hη))
  obtain ⟨δ, hδ, hδS⟩ := Metric.eventually_nhds_iff.1 hev
  have ht₀ : (τ₀ : ℝ) < 1 := Subtype.coe_lt_coe.2 (unitInterval.lt_one_iff_ne_one.2 fun e => by
    rw [e, (ha.2.1 j).2, sub_self, norm_zero] at hτ₀
    exact hr0.ne hτ₀)
  -- a common point of both parallels on the arc
  obtain ⟨u, hu, u', hu', huδ, huδ', hvτ, hv1, hv'⟩ := exists_common_param hτ hτ' hδ ht₀
  set v := 1 - u * (1 - (τ : ℝ))
  have hx : S.map (u, 0) = faceArc a j 0 v :=
    (hS _).trans (hK.eq_faceArc (Or.inl rfl) (Ioc_subset_Icc_self hu))
  have hx' : S'.map (u', 0) = faceArc a j 0 v :=
    (hS' _).trans ((hK'.eq_faceArc (Or.inl rfl) (Ioc_subset_Icc_self hu')).trans (by rw [hv']))
  have hval : S.val (u, 0) = B v := by
    rw [Side.val_face hK hτ hS (Or.inl rfl) hB hu, h1, mul_inv_cancel, one_mul]
  have hval' : S'.val (u', 0) = B v := by
    rw [Side.val_face hK' hτ' hS' (Or.inl rfl) hB hu', h1', mul_inv_cancel, one_mul, hv']
  -- the bottom face of the chart
  have hRr : R ≤ r := by
    refine le_of_forall_lt_imp_le_of_dense fun t ht => ?_
    rcases le_or_gt t 0 with h0 | h0
    · exact h0.trans hr0.le
    have hn : ‖p j + (t : ℂ) - p j‖ = t := by
      rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg h0.le]
    have := mem_ball.1 (hK₀r ((hflat (p j + t)).2 (hn.trans_lt ht)))
    rw [(hL.2.2.1 j).1, Prod.dist_eq, dist_self, dist_eq_norm, hn] at this
    exact ((le_max_left _ _).trans_lt this).le
  have hdisc : ∀ x ∈ K₀.W ∩ complement L, x.2 = 0 → ‖x.1 - p j‖ ∈ Ioo 0 R := fun x hx h0 =>
    ⟨norm_pos_iff.2 (sub_ne_zero.2 (fst_ne_of_mem_complement hL hx.2 h0 j)),
      (hflat x.1).1 (by rw [← h0]; exact hx.1)⟩
  let F := flatChart hL j hr hne 1 (convex_Ioo 0 R)
    fun t ht => ⟨ht.1, ht.2.le.trans hRr⟩
  have hF : ∀ x ∈ F.W ∩ complement L, x ∈ K₀.W ∩ complement L ∧ x.2 = 0 := fun x hx =>
    ⟨⟨by have := (hflat x.1).2 hx.1.2.2
         rwa [← hx.1.1] at this, hx.2⟩, hx.1.1⟩
  have hN : ∀ x : ℝ × ℝ, 0 < x.1 → dist x (0, 0) < δ →
      S.map x ∈ K₀.W ∩ complement L ∧ S'.map x ∈ K₀.W ∩ complement L := fun x hx hd =>
    ⟨⟨hηK ⟨(hδS hd).1, (S.map_mem x hx).1⟩, S.map_mem x hx⟩,
      hηK ⟨(hδS hd).2, (S'.map_mem x hx).1⟩, S'.map_mem x hx⟩
  have hd : ∀ u ∈ Ioc (0 : ℝ) 1, u < δ → dist (u, (0 : ℝ)) (0, 0) < δ := fun u hu hud => by
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_pos hu.1]
    exact max_lt hud hδ
  have hy' := (hN _ hu'.1 (hd _ hu' huδ')).2
  have hstart : K₀.polarMap ⟨_, h⟩ ∈ K₀.W ∩ complement L := K₀.polarMap_mem _
  obtain ⟨d, hdF⟩ := F.exists_path (y := S'.map (u', 0))
    (z := K₀.polarMap ⟨_, h⟩) ⟨⟨by rw [hx']; rfl, hdisc _ hy' (by rw [hx']; rfl)⟩, hy'.2⟩
    ⟨⟨by simpa using hbot 0, hdisc _ hstart (by simpa using hbot 0)⟩, hstart.2⟩
  -- the meridian in the larger disc
  let ζ : Circle := ⟨(a j τ₀ - p j) / r, mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, hτ₀, Complex.norm_real, Real.norm_of_nonneg hr0.le, div_self hr0.ne'])⟩
  let F' := flatChart hL j hr hne ζ (convex_Ioc 0 r) subset_rfl
  have h' : ((0 : ℝ), r, (0 : ℝ)) ∈ F'.dom := ⟨rfl, ⟨hr0, le_rfl⟩, mem_univ _⟩
  have hcirc : ∀ t, F'.circle h' t = c t := fun t => by
    rw [F'.circle_apply, hc]
    show (p j + (a j τ₀ - p j) / r * (r * (Circle.exp (2 * Real.pi * t) : ℂ)), (0 : ℝ)) = _
    rw [← mul_assoc, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hr0.ne')]
  have hend : F'.polarMap ⟨_, h'⟩ = faceArc a j 0 τ₀ := by
    have e := hcirc 0
    rw [(F'.circle h').source, hc] at e
    rw [e]
    exact Prod.ext (by simp [faceArc]) rfl
  let d' : Path (S'.map (u', 0)) (F'.polarMap ⟨_, h'⟩) :=
    ((Path.segment v (τ₀ : ℝ)).map (faceArc a j 0).continuous).cast hx' hend
  have hseg : ∀ t, Path.segment v (τ₀ : ℝ) t ∈ Ico (τ₀ : ℝ) 1 :=
    Path.segment_mem_of_convex (convex_Ico _ _) ⟨hvτ, hv1⟩ ⟨le_rfl, ht₀⟩
  have hd' : ∀ t, d' t ∈ F'.W ∩ complement L := fun t => by
    have hm : d' t ∈ complement L := faceArc_mem hL ha j (Or.inl rfl) (hseg t).2
    refine ⟨⟨rfl, norm_pos_iff.2 (sub_ne_zero.2 (fst_ne_of_mem_complement hL hm rfl j)),
      mem_closedBall_iff_norm.1 (htail _ ?_)⟩, hm⟩
    exact (projIcc_val (zero_le_one' ℝ) τ₀).ge.trans (monotone_projIcc _ (hseg t).1)
  have hFF : ∀ x ∈ K₀.W ∩ complement L, x.2 = 0 → x ∈ F'.W ∩ complement L := fun x hx h0 =>
    ⟨⟨h0, (hdisc x hx h0).1, (hdisc x hx h0).2.le.trans hRr⟩, hx.2⟩
  have hdF' : ∀ t, d t ∈ F'.W ∩ complement L := fun t => hFF _ (hF _ (hdF t)).1 (hF _ (hdF t)).2
  have hcF' : ∀ t, K₀.circle h t ∈ F'.W ∩ complement L := fun t =>
    hFF _ (K₀.polarMap_mem _) (hbot t)
  obtain ⟨k, hk⟩ := F'.exists_zpow hΦ h' d' hd' ((d.trans (K₀.circle h)).trans d.symm)
    (Path.trans_mem (Path.trans_mem hdF' hcF') (Path.symm_mem hdF'))
  have hBd : B τ₀ = B v * Φ _ _ d' := by
    rw [hB v τ₀ (Path.segment _ _) fun t => (hseg t).2]
    exact congrArg (B v * ·) (VanKampen.congr_of_forall_eq Φ _ _ fun t => rfl)
  refine ⟨min δ η, lt_min hδ hη, fun x x' hx0 hx0' hxd hxd' q hq => ?_⟩
  have hx1 : (u, (0 : ℝ)) ∈ {x : ℝ × ℝ | 0 < x.1} ∩ ball (0, 0) δ :=
    ⟨hu.1, hd _ hu huδ⟩
  have hx1' : (u', (0 : ℝ)) ∈ {x : ℝ × ℝ | 0 < x.1} ∩ ball (0, 0) δ :=
    ⟨hu'.1, hd _ hu' huδ'⟩
  let q₁ : Path (S.map (u, 0)) (S'.map (u', 0)) :=
    (Path.refl _).cast rfl (hx'.trans hx.symm)
  have hq₁ : ∀ t, q₁ t ∈ K₀.W ∩ complement L := fun t => (hN _ hx1.1 hx1.2).1
  refine Side.mem_of_chart hΦ K₀ (Side.convex_half.inter (convex_ball ((0 : ℝ), (0 : ℝ)) δ))
    (fun x hx => hx.1) (fun x hx => (hN x hx.1 hx.2).1.1) (fun x hx => (hN x hx.1 hx.2).2.1)
    hx1 hx1' q₁ hq₁ ?_ h d (fun t => (hF _ (hdF t)).1) ?_ ⟨hx0, hxd.trans_le (min_le_left _ _)⟩
    ⟨hx0', hxd'.trans_le (min_le_left _ _)⟩ q fun t =>
      ⟨hηK ⟨(hq t).2.trans_le (min_le_right _ _), (hq t).1.1⟩, (hq t).1⟩
  · rw [hΦ.of_forall_eq_const (hq₁ 0).2 q₁ fun t => rfl, hval, hval', mul_one, mul_inv_cancel]
    exact Z.one_mem
  · have hdC : ∀ t, d t ∈ complement L := fun t => (hdF' t).2
    have hcC : ∀ t, K₀.circle h t ∈ complement L := fun t => (hcF' t).2
    rw [hΦ.1 _ _ (Path.trans_mem hdC hcC) (Path.symm_mem hdC), hΦ.1 _ _ hdC hcC,
      hΦ.symm d hdC] at hk
    rw [hk, hval', VanKampen.congr_of_forall_eq Φ (F'.circle h') c hcirc]
    convert Z.zpow_mem hZ k using 1
    rw [conj_zpow, hBd]
    group

/-- The value of a longitude, through the potentials along the parallel and along the arcs. -/
theorem Side.val_longitude (ha : IsArcSystem p b a)
    (hΦ : VanKampen.IsCocycleOn (complement L) Φ) (hK : IsParallel L a j τ K)
    (hτ : τ ≠ 1) {S : Side L j Φ}
    (hS : ∀ x, S.map x = K (projIcc 0 1 zero_le_one x.1, projIcc 0 1 zero_le_one x.2))
    {B B' : ℝ → G} (hB : ∀ x y (e : Path x y), (∀ t, e t ∈ Iio (1 : ℝ)) →
      B y = B x * Φ _ _ (e.map (faceArc a j 0).continuous))
    (hB' : ∀ x y (e : Path x y), (∀ t, e t ∈ Iio (1 : ℝ)) →
      B' y = B' x * Φ _ _ (e.map (faceArc a j 1).continuous))
    (h0 : B 0 = 1) (h1 : S.val (1, 0) = B τ) {x : ℂ × ℝ} (l : Path x x)
    (hl : ∀ t : I, l t =
      if (t : ℝ) ≤ 1 / 4 then (a j (projIcc 0 1 zero_le_one (4 * t * τ)), 0)
      else if (t : ℝ) ≤ 1 / 2 then K (1, projIcc 0 1 zero_le_one (4 * t - 1))
      else if (t : ℝ) ≤ 3 / 4 then (a j (projIcc 0 1 zero_le_one ((3 - 4 * t) * τ)), 1)
      else (b, 4 * (1 - t)))
    (hlC : ∀ t, l t ∈ complement L) :
    Φ _ _ l = S.val (1, 1) * (B' τ)⁻¹ * B' 0 * Φ _ _ (Path.segment ((b, 1) : ℂ × ℝ) (b, 0)) := by
  let q₁ : I := ⟨1 / 4, by norm_num⟩
  let q₂ : I := ⟨1 / 2, by norm_num⟩
  let q₃ : I := ⟨3 / 4, by norm_num⟩
  have h12 : q₁ ≤ q₂ := show (1 / 4 : ℝ) ≤ 1 / 2 by norm_num
  have h23 : q₂ ≤ q₃ := show (1 / 2 : ℝ) ≤ 3 / 4 by norm_num
  have hcut : Φ _ _ l = Φ _ _ (l.subpath 0 q₁) * (Φ _ _ (l.subpath q₁ q₂) *
      (Φ _ _ (l.subpath q₂ q₃) * Φ _ _ (l.subpath q₃ 1))) := by
    rw [← hΦ.subpath_mul l h23 unitInterval.le_one' fun t _ => hlC t,
      ← hΦ.subpath_mul l h12 unitInterval.le_one' fun t _ => hlC t,
      ← hΦ.subpath_mul l unitInterval.nonneg' unitInterval.le_one' fun t _ => hlC t]
    exact VanKampen.congr_of_forall_eq Φ _ _ fun t => congrArg l (Icc.convexComb_zero_one t).symm
  have hτ' : (τ : ℝ) < 1 := Subtype.coe_lt_coe.2 (unitInterval.lt_one_iff_ne_one.2 hτ)
  have hsub : ∀ u v t : I, l.subpath u v t = l ⟨(1 - t) * u + t * v, (Icc.convexComb u v t).2⟩ :=
    fun u v t => rfl
  have hseg : ∀ (u v : ℝ) (t : I), Path.segment u v t = (1 - t) * u + t * v := fun u v t => by
    simp [Path.segment_apply, AffineMap.lineMap_apply_module]
  have e1 : B τ = Φ _ _ (l.subpath 0 q₁) := by
    rw [hB 0 τ (Path.segment _ _) (Path.segment_mem_of_convex (convex_Iio 1)
      (zero_lt_one (α := ℝ)) hτ'), h0, one_mul]
    refine VanKampen.congr_of_forall_eq Φ _ _ fun t => ?_
    have hw : (1 - (t : ℝ)) * ((0 : I) : ℝ) + t * q₁ = t / 4 := by
      show (1 - (t : ℝ)) * 0 + t * (1 / 4) = t / 4
      ring
    rw [hsub, hl]
    simp only [hw]
    rw [if_pos (by linarith [t.2.2])]
    show faceArc a j 0 (Path.segment (0 : ℝ) τ t) = _
    rw [hseg]
    exact congrArg (fun y => (a j (projIcc 0 1 zero_le_one y), (0 : ℝ))) (by ring)
  have e2 : S.val (1, 1) = S.val (1, 0) * Φ _ _ (l.subpath q₁ q₂) := by
    rw [S.val_eq (1, 0) (1, 1) (Path.segment _ _) (Path.segment_mem_of_convex Side.convex_half
      (zero_lt_one (α := ℝ)) (zero_lt_one (α := ℝ)))]
    refine congrArg (S.val (1, 0) * ·) (VanKampen.congr_of_forall_eq Φ _ _ fun t => ?_)
    have hw : (1 - (t : ℝ)) * q₁ + t * q₂ = (1 + t) / 4 := by
      show (1 - (t : ℝ)) * (1 / 4) + t * (1 / 2) = (1 + t) / 4
      ring
    rw [hsub, hl]
    simp only [hw]
    have e : Path.segment ((1 : ℝ), (0 : ℝ)) (1, 1) t = (1, (t : ℝ)) := by
      simp [Path.segment_apply, AffineMap.lineMap_apply_module]
    refine (congrArg S.map e).trans ((hS _).trans ?_)
    rcases t.2.1.eq_or_lt with h | h
    · rw [← h, if_pos (by norm_num), hK.eq_faceArc (Or.inl rfl) (right_mem_Icc.2 zero_le_one)]
      exact congrArg (fun y => (a j (projIcc 0 1 zero_le_one y), (0 : ℝ))) (by ring)
    · rw [if_neg (by linarith), if_pos (by linarith [t.2.2]), projIcc_right]
      exact congrArg (fun y => K (1, projIcc 0 1 zero_le_one y)) (by ring)
  have e3 : B' 0 = B' τ * Φ _ _ (l.subpath q₂ q₃) := by
    rw [hB' τ 0 (Path.segment _ _) (Path.segment_mem_of_convex (convex_Iio 1) hτ'
      (zero_lt_one (α := ℝ)))]
    refine congrArg (B' τ * ·) (VanKampen.congr_of_forall_eq Φ _ _ fun t => ?_)
    have hw : (1 - (t : ℝ)) * q₂ + t * q₃ = (2 + t) / 4 := by
      show (1 - (t : ℝ)) * (1 / 2) + t * (3 / 4) = (2 + t) / 4
      ring
    rw [hsub, hl]
    simp only [hw]
    show faceArc a j 1 (Path.segment (τ : ℝ) 0 t) = _
    rw [hseg, if_neg (by linarith [t.2.1])]
    rcases t.2.1.eq_or_lt with h | h
    · have e := hK.eq_faceArc (Or.inr rfl) (right_mem_Icc.2 zero_le_one)
      rw [← h, if_pos (by norm_num), show 4 * ((2 + (0 : ℝ)) / 4) - 1 = 1 by norm_num]
      rw [projIcc_right] at e ⊢
      rw [show (1 : I) = ⟨1, right_mem_Icc.2 zero_le_one⟩ from rfl, e]
      exact congrArg (faceArc a j 1) (by ring)
    · rw [if_neg (by linarith), if_pos (by linarith [t.2.2])]
      exact congrArg (fun y => (a j (projIcc 0 1 zero_le_one y), (1 : ℝ))) (by ring)
  have e4 : Φ _ _ (Path.segment ((b, 1) : ℂ × ℝ) (b, 0)) = Φ _ _ (l.subpath q₃ 1) := by
    refine VanKampen.congr_of_forall_eq Φ _ _ fun t => ?_
    have hw : (1 - (t : ℝ)) * q₃ + t * ((1 : I) : ℝ) = (3 + t) / 4 := by
      show (1 - (t : ℝ)) * (3 / 4) + t * 1 = (3 + t) / 4
      ring
    rw [hsub, hl]
    simp only [hw]
    have e : Path.segment ((b, 1) : ℂ × ℝ) (b, 0) t = (b, 1 - (t : ℝ)) := by
      refine Prod.ext ?_ ?_
      · simp only [Path.segment_apply, AffineMap.lineMap_apply_module]
        exact Convex.combo_self (by ring) _
      · simp [Path.segment_apply, AffineMap.lineMap_apply_module]
    rw [e, if_neg (by linarith [t.2.1]), if_neg (by linarith [t.2.1])]
    rcases t.2.1.eq_or_lt with h | h
    · rw [← h, if_pos (by norm_num), show (3 - 4 * ((3 + (0 : ℝ)) / 4)) * τ = 0 by ring,
        projIcc_left, sub_zero]
      exact congrArg (fun z => (z, (1 : ℝ))) (ha.2.1 j).1.symm
    · rw [if_neg (by linarith)]
      exact congrArg (fun y => (b, y)) (by ring)
  rw [hcut, e2, e3, e4, h1, e1]
  group

/-- The value of a meridian, through the potential along the arc. -/
theorem val_meridian (hΦ : VanKampen.IsCocycleOn (complement L) Φ) (hτ : τ ≠ 1)
    {B : ℝ → G} (hB : ∀ x y (e : Path x y), (∀ t, e t ∈ Iio (1 : ℝ)) →
      B y = B x * Φ _ _ (e.map (faceArc a j 0).continuous)) (h0 : B 0 = 1) {x y : ℂ × ℝ}
    (m : Path x x) (hm : ∀ t : I, m t = (DiscStringLink.meridianCurve (a j) (p j) τ t, 0))
    (hmC : ∀ t, m t ∈ complement L) (c : Path y y)
    (hc : ∀ t : I, c t = (p j + (a j τ - p j) * Circle.exp (2 * Real.pi * t), 0)) :
    Φ _ _ m = B τ * Φ _ _ c * (B τ)⁻¹ := by
  let q₁ : I := ⟨1 / 3, by norm_num⟩
  let q₂ : I := ⟨2 / 3, by norm_num⟩
  have h12 : q₁ ≤ q₂ := show (1 / 3 : ℝ) ≤ 2 / 3 by norm_num
  have hcut : Φ _ _ m = Φ _ _ (m.subpath 0 q₁) * (Φ _ _ (m.subpath q₁ q₂) *
      Φ _ _ (m.subpath q₂ 1)) := by
    rw [← hΦ.subpath_mul m h12 unitInterval.le_one' fun t _ => hmC t,
      ← hΦ.subpath_mul m unitInterval.nonneg' unitInterval.le_one' fun t _ => hmC t]
    exact VanKampen.congr_of_forall_eq Φ _ _ fun t => congrArg m (Icc.convexComb_zero_one t).symm
  have hτ' : (τ : ℝ) < 1 := Subtype.coe_lt_coe.2 (unitInterval.lt_one_iff_ne_one.2 hτ)
  have hsub : ∀ u v t : I, m.subpath u v t = m ⟨(1 - t) * u + t * v, (Icc.convexComb u v t).2⟩ :=
    fun u v t => rfl
  have hseg : ∀ (u v : ℝ) (t : I), Path.segment u v t = (1 - t) * u + t * v := fun u v t => by
    simp [Path.segment_apply, AffineMap.lineMap_apply_module]
  have e1 : B τ = Φ _ _ (m.subpath 0 q₁) := by
    rw [hB 0 τ (Path.segment _ _) (Path.segment_mem_of_convex (convex_Iio 1)
      (zero_lt_one (α := ℝ)) hτ'), h0, one_mul]
    refine VanKampen.congr_of_forall_eq Φ _ _ fun t => ?_
    have hw : (1 - (t : ℝ)) * ((0 : I) : ℝ) + t * q₁ = t / 3 := by
      show (1 - (t : ℝ)) * 0 + t * (1 / 3) = t / 3
      ring
    rw [hsub, hm]
    simp only [hw, DiscStringLink.meridianCurve]
    rw [if_pos (by linarith [t.2.2])]
    show faceArc a j 0 (Path.segment (0 : ℝ) τ t) = _
    rw [hseg]
    exact congrArg (fun y => (a j (projIcc 0 1 zero_le_one y), (0 : ℝ))) (by ring)
  have e2 : Φ _ _ c = Φ _ _ (m.subpath q₁ q₂) := by
    refine VanKampen.congr_of_forall_eq Φ _ _ fun t => ?_
    have hw : (1 - (t : ℝ)) * q₁ + t * q₂ = (1 + t) / 3 := by
      show (1 - (t : ℝ)) * (1 / 3) + t * (2 / 3) = (1 + t) / 3
      ring
    rw [hsub, hm, hc]
    simp only [hw, DiscStringLink.meridianCurve]
    rcases t.2.1.eq_or_lt with h | h
    · rw [← h, if_pos (by norm_num), show 3 * ((1 + (0 : ℝ)) / 3) * τ = τ by ring, projIcc_val]
      simp
    · rw [if_neg (by linarith), if_pos (by linarith [t.2.2]),
        show 3 * ((1 + (t : ℝ)) / 3) - 1 = t by ring]
  have e3 : B 0 = B τ * Φ _ _ (m.subpath q₂ 1) := by
    rw [hB τ 0 (Path.segment _ _) (Path.segment_mem_of_convex (convex_Iio 1) hτ'
      (zero_lt_one (α := ℝ)))]
    refine congrArg (B τ * ·) (VanKampen.congr_of_forall_eq Φ _ _ fun t => ?_)
    have hw : (1 - (t : ℝ)) * q₂ + t * ((1 : I) : ℝ) = (2 + t) / 3 := by
      show (1 - (t : ℝ)) * (2 / 3) + t * 1 = (2 + t) / 3
      ring
    rw [hsub, hm]
    simp only [hw, DiscStringLink.meridianCurve]
    show faceArc a j 0 (Path.segment (τ : ℝ) 0 t) = _
    rw [hseg, if_neg (by linarith [t.2.1])]
    rcases t.2.1.eq_or_lt with h | h
    · rw [← h, if_pos (by norm_num), show 3 * ((2 + (0 : ℝ)) / 3) - 1 = 1 by norm_num, mul_one,
        Circle.exp_two_pi, Circle.coe_one, mul_one, add_sub_cancel,
        show (1 - (0 : ℝ)) * τ + 0 * 0 = τ by ring]
      exact congrArg (fun s => (a j s, (0 : ℝ))) (projIcc_val _ τ)
    · rw [if_neg (by linarith)]
      exact congrArg (fun y => (a j (projIcc 0 1 zero_le_one y), (0 : ℝ))) (by ring)
  rw [hcut, ← e1, ← e2, eq_inv_mul_of_mul_eq e3.symm, h0, mul_one, mul_assoc]

/-- **Two longitudes of a string differ by a power of its meridian.** -/
theorem longitude_mul_inv_mem_zpowers (hL : IsSmoothStringLink p L) (ha : IsArcSystem p b a)
    (hΦ : VanKampen.IsCocycleOn (complement L) Φ) {τ' : I} {K' : C(I × I, ℂ × ℝ)}
    (hK : IsParallel L a j τ K) (hK' : IsParallel L a j τ' K') (hτ : τ ≠ 1) (hτ' : τ' ≠ 1)
    {x : ℂ × ℝ} (l l' m : Path x x) (hl : ∀ t : I, l t =
      if (t : ℝ) ≤ 1 / 4 then (a j (projIcc 0 1 zero_le_one (4 * t * τ)), 0)
      else if (t : ℝ) ≤ 1 / 2 then K (1, projIcc 0 1 zero_le_one (4 * t - 1))
      else if (t : ℝ) ≤ 3 / 4 then (a j (projIcc 0 1 zero_le_one ((3 - 4 * t) * τ)), 1)
      else (b, 4 * (1 - t)))
    (hl' : ∀ t : I, l' t =
      if (t : ℝ) ≤ 1 / 4 then (a j (projIcc 0 1 zero_le_one (4 * t * τ')), 0)
      else if (t : ℝ) ≤ 1 / 2 then K' (1, projIcc 0 1 zero_le_one (4 * t - 1))
      else if (t : ℝ) ≤ 3 / 4 then (a j (projIcc 0 1 zero_le_one ((3 - 4 * t) * τ')), 1)
      else (b, 4 * (1 - t)))
    (hlC : ∀ t, l t ∈ complement L) (hlC' : ∀ t, l' t ∈ complement L)
    {r : ℝ} (hr0 : 0 < r) (hr : closedBall (p j) r ⊆ closedBall 0 1)
    (hne : ∀ l, l ≠ j → p l ∉ closedBall (p j) r) {τ₀ : I} (hτ₀ : ‖a j τ₀ - p j‖ = r)
    (htail : ∀ t, τ₀ ≤ t → a j t ∈ closedBall (p j) r)
    (hm : ∀ t : I, m t = (DiscStringLink.meridianCurve (a j) (p j) τ₀ t, 0))
    (hmC : ∀ t, m t ∈ complement L) :
    Φ _ _ l * (Φ _ _ l')⁻¹ ∈ Subgroup.zpowers (Φ _ _ m) := by
  have hp : ∀ i, ‖p i‖ < 1 := fun i => (ha.2.1 i).2 ▸ ha.2.2.2.1 i 1 one_ne_zero
  have hτ₀1 : τ₀ ≠ 1 := fun e => by
    rw [e, (ha.2.1 j).2, sub_self, norm_zero] at hτ₀
    exact hr0.ne hτ₀
  obtain ⟨B, hB0, hB⟩ := exists_potential_of_convex hΦ (convex_Iio (1 : ℝ)) (faceArc a j 0)
    (fun t ht => faceArc_mem hL ha j (Or.inl rfl) ht) (zero_lt_one (α := ℝ)) 1
  obtain ⟨B', -, hB'⟩ := exists_potential_of_convex hΦ (convex_Iio (1 : ℝ)) (faceArc a j 1)
    (fun t ht => faceArc_mem hL ha j (Or.inr rfl) ht) (zero_lt_one (α := ℝ)) 1
  obtain ⟨S, hS1, hS⟩ := hK.exists_side hΦ (B τ)
  obtain ⟨S', hS1', hS'⟩ := hK'.exists_side hΦ (B τ')
  let c : Path ((a j τ₀, 0) : ℂ × ℝ) (a j τ₀, 0) :=
    { toFun := fun t => (p j + (a j τ₀ - p j) * Circle.exp (2 * Real.pi * t), 0)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp [-Circle.coe_exp] }
  have hZ : B τ₀ * Φ _ _ c * (B τ₀)⁻¹ ∈ Subgroup.zpowers (Φ _ _ m) := by
    rw [← val_meridian hΦ hτ₀1 hB hB0 m hm hmC c fun t => rfl]
    exact Subgroup.mem_zpowers _
  obtain ⟨ρ, hρ, hag⟩ := Side.agree_of_zero hL hp hΦ (Side.agree_zero hL ha hΦ hK hK' hτ hτ' hS hS'
    hB hS1 hS1' hr0 hr hne hτ₀ htail c (fun t => rfl) hZ) 1
  -- both parallels end on the arc in the top face
  have hlim : Tendsto (faceArc a j 1) (𝓝 1) (𝓝 (L j 1)) := by
    refine (faceArc a j 1).continuous.tendsto' _ _ ?_
    rw [(hL.2.2.1 j).2, ← (ha.2.1 j).2]
    exact congrArg (fun s => (a j s, (1 : ℝ))) (projIcc_right _)
  obtain ⟨δ, hδ, hδρ⟩ := Metric.eventually_nhds_iff.1 (hlim.eventually (ball_mem_nhds _ hρ))
  obtain ⟨u, hu, u', hu', huρ, huρ', hvδ, hv1, hv'⟩ :=
    exists_common_param hτ hτ' hρ (sub_lt_self 1 (half_pos hδ))
  have hx : S.map (u, 1) = faceArc a j 1 (1 - u * (1 - τ)) :=
    (hS _).trans (hK.eq_faceArc (Or.inr rfl) (Ioc_subset_Icc_self hu))
  have hx' : S'.map (u', 1) = faceArc a j 1 (1 - u * (1 - τ)) :=
    (hS' _).trans ((hK'.eq_faceArc (Or.inr rfl) (Ioc_subset_Icc_self hu')).trans (by rw [hv']))
  have hd : ∀ u ∈ Ioc (0 : ℝ) 1, u < ρ → dist (u, (1 : ℝ)) (0, ((1 : I) : ℝ)) < ρ := by
    intro u hu h
    rw [Prod.dist_eq, Icc.coe_one, dist_self, Real.dist_eq, sub_zero, abs_of_pos hu.1]
    exact max_lt h hρ
  have hC := S.map_mem (u, 1) hu.1
  let q : Path (S.map (u, 1)) (S'.map (u', 1)) := (Path.refl _).cast rfl (hx'.trans hx.symm)
  have key := hag (u, 1) (u', 1) hu.1 hu'.1 (hd u hu huρ) (hd u' hu' huρ') q fun t => ⟨hC, by
      show dist (S.map (u, 1)) _ < ρ
      rw [hx]
      exact hδρ (by rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]; linarith)⟩
  rw [hΦ.of_forall_eq_const hC q fun t => rfl, mul_one,
    Side.val_face hK hτ hS (Or.inr rfl) hB' hu, Side.val_face hK' hτ' hS' (Or.inr rfl) hB' hu',
    hv'] at key
  rw [Side.val_longitude ha hΦ hK hτ hS hB hB' hB0 hS1 l hl hlC,
    Side.val_longitude ha hΦ hK' hτ' hS' hB hB' hB0 hS1' l' hl' hlC']
  convert key using 1
  group

end Parallel

end LinkHomotopy

end

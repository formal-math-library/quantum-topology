/-
Transport of a flat connection across a move.
-/
import Canon.Lemmas.LinkHomotopy.Colouring.SweepMeridian

/-!
# Transport of a flat connection across an elementary move

A flat connection outside the link before a move becomes one outside the link after the move when
each crossing of the tile is corrected by the meridian of the old side.  On a segment in general
position this is a formula; on other segments it is the limit under small translations, after a
change of gauge at the points of the old side.

## Main results

* `LinkHomotopy.Sweep.isFlatOn_transport`: the corrected connection is flat.
* `LinkHomotopy.Sweep.map_transport`: its image in the quotient is unchanged.
* `LinkHomotopy.Sweep.transport_eq_of_disjoint`: it agrees with the old one away from the move.
-/

open Set Filter Metric
open scoped Topology

namespace LinkHomotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A property of segments in `U` that holds for short segments and passes from the two halves of
a segment to the segment holds for all segments in `U`. -/
theorem segment_induction {U : Set E} {P : E → E → Prop}
    (hmid : ∀ x y, segment ℝ x y ⊆ U → P x (midpoint ℝ x y) → P (midpoint ℝ x y) y → P x y)
    (hloc : ∀ p ∈ U, ∃ δ > 0, ∀ x ∈ ball p δ, ∀ y ∈ ball p δ, segment ℝ x y ⊆ U → P x y)
    {x₀ y₀ : E} (hU₀ : segment ℝ x₀ y₀ ⊆ U) : P x₀ y₀ := by
  set K := segment ℝ x₀ y₀
  choose δ hδ hP using fun p : K => hloc p.1 (hU₀ p.2)
  have hKc : IsCompact K := by
    simp only [K, segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  obtain ⟨η, hη, hball⟩ := lebesgue_number_lemma_of_metric hKc
    (c := fun p : K => ball (p : E) (δ p)) (fun _ => isOpen_ball)
    (fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, mem_ball_self (hδ _)⟩)
  have hKconv : Convex ℝ K := convex_segment x₀ y₀
  have key : ∀ (n : ℕ) {x y : E}, x ∈ K → y ∈ K → dist x y < η * 2 ^ n → P x y := by
    intro n
    induction n with
    | zero =>
      intro x y hx hy hxy
      rw [pow_zero, mul_one] at hxy
      obtain ⟨p, hp⟩ := hball x hx
      exact hP p x (hp (mem_ball_self hη)) y (hp (by rwa [mem_ball, dist_comm]))
        ((hKconv.segment_subset hx hy).trans hU₀)
    | succ n ih =>
      intro x y hx hy hxy
      rw [pow_succ, ← mul_assoc] at hxy
      have hm : midpoint ℝ x y ∈ K := hKconv.segment_subset hx hy (midpoint_mem_segment x y)
      refine hmid x y ((hKconv.segment_subset hx hy).trans hU₀) (ih hx hm ?_) (ih hm hy ?_)
      · rw [dist_left_midpoint]; norm_num; linarith
      · rw [dist_midpoint_right]; norm_num; linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (dist x₀ y₀ / η) (one_lt_two : (1 : ℝ) < 2)
  rw [div_lt_iff₀ hη, mul_comm] at hn
  exact key n (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) hn

namespace Sweep

variable {G Q : Type*} [Group G] [Group Q]

/-- The choices in a transport: the meridian at the centre, and for each point of the old side a
nearby point below the plane and a lift of the quotient connection between them. -/
structure Frame (E G : Type*) where
  /-- The meridian. -/
  meridian : G
  /-- The nearby points. -/
  base : E → E
  /-- The lifts. -/
  lift : E → G

variable (S : Sweep E)

/-- The conditions on the choices of a transport. -/
structure IsFrame (π : G →* Q) (X₀ X₁ : Set E) (c : E → E → G) (q : E → E → Q)
    (F : Frame E G) : Prop where
  meridian_mem : F.meridian ∈ π.ker
  isMeridianAt : ∀ p ∈ S.rim \ X₁, S.IsMeridianAt π c q p F.meridian
  base_spec : ∀ x ∈ X₀ \ X₁, ∃ r > 0, ball x r ⊆ X₁ᶜ ∧ F.base x ∈ ball x r ∧
    S.height (F.base x) < 0
  lift_spec : ∀ x ∈ X₀ \ X₁, π (F.lift x) = q x (F.base x)

variable (π : G →* Q) (X₀ : Set E) (c : E → E → G) (q : E → E → Q) (F : Frame E G)

open scoped Classical in
/-- The correction of a segment in general position at its crossing with the tile. -/
noncomputable def correction (x y : E) : G :=
  if S.height x * S.height y < 0 ∧ S.crossing x y ∈ S.inner then
    if S.height x < 0 then
      kernelAct π (q x (S.crossing x y) * q (S.crossing x y) S.centre) F.meridian
    else (kernelAct π (q x (S.crossing x y) * q (S.crossing x y) S.centre) F.meridian)⁻¹
  else 1

/-- The new connection on a segment in general position. -/
noncomputable def generic (x y : E) : G :=
  S.correction π q F x y * c x y

open scoped Classical in
/-- The change of gauge from a point to its translate. -/
noncomputable def gaugeAt (ε : ℝ) (x : E) : G :=
  if x ∈ X₀ then F.lift x * c (F.base x) (x + S.germ ε) else c x (x + S.germ ε)

/-- The new connection on a translated segment, brought back to the segment. -/
noncomputable def transportAt (ε : ℝ) (x y : E) : G :=
  S.gaugeAt X₀ c F ε x * S.generic π c q F (x + S.germ ε) (y + S.germ ε) *
    (S.gaugeAt X₀ c F ε y)⁻¹

/-- The new connection: the eventual value of `transportAt`. -/
noncomputable def transport (x y : E) : G :=
  Classical.epsilon fun L => ∀ᶠ ε in 𝓝[>] (0 : ℝ), S.transportAt π X₀ c q F ε x y = L

variable {S π X₀ c q F}
variable {X₁ Y : Set E}

/-- An eventual value of `transportAt` is the value of `transport`. -/
theorem transport_eq {x y : E} {L : G}
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), S.transportAt π X₀ c q F ε x y = L) :
    S.transport π X₀ c q F x y = L := by
  obtain ⟨ε, h₁, h₂⟩ := ((Classical.epsilon_spec
    (p := fun L => ∀ᶠ ε in 𝓝[>] (0 : ℝ), S.transportAt π X₀ c q F ε x y = L) ⟨L, h⟩).and h).exists
  exact h₁.symm.trans h₂

/-- A segment on one side of the plane needs no correction. -/
theorem generic_of_not_lt {x y : E} (h : ¬ S.height x * S.height y < 0) :
    S.generic π c q F x y = c x y := by
  rw [generic, correction, if_neg fun h' => h h'.1, one_mul]

/-- A segment crossing the plane off the tile needs no correction. -/
theorem generic_of_notMem {x y : E} (h : S.crossing x y ∉ S.inner) :
    S.generic π c q F x y = c x y := by
  rw [generic, correction, if_neg fun h' => h h'.2, one_mul]

/-- A segment crossing the tile upwards is corrected by the meridian. -/
theorem generic_of_up {x y : E} (hx : S.height x < 0) (hy : 0 < S.height y)
    (h : S.crossing x y ∈ S.inner) : S.generic π c q F x y =
      kernelAct π (q x (S.crossing x y) * q (S.crossing x y) S.centre) F.meridian * c x y := by
  rw [generic, correction, if_pos ⟨mul_neg_of_neg_of_pos hx hy, h⟩, if_pos hx]

namespace Data

variable (D : S.Data π X₀ X₁ Y c q)
include D

/-- A segment in general position that misses the new link misses the old one. -/
theorem segment_compl₀ {x y : E} (h : S.Good x y) (h₁ : segment ℝ x y ⊆ X₁ᶜ) :
    segment ℝ x y ⊆ X₀ᶜ :=
  fun _ hw => D.notMem₀ (h₁ hw) fun hr => h.disjoint_rim.le_bot ⟨hw, hr⟩

/-- A ball missing the new link, cut below the plane, misses the old one. -/
theorem lower_compl₀ {x : E} {r : ℝ} (h : ball x r ⊆ X₁ᶜ) :
    ball x r ∩ {w | S.height w < 0} ⊆ X₀ᶜ :=
  fun _ hw => D.notMem₀ (h hw.1) fun hr => (ne_of_lt hw.2 : _) hr.1.1

/-- The reversed segment has the inverse value. -/
theorem generic_symm (hF : S.IsFrame π X₀ X₁ c q F) {x y : E} (h : S.Good x y)
    (h₁ : segment ℝ x y ⊆ X₁ᶜ) : S.generic π c q F y x = (S.generic π c q F x y)⁻¹ := by
  wlog hx : S.height x < 0 generalizing x y
  · rcases lt_or_gt_of_ne h.2.1 with hy | hy
    · rw [this h.symm (segment_symm ℝ x y ▸ h₁) hy, inv_inv]
    · have hxp := (lt_or_gt_of_ne h.1).resolve_left hx
      rw [generic_of_not_lt (mul_pos hy hxp).not_gt, generic_of_not_lt (mul_pos hxp hy).not_gt,
        D.flat.apply_symm (D.segment_compl₀ h h₁)]
  have h₀ := D.segment_compl₀ h h₁
  rcases lt_or_gt_of_ne h.2.1 with hy | hy
  · rw [generic_of_not_lt (mul_pos_of_neg_of_neg hy hx).not_gt,
      generic_of_not_lt (mul_pos_of_neg_of_neg hx hy).not_gt, D.flat.apply_symm h₀]
  have hne : S.height x ≠ S.height y := (hx.trans hy).ne
  set z := S.crossing x y
  have hz : z ∈ segment ℝ x y := S.crossing_mem_segment (mul_neg_of_neg_of_pos hx hy)
  by_cases hi : z ∈ S.inner
  swap
  · rw [generic_of_notMem hi, generic_of_notMem (by rwa [S.crossing_comm hne]),
      D.flat.apply_symm h₀]
  rw [generic_of_up hx hy hi, generic, correction,
    if_pos ⟨mul_neg_of_pos_of_neg hy hx, by rwa [S.crossing_comm hne]⟩,
    if_neg (not_lt_of_gt hy), S.crossing_comm hne]
  have hm := kernelAct_mem (π := π) (q x z * q z S.centre) hF.meridian_mem
  have hq : q y z * q z S.centre = π (c y x) * (q x z * q z S.centre) := by
    rw [D.compat y x (segment_symm ℝ x y ▸ h₀), ← mul_assoc,
      D.quot_convex (convex_segment x y) h₁ (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _) hz]
  rw [hq, kernelAct_mul D.commKernel D.surjective _ _ hF.meridian_mem,
    kernelAct_map D.commKernel hm, D.flat.apply_symm h₀]
  simp only [z]
  group

/-- The new connection lifts the quotient connection. -/
theorem map_generic (hF : S.IsFrame π X₀ X₁ c q F) {x y : E} (h : S.Good x y)
    (h₁ : segment ℝ x y ⊆ X₁ᶜ) : π (S.generic π c q F x y) = q x y := by
  classical
  have hk : S.correction π q F x y ∈ π.ker := by
    rw [correction]
    split_ifs
    exacts [kernelAct_mem _ hF.meridian_mem, inv_mem (kernelAct_mem _ hF.meridian_mem),
      one_mem _]
  rw [generic, map_mul, MonoidHom.mem_ker.1 hk, one_mul, D.compat _ _ (D.segment_compl₀ h h₁)]

/-- The new connection is additive along segments in general position. -/
theorem generic_mul (hF : S.IsFrame π X₀ X₁ c q F) {x m y : E} (hxm : S.Good x m)
    (hmy : S.Good m y) (hxy : S.Good x y) (hm : m ∈ segment ℝ x y)
    (h₁ : segment ℝ x y ⊆ X₁ᶜ) :
    S.generic π c q F x m * S.generic π c q F m y = S.generic π c q F x y := by
  have h₀ := D.segment_compl₀ hxy h₁
  have hl := (convex_segment x y).segment_subset (left_mem_segment ℝ x y) hm
  have hr := (convex_segment x y).segment_subset hm (right_mem_segment ℝ x y)
  have hadd := D.flat.mul_eq_of_mem_segment h₀ hm
  wlog hx : S.height x < 0 generalizing x y
  · rcases lt_or_gt_of_ne hxy.2.1 with hy | hy
    · have h' := congrArg (·⁻¹) (this hmy.symm hxm.symm hxy.symm (segment_symm ℝ x y ▸ hm)
        (segment_symm ℝ x y ▸ h₁) (segment_symm ℝ x y ▸ h₀) (by rw [segment_symm ℝ y x, segment_symm ℝ y m]; exact hr)
        (by rw [segment_symm ℝ y x, segment_symm ℝ m x]; exact hl)
        (D.flat.mul_eq_of_mem_segment (segment_symm ℝ x y ▸ h₀) (segment_symm ℝ x y ▸ hm)) hy)
      simpa [D.generic_symm hF hxm (hl.trans h₁), D.generic_symm hF hmy (hr.trans h₁),
        D.generic_symm hF hxy h₁] using h'
    · have hxp := (lt_or_gt_of_ne hxy.1).resolve_left hx
      have hmp := (convex_pos S.height).segment_subset hxp hy hm
      rw [generic_of_not_lt (mul_pos hxp hmp).not_gt, generic_of_not_lt (mul_pos hmp hy).not_gt,
        generic_of_not_lt (mul_pos hxp hy).not_gt, hadd]
  rcases lt_or_gt_of_ne hxy.2.1 with hy | hy
  · have hmn := (convex_neg S.height).segment_subset hx hy hm
    rw [generic_of_not_lt (mul_pos_of_neg_of_neg hx hmn).not_gt,
      generic_of_not_lt (mul_pos_of_neg_of_neg hmn hy).not_gt,
      generic_of_not_lt (mul_pos_of_neg_of_neg hx hy).not_gt, hadd]
  have hne : S.height x ≠ S.height y := (hx.trans hy).ne
  set z := S.crossing x y
  have hz : z ∈ segment ℝ x y := S.crossing_mem_segment (mul_neg_of_neg_of_pos hx hy)
  rcases lt_or_gt_of_ne hxm.2.1 with hmn | hmp
  · have hzm : S.crossing m y = z :=
      S.eq_crossing hne (hr (S.crossing_mem_segment (mul_neg_of_neg_of_pos hmn hy)))
        (S.height_crossing (hmn.trans hy).ne)
    rw [generic_of_not_lt (mul_pos_of_neg_of_neg hx hmn).not_gt]
    by_cases hi : z ∈ S.inner
    · rw [generic_of_up hmn hy (hzm ▸ hi), generic_of_up hx hy hi, hzm]
      have hq : q x z * q z S.centre = π (c x m) * (q m z * q z S.centre) := by
        rw [D.compat x m (hl.trans h₀), ← mul_assoc,
          D.quot_convex (convex_segment x y) h₁ (left_mem_segment ℝ _ _) hm hz]
      rw [hq, kernelAct_mul D.commKernel D.surjective (π (c x m)) _ hF.meridian_mem,
        kernelAct_map D.commKernel (kernelAct_mem _ hF.meridian_mem), ← hadd]
      group
    · rw [generic_of_notMem (hzm.symm ▸ hi), generic_of_notMem hi, hadd]
  · have hzm : S.crossing x m = z :=
      S.eq_crossing hne (hl (S.crossing_mem_segment (mul_neg_of_neg_of_pos hx hmp)))
        (S.height_crossing (hx.trans hmp).ne)
    rw [generic_of_not_lt (mul_pos hmp hy).not_gt]
    by_cases hi : z ∈ S.inner
    · rw [generic_of_up hx hmp (hzm ▸ hi), generic_of_up hx hy hi, hzm, mul_assoc, hadd]
    · rw [generic_of_notMem (hzm.symm ▸ hi), generic_of_notMem hi, hadd]

/-- Near a point off the new link the new connection has a potential. -/
theorem exists_potential (hF : S.IsFrame π X₀ X₁ c q F) {p : E} (hp : p ∉ X₁) :
    ∃ r > 0, ball p r ⊆ X₁ᶜ ∧ ∃ Ψ : E → G, ∀ x ∈ ball p r, ∀ y ∈ ball p r, S.Good x y →
      S.generic π c q F x y = Ψ x * (Ψ y)⁻¹ := by
  classical
  -- a ball without the new link, without the tile unless it meets `p`, with stable signs
  have hsigns : ∀ᶠ w in 𝓝 p, w ∉ X₁ ∧ (∀ k, 0 < S.side k p → 0 < S.side k w) ∧
      (p ∉ S.tile → w ∉ S.tile) ∧ (p ∉ X₀ → w ∉ X₀) := by
    refine (D.isClosed₁.isOpen_compl.eventually_mem hp).and ?_
    refine (eventually_all.2 fun k => ?_).and (Filter.Eventually.and ?_ ?_)
    · by_cases hk : 0 < S.side k p
      · exact ((S.side k).continuous.continuousAt.eventually_const_lt hk).mono fun _ h _ => h
      · exact .of_forall fun _ h => absurd h hk
    · by_cases ht : p ∈ S.tile
      · exact .of_forall fun _ h => absurd ht h
      · exact (S.isClosed_tile.isOpen_compl.eventually_mem ht).mono fun _ h _ => h
    · by_cases ht : p ∈ X₀
      · exact .of_forall fun _ h => absurd ht h
      · exact (D.isClosed₀.isOpen_compl.eventually_mem ht).mono fun _ h _ => h
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hsigns
  have hB : ball p r ⊆ X₁ᶜ := fun w hw => (hball w hw).1
  have hpb : p ∈ ball p r := mem_ball_self hr
  by_cases hp₀ : p ∈ X₀
  swap
  · -- off both links the old connection is flat on a ball
    have hB₀ : ball p r ⊆ X₀ᶜ := fun w hw => (hball w hw).2.2.2 hp₀
    have hflat : ∀ {x y z : E}, x ∈ ball p r → y ∈ ball p r → z ∈ ball p r →
        c x y * c y z = c x z := D.flat.mul_eq (convex_ball p r) hB₀
    have hsymm : ∀ {x}, x ∈ ball p r → c p x = (c x p)⁻¹ := fun hx =>
      D.flat.apply_symm (((convex_ball p r).segment_subset hx hpb).trans hB₀)
    by_cases ht : p ∈ S.tile
    swap
    · refine ⟨r, hr, hB, fun x => c x p, fun x hx y hy hg => ?_⟩
      have : ¬ (S.height x * S.height y < 0 ∧ S.crossing x y ∈ S.inner) := fun ⟨h, hi⟩ =>
        (hball _ ((convex_ball p r).segment_subset hx hy (S.crossing_mem_segment h))).2.2.1 ht
          (S.mem_tile_of_mem_inner (S.height_crossing fun e => by
            rw [e] at h; exact (mul_self_nonneg _).not_gt h) hi)
      rw [generic, correction, if_neg this, one_mul, ← hflat hx hpb hy, hsymm hy]
    -- inside the tile every crossing is corrected by the same amount
    have hin : ∀ w ∈ ball p r, w ∈ S.inner := fun w hw k => (hball w hw).2.1 k <| by
      rcases eq_or_lt_of_le (ht.2 k) with h | h
      · exact absurd ⟨ht, k, h.symm⟩ fun hr' => (D.rim_subset hr').elim hp₀ hp
      · exact h
    let A : G := kernelAct π (q p S.centre) F.meridian
    have hA : A ∈ π.ker := kernelAct_mem _ hF.meridian_mem
    refine ⟨r, hr, hB, fun x => if S.height x < 0 then c x p else c x p * A⁻¹,
      fun x hx y hy hg => ?_⟩
    wlog hx' : S.height x < 0 generalizing x y
    · rcases lt_or_gt_of_ne hg.2.1 with hy' | hy'
      · have h := this y hy x hx hg.symm hy'
        rw [D.generic_symm hF hg (((convex_ball p r).segment_subset hx hy).trans hB),
          inv_eq_iff_eq_inv] at h
        rw [h]
        group
      · have hxp := (lt_or_gt_of_ne hg.1).resolve_left hx'
        beta_reduce
        rw [generic_of_not_lt (mul_pos hxp hy').not_gt, if_neg hx', if_neg (not_lt_of_gt hy'),
          ← hflat hx hpb hy, hsymm hy]
        group
    beta_reduce
    rcases lt_or_gt_of_ne hg.2.1 with hy' | hy'
    · rw [generic_of_not_lt (mul_pos_of_neg_of_neg hx' hy').not_gt, if_pos hx', if_pos hy',
        ← hflat hx hpb hy, hsymm hy]
    have hm := mul_neg_of_neg_of_pos hx' hy'
    have hz := (convex_ball p r).segment_subset hx hy (S.crossing_mem_segment hm)
    rw [generic_of_up hx' hy' (hin _ hz), if_pos hx', if_neg (not_lt_of_gt hy')]
    have hzt := S.mem_tile_of_mem_inner (S.height_crossing (hx'.trans hy').ne) (hin _ hz)
    have hq : q x (S.crossing x y) * q (S.crossing x y) S.centre = π (c x p) * q p S.centre := by
      rw [D.compat x p (((convex_ball p r).segment_subset hx hpb).trans hB₀),
        ← D.quot_tile hzt ht S.centre_mem_tile, ← mul_assoc,
        D.quot_convex (convex_ball p r) hB hx hz hpb]
    rw [hq, kernelAct_mul D.commKernel D.surjective _ _ hF.meridian_mem,
      kernelAct_map D.commKernel (show kernelAct π (q p S.centre) F.meridian ∈ π.ker from hA),
      ← hflat hx hpb hy, hsymm hy]
    simp only [A]
    group
  -- at the old side the two values through the plane are exchanged
  have hrim : p ∈ S.rim := D.sdiff_subset ⟨hp₀, hp⟩
  obtain ⟨s, hs, hmer⟩ := hF.isMeridianAt p ⟨hrim, hp⟩
  have ht : 0 < min r s := lt_min hr hs
  have hsr : ball p (min r s) ⊆ ball p r := ball_subset_ball (min_le_left r s)
  have hss : ball p (min r s) ⊆ ball p s := ball_subset_ball (min_le_right r s)
  obtain ⟨u, hu, v, hv, zi, hzi, zo, hzo, hhu, hhv, hhi, hho, hii, hout⟩ := exists_probe hrim ht
  obtain ⟨k₀, hk₀⟩ := hrim.2
  have hzo' : zo ∉ S.rim := fun h => absurd (h.1.2 k₀) (not_le_of_gt (hout k₀ hk₀))
  set B := ball p (min r s)
  have hlow : Convex ℝ (B ∩ {w | S.height w < 0}) :=
    (convex_ball _ _).inter (convex_neg _)
  have hupp : Convex ℝ (B ∩ {w | 0 < S.height w}) :=
    (convex_ball _ _).inter (convex_pos _)
  have hlow₀ : B ∩ {w | S.height w < 0} ⊆ X₀ᶜ := D.lower_compl₀ (hsr.trans hB)
  have hupp₀ : B ∩ {w | 0 < S.height w} ⊆ X₀ᶜ :=
    fun w hw => D.notMem₀ (hB (hsr hw.1)) fun h => (ne_of_gt hw.2 : _) h.1.1
  let e : G := c u zo * c zo v
  refine ⟨min r s, ht, hsr.trans hB,
    fun x => if S.height x < 0 then c x u else c x v * e⁻¹, fun x hx y hy hg => ?_⟩
  wlog hx' : S.height x < 0 generalizing x y
  · rcases lt_or_gt_of_ne hg.2.1 with hy' | hy'
    · have h := this y hy x hx hg.symm hy'
      rw [D.generic_symm hF hg (((convex_ball _ _).segment_subset hx hy).trans (hsr.trans hB)),
        inv_eq_iff_eq_inv] at h
      rw [h]
      group
    · have hxp := (lt_or_gt_of_ne hg.1).resolve_left hx'
      beta_reduce
      rw [generic_of_not_lt (mul_pos hxp hy').not_gt, if_neg hx', if_neg (not_lt_of_gt hy'),
        ← D.flat.mul_eq hupp hupp₀ (y := v) ⟨hx, hxp⟩ ⟨hv, hhv⟩ ⟨hy, hy'⟩,
        D.flat.apply_symm (x := y) (y := v) ((hupp.segment_subset ⟨hy, hy'⟩ ⟨hv, hhv⟩).trans hupp₀)]
      group
  beta_reduce
  rcases lt_or_gt_of_ne hg.2.1 with hy' | hy'
  · rw [generic_of_not_lt (mul_pos_of_neg_of_neg hx' hy').not_gt, if_pos hx', if_pos hy',
      ← D.flat.mul_eq hlow hlow₀ (y := u) ⟨hx, hx'⟩ ⟨hu, hhu⟩ ⟨hy, hy'⟩,
      D.flat.apply_symm (x := y) (y := u) ((hlow.segment_subset ⟨hy, hy'⟩ ⟨hu, hhu⟩).trans hlow₀)]
  have hm := mul_neg_of_neg_of_pos hx' hy'
  have hzs := S.crossing_mem_segment hm
  have hz : S.crossing x y ∈ B := (convex_ball _ _).segment_subset hx hy hzs
  have hhz := S.height_crossing (hx'.trans hy').ne
  have hgen : S.generic π c q F x y = c x zo * c zo y := by
    have hsplit := D.flat.mul_eq_of_mem_segment
      (D.segment_compl₀ hg (((convex_ball _ _).segment_subset hx hy).trans (hsr.trans hB))) hzs
    by_cases hi : S.crossing x y ∈ S.inner
    · rw [generic_of_up hx' hy' hi, hmer x (hss hx) y (hss hy) _ (hss hz) zo (hss hzo) hx' hy'
        hhz hho hi ⟨k₀, hout k₀ hk₀⟩, hsplit,
        ← D.quot_tile (S.mem_tile_of_mem_inner hhz hi) hrim.1 S.centre_mem_tile, ← mul_assoc,
        D.quot_convex (convex_ball p r) hB (hsr hx) (hsr hz) hpb]
    · obtain ⟨k, hk⟩ : ∃ k, S.side k (S.crossing x y) < 0 := by
        simp only [inner, mem_ofPred_eq, not_forall, not_lt] at hi
        obtain ⟨k, hk⟩ := hi
        exact ⟨k, lt_of_le_of_ne hk (hg.2.2 hm k)⟩
      rw [generic_of_notMem hi, ← hsplit]
      have h₁ := hmer x (hss hx) y (hss hy) zi (hss hzi) _ (hss hz) hx' hy' hhi hhz hii ⟨k, hk⟩
      have h₂ := hmer x (hss hx) y (hss hy) zi (hss hzi) zo (hss hzo) hx' hy' hhi hho hii
        ⟨k₀, hout k₀ hk₀⟩
      exact h₁.trans h₂.symm
  have hl : ∀ {w}, w ∈ B → S.height w < 0 → segment ℝ w zo ⊆ X₀ᶜ := fun hw hw' z hz => by
    have hzB := (convex_ball p (min r s)).segment_subset hw hzo hz
    refine D.notMem₀ (hB (hsr hzB)) fun h => hzo' ?_
    obtain ⟨a, b, ha, hb, hab, rfl, hf⟩ := apply_mem_segment S.height hz
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; subst hab; simpa using h
    · have := h.1.1; rw [hf, hho] at this; nlinarith
  have hu' : ∀ {w}, w ∈ B → 0 < S.height w → segment ℝ zo w ⊆ X₀ᶜ := fun hw hw' z hz => by
    have hzB := (convex_ball p (min r s)).segment_subset hzo hw hz
    refine D.notMem₀ (hB (hsr hzB)) fun h => hzo' ?_
    obtain ⟨a, b, ha, hb, hab, rfl, hf⟩ := apply_mem_segment S.height hz
    rcases eq_or_lt_of_le hb with rfl | hb'
    · rw [add_zero] at hab; subst hab; simpa using h
    · have := h.1.1; rw [hf, hho] at this; nlinarith
  have hcx : c x u * c u zo = c x zo := D.flat x u zo <| by
    refine (convexHull_min ?_ ((convex_ball p (min r s)).inter
      (convex_nonpos_inter S.height (convex_singleton zo)))).trans ?_
    · exact insert_subset ⟨hx, Or.inl hx'⟩ (pair_subset ⟨hu, Or.inl hhu⟩ ⟨hzo, Or.inr ⟨hho, rfl⟩⟩)
    · rintro w ⟨hw, h | ⟨-, rfl⟩⟩
      exacts [hlow₀ ⟨hw, h⟩, D.notMem₀ (hB (hsr hzo)) hzo']
  have hcy : c zo v * c v y = c zo y := D.flat zo v y <| by
    refine (convexHull_min ?_ ((convex_ball p (min r s)).inter
      (convex_nonpos_inter (-S.height) (convex_singleton zo)))).trans ?_
    · exact insert_subset ⟨hzo, Or.inr ⟨by simpa using hho, rfl⟩⟩
        (pair_subset ⟨hv, Or.inl (by simpa using hhv)⟩ ⟨hy, Or.inl (by simpa using hy')⟩)
    · rintro w ⟨hw, h | ⟨-, rfl⟩⟩
      exacts [hupp₀ ⟨hw, by simpa using h⟩, D.notMem₀ (hB (hsr hzo)) hzo']
  rw [hgen, ← hcx, ← hcy, if_pos hx', if_neg (not_lt_of_gt hy'),
    D.flat.apply_symm (x := y) (y := v) ((hupp.segment_subset ⟨hy, hy'⟩ ⟨hv, hhv⟩).trans hupp₀)]
  simp only [e]
  group

/-- The change of gauge to the translate eventually follows any potential. -/
theorem exists_gauge_limit (hF : S.IsFrame π X₀ X₁ c q F) {p : E} {r : ℝ}
    (hB : ball p r ⊆ X₁ᶜ) {Ψ : E → G} (hΨ : ∀ x ∈ ball p r, ∀ y ∈ ball p r, S.Good x y →
      S.generic π c q F x y = Ψ x * (Ψ y)⁻¹) {x : E} (hx : x ∈ ball p r) :
    ∃ L, ∀ᶠ ε in 𝓝[>] (0 : ℝ), S.gaugeAt X₀ c F ε x * Ψ (x + S.germ ε) = L := by
  classical
  -- a convex set off the old link, containing the translates, on one side of the plane
  obtain ⟨W, hW, hW₀, b, hb, hWside, hev⟩ : ∃ W, Convex ℝ W ∧ W ⊆ X₀ᶜ ∧ ∃ b : E, b ∈ W ∧
      ((∀ w ∈ W, S.height w ≠ 0 → ∀ w' ∈ W, S.height w' ≠ 0 → x ∈ X₀ →
          S.height w * S.height w' > 0) ∧
        (x ∉ X₀ → b = x) ∧ (x ∈ X₀ → b = F.base x)) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), x + S.germ ε ∈ W := by
    have hto : Tendsto (fun ε => x + S.germ ε) (𝓝[>] 0) (𝓝 x) := by
      simpa using S.germ_tendsto.const_add x
    by_cases hx₀ : x ∈ X₀
    · obtain ⟨s, hs, hsB, hb, hbn⟩ := hF.base_spec x ⟨hx₀, hB hx⟩
      refine ⟨_, (convex_ball x s).inter (convex_neg S.height), D.lower_compl₀ hsB, F.base x,
        ⟨hb, hbn⟩, ⟨fun w hw _ w' hw' _ _ => mul_pos_of_neg_of_neg hw.2 hw'.2,
          fun h => absurd hx₀ h, fun _ => rfl⟩, ?_⟩
      filter_upwards [hto.eventually_mem (ball_mem_nhds x hs), S.eventually_height x] with ε h₁ h₂
      exact ⟨h₁, h₂.1 (D.sdiff_subset ⟨hx₀, hB hx⟩).1.1.le⟩
    · obtain ⟨s, hs, hsB⟩ := Metric.isOpen_iff.1 D.isClosed₀.isOpen_compl x hx₀
      exact ⟨_, convex_ball x s, hsB, x, mem_ball_self hs,
        ⟨fun _ _ _ _ _ _ h => absurd h hx₀, fun _ => rfl, fun h => absurd h hx₀⟩,
        hto.eventually_mem (ball_mem_nhds x hs)⟩
  have hgood : ∀ᶠ ε in 𝓝[>] (0 : ℝ), x + S.germ ε ∈ W ∧ x + S.germ ε ∈ ball p r ∧
      (S.height x ≤ 0 → S.height (x + S.germ ε) < 0) ∧
      (0 < S.height x → 0 < S.height (x + S.germ ε)) := by
    have hto : Tendsto (fun ε => x + S.germ ε) (𝓝[>] 0) (𝓝 x) := by
      simpa using S.germ_tendsto.const_add x
    exact hev.and ((hto.eventually_mem (isOpen_ball.mem_nhds hx)).and (S.eventually_height x))
  obtain ⟨δ, hδW, hδB, hδn, hδp⟩ := hgood.exists
  refine ⟨S.gaugeAt X₀ c F δ x * Ψ (x + S.germ δ), ?_⟩
  filter_upwards [hgood] with ε hε
  obtain ⟨hεW, hεB, hεn, hεp⟩ := hε
  have hnot : ¬ S.height (x + S.germ δ) * S.height (x + S.germ ε) < 0 := by
    rcases le_or_gt (S.height x) 0 with h | h
    exacts [(mul_pos_of_neg_of_neg (hδn h) (hεn h)).not_gt, (mul_pos (hδp h) (hεp h)).not_gt]
  have hne : ∀ {t : ℝ}, (S.height x ≤ 0 → S.height (x + S.germ t) < 0) →
      (0 < S.height x → 0 < S.height (x + S.germ t)) → S.height (x + S.germ t) ≠ 0 := fun hn hp => by
    rcases le_or_gt (S.height x) 0 with h | h
    exacts [(hn h).ne, (hp h).ne']
  have hst := hΨ _ hδB _ hεB ⟨hne hδn hδp, hne hεn hεp, fun h => absurd h hnot⟩
  rw [generic_of_not_lt hnot] at hst
  have hg : S.gaugeAt X₀ c F ε x = S.gaugeAt X₀ c F δ x * c (x + S.germ δ) (x + S.germ ε) := by
    rw [gaugeAt, gaugeAt]
    split_ifs with h
    · rw [← hWside.2.2 h, mul_assoc, D.flat.mul_eq hW hW₀ hb hδW hεW]
    · have := hWside.2.1 h
      subst this
      rw [D.flat.mul_eq hW hW₀ hb hδW hεW]
  rw [hg, hst]
  group

/-- On a small ball the transported connection is the boundary of a function. -/
theorem exists_local_value (hF : S.IsFrame π X₀ X₁ c q F) {p : E} (hp : p ∉ X₁) :
    ∃ r > 0, ball p r ⊆ X₁ᶜ ∧ ∃ Φ : E → G, ∀ x ∈ ball p r, ∀ y ∈ ball p r,
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), S.transportAt π X₀ c q F ε x y = Φ x * (Φ y)⁻¹ := by
  obtain ⟨r, hr, hB, Ψ, hΨ⟩ := D.exists_potential hF hp
  choose L hL using fun x : ball p r => D.exists_gauge_limit hF hB hΨ x.2
  classical
  refine ⟨r, hr, hB, fun x => if h : x ∈ ball p r then L ⟨x, h⟩ else 1, fun x hx y hy => ?_⟩
  have hto : ∀ z ∈ ball p r, ∀ᶠ ε in 𝓝[>] (0 : ℝ), z + S.germ ε ∈ ball p r := fun z hz =>
    (show Tendsto (fun ε => z + S.germ ε) (𝓝[>] 0) (𝓝 z) by
      simpa using S.germ_tendsto.const_add z).eventually_mem (isOpen_ball.mem_nhds hz)
  filter_upwards [hL ⟨x, hx⟩, hL ⟨y, hy⟩, hto x hx, hto y hy, S.eventually_good x y]
    with ε h₁ h₂ h₃ h₄ h₅
  rw [dif_pos hx, dif_pos hy, ← h₁, ← h₂, transportAt, hΨ _ h₃ _ h₄ h₅]
  group

/-- The translated values converge along every segment off the new link. -/
theorem exists_limit (hF : S.IsFrame π X₀ X₁ c q F) {x y : E} (h : segment ℝ x y ⊆ X₁ᶜ) :
    ∃ L, ∀ᶠ ε in 𝓝[>] (0 : ℝ), S.transportAt π X₀ c q F ε x y = L := by
  refine segment_induction
    (P := fun x y => ∃ L, ∀ᶠ ε in 𝓝[>] (0 : ℝ), S.transportAt π X₀ c q F ε x y = L) ?_ ?_ h
  · rintro x y hU ⟨L₁, h₁⟩ ⟨L₂, h₂⟩
    refine ⟨L₁ * L₂, ?_⟩
    filter_upwards [h₁, h₂, S.eventually_segment_subset D.isClosed₁.isOpen_compl hU,
      S.eventually_good x (midpoint ℝ x y), S.eventually_good (midpoint ℝ x y) y,
      S.eventually_good x y] with ε e₁ e₂ ⟨W', _, _, _, _, _, _, hseg⟩ g₁ g₂ g₃
    have hm : midpoint ℝ x y + S.germ ε ∈ segment ℝ (x + S.germ ε) (y + S.germ ε) := by
      rw [add_comm (midpoint ℝ x y), add_comm x (S.germ ε), add_comm y (S.germ ε),
        mem_segment_translate]
      exact midpoint_mem_segment x y
    rw [← e₁, ← e₂, transportAt, transportAt, transportAt, ← D.generic_mul hF g₁ g₂ g₃ hm hseg]
    group
  · intro p hp
    obtain ⟨r, hr, -, Φ, hΦ⟩ := D.exists_local_value hF hp
    exact ⟨r, hr, fun x hx y hy _ => ⟨_, hΦ x hx y hy⟩⟩

/-- The transported connection is flat off the new link. -/
theorem isFlatOn_transport (hF : S.IsFrame π X₀ X₁ c q F) :
    IsFlatOn X₁ᶜ (S.transport π X₀ c q F) := by
  refine IsFlatOn.of_local (fun x y hU => ?_) fun p hp => ?_
  · have hm := midpoint_mem_segment (𝕜 := ℝ) x y
    obtain ⟨L₁, h₁⟩ := D.exists_limit hF (x := x) (y := midpoint ℝ x y)
      (((convex_segment x y).segment_subset (left_mem_segment ℝ x y) hm).trans hU)
    obtain ⟨L₂, h₂⟩ := D.exists_limit hF (x := midpoint ℝ x y) (y := y)
      (((convex_segment x y).segment_subset hm (right_mem_segment ℝ x y)).trans hU)
    rw [transport_eq h₁, transport_eq h₂]
    refine (transport_eq ?_).symm
    filter_upwards [h₁, h₂, S.eventually_segment_subset D.isClosed₁.isOpen_compl hU,
      S.eventually_good x (midpoint ℝ x y), S.eventually_good (midpoint ℝ x y) y,
      S.eventually_good x y] with ε e₁ e₂ ⟨W', _, _, _, _, _, _, hseg⟩ g₁ g₂ g₃
    have hm' : midpoint ℝ x y + S.germ ε ∈ segment ℝ (x + S.germ ε) (y + S.germ ε) := by
      rw [add_comm (midpoint ℝ x y), add_comm x (S.germ ε), add_comm y (S.germ ε),
        mem_segment_translate]
      exact hm
    rw [← e₁, ← e₂, transportAt, transportAt, transportAt, ← D.generic_mul hF g₁ g₂ g₃ hm' hseg]
    group
  · obtain ⟨r, hr, -, Φ, hΦ⟩ := D.exists_local_value hF hp
    refine ⟨r, hr, fun x y z h => ?_⟩
    have h' := fun {w} (hw : w ∈ ({x, y, z} : Set E)) => (h (subset_convexHull ℝ _ hw)).1
    rw [transport_eq (hΦ x (h' (by simp)) y (h' (by simp))),
      transport_eq (hΦ y (h' (by simp)) z (h' (by simp))),
      transport_eq (hΦ x (h' (by simp)) z (h' (by simp)))]
    group

/-- The change of gauge to the translate lies over the quotient connection. -/
theorem eventually_map_gaugeAt (hF : S.IsFrame π X₀ X₁ c q F) {x : E} (hx : x ∉ X₁) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), π (S.gaugeAt X₀ c F ε x) = q x (x + S.germ ε) := by
  classical
  have hto : Tendsto (fun ε => x + S.germ ε) (𝓝[>] 0) (𝓝 x) := by
    simpa using S.germ_tendsto.const_add x
  by_cases hx₀ : x ∈ X₀
  · obtain ⟨s, hs, hsB, hb, hbn⟩ := hF.base_spec x ⟨hx₀, hx⟩
    filter_upwards [hto.eventually_mem (ball_mem_nhds x hs), S.eventually_height x] with ε h₁ h₂
    have hseg : segment ℝ (F.base x) (x + S.germ ε) ⊆ X₀ᶜ :=
      (((convex_ball x s).inter (convex_neg S.height)).segment_subset ⟨hb, hbn⟩
        ⟨h₁, h₂.1 (D.sdiff_subset ⟨hx₀, hx⟩).1.1.le⟩).trans (D.lower_compl₀ hsB)
    rw [gaugeAt, if_pos hx₀, map_mul, hF.lift_spec x ⟨hx₀, hx⟩, D.compat _ _ hseg,
      D.quot_convex (convex_ball x s) hsB (mem_ball_self hs) hb h₁]
  · obtain ⟨s, hs, hsB⟩ := Metric.isOpen_iff.1 D.isClosed₀.isOpen_compl x hx₀
    filter_upwards [hto.eventually_mem (ball_mem_nhds x hs)] with ε h₁
    rw [gaugeAt, if_neg hx₀,
      D.compat _ _ (((convex_ball x s).segment_subset (mem_ball_self hs) h₁).trans hsB)]

/-- The transported connection lifts the quotient connection. -/
theorem map_transport (hF : S.IsFrame π X₀ X₁ c q F) {x y : E} (h : segment ℝ x y ⊆ X₁ᶜ) :
    π (S.transport π X₀ c q F x y) = q x y := by
  obtain ⟨L, hL⟩ := D.exists_limit hF h
  rw [transport_eq hL]
  obtain ⟨ε, h₀, h₁, h₂, h₃, W, hW, hW₁, hxW, hyW, hxW', hyW', hseg⟩ := (hL.and
    ((D.eventually_map_gaugeAt hF (h (left_mem_segment ℝ x y))).and
      ((D.eventually_map_gaugeAt hF (h (right_mem_segment ℝ x y))).and
        ((S.eventually_good x y).and
          (S.eventually_segment_subset D.isClosed₁.isOpen_compl h))))).exists
  rw [← h₀, transportAt, map_mul, map_mul, map_inv, h₁, h₂, D.map_generic hF h₃ hseg,
    D.quot_convex hW hW₁ hxW hxW' hyW', ← D.quot_convex hW hW₁ hxW hyW hyW']
  group

/-- Away from both links and the tile the connection is unchanged. -/
theorem transport_eq_of_disjoint {x y : E} (h₀ : segment ℝ x y ⊆ X₀ᶜ)
    (ht : segment ℝ x y ⊆ S.tileᶜ) : S.transport π X₀ c q F x y = c x y := by
  classical
  refine transport_eq ?_
  filter_upwards [S.eventually_segment_subset D.isClosed₀.isOpen_compl h₀,
    S.eventually_segment_subset S.isClosed_tile.isOpen_compl ht, S.eventually_good x y]
    with ε ⟨W, hW, hW₀, hxW, hyW, hxW', hyW', _⟩ ⟨_, _, _, _, _, _, _, hseg⟩ hg
  have hgen : S.generic π c q F (x + S.germ ε) (y + S.germ ε) =
      c (x + S.germ ε) (y + S.germ ε) := by
    by_cases h : S.height (x + S.germ ε) * S.height (y + S.germ ε) < 0
    · refine generic_of_notMem fun hi => hseg (S.crossing_mem_segment h)
        (S.mem_tile_of_mem_inner (S.height_crossing fun e => ?_) hi)
      rw [e] at h
      exact (mul_self_nonneg _).not_gt h
    · exact generic_of_not_lt h
  rw [transportAt, hgen, gaugeAt, gaugeAt, if_neg (h₀ (left_mem_segment ℝ x y)),
    if_neg (h₀ (right_mem_segment ℝ x y)), D.flat.mul_eq hW hW₀ hxW hxW' hyW',
    ← D.flat.mul_eq hW hW₀ hxW hyW hyW']
  group

end Data

end Sweep

end LinkHomotopy

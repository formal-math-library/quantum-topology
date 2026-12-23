/-
The boundary of the panels of a gluing, divided into sides that are glued in pairs.
-/
import Canon.Lemmas.Links2.Proofs.HalfTranslation.Natural
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The sides of glued panels

In a gluing of panels it is only known near every boundary point to what the boundary is glued.  The
corners of the panels, the points glued to them and the singular points are finitely many.  They
break the boundary into finitely many sides, and every side is glued to one side, which may be
itself, by a half turn or a translation.

The points of the boundary are named as in `Surface.PanelShape.Spot`, by a dart and a distance from
its corner.

## Main definitions

* `Published2.Links.PanelGluing.breaks`: the points that break the boundary.
* `Published2.Links.PanelGluing.IsSide`: the sides.

## Main results

* `Published2.Links.PanelGluing.IsSide.exists_pair`: the sides are glued in pairs.
* `Published2.Links.PanelGluing.IsSide.dir_sq_eq`: sides that are glued to each other are parallel.
-/

open Filter Set Topology
open Surface (Panels PanelShape)
open Published2.Links.HalfTranslation

namespace Published2.Links.PanelGluing

variable {D : Type}

section Shape

variable (S : PanelShape D)

/-- The place of a boundary point, seen from the points before it: the corner of a dart is also the
end of the boundary of the reversed dart. -/
noncomputable def backPlace (v : S.Spot) : D × ℝ :=
  if v.1.2 = 0 then (S.τ v.1.1, S.wid v.1.1 + S.len v.1.1) else v.1

/-- Different boundary points have different places in the panels. -/
theorem spotPoint_injective : Function.Injective S.spotPoint := fun _ _ h =>
  S.spot_ext (congrArg (fun p => p.1.1) h) (congrArg (fun p => p.1.2) h)

/-- A boundary point has no name as a turned boundary point. -/
theorem turn_spotPoint_ne (u v : S.Spot) : S.turn (S.spotPoint u) ≠ S.spotPoint v := fun h =>
  S.turnFun_edge_ne u v (congrArg Subtype.val h)

/-- The forward ray at a boundary point runs along the boundary. -/
theorem eventually_spotPoint_eq_ray (u : S.Spot) : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ w : S.Spot,
    w.1 = (u.1.1, u.1.2 + t) → (S.spotPoint w).1 = S.ray u (S.dir u) t := by
  obtain ⟨⟨d, s⟩, h0, h1⟩ := u
  have key : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ (s < S.wid d → s + t ≤ S.wid d) := by
    refine eventually_mem_nhdsWithin.and (eventually_imp_distrib_left.2 fun h => ?_)
    filter_upwards [nhdsWithin_le_nhds (Iic_mem_nhds (sub_pos.2 h))] with t ht
    linarith [mem_Iic.1 ht]
  filter_upwards [key] with t ⟨ht, hs⟩
  rintro ⟨⟨d', s'⟩, h0', h1'⟩ h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  refine Prod.ext rfl ?_
  simp only [PanelShape.spotPoint, PanelShape.ray, PanelShape.edge, PanelShape.dir]
  rcases lt_or_ge s (S.wid d') with h | h
  · rw [if_pos (hs h), if_pos h.le, if_pos h]
    apply Complex.ext <;> simp
    ring
  · rw [if_neg (by linarith), if_neg h.not_gt]
    split_ifs with h'
    · obtain rfl := le_antisymm h' h
      apply Complex.ext <;> simp
    · apply Complex.ext <;> simp
      ring

/-- The backward ray at a boundary point runs along the boundary in the other direction. -/
theorem eventually_exists_spot (v : S.Spot) : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ w : S.Spot,
    w.1 = ((backPlace S v).1, (backPlace S v).2 - t) ∧
      (S.ray v (S.backDir v) t = (S.spotPoint w).1 ∨
        S.ray v (S.backDir v) t = S.turnFun (S.spotPoint w).1) := by
  obtain ⟨⟨e, r⟩, h0, h1⟩ := v
  have hl := S.len_pos e
  have hw := S.wid_pos e
  simp only at h0 h1
  rcases h0.eq_or_lt with rfl | h0
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hl)] with t ht ht'
    rw [mem_Ioi] at ht
    rw [mem_Iio] at ht'
    refine ⟨⟨(S.τ e, S.wid e + S.len e - t), ?_, ?_⟩, by simp [backPlace], .inr ?_⟩
    · simp only
      linarith
    · simp only [S.wid_τ, S.len_τ]
      linarith
    · simp only [PanelShape.spotPoint, PanelShape.ray, PanelShape.turnFun, PanelShape.dart,
        PanelShape.edge, PanelShape.backDir, PanelShape.dir, PanelShape.quarters, S.τ_τ,
        PanelShape.corner, S.wid_τ, S.len_τ]
      refine Prod.ext rfl ?_
      rw [if_neg (by linarith : ¬ S.wid e + S.len e - t ≤ S.wid e)]
      apply Complex.ext <;> simp [hw, hw.le]
      ring
  · rcases le_or_gt r (S.wid e) with h | h
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds h0)] with t ht ht'
      rw [mem_Ioi] at ht
      rw [mem_Iio] at ht'
      refine ⟨⟨(e, r - t), ?_, ?_⟩, by simp [backPlace, h0.ne'], .inl ?_⟩
      · simp only
        linarith
      · simp only
        linarith
      · simp only [PanelShape.spotPoint, PanelShape.ray, PanelShape.dart, PanelShape.edge,
          PanelShape.backDir, PanelShape.dir, PanelShape.quarters]
        refine Prod.ext rfl ?_
        rw [if_pos (by linarith : r - t ≤ S.wid e), if_pos h]
        rcases h.lt_or_eq with h' | rfl
        · apply Complex.ext <;> simp [h', h0.ne', h'.ne]
          ring
        · apply Complex.ext <;> simp
          ring
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.2 h))]
        with t ht ht'
      rw [mem_Ioi] at ht
      rw [mem_Iio] at ht'
      refine ⟨⟨(e, r - t), ?_, ?_⟩, by simp [backPlace, h0.ne'], .inl ?_⟩
      · simp only
        linarith
      · simp only
        linarith
      · simp only [PanelShape.spotPoint, PanelShape.ray, PanelShape.dart, PanelShape.edge,
          PanelShape.backDir, PanelShape.dir, PanelShape.quarters]
        refine Prod.ext rfl ?_
        rw [if_neg (by linarith : ¬ r - t ≤ S.wid e), if_neg h.not_ge, if_neg h.not_gt]
        apply Complex.ext <;> simp [h0.ne', h.ne']
        ring

end Shape

variable [TopologicalSpace D] (P : Panels D)

/-- The points that **break** the boundary: the corners of the panels, the boundary points glued to
them, and those around which the coordinates of the panels do not fit together. -/
def breaks : Set P.Spot :=
  {u | ¬ P.IsNatural (P.pt (P.spotPoint u)) ∨
    ∃ v, P.quarters v = 1 ∧ P.pt (P.spotPoint v) = P.pt (P.spotPoint u)}

variable [Finite D] [DiscreteTopology D]

/-- There are finitely many breaks. -/
theorem finite_breaks : (breaks P).Finite := by
  have hc : {v : P.Spot | P.quarters v = 1}.Finite := by
    refine Finite.of_finite_image (f := Subtype.val) ((finite_range fun x : D × Bool =>
      (x.1, if x.2 then 0 else P.wid x.1)).subset ?_) Subtype.val_injective.injOn
    rintro _ ⟨⟨⟨d, s⟩, hs⟩, h, rfl⟩
    have h' : s = 0 ∨ s = P.wid d := by
      simpa [PanelShape.quarters, or_iff_not_imp_left] using h
    rcases h' with rfl | rfl
    exacts [⟨(d, true), rfl⟩, ⟨(d, false), rfl⟩]
  have h := P.finite_not_isNatural.union (hc.image fun v => P.pt (P.spotPoint v))
  refine (h.biUnion fun x _ => P.finite_spotsAt x).subset fun u hu => ?_
  exact mem_iUnion₂.2 ⟨P.pt (P.spotPoint u), hu, rfl⟩

/-- Breaks are glued to breaks. -/
theorem succ_mem_breaks {u : P.Spot} : P.succ u ∈ breaks P ↔ u ∈ breaks P := by
  rw [breaks, mem_ofPred_eq, mem_ofPred_eq, P.pt_spotPoint_succ]

/-- Apart from the breaks the boundary points are glued in pairs. -/
theorem period_of_notMem_breaks {u : P.Spot} (h : u ∉ breaks P) : P.period u = 2 := by
  obtain ⟨h1, h2⟩ := not_or.1 h
  have h3 := P.two_mul_prongs u
  rw [← (hasProngs_iff P u 2).1 ((isNatural_iff_hasProngs P _).1 (not_not.1 h1)),
    Panels.turns, Finset.sum_congr rfl fun i _ => (?_ : _ = 2)] at h3
  · simp at h3
    omega
  · have h4 := P.quarters_pos (P.seq u (i + 1))
    have h5 := P.quarters_le (P.seq u (i + 1))
    have h6 : P.quarters (P.seq u (i + 1)) ≠ 1 := fun h => h2 ⟨_, h, P.pt_seq u _⟩
    omega

/-- Apart from the breaks no boundary point is glued to itself. -/
theorem succ_ne_of_notMem_breaks {u : P.Spot} (h : u ∉ breaks P) : P.succ u ≠ u := fun h' => by
  have h1 := period_of_notMem_breaks P h
  rw [Panels.period, Function.minimalPeriod_eq_one_iff_isFixedPt.2 h'] at h1
  omega

/-- Apart from the breaks the two boundary points of a pair are glued to each other. -/
theorem succ_succ_of_notMem_breaks {u : P.Spot} (h : u ∉ breaks P) : P.succ (P.succ u) = u := by
  have h1 := P.seq_period u
  rwa [period_of_notMem_breaks P h] at h1

variable {P}

/-- The stretch of the boundary that begins at `u` is glued to one that ends here. -/
noncomputable def gluedPlace (u : P.Spot) : D × ℝ :=
  backPlace P.toPanelShape (P.succ u)

/-- The boundary points shortly after `u` are glued to those shortly before `gluedPlace u`. -/
theorem eventually_succ_eq (u : P.Spot) : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ w : P.Spot,
    w.1 = (u.1.1, u.1.2 + t) → w ∉ breaks P ∧
      (P.succ w).1 = ((gluedPlace u).1, (gluedPlace u).2 - t) := by
  have hbr : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ w : P.Spot, w.1 = (u.1.1, u.1.2 + t) → w ∉ breaks P := by
    have h : ((fun w : P.Spot => w.1.2 - u.1.2) '' breaks P).Finite := (finite_breaks P).image _
    filter_upwards [(nhdsGT_le_nhdsNE 0).trans (nhdsNE_le_cofinite 0) h.eventually_cofinite_notMem]
      with t ht w hw hwb
    exact ht ⟨w, hwb, by simp [hw]⟩
  filter_upwards [P.glues_succ u, hbr, eventually_spotPoint_eq_ray P.toPanelShape u,
    eventually_exists_spot P.toPanelShape (P.succ u)]
    with t ⟨p, q, hp, hq, hpq, hall⟩ hbr hray ⟨v, hv, hvq⟩ w hw
  refine ⟨hbr w hw, (congrArg Subtype.val ?_ : (P.succ w).1 = v.1).trans hv⟩
  obtain rfl : P.spotPoint w = p := Subtype.ext ((hray w hw).trans hp.symm)
  have hq : q = P.spotPoint v ∨ q = P.turn (P.spotPoint v) :=
    hvq.imp (fun h => Subtype.ext (hq.trans h)) fun h => Subtype.ext (hq.trans h)
  rcases hall _ (P.glues_succ w).rel with h | h | h | h
  · exact absurd (spotPoint_injective _ h) (succ_ne_of_notMem_breaks P (hbr w hw))
  · exact absurd h.symm (turn_spotPoint_ne _ _ _)
  · rcases hq with rfl | rfl
    exacts [spotPoint_injective _ h, absurd h.symm (turn_spotPoint_ne _ _ _)]
  · rcases hq with rfl | rfl
    · exact absurd h.symm (turn_spotPoint_ne _ _ _)
    · exact spotPoint_injective _ (h.trans (P.turn_turn _))

omit [Finite D] [DiscreteTopology D] in
/-- Apart from the breaks the place of a boundary point has one name. -/
theorem backPlace_of_notMem_breaks {v : P.Spot} (h : v ∉ breaks P) :
    backPlace P.toPanelShape v = v.1 :=
  if_neg fun h0 => h (.inr ⟨v, by simp [PanelShape.quarters, h0], rfl⟩)

/-- A **side** is a stretch of the boundary between two successive breaks.  It leads from the break
`u` to the point at the distance `b` from the corner of the same dart. -/
structure IsSide (u : P.Spot) (b : ℝ) : Prop where
  /-- It starts at a break. -/
  start_mem : u ∈ breaks P
  /-- It leads forward. -/
  lt : u.1.2 < b
  /-- It does not leave the part of the boundary that belongs to the dart. -/
  le : b ≤ P.wid u.1.1 + P.len u.1.1
  /-- There are no breaks between its ends. -/
  notMem : ∀ w : P.Spot, w.1.1 = u.1.1 → w.1.2 ∈ Ioo u.1.2 b → w ∉ breaks P
  /-- It ends at a break, or at the end of the part of the dart. -/
  stop_mem : ∀ w : P.Spot, w.1 = (u.1.1, b) → w ∈ breaks P

/-- A side is glued to a stretch of the boundary that is run through backwards. -/
theorem IsSide.gluedPlace_eq {u : P.Spot} {b : ℝ} (h : IsSide u b) {w : P.Spot}
    (hw : w.1.1 = u.1.1) (hw' : w.1.2 ∈ Ico u.1.2 b) :
    gluedPlace w = ((gluedPlace u).1, (gluedPlace u).2 - (w.1.2 - u.1.2)) := by
  let spot (x : Ico u.1.2 b) : P.Spot := ⟨(u.1.1, x), u.2.1.trans x.2.1, x.2.2.trans_le h.le⟩
  let f (x : Ico u.1.2 b) : D × ℝ := ((gluedPlace (spot x)).1, (gluedPlace (spot x)).2 + x)
  have hf : IsLocallyConstant f := by
    refine (IsLocallyConstant.iff_eventually_eq f).2 fun x => ?_
    have hright : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ y : Ico u.1.2 b, (y : ℝ) = x + t → f y = f x := by
      filter_upwards [eventually_succ_eq (spot x)] with t ht y hy
      obtain ⟨h1, h2⟩ := ht (spot y) (Prod.ext rfl hy)
      have h3 : gluedPlace (spot y) = _ :=
        (backPlace_of_notMem_breaks ((succ_mem_breaks P).not.2 h1)).trans h2
      simp only [f, h3, hy]
      ring_nf
    have hleft : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ y : Ico u.1.2 b, (y : ℝ) = x - t → f y = f x := by
      rcases x.2.1.eq_or_lt with hx | hx
      · filter_upwards [self_mem_nhdsWithin] with t ht y hy
        linarith [y.2.1, mem_Ioi.1 ht]
      have h1 : spot x ∉ breaks P := h.notMem _ rfl ⟨hx, x.2.2⟩
      have h2 : P.succ (spot x) ∉ breaks P := (succ_mem_breaks P).not.2 h1
      filter_upwards [eventually_succ_eq (P.succ (spot x)), self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.2 (P.succ (spot x)).2.2))] with t ht ht0 htl y hy
      let v : P.Spot := ⟨((P.succ (spot x)).1.1, (P.succ (spot x)).1.2 + t),
        add_nonneg (P.succ (spot x)).2.1 (mem_Ioi.1 ht0).le, lt_sub_iff_add_lt'.1 htl⟩
      obtain ⟨h3, h4⟩ := ht v rfl
      rw [gluedPlace, succ_succ_of_notMem_breaks P h1, backPlace_of_notMem_breaks h1] at h4
      have h5 : P.succ v = spot y := Subtype.ext (h4.trans (Prod.ext rfl hy.symm))
      have h6 : gluedPlace (spot y) = v.1 := by
        rw [gluedPlace, ← h5, succ_succ_of_notMem_breaks P h3, backPlace_of_notMem_breaks h3]
      have h7 : gluedPlace (spot x) = (P.succ (spot x)).1 := backPlace_of_notMem_breaks h2
      simp only [f, h6, h7, hy, v]
      ring_nf
    obtain ⟨ε, hε, hr⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hleft.and hright)
    filter_upwards [Metric.ball_mem_nhds x (mem_Ioi.1 hε)] with y hy
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt] at hy
    rcases lt_trichotomy (y : ℝ) x with hxy | hxy | hxy
    · exact (hr (a := x - y) ⟨by linarith, by linarith⟩).1 y (by ring)
    · rw [Subtype.ext hxy]
    · exact (hr (a := y - x) ⟨by linarith, by linarith⟩).2 y (by ring)
  have := Subtype.preconnectedSpace (isPreconnected_Ico (a := u.1.2) (b := b))
  have h1 := hf.apply_eq_of_preconnectedSpace ⟨w.1.2, hw'⟩ ⟨u.1.2, le_rfl, h.lt⟩
  have h2 : spot ⟨w.1.2, hw'⟩ = w := Subtype.ext (Prod.ext hw.symm rfl)
  obtain ⟨h3, h4⟩ := Prod.mk.inj h1
  simp only [h2] at h3 h4
  exact Prod.ext h3 (by linarith)

/-- **The sides are glued in pairs.** Every side is glued to a side of the same length, which is run
through backwards, and this one is glued to the first. -/
theorem IsSide.exists_pair {u : P.Spot} {b : ℝ} (h : IsSide u b) : ∃ (v : P.Spot) (c : ℝ),
    IsSide v c ∧ gluedPlace u = (v.1.1, c) ∧ gluedPlace v = (u.1.1, b) ∧ c - v.1.2 = b - u.1.2 := by
  have hle : (gluedPlace u).2 ≤ P.wid (gluedPlace u).1 + P.len (gluedPlace u).1 := by
    rw [gluedPlace, backPlace]
    split_ifs
    · simp [P.wid_τ, P.len_τ]
    · exact (P.succ u).2.2.le
  -- the points of the side and what they are glued to
  have hin (t : ℝ) (ht : t ∈ Ioo u.1.2 b) : ∃ w : P.Spot, w.1 = (u.1.1, t) ∧ w ∉ breaks P ∧
      (P.succ w).1 = ((gluedPlace u).1, (gluedPlace u).2 - (t - u.1.2)) := by
    refine ⟨⟨(u.1.1, t), u.2.1.trans ht.1.le, ht.2.trans_le h.le⟩, rfl, ?_⟩
    have h1 := h.notMem ⟨(u.1.1, t), u.2.1.trans ht.1.le, ht.2.trans_le h.le⟩ rfl ht
    refine ⟨h1, (backPlace_of_notMem_breaks ((succ_mem_breaks P).not.2 h1)).symm.trans ?_⟩
    exact h.gluedPlace_eq rfl ⟨ht.1.le, ht.2⟩
  have h0 : 0 ≤ (gluedPlace u).2 - (b - u.1.2) := by
    by_contra! hneg
    obtain ⟨t, ht, htb⟩ := exists_between (max_lt h.lt
      (by linarith : u.1.2 + (gluedPlace u).2 < b))
    obtain ⟨w, -, -, hw⟩ := hin t ⟨(le_max_left _ _).trans_lt ht, htb⟩
    have h1 := (P.succ w).2.1
    rw [hw] at h1
    linarith [(le_max_right _ _).trans_lt ht]
  let v : P.Spot := ⟨((gluedPlace u).1, (gluedPlace u).2 - (b - u.1.2)), h0, by
    linarith [h.lt]⟩
  have hv : gluedPlace v = (u.1.1, b) := by
    have hlt : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < b - u.1.2 :=
      nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.2 h.lt))
    obtain ⟨t, ht, ht0, htb⟩ :=
      ((eventually_succ_eq v).and (eventually_mem_nhdsWithin.and hlt)).exists
    rw [mem_Ioi] at ht0
    obtain ⟨w, hw, hwb, hw'⟩ := hin (b - t) ⟨by linarith, by linarith⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hw.symm.trans ((congrArg Subtype.val
      (succ_succ_of_notMem_breaks P hwb)).symm.trans
        (ht (P.succ w) (hw'.trans (Prod.ext rfl (by simp only [v]; ring)))).2))
    exact Prod.ext h1.symm (by linarith)
  refine ⟨v, (gluedPlace u).2, ⟨?_, ?_, hle, ?_, ?_⟩, rfl, hv, by simp [v]⟩
  · by_contra hvb
    have h1 := (succ_mem_breaks P).not.2 hvb
    exact h1 (h.stop_mem _ ((backPlace_of_notMem_breaks h1).symm.trans hv))
  · simp only [v]
    linarith [h.lt]
  · intro w hw hw'
    obtain ⟨w', -, h1, h2⟩ := hin (u.1.2 + ((gluedPlace u).2 - w.1.2))
      ⟨by linarith [hw'.2], by linarith [show _ < w.1.2 from hw'.1]⟩
    obtain rfl : P.succ w' = w := Subtype.ext (h2.trans (Prod.ext hw.symm (by ring)))
    exact (succ_mem_breaks P).not.2 h1
  · intro w hw
    by_cases h1 : (P.succ u).1.2 = 0
    · have h2 := w.2.2
      rw [hw] at h2
      simp only [v, gluedPlace, backPlace, if_pos h1, P.wid_τ, P.len_τ, lt_irrefl] at h2
    · obtain rfl : w = P.succ u := Subtype.ext (hw.trans (if_neg h1))
      exact (succ_mem_breaks P).2 h.start_mem

omit [Finite D] [DiscreteTopology D] in
/-- No two sides end at the same place. -/
theorem IsSide.eq {u v : P.Spot} {b : ℝ} (hu : IsSide u b) (hv : IsSide v b)
    (h : u.1.1 = v.1.1) : u = v := by
  rcases lt_trichotomy u.1.2 v.1.2 with h' | h' | h'
  · exact absurd hv.start_mem (hu.notMem v h.symm ⟨h', hv.lt⟩)
  · exact Subtype.ext (Prod.ext h h')
  · exact absurd hu.start_mem (hv.notMem u h ⟨h', hu.lt⟩)

omit [Finite D] [DiscreteTopology D] in
/-- No two sides start at the same break. -/
theorem IsSide.stop_eq {u : P.Spot} {b c : ℝ} (hb : IsSide u b) (hc : IsSide u c) : b = c := by
  have key {b c : ℝ} (hb : IsSide u b) (hc : IsSide u c) : b ≤ c := by
    by_contra! h
    let w : P.Spot := ⟨(u.1.1, c), u.2.1.trans hc.lt.le, h.trans_le hb.le⟩
    exact hb.notMem w rfl ⟨hc.lt, h⟩ (hc.stop_mem w rfl)
  exact (key hb hc).antisymm (key hc hb)

omit [Finite D] [DiscreteTopology D] in
/-- A side does not run around a corner of its rectangle. -/
theorem IsSide.le_wid_iff {u : P.Spot} {b : ℝ} (h : IsSide u b) :
    b ≤ P.wid u.1.1 ↔ u.1.2 < P.wid u.1.1 := by
  refine ⟨h.lt.trans_le, fun h1 => ?_⟩
  by_contra! h2
  have hl := P.len_pos u.1.1
  refine h.notMem ⟨(u.1.1, P.wid u.1.1), (P.wid_pos _).le, by simpa using hl⟩ rfl ⟨h1, h2⟩ (.inr
    ⟨_, ?_, rfl⟩)
  simp [PanelShape.quarters]

omit [Finite D] [DiscreteTopology D] in
/-- Sides that are glued to each other are parallel. -/
theorem IsSide.dir_sq_eq {u v : P.Spot} {c : ℝ} (hv : IsSide v c)
    (h : gluedPlace u = (v.1.1, c)) : P.dir u ^ 2 = P.dir v ^ 2 := by
  rw [P.parallel u (P.succ u) (P.glues_succ u)]
  rw [gluedPlace, backPlace] at h
  split_ifs at h with h0
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have h3 : ¬ v.1.2 < P.wid v.1.1 := by
      rw [← hv.le_wid_iff, ← h1, ← h2, P.wid_τ]
      simpa using P.len_pos _
    simp [PanelShape.backDir, PanelShape.dir, PanelShape.quarters, h0, h3, P.wid_pos]
  · have h1 := hv.le_wid_iff
    rw [h] at h0
    simp only at h0
    simp only [PanelShape.backDir, PanelShape.dir, PanelShape.quarters, h, ← h1, h0, false_or]
    rcases lt_trichotomy c (P.wid v.1.1) with h2 | h2 | h2
    · simp [h2, h2.le, h2.ne]
    · simp [h2]
    · simp [h2.not_gt, h2.not_ge, h2.ne']

end Published2.Links.PanelGluing

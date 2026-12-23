/-
The visible parts of the cores of a straight family of bands are finitely many arcs.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.Arcs

/-!
# The system of arcs of a cut

The visible parts of the cores of a straight family of bands are finitely many arcs and closed
curves.

## Main definitions

* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsArc`: a smooth curve with a framing that draws a
  maximal visible interval of a core.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsStraight.exists_arcs`: finitely many arcs draw
  every visible point, and they are disjoint.
-/

open Set Function Metric Topology TopologicalSpace Skein Filter RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- A point off a closed periodic set of real numbers lies in a gap of this set. -/
theorem exists_gap {H : Set ℝ} (hH : IsClosed H) (hper : ∀ (x : ℝ) (m : ℤ), x + m ∈ H ↔ x ∈ H)
    (hne : H.Nonempty) {y : ℝ} (hy : y ∉ H) :
    ∃ a ∈ H, ∃ b ∈ H, a < y ∧ y < b ∧ ∀ z ∈ Ioo a b, z ∉ H := by
  obtain ⟨h, hh⟩ := hne
  have h1 : (H ∩ Iic y).Nonempty := by
    refine ⟨h + (⌊y - h⌋ : ℤ), (hper _ _).2 hh, ?_⟩
    have := Int.floor_le (y - h)
    exact mem_Iic.2 (by linarith)
  have h2 : (H ∩ Ici y).Nonempty := by
    refine ⟨h + (⌈y - h⌉ : ℤ), (hper _ _).2 hh, ?_⟩
    have := Int.le_ceil (y - h)
    exact mem_Ici.2 (by linarith)
  have h3 : BddAbove (H ∩ Iic y) := ⟨y, fun z hz => hz.2⟩
  have h4 : BddBelow (H ∩ Ici y) := ⟨y, fun z hz => hz.2⟩
  have h5 := (hH.inter isClosed_Iic).csSup_mem h1 h3
  have h6 := (hH.inter isClosed_Ici).csInf_mem h2 h4
  refine ⟨_, h5.1, _, h6.1, lt_of_le_of_ne h5.2 ?_, lt_of_le_of_ne h6.2 ?_, fun z hz hzH => ?_⟩
  · exact fun h => hy (h ▸ h5.1)
  · exact fun h => hy (h ▸ h6.1)
  · rcases le_total z y with h | h
    · exact (le_csSup h3 ⟨hzH, h⟩).not_gt hz.1
    · exact (csInf_le h4 ⟨hzH, h⟩).not_gt hz.2

/-- Two gaps of a periodic set that contain points which differ by an integer differ by this
integer. -/
theorem eq_add_of_gap {H : Set ℝ} (hper : ∀ (x : ℝ) (m : ℤ), x + m ∈ H ↔ x ∈ H)
    {a b a' b' y : ℝ} {m : ℤ} (ha : a ∈ H) (hb : b ∈ H) (h : ∀ z ∈ Ioo a b, z ∉ H)
    (ha' : a' ∈ H) (hb' : b' ∈ H) (h' : ∀ z ∈ Ioo a' b', z ∉ H) (hy : y ∈ Ioo a b)
    (hy' : y + m ∈ Ioo a' b') :
    a' = a + m ∧ b' = b + m := by
  have hper' : ∀ x : ℝ, x - m ∈ H ↔ x ∈ H := fun x => by
    rw [← hper (x - m) m, sub_add_cancel]
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩ <;> by_contra! h1
  · exact h (a' - m) ⟨by linarith, by linarith [hy.2, hy'.1]⟩ ((hper' _).2 ha')
  · exact h' (a + m) ⟨h1, by linarith [hy.1, hy'.2]⟩ ((hper _ _).2 ha)
  · exact h' (b + m) ⟨by linarith [hy.2, hy'.1], h1⟩ ((hper _ _).2 hb)
  · exact h (b' - m) ⟨by linarith [hy.1, hy'.2], by linarith⟩ ((hper' _).2 hb')

namespace OneHandlebody

variable {s t : ℕ} {V : OneHandlebody s t} {ρ : AttachingMap → Bool → ℝ} {n : ℕ}
  {g : Fin n → ℝ × ℝ → V.region.Front} {i : Fin n}

/-- The parameters at which a core is hidden form a closed set. -/
theorem IsStraight.isClosed_hidden (hg : V.IsStraight ρ g) (i : Fin n) :
    IsClosed (V.hidden ρ g i) := by
  rw [← isOpen_compl_iff, isOpen_iff_eventually]
  intro x hx
  obtain ⟨p, hp, hpc⟩ : ∃ p ∈ V.region.trace {g i (x, 0)}, p ∈ V.cut ρ := by
    simpa [hidden] using hx
  obtain ⟨k, rfl, hk⟩ := Region.exists_lift (hg.isBandGerm.1 i) hp
  have hline : ContinuousAt (fun y : ℝ => ((y, 0) : ℝ × ℝ)) x := by fun_prop
  filter_upwards [hline.eventually hk, hline.eventually
    (hk.self_of_nhds.1.continuousAt.eventually_mem ((V.cut ρ).isOpen.mem_nhds hpc))]
    with y h1 h2 h3
  exact h3 _ h1.2 h2

variable (V ρ g) in
/-- The smooth curve `F` with the framing `N` draws the core `i` over the interval `[a, b]`, which
is a maximal interval of visible parameters, or one period when the whole core is visible. -/
structure IsArc (i : Fin n) (a b : ℝ) (F N : ℝ → Space) : Prop where
  lt : a < b
  notMem_hidden : ∀ x ∈ Ioo a b, x ∉ V.hidden ρ g i
  mem_hidden : (V.hidden ρ g i).Nonempty → a ∈ V.hidden ρ g i ∧ b ∈ V.hidden ρ g i
  periodic : V.hidden ρ g i = ∅ → a = 0 ∧ b = 1 ∧ Periodic F 1 ∧ Periodic N 1
  contDiff_curve : ContDiff ℝ ∞ F
  contDiff_framing : ContDiff ℝ ∞ N
  isArcPoint : ∀ x ∈ Icc a b, ∀ e, (e = false → x < b) → (e = true → a < x) →
    V.IsArcPoint ρ g i x e (F x) (deriv F x) (N x)

variable (V ρ g) in
/-- The parameters in `[0, 1)` at which the core `i` becomes visible, with `0` for a core that is
visible everywhere. -/
def arcStarts (i : Fin n) : Set ℝ :=
  {a | a ∈ Ico 0 1 ∧ ((a ∈ V.hidden ρ g i ∧ ∀ᶠ y in 𝓝[>] a, y ∉ V.hidden ρ g i) ∨
    V.hidden ρ g i = ∅ ∧ a = 0)}

/-- A core becomes visible at finitely many parameters of a period. -/
theorem IsStraight.finite_arcStarts (hg : V.IsStraight ρ g) (i : Fin n) :
    (V.arcStarts ρ g i).Finite := by
  rcases (V.hidden ρ g i).eq_empty_or_nonempty with h | h
  · refine (finite_singleton (0 : ℝ)).subset ?_
    rintro a ⟨-, ⟨ha, -⟩ | ⟨-, ha⟩⟩
    · simp [h] at ha
    · exact ha
  by_contra hinf
  obtain ⟨x, -, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun a ha => Ico_subset_Icc_self ha.1
  rw [accPt_iff_frequently_nhdsNE, ← nhdsLT_sup_nhdsGT, frequently_sup] at hx
  obtain ⟨e, he⟩ : ∃ e, ∃ᶠ a in side e x, a ∈ V.arcStarts ρ g i := by
    rcases hx with hx | hx
    exacts [⟨true, hx⟩, ⟨false, hx⟩]
  obtain ⟨k, hk, -⟩ | hh := hg.exists_isOuterLift_or i x e
  · obtain ⟨a, ha, ha'⟩ := (he.and_eventually hk.eventually_notMem_hidden).exists
    obtain ⟨-, ⟨ha, -⟩ | ⟨h', -⟩⟩ := ha
    · exact ha' ha
    · exact h.ne_empty h'
  · have hh' : ∀ᶠ a in side e x, ∀ᶠ y in 𝓝 a, y ∈ V.hidden ρ g i := by
      cases e
      · filter_upwards [eventually_eventually_nhdsWithin.2 hh,
          (self_mem_nhdsWithin : Ioi x ∈ 𝓝[>] x)] with a ha hxa
        rwa [isOpen_Ioi.nhdsWithin_eq hxa] at ha
      · filter_upwards [eventually_eventually_nhdsWithin.2 hh,
          (self_mem_nhdsWithin : Iio x ∈ 𝓝[<] x)] with a ha hxa
        rwa [isOpen_Iio.nhdsWithin_eq hxa] at ha
    obtain ⟨a, ha, ha'⟩ := (he.and_eventually hh').exists
    obtain ⟨-, ⟨-, ha⟩ | ⟨h', -⟩⟩ := ha
    · obtain ⟨y, h1, h2⟩ := (ha.and (nhdsWithin_le_nhds ha')).exists
      exact h1 h2
    · exact h.ne_empty h'

/-- Every start of an arc is the start of an arc. -/
theorem IsStraight.exists_isArc (hg : V.IsStraight ρ g) {a : ℝ} (ha : a ∈ V.arcStarts ρ g i) :
    ∃ b F N, V.IsArc ρ g i a b F N := by
  rcases (V.hidden ρ g i).eq_empty_or_nonempty with h | h
  · obtain ⟨F, N, h1, h2, h3, h4, h5⟩ := hg.exists_closed_arc h
    obtain rfl : a = 0 := by
      obtain ⟨-, ⟨ha, -⟩ | ⟨-, ha⟩⟩ := ha
      · simp [h] at ha
      · exact ha
    exact ⟨1, F, N, one_pos, by simp [h], fun h' => absurd h h'.ne_empty,
      fun _ => ⟨rfl, rfl, h3, h4⟩, h1, h2, fun x _ e _ _ => h5 x e⟩
  · obtain ⟨-, ⟨ha, ha'⟩ | ⟨h', -⟩⟩ := ha
    swap
    · exact absurd h' h.ne_empty
    obtain ⟨u, hu, hau⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ha'
    have hu : a < u := hu
    obtain ⟨a', h1, b, h2, h3, h4, h5⟩ := exists_gap (hg.isClosed_hidden i)
      (fun x m => hg.add_int_mem_hidden_iff m) h (hau (⟨by linarith, by linarith⟩ :
        (a + u) / 2 ∈ Ioo a u))
    obtain rfl : a' = a := by
      refine le_antisymm ?_ ?_ <;> by_contra! h6
      · exact hau ⟨h6, by linarith⟩ h1
      · exact h5 a ⟨h6, by linarith⟩ ha
    obtain ⟨F, N, h6, h7, h8⟩ := hg.exists_arc i (h3.trans h4) h5
    refine ⟨b, F, N, h3.trans h4, h5, fun _ => ⟨h1, h2⟩, fun h' => absurd h' h.ne_empty, h6, h7,
      fun x hx e h9 h10 => ?_⟩
    cases e
    exacts [(h8 x hx).1 (h9 rfl), (h8 x hx).2 (h10 rfl)]

/-- An outer lift belongs to an arc. -/
theorem IsStraight.exists_arcStart (hg : V.IsStraight ρ g) {x : ℝ} {e : Bool}
    {k : ℝ × ℝ → Space} (hk : V.IsOuterLift ρ g i x e k) : ∃ a ∈ V.arcStarts ρ g i, ∀ {b F N},
      V.IsArc ρ g i a b F N → ∃ (m : ℤ) (e' : Bool), x + m ∈ Icc a b ∧ V.IsOuterLift ρ g i x e' k ∧
        (e' = false → x + m < b) ∧ (e' = true → a < x + m) := by
  rcases (V.hidden ρ g i).eq_empty_or_nonempty with h | h
  · refine ⟨0, ⟨by simp, Or.inr ⟨h, rfl⟩⟩, fun {b F N} hA => ?_⟩
    obtain ⟨-, rfl, -⟩ := hA.periodic h
    have h1 := Int.floor_le x
    have h2 := Int.lt_floor_add_one x
    refine ⟨-⌊x⌋, false, ⟨?_, ?_⟩, hk.of_notMem_hidden hg (by simp [h]) _, fun _ => ?_, by simp⟩ <;>
      push_cast <;> linarith
  have hper : ∀ (x : ℝ) (m : ℤ), x + m ∈ V.hidden ρ g i ↔ x ∈ V.hidden ρ g i :=
    fun x m => hg.add_int_mem_hidden_iff m
  -- the gap next to the parameter
  obtain ⟨a, ha, b, hb, hab, hgap, hxab, hxb, hax⟩ : ∃ a ∈ V.hidden ρ g i, ∃ b ∈ V.hidden ρ g i,
      a < b ∧ (∀ z ∈ Ioo a b, z ∉ V.hidden ρ g i) ∧ x ∈ Icc a b ∧ (e = false → x < b) ∧
        (e = true → a < x) := by
    have h1 := hk.eventually_notMem_hidden
    cases e
    · obtain ⟨u, hu, hxu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
      have hu : x < u := hu
      obtain ⟨a, ha, b, hb, h3, h4, h5⟩ := exists_gap (hg.isClosed_hidden i) hper h
        (hxu (⟨by linarith, by linarith⟩ : (x + u) / 2 ∈ Ioo x u))
      have h6 : a ≤ x := not_lt.1 fun h6 => hxu ⟨h6, by linarith⟩ ha
      exact ⟨a, ha, b, hb, h3.trans h4, h5, ⟨h6, by linarith⟩, fun _ => by linarith, by simp⟩
    · obtain ⟨u, hu, hxu⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 h1
      have hu : u < x := hu
      obtain ⟨a, ha, b, hb, h3, h4, h5⟩ := exists_gap (hg.isClosed_hidden i) hper h
        (hxu (⟨by linarith, by linarith⟩ : (u + x) / 2 ∈ Ioo u x))
      have h6 : x ≤ b := not_lt.1 fun h6 => hxu ⟨by linarith, h6⟩ hb
      exact ⟨a, ha, b, hb, h3.trans h4, h5, ⟨by linarith, h6⟩, by simp, fun _ => by linarith⟩
  have h1 := Int.floor_le a
  have h2 := Int.lt_floor_add_one a
  refine ⟨a + (-⌊a⌋ : ℤ), ⟨⟨by push_cast; linarith, by push_cast; linarith⟩,
    Or.inl ⟨(hper _ _).2 ha, ?_⟩⟩, fun {b' F N} hA => ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT (show a + (-⌊a⌋ : ℤ) < b + (-⌊a⌋ : ℤ) by linarith)] with y hy hyH
    refine hgap (y + (⌊a⌋ : ℤ)) ⟨?_, ?_⟩ ((hper _ _).2 hyH) <;>
    · have h3 := hy.1
      have h4 := hy.2
      push_cast at h3 h4
      linarith
  · generalize -⌊a⌋ = m at hA
    have hb' := hA.lt
    have h3 : a < min (b' - m) b := lt_min (by linarith) hab
    have h4 := min_le_left (b' - m) b
    have h5 := min_le_right (b' - m) b
    obtain ⟨-, rfl⟩ := eq_add_of_gap hper ha hb hgap (hA.mem_hidden h).1 (hA.mem_hidden h).2
      hA.notMem_hidden (⟨by linarith, by linarith⟩ : (a + min (b' - m) b) / 2 ∈ Ioo a b)
      (⟨by linarith, by linarith⟩ : (a + min (b' - m) b) / 2 + m ∈ Ioo (a + m) b')
    exact ⟨m, e, ⟨by linarith [hxab.1], by linarith [hxab.2]⟩, hk, fun h => by linarith [hxb h],
      fun h => by linarith [hax h]⟩

/-- Outer lifts with the same value at a parameter agree near it. -/
theorem IsOuterLift.of_eq {x : ℝ} {e e' : Bool} {k k' : ℝ × ℝ → Space}
    (h : V.IsOuterLift ρ g i x e k) (h' : V.IsOuterLift ρ g i x e' k')
    (hkk' : k (x, 0) = k' (x, 0)) : V.IsOuterLift ρ g i x e k' := by
  have h1 := h.eventually_lift.self_of_nhds.1.continuousAt.tendsto
  rw [hkk'] at h1
  have h2 := Region.eventuallyEq_of_lift h1 h'.eventually_lift.self_of_nhds.1.continuousAt.tendsto
    (h.eventually_lift.mono fun _ h => h.2) (h'.eventually_lift.mono fun _ h => h.2)
  have hline : Tendsto (fun y : ℝ => ((y, 0) : ℝ × ℝ)) (side e x) (𝓝 (x, 0)) :=
    (show ContinuousAt (fun y : ℝ => ((y, 0) : ℝ × ℝ)) x by fun_prop).tendsto.mono_left
      (side_le e x)
  refine ⟨h'.eventually_lift, ?_⟩
  filter_upwards [h.eventually_mem_cut, hline.eventually h2] with y h3 h4
  rwa [← h4]

/-- A visible point lies on one arc only. -/
theorem IsArc.eq_of_apply_eq (hg : V.IsStraight ρ g) {a b a' b' : ℝ} {F N F' N' : ℝ → Space}
    {i' : Fin n} (h : V.IsArc ρ g i a b F N) (h' : V.IsArc ρ g i' a' b' F' N') (ha : a ∈ Ico 0 1)
    (ha' : a' ∈ Ico 0 1) {x x' : ℝ} (hx : x ∈ Icc a b) (hx' : x' ∈ Icc a' b')
    (hxx' : F x = F' x') :
    i = i' ∧ a = a' ∧ (x = x' ∨ V.hidden ρ g i = ∅ ∧ |x - x'| = 1) := by
  -- a side of a parameter on which the arc lies
  have hside : ∀ {a b x : ℝ}, a < b → x ∈ Icc a b → ∃ e, (e = false → x < b) ∧ (e = true → a < x) :=
      fun {a b x} hab hx => by
    rcases hx.2.lt_or_eq with h | rfl
    exacts [⟨false, fun _ => h, by simp⟩, ⟨true, by simp, fun _ => hab⟩]
  obtain ⟨e, he1, he2⟩ := hside h.lt hx
  obtain ⟨e', he1', he2'⟩ := hside h'.lt hx'
  obtain ⟨k, hk, hk0, -⟩ := h.isArcPoint x hx e he1 he2
  obtain ⟨k', hk', hk0', -⟩ := h'.isArcPoint x' hx' e' he1' he2'
  have hk1 := hk.eventually_lift.self_of_nhds.2
  have hk1' := hk'.eventually_lift.self_of_nhds.2
  rw [hk0, hxx', ← hk0'] at hk1
  obtain ⟨rfl, m, rfl⟩ := hg.isBandGerm.2.2.2.1 i i' x x' (hk1.2.symm.trans hk1'.2)
  refine ⟨rfl, ?_⟩
  rcases (V.hidden ρ g i).eq_empty_or_nonempty with hH | hH
  · obtain ⟨rfl, rfl, -⟩ := h.periodic hH
    obtain ⟨rfl, rfl, -⟩ := h'.periodic hH
    refine ⟨rfl, ?_⟩
    have h1 : m < 2 := by
      have : (m : ℝ) < 2 := by linarith [hx.1, hx'.2]
      exact_mod_cast this
    have h2 : -2 < m := by
      have : (-2 : ℝ) < m := by linarith [hx.2, hx'.1]
      exact_mod_cast this
    obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    · exact Or.inr ⟨hH, by norm_num⟩
    · exact Or.inl (by simp)
    · exact Or.inr ⟨hH, by norm_num⟩
  have hper : ∀ (x : ℝ) (m : ℤ), x + m ∈ V.hidden ρ g i ↔ x ∈ V.hidden ρ g i :=
    fun x m => hg.add_int_mem_hidden_iff m
  obtain ⟨ha1, hb1⟩ := h.mem_hidden hH
  obtain ⟨ha1', hb1'⟩ := h'.mem_hidden hH
  -- a common side
  obtain ⟨d, hd1, hd2, hd1', hd2'⟩ : ∃ d, (d = false → x < b) ∧ (d = true → a < x) ∧
      (d = false → x + m < b') ∧ (d = true → a' < x + m) := by
    by_cases hee' : e = e'
    · subst hee'
      exact ⟨e, he1, he2, he1', he2'⟩
    have hx0 : x + m ∉ V.hidden ρ g i := by
      have h3 := (hk.comp_sub hg m).of_eq hk' (by simp [hk0, hk0', hxx'])
      have h4 : ∀ d, V.IsOuterLift ρ g i (x + m) d k' := fun d => by
        rcases eq_or_ne d e with rfl | h5
        · exact h3
        · obtain rfl : d = e' := by
            revert hee' h5
            cases d <;> cases e <;> cases e' <;> simp
          exact hk'
      intro h5
      exact h5 _ hk'.eventually_lift.self_of_nhds.2 ((h4 false).mem_cut hg (h4 true))
    have hx1 := (hper x m).not.1 hx0
    refine ⟨false, fun _ => lt_of_le_of_ne hx.2 ?_, by simp, fun _ => lt_of_le_of_ne hx'.2 ?_,
      by simp⟩
    · rintro rfl
      exact hx1 hb1
    · intro h5
      exact hx0 (h5 ▸ hb1')
  obtain ⟨y, hy, hy'⟩ : ∃ y ∈ Ioo a b, y + m ∈ Ioo a' b' := by
    cases d
    · have h1 := hd1 rfl
      have h2 := hd1' rfl
      have h3 : x < min b (b' - m) := lt_min h1 (by linarith)
      have h4 := min_le_left b (b' - m)
      have h5 := min_le_right b (b' - m)
      exact ⟨(x + min b (b' - m)) / 2, ⟨by linarith [hx.1], by linarith⟩,
        by linarith [hx'.1], by linarith⟩
    · have h1 := hd2 rfl
      have h2 := hd2' rfl
      have h3 : max a (a' - m) < x := max_lt h1 (by linarith)
      have h4 := le_max_left a (a' - m)
      have h5 := le_max_right a (a' - m)
      exact ⟨(max a (a' - m) + x) / 2, ⟨by linarith, by linarith [hx.2]⟩,
        by linarith, by linarith [hx'.2]⟩
  obtain ⟨h1, -⟩ := eq_add_of_gap hper ha1 hb1 h.notMem_hidden ha1' hb1' h'.notMem_hidden hy hy'
  obtain rfl : m = 0 := by
    have h2 : (m : ℝ) < 1 := by linarith [ha.1, ha'.2]
    have h3 : (-1 : ℝ) < m := by linarith [ha.2, ha'.1]
    have h4 : m < 1 := by exact_mod_cast h2
    have h5 : -1 < m := by exact_mod_cast h3
    omega
  exact ⟨by simp [h1], Or.inl (by simp)⟩

/-- **The system of arcs.**  Finitely many arcs draw every visible point of a straight family of
bands, and they are disjoint. -/
theorem IsStraight.exists_arcs (hg : V.IsStraight ρ g) :
    ∃ (ι : Type) (_ : Finite ι) (i : ι → Fin n) (a b : ι → ℝ) (F N : ι → ℝ → Space),
      (∀ r, V.IsArc ρ g (i r) (a r) (b r) (F r) (N r)) ∧
      (∀ j x e p τ ν, V.IsArcPoint ρ g j x e p τ ν →
        ∃ r, ∃ y ∈ Icc (a r) (b r), F r y = p ∧ deriv (F r) y = τ ∧ N r y = ν) ∧
      ∀ r r', ∀ x ∈ Icc (a r) (b r), ∀ x' ∈ Icc (a r') (b r'), F r x = F r' x' →
        r = r' ∧ (x = x' ∨ V.hidden ρ g (i r) = ∅ ∧ |x - x'| = 1) := by
  have hfin : Finite (Σ i : Fin n, V.arcStarts ρ g i) := by
    have := fun i => (hg.finite_arcStarts i).to_subtype
    infer_instance
  choose b F N hA using fun r : Σ i : Fin n, V.arcStarts ρ g i => hg.exists_isArc r.2.2
  refine ⟨Σ i : Fin n, V.arcStarts ρ g i, hfin, fun r => r.1, fun r => r.2, b, F, N, hA, ?_, ?_⟩
  · rintro j x e p τ ν ⟨k, hk, rfl, rfl, rfl⟩
    obtain ⟨a, ha, h⟩ := hg.exists_arcStart hk
    obtain ⟨m, e', h1, h2, h3, h4⟩ := h (hA ⟨j, a, ha⟩)
    refine ⟨⟨j, a, ha⟩, x + m, h1, ?_⟩
    exact ((hA ⟨j, a, ha⟩).isArcPoint (x + m) h1 e' h3 h4).eq hg
      (IsArcPoint.add_int hg ⟨k, h2, rfl, rfl, rfl⟩ m)
  · rintro ⟨i, a, ha⟩ ⟨i', a', ha'⟩ x hx x' hx' h
    obtain ⟨rfl, h1, h2⟩ := (hA ⟨i, a, ha⟩).eq_of_apply_eq hg (hA ⟨i', a', ha'⟩) ha.1 ha'.1 hx hx' h
    obtain rfl : a = a' := h1
    exact ⟨rfl, h2⟩

end OneHandlebody

end FurtherNotions.RelativeHandlebody

end

import Canon.Lemmas.Links2.RibbonSlices.Rows
import Canon.Published2.RibbonSlices.Slice

/-!
# Slices of ribbon graphs

Affine changes of the second coordinate and of the height that keep their directions carry slices to
slices.  The rows in which the two planes that bound a slice cut the graph can be read from the
slice, lists of slices of two layers, one above the other, are put one after the other, and three
graphs side by side, the middle one elementary and the others vertical, form a slice.
-/

open CategoryTheory RibbonGraphB Set

universe v u

namespace Published2.RibbonSlices

variable {C : Type u} [Category.{v} C]

/-! ### Elementary pieces -/

variable [MonoidalCategory C] [RightRigidCategory C]

/-- An elementary layer depends only on the points and coupons in it. -/
theorem IsPiece.congr {T S : Figure C} {a b : ℝ} {l m : List (C × Bool)} {p : Piece C l m}
    (H : IsPiece T a b p) (h1 : ∀ z, z.1.2.2 ∈ Icc a b → (z ∈ S.1 ↔ z ∈ T.1))
    (h2 : ∀ κ, (∃ q, (κ.1 q).2.2 ∈ Icc a b) → (κ ∈ S.2 ↔ κ ∈ T.2)) : IsPiece S a b p := by
  obtain ⟨hf, c, d, hac, hcd, hdb, hl, hm, hp⟩ := H
  have hI : ∀ h ∈ Icc c d, h ∈ Icc a b := fun h hh => ⟨hac.le.trans hh.1, hh.2.trans hdb.le⟩
  have hrow : ∀ {w : List (C × Bool)}, ∀ h ∈ Icc a b, IsRowAt T h w → IsRowAt S h w :=
    fun h hh H => H.congr (fun z hz => h1 z (hz ▸ hh))
      fun κ hκ ⟨q, hq⟩ => (h2 κ ⟨q, hq ▸ hh⟩).1 hκ
  have hc : (∀ κ ∈ T.2, ∀ q, (κ.1 q).2.2 ≠ c) → ∀ κ ∈ S.2, ∀ q, (κ.1 q).2.2 ≠ c :=
    fun H κ hκ q hq => H κ ((h2 κ ⟨q, hq ▸ hI c ⟨le_rfl, hcd⟩⟩).1 hκ) q hq
  refine ⟨fun z hz hh => (h1 (z.1, z.2.1, (1, 0, 0), z.2.2.2) hh).2 (hf z ((h1 z hh).1 hz) hh),
    c, d, hac, hcd, hdb,
    fun h hh => hrow h ⟨hh.1, (hh.2.trans_le (hcd.trans hdb.le)).le⟩ (hl h hh),
    fun h hh => hrow h ⟨hac.le.trans (hcd.trans hh.1.le), hh.2⟩ (hm h hh), ?_⟩
  have hcc : ∀ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C, z.1.2.2 = c →
      (z ∈ S.1 ↔ z ∈ T.1) := fun z hz => h1 z (hz ▸ hI c ⟨le_rfl, hcd⟩)
  cases p with
  | crossing x y front =>
    obtain ⟨he, hk, z, hz, z', hz', ha, hrest⟩ := hp
    have hzc : z.1.2.2 = c := (ha z hz).2 (Or.inl rfl)
    have hzc' : z'.1.2.2 = c := (ha z' hz').2 (Or.inr rfl)
    refine ⟨he, hc hk, z, (hcc z hzc).2 hz, z', (hcc z' hzc').2 hz', fun w hw => ?_, hrest⟩
    constructor
    · exact fun hwc => (ha w ((hcc w hwc).1 hw)).1 hwc
    · rintro (h | h)
      exacts [h ▸ hzc, h ▸ hzc']
  | cup X ε =>
    obtain ⟨he, hk, z, hz, ha⟩ := hp
    have hzc : z.1.2.2 = c := (ha z hz).2 rfl
    exact ⟨he, hc hk, z, (hcc z hzc).2 hz, fun w hw =>
      ⟨fun hwc => (ha w ((hcc w hwc).1 hw)).1 hwc, fun h => h ▸ hzc⟩⟩
  | cap X ε =>
    obtain ⟨he, hk, z, hz, ha⟩ := hp
    have hzc : z.1.2.2 = c := (ha z hz).2 rfl
    exact ⟨he, hc hk, z, (hcc z hzc).2 hz, fun w hw =>
      ⟨fun hwc => (ha w ((hcc w hwc).1 hw)).1 hwc, fun h => h ▸ hzc⟩⟩
  | coupon f =>
    obtain ⟨he, κ, hκ, hu, h0, h3, h4, h5⟩ := hp
    have hκ0 : (κ ⟨(0, 0), by simp [unitSquare]⟩).2.2 = c := (h0 _).1 rfl
    refine ⟨he, κ, (h2 _ ⟨⟨(0, 0), by simp [unitSquare]⟩, hκ0 ▸ hI c ⟨le_rfl, hcd⟩⟩).2 hκ,
      fun k hk ⟨q, hq⟩ => hu k ((h2 k ⟨q, hI _ hq⟩).1 hk) ⟨q, hq⟩, h0, h3, h4,
      fun z hz hh => h5 z ((h1 z (hI _ hh)).1 hz) hh⟩

/-- An affine change of the second coordinate and of the height that keeps their directions carries
elementary layers to elementary layers. -/
theorem IsPiece.map_stretch {T : Figure C} {a b : ℝ} {l m : List (C × Bool)} {p : Piece C l m}
    (H : IsPiece T a b p) {c d c' d' : ℝ} (hd : 0 < d) (hd' : 0 < d') :
    IsPiece (T.map (stretch c d c' d')) (c' + d' * a) (c' + d' * b) p := by
  obtain ⟨hf, u, v, hau, huv, hvb, hl, hm, hp⟩ := H
  have hlt : ∀ {s t : ℝ}, c' + d' * s < c' + d' * t ↔ s < t := fun {s t} => by
    rw [add_lt_add_iff_left, mul_lt_mul_iff_right₀ hd']
  have hle : ∀ {s t : ℝ}, c' + d' * s ≤ c' + d' * t ↔ s ≤ t := fun {s t} => by
    rw [add_le_add_iff_left, mul_le_mul_iff_right₀ hd']
  have hinj : ∀ {s t : ℝ}, c' + d' * s = c' + d' * t ↔ s = t := fun {s t} => by
    rw [add_right_inj, mul_right_inj' hd'.ne']
  refine ⟨flat_map_stretch hd' hf, c' + d' * u, c' + d' * v, hlt.2 hau, hle.2 huv, hlt.2 hvb,
    fun t ht => ?_, fun t ht => ?_, ?_⟩
  · obtain ⟨h, -, rfl⟩ := exists_height hd' ⟨ht.1, ht.2.le⟩
    exact (hl h ⟨hle.1 ht.1, hlt.1 ht.2⟩).map_stretch hd hd'
  · obtain ⟨h, -, rfl⟩ := exists_height hd' ⟨ht.1.le, ht.2⟩
    exact (hm h ⟨hlt.1 ht.1, hle.1 ht.2⟩).map_stretch hd hd'
  have hk : (∀ κ ∈ T.2, ∀ q, (κ.1 q).2.2 ≠ u) →
      ∀ κ ∈ (T.map (stretch c d c' d')).2, ∀ q, (κ.1 q).2.2 ≠ c' + d' * u := by
    rintro hk _ ⟨κ, hκ, rfl⟩ q hq
    exact hk κ hκ q (hinj.1 hq)
  have hs : ∀ p p' : ℝ × ℝ × ℝ, (p.1, c + d * p.2.1, c' + d' * p.2.2) =
      (p'.1, c + d * p'.2.1, c' + d' * p'.2.2) ↔ p = p' := by
    rintro ⟨x, y, t⟩ ⟨x', y', t'⟩
    simp only [Prod.mk.injEq, add_right_inj, mul_right_inj' hd.ne', mul_right_inj' hd'.ne']
  have hturn : (∃ z ∈ T.1, ∀ w ∈ T.1, w.1.2.2 = u ↔ w.1 = z.1) →
      ∃ z ∈ (T.map (stretch c d c' d')).1, ∀ w ∈ (T.map (stretch c d c' d')).1,
        w.1.2.2 = c' + d' * u ↔ w.1 = z.1 := by
    rintro ⟨⟨p, τ, n, X⟩, hz, ha⟩
    refine ⟨_, mem_map_stretch.2 ⟨p, τ, n, X, hz, rfl⟩, fun w hw => ?_⟩
    obtain ⟨p', τ', n', X', hw', rfl⟩ := mem_map_stretch.1 hw
    exact hinj.trans ((ha _ hw').trans (hs p' p).symm)
  cases p with
  | crossing x y front =>
    obtain ⟨he, hc, ⟨p, τ, n, X⟩, hz, ⟨p', τ', n', X'⟩, hz', ha, hy, hx, hsl, h1, h2⟩ := hp
    have hsg : ∀ (ε : Bool) (s : ℝ), 0 < outward ε * s → 0 < outward ε * (d' * s) := fun ε s h => by
      rw [mul_left_comm]
      exact mul_pos hd' h
    refine ⟨by rw [he], hk hc, _, mem_map_stretch.2 ⟨p, τ, n, X, hz, rfl⟩, _,
      mem_map_stretch.2 ⟨p', τ', n', X', hz', rfl⟩, fun w hw => ?_, ?_, hx, ?_, ⟨h1.1, hsg _ _ h1.2⟩,
      h2.1, hsg _ _ h2.2⟩
    · obtain ⟨q, σ, ν, Y, hw', rfl⟩ := mem_map_stretch.1 hw
      exact hinj.trans ((ha _ hw').trans (or_congr (hs q p).symm (hs q p').symm))
    · exact congrArg (fun s => c + d * s) hy
    · show d * τ'.2.1 / (d' * τ'.2.2) < d * τ.2.1 / (d' * τ.2.2)
      rw [mul_div_mul_comm, mul_div_mul_comm]
      exact mul_lt_mul_of_pos_left hsl (div_pos hd hd')
  | cup X ε => exact ⟨by rw [hp.1], hk hp.2.1, hturn hp.2.2⟩
  | cap X ε => exact ⟨by rw [hp.1], hk hp.2.1, hturn hp.2.2⟩
  | coupon f =>
    obtain ⟨he, κ, hκ, hu, h0, h3, h4, h5⟩ := hp
    refine ⟨hlt.2 he, stretch c d c' d' ∘ κ, ⟨_, hκ, rfl⟩, ?_, fun q => ⟨fun h => ?_, fun h => ?_⟩,
      fun q q' => hlt.trans (h3 q q'), fun q q' h h' => ?_, fun z hz hh => ?_⟩
    · rintro _ ⟨k, hk', rfl⟩ ⟨q, hq⟩
      obtain ⟨h, hh, he'⟩ := exists_height hd' hq
      rw [hu k hk' ⟨q, by rwa [hinj.1 he']⟩]
    · exact congrArg (fun s => c' + d' * s) ((h0 q).1 h)
    · exact congrArg (fun s => c' + d' * s) ((h0 q).2 h)
    · exact add_lt_add_right (mul_lt_mul_of_pos_left (h4 q q' h h') hd) c
    · obtain ⟨p, τ, n, X, hz', rfl⟩ := mem_map_stretch.1 hz
      obtain ⟨h, hh', he'⟩ := exists_height hd' hh
      obtain ⟨q, hq⟩ := h5 _ hz' (by rwa [hinj.1 he'])
      exact ⟨q, congrArg (stretch c d c' d') hq⟩

/-! ### Slices -/

/-- An affine change of the second coordinate and of the height that keeps their directions carries
slices to slices. -/
theorem IsSlice.map_stretch {T : Figure C} {a b : ℝ} {s : Slice C} (H : IsSlice T a b s)
    {c d c' d' : ℝ} (hd : 0 < d) (hd' : 0 < d') :
    IsSlice (T.map (stretch c d c' d')) (c' + d' * a) (c' + d' * b) s := by
  obtain ⟨f, g, hf, hg, hfg, hw, h1, h2, h3⟩ := H
  have hr : ∀ t, (c' + d' * t - c') / d' = t := fun t => by
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hd'.ne']
  have hI : ∀ t, c' + d' * t ∈ Icc (c' + d' * a) (c' + d' * b) ↔ t ∈ Icc a b := fun t => by
    rw [mem_Icc, mem_Icc, add_le_add_iff_left, add_le_add_iff_left, mul_le_mul_iff_right₀ hd',
      mul_le_mul_iff_right₀ hd']
  have hmaps : MapsTo (fun t => (t - c') / d') (Icc (c' + d' * a) (c' + d' * b)) (Icc a b) := by
    intro t ht
    obtain ⟨h, hh, rfl⟩ := exists_height hd' ht
    show (c' + d' * h - c') / d' ∈ _
    rwa [hr]
  have hcont : ∀ u : ℝ → ℝ, ContinuousOn u (Icc a b) →
      ContinuousOn (fun t => c + d * u ((t - c') / d')) (Icc (c' + d' * a) (c' + d' * b)) :=
    fun u hu => continuousOn_const.add (continuousOn_const.mul
      (hu.comp (by fun_prop) hmaps))
  have hlt : ∀ {s t : ℝ}, c + d * s < c + d * t ↔ s < t := fun {s t} => by
    rw [add_lt_add_iff_left, mul_lt_mul_iff_right₀ hd]
  have hinj : ∀ {s t : ℝ}, c + d * s = c + d * t ↔ s = t := fun {s t} => by
    rw [add_right_inj, mul_right_inj' hd.ne']
  refine ⟨fun t => c + d * f ((t - c') / d'), fun t => c + d * g ((t - c') / d'), hcont f hf,
    hcont g hg, fun t ht => hlt.2 (hfg _ (hmaps ht)), fun p hp hy => ?_, ?_, ?_, ?_⟩
  · obtain ⟨h, hh, he⟩ := exists_height hd' hp
    obtain ⟨y, hy'⟩ : ∃ y, p.2.1 = c + d * y := ⟨(p.2.1 - c) / d, by field_simp; ring⟩
    have hp' : p = stretch c d c' d' (p.1, y, h) := Prod.ext rfl (Prod.ext hy' he)
    simp only [he, hy', hr, hinj] at hy
    have hs : ∀ q, stretch c d c' d' q = p → q = (p.1, y, h) := fun q hq => by
      rw [hp'] at hq
      simp only [stretch, Prod.mk.injEq, hinj, add_right_inj, mul_right_inj' hd'.ne'] at hq
      exact Prod.ext hq.1 (Prod.ext hq.2.1 hq.2.2)
    refine ⟨?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩ hzp
      exact (hw (p.1, y, h) hh hy).1 z hz (hs _ hzp)
    · rintro _ ⟨κ, hκ, rfl⟩ q hq
      exact (hw (p.1, y, h) hh hy).2 κ hκ q (hs _ hq)
  · rw [part_map]
    convert h1.map_stretch hd hd' using 4
    ext p
    simp only [stretch, mem_preimage, mem_ofPred_eq, hI, hr, hlt]
  · rw [part_map]
    convert h2.map_stretch hd hd' using 4
    ext p
    simp only [stretch, mem_preimage, mem_ofPred_eq, hI, hr, hlt]
  · rw [part_map]
    convert h3.map_stretch hd hd' using 4
    ext p
    simp only [stretch, mem_preimage, mem_ofPred_eq, hI, hr, hlt]

/-- The planes that bound an elementary layer lie in this order. -/
theorem IsPiece.lt {T : Figure C} {a b : ℝ} {l m : List (C × Bool)} {p : Piece C l m}
    (H : IsPiece T a b p) : a < b := by
  obtain ⟨-, c, d, h1, h2, h3, -⟩ := H
  exact h1.trans_le (h2.trans h3.le)

/-- The planes that bound a slice lie in this order. -/
theorem IsSlice.lt {T : Figure C} {a b : ℝ} {s : Slice C} (H : IsSlice T a b s) : a < b := by
  obtain ⟨f, g, -, -, -, -, -, h, -⟩ := H
  exact h.lt

/-- The plane below a slice cuts the graph in the strands on the left, the row below the elementary
piece and the strands on the right. -/
theorem IsSlice.isRowAt_bottom {T : Figure C} {a b : ℝ} {s : Slice C} (H : IsSlice T a b s) :
    IsRowAt T a (s.left ++ s.source ++ s.right) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, H.lt.le⟩
  obtain ⟨f, g, -, -, hfg, hw, h1, h2, h3⟩ := H
  refine isRowAt_of_walls ha rfl rfl (hfg a ha) hw (h1.2.1 a ha) ?_ (h3.2.1 a ha)
  obtain ⟨-, c, d, hac, -, -, hl, -⟩ := h2
  exact hl a ⟨le_rfl, hac⟩

/-- The plane above a slice cuts the graph in the strands on the left, the row above the elementary
piece and the strands on the right. -/
theorem IsSlice.isRowAt_top {T : Figure C} {a b : ℝ} {s : Slice C} (H : IsSlice T a b s) :
    IsRowAt T b (s.left ++ s.target ++ s.right) := by
  have hb : b ∈ Icc a b := ⟨H.lt.le, le_rfl⟩
  obtain ⟨f, g, -, -, hfg, hw, h1, h2, h3⟩ := H
  refine isRowAt_of_walls hb rfl rfl (hfg b hb) hw (h1.2.1 b hb) ?_ (h3.2.1 b hb)
  obtain ⟨-, c, d, -, -, hdb, -, hm, -⟩ := h2
  exact hm b ⟨hdb, le_rfl⟩

/-- A slice depends only on the points and coupons in its layer. -/
theorem IsSlice.congr {T S : Figure C} {a b : ℝ} {s : Slice C} (H : IsSlice T a b s)
    (h1 : ∀ z, z.1.2.2 ∈ Icc a b → (z ∈ S.1 ↔ z ∈ T.1))
    (h2 : ∀ κ, (∃ q, (κ.1 q).2.2 ∈ Icc a b) → (κ ∈ S.2 ↔ κ ∈ T.2)) : IsSlice S a b s := by
  obtain ⟨f, g, hf, hg, hfg, hw, k1, k2, k3⟩ := H
  have hpart : ∀ P : ℝ × ℝ × ℝ → Prop, part S {p | p.2.2 ∈ Icc a b ∧ P p} =
      part T {p | p.2.2 ∈ Icc a b ∧ P p} := fun P => by
    refine Prod.ext ?_ ?_
    · ext z
      exact and_congr_left fun hz => h1 z hz.1
    · ext κ
      exact and_congr_left fun ⟨q, hq⟩ => h2 κ ⟨q, hq.1⟩
  refine ⟨f, g, hf, hg, hfg, fun p hp hy => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro z hz rfl
    exact (hw z.1 hp hy).1 z ((h1 z hp).1 hz) rfl
  · rintro κ hκ q rfl
    exact (hw (κ.1 q) hp hy).2 κ ((h2 κ ⟨q, hp⟩).1 hκ) q rfl
  · rwa [hpart]
  · rwa [hpart]
  · rwa [hpart]

/-- A vertical graph, an elementary graph and a vertical graph side by side form a slice. -/
theorem isSlice_sup {L P R : Figure C} {a b u v : ℝ} {l m w w' : List (C × Bool)} {p : Piece C l m}
    (hL : IsVertical L a b w) (hP : IsPiece P a b p) (hR : IsVertical R a b w') (huv : u < v)
    (hL1 : ∀ z ∈ L.1, z.1.2.1 < u) (hL2 : ∀ κ ∈ L.2, ∀ q, (κ.1 q).2.1 < u)
    (hP1 : ∀ z ∈ P.1, z.1.2.1 ∈ Ioo u v) (hP2 : ∀ κ ∈ P.2, ∀ q, (κ.1 q).2.1 ∈ Ioo u v)
    (hR1 : ∀ z ∈ R.1, v < z.1.2.1) (hR2 : ∀ κ ∈ R.2, ∀ q, v < (κ.1 q).2.1) :
    IsSlice (L ⊔ (P ⊔ R)) a b ⟨w, l, m, p, w'⟩ := by
  refine ⟨fun _ => u, fun _ => v, continuousOn_const, continuousOn_const, fun _ _ => huv,
    fun q _ hq => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro z (hz | hz | hz) rfl
    · have := hL1 z hz
      rcases hq with h | h <;> linarith
    · have := hP1 z hz
      rcases hq with h | h <;> linarith [this.1, this.2]
    · have := hR1 z hz
      rcases hq with h | h <;> linarith
  · rintro κ (hκ | hκ | hκ) r rfl
    · have := hL2 κ hκ r
      rcases hq with h | h <;> linarith
    · have := hP2 κ hκ r
      rcases hq with h | h <;> linarith [this.1, this.2]
    · have := hR2 κ hκ r
      rcases hq with h | h <;> linarith
  · refine hL.congr (fun z hz => ⟨?_, fun h => ⟨Or.inl h, hz, hL1 z h⟩⟩) ?_
    · rintro ⟨h | h | h, -, hlt⟩
      · exact h
      · exact absurd hlt (not_lt.2 (hP1 z h).1.le)
      · exact absurd hlt (not_lt.2 (huv.trans (hR1 z h)).le)
    · rintro κ ⟨h | h | h, q, -, hlt⟩ -
      · exact h
      · exact absurd hlt (not_lt.2 (hP2 κ h q).1.le)
      · exact absurd hlt (not_lt.2 (huv.trans (hR2 κ h q)).le)
  · refine hP.congr (fun z hz => ⟨?_, fun h => ⟨Or.inr (Or.inl h), hz, hP1 z h⟩⟩) fun κ hκ => ⟨?_, ?_⟩
    · rintro ⟨h | h | h, -, hlt, hlt'⟩
      · exact absurd hlt (not_lt.2 (hL1 z h).le)
      · exact h
      · exact absurd hlt' (not_lt.2 (hR1 z h).le)
    · rintro ⟨h | h | h, q, -, hlt, hlt'⟩
      · exact absurd hlt (not_lt.2 (hL2 κ h q).le)
      · exact h
      · exact absurd hlt' (not_lt.2 (hR2 κ h q).le)
    · intro h
      obtain ⟨q, hq⟩ := hκ
      exact ⟨Or.inr (Or.inl h), q, hq, hP2 κ h q⟩
  · refine hR.congr (fun z hz => ⟨?_, fun h => ⟨Or.inr (Or.inr h), hz, hR1 z h⟩⟩) ?_
    · rintro ⟨h | h | h, -, hlt⟩
      · exact absurd hlt (not_lt.2 ((hL1 z h).trans huv).le)
      · exact absurd hlt (not_lt.2 (hP1 z h).2.le)
      · exact h
    · rintro κ ⟨h | h | h, q, -, hlt⟩ -
      · exact absurd hlt (not_lt.2 ((hL2 κ h q).trans huv).le)
      · exact absurd hlt (not_lt.2 (hP2 κ h q).2.le)
      · exact h

/-- An elementary graph without strands beside it is a slice. -/
theorem IsPiece.isSlice {P : Figure C} {a b u v : ℝ} {l m : List (C × Bool)} {p : Piece C l m}
    (hP : IsPiece P a b p) (huv : u < v) (hP1 : ∀ z ∈ P.1, z.1.2.1 ∈ Ioo u v)
    (hP2 : ∀ κ ∈ P.2, ∀ q, (κ.1 q).2.1 ∈ Ioo u v) : IsSlice P a b ⟨[], l, m, p, []⟩ := by
  have hbot : IsVertical (⊥ : Figure C) a b [] :=
    ⟨hP.lt.le, fun h _ => isRowAt_nil (fun _ hz => hz.elim) fun _ hκ => hκ.elim,
      fun _ hz => hz.elim⟩
  have := isSlice_sup hbot hP hbot huv (fun _ hz => hz.elim) (fun _ hκ => hκ.elim) hP1 hP2
    (fun _ hz => hz.elim) fun _ hκ => hκ.elim
  rwa [sup_bot_eq, bot_sup_eq] at this

/-! ### Lists of slices -/

/-- The planes that bound a sliced layer lie in this order. -/
theorem IsSliced.le {T : Figure C} {L : List (Slice C)} : ∀ {a b : ℝ}, IsSliced T a b L → a ≤ b := by
  induction L with
  | nil => exact fun ⟨w, h⟩ => h.1
  | cons s L ih => exact fun ⟨h, k, ⟨w, h1⟩, h2, h3⟩ => h1.1.trans (h2.lt.le.trans (ih h3))

/-- The slices of a layer below are followed by the slices of the layer above it. -/
theorem IsSliced.append {T : Figure C} {L L' : List (Slice C)} :
    ∀ {a b c : ℝ}, IsSliced T a b L → IsSliced T b c L' → IsSliced T a c (L ++ L') := by
  induction L with
  | nil =>
    rintro a b c ⟨w, h⟩ h'
    cases L' with
    | nil =>
      obtain ⟨w', h'⟩ := h'
      exact ⟨w, h.trans h'⟩
    | cons s L' =>
      obtain ⟨u, v, ⟨w', h1⟩, h2, h3⟩ := h'
      exact ⟨u, v, ⟨w, h.trans h1⟩, h2, h3⟩
  | cons s L ih =>
    rintro a b c ⟨u, v, h1, h2, h3⟩ h'
    exact ⟨u, v, h1, h2, ih h3 h'⟩

/-- The slices of a layer depend only on the points and coupons in it. -/
theorem IsSliced.congr {T S : Figure C} {L : List (Slice C)} :
    ∀ {a b : ℝ}, IsSliced T a b L → (∀ z, z.1.2.2 ∈ Icc a b → (z ∈ S.1 ↔ z ∈ T.1)) →
      (∀ κ, (∃ q, (κ.1 q).2.2 ∈ Icc a b) → (κ ∈ S.2 ↔ κ ∈ T.2)) → IsSliced S a b L := by
  induction L with
  | nil => exact fun ⟨w, h⟩ h1 h2 => ⟨w, h.congr h1 fun κ hκ hq => (h2 κ hq).1 hκ⟩
  | cons s L ih =>
    rintro a b ⟨u, v, ⟨w, k1⟩, k2, k3⟩ h1 h2
    have hu := k1.1
    have hv := k2.lt.le
    have hb := k3.le
    have i1 : Icc a u ⊆ Icc a b := Icc_subset_Icc le_rfl (hv.trans hb)
    have i2 : Icc u v ⊆ Icc a b := Icc_subset_Icc hu hb
    have i3 : Icc v b ⊆ Icc a b := Icc_subset_Icc (hu.trans hv) le_rfl
    exact ⟨u, v, ⟨w, k1.congr (fun z hz => h1 z (i1 hz)) fun κ hκ ⟨q, hq⟩ => (h2 κ ⟨q, i1 hq⟩).1 hκ⟩,
      k2.congr (fun z hz => h1 z (i2 hz)) fun κ ⟨q, hq⟩ => h2 κ ⟨q, i2 hq⟩,
      ih k3 (fun z hz => h1 z (i3 hz)) fun κ ⟨q, hq⟩ => h2 κ ⟨q, i3 hq⟩⟩

/-- An affine change of the second coordinate and of the height that keeps their directions keeps
the list of slices. -/
theorem IsSliced.map_stretch {T : Figure C} {L : List (Slice C)} {c d c' d' : ℝ} (hd : 0 < d)
    (hd' : 0 < d') : ∀ {a b : ℝ}, IsSliced T a b L →
      IsSliced (T.map (stretch c d c' d')) (c' + d' * a) (c' + d' * b) L := by
  induction L with
  | nil => exact fun ⟨w, h⟩ => ⟨w, h.map_stretch hd hd'⟩
  | cons s L ih =>
    exact fun ⟨u, v, ⟨w, h1⟩, h2, h3⟩ =>
      ⟨_, _, ⟨w, h1.map_stretch hd hd'⟩, h2.map_stretch hd hd', ih h3⟩

/-- The ribbons in a slice are flat. -/
theorem IsSlice.flat {T : Figure C} {a b : ℝ} {s : Slice C} (H : IsSlice T a b s) :
    ∀ z ∈ T.1, z.1.2.2 ∈ Icc a b → (z.1, z.2.1, (1, 0, 0), z.2.2.2) ∈ T.1 := by
  obtain ⟨f, g, -, -, -, hw, h1, h2, h3⟩ := H
  intro z hz hh
  have hf : z.1.2.1 ≠ f z.1.2.2 := fun e => (hw z.1 hh (Or.inl e)).1 z hz rfl
  have hg : z.1.2.1 ≠ g z.1.2.2 := fun e => (hw z.1 hh (Or.inr e)).1 z hz rfl
  rcases lt_or_gt_of_ne hf with e | e
  · exact (h1.2.2 z ⟨hz, hh, e⟩ hh).1
  rcases lt_or_gt_of_ne hg with e' | e'
  exacts [(h2.1 z ⟨hz, hh, e, e'⟩ hh).1, (h3.2.2 z ⟨hz, hh, e'⟩ hh).1]

/-- A slice is cut into itself. -/
theorem IsSlice.isSliced {T : Figure C} {a b : ℝ} {s : Slice C} (H : IsSlice T a b s) :
    IsSliced T a b [s] := by
  refine ⟨a, b, ⟨s.left ++ s.source ++ s.right, le_rfl, fun h hh => ?_, fun z hz hh => ?_⟩, H,
    s.left ++ s.target ++ s.right, le_rfl, fun h hh => ?_, fun z hz hh => ?_⟩
  · rw [le_antisymm hh.2 hh.1]
    exact H.isRowAt_bottom
  · exact H.flat z hz ⟨hh.1, hh.2.trans H.lt.le⟩
  · rw [le_antisymm hh.2 hh.1]
    exact H.isRowAt_top
  · exact H.flat z hz ⟨H.lt.le.trans hh.1, hh.2⟩

end Published2.RibbonSlices

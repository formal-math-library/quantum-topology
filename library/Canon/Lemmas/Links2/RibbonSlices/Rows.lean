import Canon.Lemmas.Links2.RibbonSlices.Part
import Canon.Published2.RibbonSlices.Level

/-!
# Rows of horizontal planes

A horizontal plane cuts a ribbon graph in at most one row.  The row depends only on what lies in the
plane, rows of graphs side by side are put one after the other, and an affine change of the second
coordinate and of the height that keeps their directions carries rows to rows.

## Main definitions

* `Published2.RibbonSlices.IsTransverseLevel T h`: the plane of height `h` misses the coupons and is
  not tangent to the ribbons, which may lie behind one another in it.
* `Published2.RibbonSlices.stretch c d c' d'`: the map `(x, y, t) ↦ (x, c + d * y, c' + d' * t)`.

## Main statements

* `Published2.RibbonSlices.isRowAt_iff_exists`: a transverse plane whose points can be listed from
  left to right cuts the graph in a row.
* `Published2.RibbonSlices.IsRowAt.unique`: the row of a horizontal plane is unique.
* `Published2.RibbonSlices.IsRowAt.sup`: the row of two graphs side by side.
* `Published2.RibbonSlices.IsRowAt.map_stretch`: rows are kept by affine changes of coordinates.
-/

open CategoryTheory RibbonGraphB Set

universe v u

namespace Published2.RibbonSlices

variable {C : Type u} [Category.{v} C]

/-- The plane of height `h` misses the coupons of the graph with figure `T`, and no ribbon is
tangent to it; the plane may pass through a crossing. -/
def IsTransverseLevel (T : Figure C) (h : ℝ) : Prop :=
  (∀ z ∈ T.1, z.1.2.2 = h → z.2.1.2.2 ≠ 0) ∧ ∀ κ ∈ T.2, ∀ q, (κ.1 q).2.2 ≠ h

/-- A plane that cuts a graph in a row is transverse to the graph. -/
theorem IsRowAt.isTransverseLevel {T : Figure C} {h : ℝ} {w : List (C × Bool)}
    (H : IsRowAt T h w) : IsTransverseLevel T h :=
  ⟨H.1.1, H.1.2.1⟩

/-- A horizontal plane cuts a ribbon graph in at most one row. -/
theorem IsRowAt.unique {T : Figure C} {h : ℝ} {w w' : List (C × Bool)} (H : IsRowAt T h w)
    (H' : IsRowAt T h w') : w = w' := by
  obtain ⟨-, L, rfl, hL, hm⟩ := H
  obtain ⟨-, L', rfl, hL', hm'⟩ := H'
  have : L = L' := by
    have : Std.Irrefl fun a b : (ℝ × ℝ) × C × Bool => a.1.2 < b.1.2 := ⟨fun a => lt_irrefl _⟩
    have : Std.Antisymm fun a b : (ℝ × ℝ) × C × Bool => a.1.2 < b.1.2 :=
      ⟨fun a b h h' => absurd h (not_lt.2 h'.le)⟩
    exact hL.eq_of_mem_iff hL' fun ⟨p, X, ε⟩ => (hm p X ε).trans (hm' p X ε).symm
  rw [this]

/-- The points in which the ribbons pass through a plane have a direction. -/
theorem IsRowAt.exists_mem {T : Figure C} {h : ℝ} {L : List ((ℝ × ℝ) × C × Bool)}
    (hr : ∀ z ∈ T.1, z.1.2.2 = h → z.2.1.2.2 ≠ 0) (hm : ∀ p X ε, (p, X, ε) ∈ L ↔
      ∃ τ n, ((p.1, p.2, h), τ, n, X) ∈ T.1 ∧ 0 < outward ε * τ.2.2)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ T.1) (hh : z.1.2.2 = h) :
    ∃ ε, ((z.1.1, z.1.2.1), z.2.2.2, ε) ∈ L := by
  subst hh
  rcases lt_or_gt_of_ne (hr z hz rfl) with h | h
  · exact ⟨false, (hm _ _ _).2 ⟨z.2.1, z.2.2.1, hz, by simpa [outward] using h⟩⟩
  · exact ⟨true, (hm _ _ _).2 ⟨z.2.1, z.2.2.1, hz, by simpa [outward] using h⟩⟩

/-- Of the points listed from left to right no two lie behind one another. -/
theorem IsRowAt.eq_of_pairwise {T : Figure C} {h : ℝ} {L : List ((ℝ × ℝ) × C × Bool)}
    (hr : ∀ z ∈ T.1, z.1.2.2 = h → z.2.1.2.2 ≠ 0) (hL : L.Pairwise fun a b => a.1.2 < b.1.2)
    (hm : ∀ p X ε, (p, X, ε) ∈ L ↔ ∃ τ n, ((p.1, p.2, h), τ, n, X) ∈ T.1 ∧ 0 < outward ε * τ.2.2)
    {z z' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ T.1) (hz' : z' ∈ T.1)
    (hh : z.1.2.2 = h) (hh' : z'.1.2.2 = h) (hy : z.1.2.1 = z'.1.2.1) :
    z.1 = z'.1 ∧ z.2.2.2 = z'.2.2.2 := by
  obtain ⟨ε, hε⟩ := IsRowAt.exists_mem hr hm hz hh
  obtain ⟨ε', hε'⟩ := IsRowAt.exists_mem hr hm hz' hh'
  have hne : L.Pairwise fun a b => a.1.2 ≠ b.1.2 := hL.imp fun h => h.ne
  have : ((z.1.1, z.1.2.1), z.2.2.2, ε) = ((z'.1.1, z'.1.2.1), z'.2.2.2, ε') := by
    have : Std.Symm fun a b : (ℝ × ℝ) × C × Bool => a.1.2 ≠ b.1.2 := ⟨fun _ _ h => h.symm⟩
    by_contra hab
    exact hne.forall hε hε' hab hy
  simp only [Prod.mk.injEq] at this
  exact ⟨Prod.ext this.1.1 (Prod.ext hy (hh.trans hh'.symm)), this.2.1⟩

/-- A plane cuts a graph in a row exactly when it is transverse to the graph and its points can be
listed from left to right. -/
theorem isRowAt_iff_exists {T : Figure C} {h : ℝ} {w : List (C × Bool)} : IsRowAt T h w ↔
    IsTransverseLevel T h ∧
      ∃ L : List ((ℝ × ℝ) × C × Bool), L.map Prod.snd = w ∧
        (L.Pairwise fun a b => a.1.2 < b.1.2) ∧ ∀ p X ε, (p, X, ε) ∈ L ↔
          ∃ τ n, ((p.1, p.2, h), τ, n, X) ∈ T.1 ∧ 0 < outward ε * τ.2.2 := by
  refine ⟨fun H => ⟨H.isTransverseLevel, H.2⟩, fun ⟨hr, L, hw, hL, hm⟩ =>
    ⟨⟨hr.1, hr.2, fun z hz z' hz' hh e => ?_⟩, L, hw, hL, hm⟩⟩
  exact (IsRowAt.eq_of_pairwise hr.1 hL hm hz hz' hh ((congrArg Prod.snd e).symm.trans hh)
    (congrArg Prod.fst e)).1

/-- In a plane that cuts a graph in a row, no two points lie behind one another. -/
theorem IsRowAt.eq_of_snd_eq {T : Figure C} {h : ℝ} {w : List (C × Bool)} (H : IsRowAt T h w)
    {z z' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ T.1) (hz' : z' ∈ T.1)
    (hh : z.1.2.2 = h) (hh' : z'.1.2.2 = h) (hy : z.1.2.1 = z'.1.2.1) :
    z.1 = z'.1 ∧ z.2.2.2 = z'.2.2.2 := by
  obtain ⟨hr, L, -, hL, hm⟩ := H
  exact IsRowAt.eq_of_pairwise hr.1 hL hm hz hz' hh hh' hy

/-- The row of a horizontal plane depends only on the points and coupons that meet it. -/
theorem IsRowAt.congr {T S : Figure C} {h : ℝ} {w : List (C × Bool)} (H : IsRowAt T h w)
    (h1 : ∀ z, z.1.2.2 = h → (z ∈ S.1 ↔ z ∈ T.1))
    (h2 : ∀ κ ∈ S.2, (∃ q, (κ.1 q).2.2 = h) → κ ∈ T.2) : IsRowAt S h w := by
  obtain ⟨⟨hr, hc⟩, L, hw, hL, hm⟩ := isRowAt_iff_exists.1 H
  refine isRowAt_iff_exists.2 ⟨⟨fun z hz hh => hr z ((h1 z hh).1 hz) hh,
    fun κ hκ q hq => hc κ (h2 κ hκ ⟨q, hq⟩) q hq⟩, L, hw, hL, fun p X ε => (hm p X ε).trans ?_⟩
  exact ⟨fun ⟨τ, n, hz, ho⟩ => ⟨τ, n, (h1 _ rfl).2 hz, ho⟩,
    fun ⟨τ, n, hz, ho⟩ => ⟨τ, n, (h1 _ rfl).1 hz, ho⟩⟩

/-- A plane that misses a ribbon graph cuts it in the empty row. -/
theorem isRowAt_nil {T : Figure C} {h : ℝ} (h1 : ∀ z ∈ T.1, z.1.2.2 ≠ h)
    (h2 : ∀ κ ∈ T.2, ∀ q, (κ.1 q).2.2 ≠ h) : IsRowAt T h [] :=
  isRowAt_iff_exists.2 ⟨⟨fun z hz hh => absurd hh (h1 z hz), h2⟩, [], rfl, List.Pairwise.nil,
    fun p X ε => by
      simp only [List.not_mem_nil, false_iff]
      rintro ⟨τ, n, hz, -⟩
      exact h1 _ hz rfl⟩

/-- A plane that cuts a ribbon graph in the empty row misses it. -/
theorem IsRowAt.ne_of_nil {T : Figure C} {h : ℝ} (H : IsRowAt T h [])
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ T.1) : z.1.2.2 ≠ h := by
  rintro rfl
  obtain ⟨⟨hr, -⟩, L, hw, -, hm⟩ := H
  rw [List.map_eq_nil_iff] at hw
  subst hw
  rcases lt_or_gt_of_ne (hr z hz rfl) with hlt | hgt
  · exact List.not_mem_nil ((hm (z.1.1, z.1.2.1) z.2.2.2 false).2
      ⟨z.2.1, z.2.2.1, hz, by simpa [outward] using hlt⟩)
  · exact List.not_mem_nil ((hm (z.1.1, z.1.2.1) z.2.2.2 true).2
      ⟨z.2.1, z.2.2.1, hz, by simpa [outward] using hgt⟩)

/-- A plane cuts two ribbon graphs, the first on the left of the second, in the row of the first
followed by the row of the second. -/
theorem IsRowAt.sup {T S : Figure C} {h : ℝ} {w w' : List (C × Bool)} (H : IsRowAt T h w)
    (H' : IsRowAt S h w')
    (hlt : ∀ z ∈ T.1, ∀ z' ∈ S.1, z.1.2.2 = h → z'.1.2.2 = h → z.1.2.1 < z'.1.2.1) :
    IsRowAt (T ⊔ S) h (w ++ w') := by
  obtain ⟨⟨hr, hc⟩, L, rfl, hL, hm⟩ := isRowAt_iff_exists.1 H
  obtain ⟨⟨hr', hc'⟩, L', rfl, hL', hm'⟩ := isRowAt_iff_exists.1 H'
  refine isRowAt_iff_exists.2 ⟨⟨?_, ?_⟩, L ++ L', List.map_append,
    List.pairwise_append.2 ⟨hL, hL', ?_⟩, ?_⟩
  · rintro z (hz | hz) hh
    exacts [hr z hz hh, hr' z hz hh]
  · rintro κ (hκ | hκ) q
    exacts [hc κ hκ q, hc' κ hκ q]
  · rintro ⟨p, X, ε⟩ ha ⟨p', X', ε'⟩ hb
    obtain ⟨τ, n, hz, -⟩ := (hm p X ε).1 ha
    obtain ⟨τ', n', hz', -⟩ := (hm' p' X' ε').1 hb
    exact hlt _ hz _ hz' rfl rfl
  · intro p X ε
    rw [List.mem_append, hm, hm']
    constructor
    · rintro (⟨τ, n, hz, ho⟩ | ⟨τ, n, hz, ho⟩)
      exacts [⟨τ, n, Or.inl hz, ho⟩, ⟨τ, n, Or.inr hz, ho⟩]
    · rintro ⟨τ, n, hz | hz, ho⟩
      exacts [Or.inl ⟨τ, n, hz, ho⟩, Or.inr ⟨τ, n, hz, ho⟩]

/-! ### Affine changes of coordinates -/

/-- The affine map of space that moves the second coordinate by `y ↦ c + d * y` and the height by
`t ↦ c' + d' * t`. -/
def stretch (c d c' d' : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, c + d * p.2.1, c' + d' * p.2.2)

/-- The derivative of the map `stretch c d c' d'`. -/
theorem fderiv_stretch (c d c' d' : ℝ) (p q : ℝ × ℝ × ℝ) :
    fderiv ℝ (stretch c d c' d') p q = (q.1, d * q.2.1, d' * q.2.2) := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => c + d * p.2.1)
      (d • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.const_smul d).const_add c
  have h2 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => c' + d' * p.2.2)
      (d' • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.const_smul d').const_add c'
  have h : HasFDerivAt (stretch c d c' d') _ p := hasFDerivAt_fst.prodMk (h1.prodMk h2)
  rw [h.fderiv]
  rfl

/-- The points of the ribbons of a graph moved by `stretch c d c' d'`. -/
theorem mem_map_stretch {T : Figure C} {c d c' d' : ℝ}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    z ∈ (T.map (stretch c d c' d')).1 ↔ ∃ p τ n X, (p, τ, n, X) ∈ T.1 ∧
      z = ((p.1, c + d * p.2.1, c' + d' * p.2.2), (τ.1, d * τ.2.1, d' * τ.2.2),
        (n.1, d * n.2.1, d' * n.2.2), X) := by
  simp only [Figure.map, mem_image, fderiv_stretch]
  constructor
  · rintro ⟨⟨p, τ, n, X⟩, hz, rfl⟩
    exact ⟨p, τ, n, X, hz, rfl⟩
  · rintro ⟨p, τ, n, X, hz, rfl⟩
    exact ⟨(p, τ, n, X), hz, rfl⟩

/-- An affine change of the second coordinate and of the height that keeps their directions carries
the row of a plane to the row of the moved plane. -/
theorem IsRowAt.map_stretch {T : Figure C} {h : ℝ} {w : List (C × Bool)} (H : IsRowAt T h w)
    {c d c' d' : ℝ} (hd : 0 < d) (hd' : 0 < d') :
    IsRowAt (T.map (stretch c d c' d')) (c' + d' * h) w := by
  obtain ⟨⟨hr, hc⟩, L, rfl, hL, hm⟩ := isRowAt_iff_exists.1 H
  have hinj : ∀ t, c' + d' * t = c' + d' * h → t = h := fun t ht =>
    mul_left_cancel₀ hd'.ne' (add_left_cancel ht)
  refine isRowAt_iff_exists.2 ⟨⟨?_, ?_⟩, L.map fun a => ((a.1.1, c + d * a.1.2), a.2),
    by simp [Function.comp_def],
    List.pairwise_map.2 (hL.imp fun hab => by simpa using mul_lt_mul_of_pos_left hab hd), ?_⟩
  · intro z hz hh
    obtain ⟨p, τ, n, X, hz', rfl⟩ := mem_map_stretch.1 hz
    exact mul_ne_zero hd'.ne' (hr (p, τ, n, X) hz' (hinj _ hh))
  · rintro _ ⟨κ, hκ, rfl⟩ q hq
    exact hc κ hκ q (hinj _ hq)
  · rintro ⟨x, y⟩ X ε
    have key : ∀ s : ℝ, 0 < outward ε * (d' * s) ↔ 0 < outward ε * s := fun s => by
      rw [mul_left_comm, mul_pos_iff_of_pos_left hd']
    rw [List.mem_map]
    constructor
    · rintro ⟨⟨⟨x, y⟩, Y, δ⟩, ha, he⟩
      simp only [Prod.mk.injEq] at he
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := he
      obtain ⟨τ, n, hz, ho⟩ := (hm (x, y) Y δ).1 ha
      exact ⟨_, _, mem_map_stretch.2 ⟨_, _, _, _, hz, rfl⟩, (key _).2 ho⟩
    · rintro ⟨_, _, hz, ho⟩
      obtain ⟨⟨x', y', t⟩, τ, n, Y, hz', he⟩ := mem_map_stretch.1 hz
      simp only [Prod.mk.injEq] at he
      obtain ⟨⟨rfl, rfl, ht⟩, rfl, -, rfl⟩ := he
      obtain rfl := hinj _ ht.symm
      exact ⟨((x, y'), X, ε), (hm _ _ _).2 ⟨τ, n, hz', (key _).1 ho⟩, rfl⟩

/-! ### Vertical layers -/

/-- Heights between the moved planes are moved heights between the planes. -/
theorem exists_height {a b c' d' t : ℝ} (hd' : 0 < d') (ht : t ∈ Icc (c' + d' * a) (c' + d' * b)) :
    ∃ h ∈ Icc a b, t = c' + d' * h := by
  refine ⟨(t - c') / d', ⟨?_, ?_⟩, by field_simp; ring⟩
  · rw [le_div_iff₀ hd']
    linarith [ht.1]
  · rw [div_le_iff₀ hd']
    linarith [ht.2]

/-- Flat ribbons stay flat under an affine change of the second coordinate and of the height. -/
theorem flat_map_stretch {T : Figure C} {a b c d c' d' : ℝ} (hd' : 0 < d')
    (H : ∀ z ∈ T.1, z.1.2.2 ∈ Icc a b → (z.1, z.2.1, (1, 0, 0), z.2.2.2) ∈ T.1) :
    ∀ z ∈ (T.map (stretch c d c' d')).1, z.1.2.2 ∈ Icc (c' + d' * a) (c' + d' * b) →
      (z.1, z.2.1, (1, 0, 0), z.2.2.2) ∈ (T.map (stretch c d c' d')).1 := by
  intro z hz ht
  obtain ⟨p, τ, n, X, hz', rfl⟩ := mem_map_stretch.1 hz
  obtain ⟨h, hh, he⟩ := exists_height hd' ht
  obtain rfl : p.2.2 = h := mul_left_cancel₀ hd'.ne' (add_left_cancel he)
  exact mem_map_stretch.2 ⟨p, τ, (1, 0, 0), X, H _ hz' hh, by simp⟩

/-- An affine change of the second coordinate and of the height carries vertical layers to vertical
layers. -/
theorem IsVertical.map_stretch {T : Figure C} {a b : ℝ} {w : List (C × Bool)}
    (H : IsVertical T a b w) {c d c' d' : ℝ} (hd : 0 < d) (hd' : 0 < d') :
    IsVertical (T.map (stretch c d c' d')) (c' + d' * a) (c' + d' * b) w := by
  obtain ⟨hab, hr, hf⟩ := H
  refine ⟨by gcongr, fun t ht => ?_, flat_map_stretch hd' hf⟩
  obtain ⟨h, hh, rfl⟩ := exists_height hd' ht
  exact (hr h hh).map_stretch hd hd'

/-- A vertical layer contains vertical layers. -/
theorem IsVertical.mono {T : Figure C} {a b a' b' : ℝ} {w : List (C × Bool)}
    (H : IsVertical T a b w) (ha : a ≤ a') (hab : a' ≤ b') (hb : b' ≤ b) : IsVertical T a' b' w :=
  ⟨hab, fun h hh => H.2.1 h (Icc_subset_Icc ha hb hh),
    fun z hz hh => H.2.2 z hz (Icc_subset_Icc ha hb hh)⟩

/-- Two vertical layers, one above the other, form a vertical layer. -/
theorem IsVertical.trans {T : Figure C} {a b c : ℝ} {w w' : List (C × Bool)}
    (H : IsVertical T a b w) (H' : IsVertical T b c w') : IsVertical T a c w := by
  obtain rfl : w = w' :=
    (H.2.1 b ⟨H.1, le_rfl⟩).unique (H'.2.1 b ⟨le_rfl, H'.1⟩)
  refine ⟨H.1.trans H'.1, fun h hh => ?_, fun z hz hh => ?_⟩
  · rcases le_total h b with hb | hb
    exacts [H.2.1 h ⟨hh.1, hb⟩, H'.2.1 h ⟨hb, hh.2⟩]
  · rcases le_total z.1.2.2 b with hb | hb
    exacts [H.2.2 z hz ⟨hh.1, hb⟩, H'.2.2 z hz ⟨hb, hh.2⟩]

/-- A vertical layer depends only on the points and coupons in it. -/
theorem IsVertical.congr {T S : Figure C} {a b : ℝ} {w : List (C × Bool)} (H : IsVertical T a b w)
    (h1 : ∀ z, z.1.2.2 ∈ Icc a b → (z ∈ S.1 ↔ z ∈ T.1))
    (h2 : ∀ κ ∈ S.2, (∃ q, (κ.1 q).2.2 ∈ Icc a b) → κ ∈ T.2) : IsVertical S a b w :=
  ⟨H.1, fun h hh => (H.2.1 h hh).congr (fun z hz => h1 z (hz ▸ hh))
      fun κ hκ ⟨q, hq⟩ => h2 κ hκ ⟨q, hq ▸ hh⟩,
    fun z hz hh => (h1 (z.1, z.2.1, (1, 0, 0), z.2.2.2) hh).2 (H.2.2 z ((h1 z hh).1 hz) hh)⟩

/-! ### Parts of a plane -/

/-- The part of a moved graph in a region is the moved part in the preimage of the region. -/
theorem part_map (T : Figure C) (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (R : Set (ℝ × ℝ × ℝ)) :
    part (T.map h) R = (part T (h ⁻¹' R)).map h := by
  refine Prod.ext ?_ ?_
  · ext z
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hz⟩
      exact ⟨w, ⟨hw, hz⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hz⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, hz⟩
  · ext κ
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hz⟩
      exact ⟨w, ⟨hw, hz⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hz⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, hz⟩

/-- The two walls of a slice cut a horizontal plane into three parts, in which the rows are put one
after the other. -/
theorem isRowAt_of_walls {T : Figure C} {a b h u v : ℝ} (hh : h ∈ Icc a b) {f g : ℝ → ℝ}
    (hu : f h = u) (hv : g h = v) (huv : u < v)
    (hw : ∀ p : ℝ × ℝ × ℝ, p.2.2 ∈ Icc a b → p.2.1 = f p.2.2 ∨ p.2.1 = g p.2.2 →
      (∀ z ∈ T.1, z.1 ≠ p) ∧ ∀ κ ∈ T.2, ∀ q, κ.1 q ≠ p) {w₁ w₂ w₃ : List (C × Bool)}
    (h1 : IsRowAt (part T {p | p.2.2 ∈ Icc a b ∧ p.2.1 < f p.2.2}) h w₁)
    (h2 : IsRowAt (part T {p | p.2.2 ∈ Icc a b ∧ f p.2.2 < p.2.1 ∧ p.2.1 < g p.2.2}) h w₂)
    (h3 : IsRowAt (part T {p | p.2.2 ∈ Icc a b ∧ g p.2.2 < p.2.1}) h w₃) :
    IsRowAt T h (w₁ ++ w₂ ++ w₃) := by
  subst hu hv
  have h12 := h1.sup h2 fun z hz z' hz' hzh hzh' => by
    have e1 : z.1.2.1 < f z.1.2.2 := hz.2.2
    have e2 : f z'.1.2.2 < z'.1.2.1 := hz'.2.2.1
    rw [hzh] at e1
    rw [hzh'] at e2
    exact e1.trans e2
  refine (h12.sup h3 fun z hz z' hz' hzh hzh' => ?_).congr (fun z hz => ?_) fun κ hκ ⟨q, hq⟩ => ?_
  · have e3 : g z'.1.2.2 < z'.1.2.1 := hz'.2.2
    rw [hzh'] at e3
    rcases hz with hz | hz
    · have e1 : z.1.2.1 < f z.1.2.2 := hz.2.2
      rw [hzh] at e1
      exact (e1.trans huv).trans e3
    · have e2 : z.1.2.1 < g z.1.2.2 := hz.2.2.2
      rw [hzh] at e2
      exact e2.trans e3
  · constructor
    · intro hzT
      have hzh : z.1.2.2 ∈ Icc a b := by rwa [hz]
      have hf : z.1.2.1 ≠ f z.1.2.2 := fun e => (hw z.1 hzh (Or.inl e)).1 z hzT rfl
      have hg : z.1.2.1 ≠ g z.1.2.2 := fun e => (hw z.1 hzh (Or.inr e)).1 z hzT rfl
      rcases lt_or_gt_of_ne hf with e | e
      · exact Or.inl (Or.inl ⟨hzT, hzh, e⟩)
      rcases lt_or_gt_of_ne hg with e' | e'
      exacts [Or.inl (Or.inr ⟨hzT, hzh, e, e'⟩), Or.inr ⟨hzT, hzh, e'⟩]
    · rintro ((hz' | hz') | hz')
      exacts [hz'.1, hz'.1, hz'.1]
  · have hqh : (κ.1 q).2.2 ∈ Icc a b := by rwa [hq]
    have hf : (κ.1 q).2.1 ≠ f (κ.1 q).2.2 := fun e => (hw (κ.1 q) hqh (Or.inl e)).2 κ hκ q rfl
    have hg : (κ.1 q).2.1 ≠ g (κ.1 q).2.2 := fun e => (hw (κ.1 q) hqh (Or.inr e)).2 κ hκ q rfl
    rcases lt_or_gt_of_ne hf with e | e
    · exact Or.inl (Or.inl ⟨hκ, q, hqh, e⟩)
    rcases lt_or_gt_of_ne hg with e' | e'
    exacts [Or.inl (Or.inr ⟨hκ, q, hqh, e, e'⟩), Or.inr ⟨hκ, q, hqh, e'⟩]

end Published2.RibbonSlices

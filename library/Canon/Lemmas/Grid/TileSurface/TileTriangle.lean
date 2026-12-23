/-
Lemmas only: crossings of three free tiles on a common column, whose rows run round a triangle,
with any other tile.
-/
import Canon.Lemmas.Grid.TileSurface.BorderedTiles

/-!
# Three tiles round a triangle of rows

Let `R` be tiles none of which has a corner inside another, no two with the same pair of columns
or of rows.  Let three of them share the column `a`, their rows running round three rows with
signs.  The signed number of them crossing a tile `t` is then known as soon as it is known for
the tiles with an end at `a`: it is the winding number times a coboundary on the columns, up to
the wrap of `t` (`Grid.sum_triangle_eq`).

## Main definitions

* `Grid.ArcNested`: containment of cyclic intervals, read off the ends.
* `Grid.tileWrap`: whether a cyclic interval passes from the last index to the first.
* `Grid.CrossesAtEnd`: crossing of two tiles with a common end, read off the rows.
-/

open Finset

namespace Grid

variable {M : ℕ} {E : Type*}

/-- The interval from `B` to `T` lies in the one from `b` to `t`, read off the ends. -/
def ArcNested (B T b t : Fin M) : Prop :=
  (B = b ∨ InOpenArc b t B) ∧ (T = t ∨ InOpenArc b t T) ∧ ¬ InOpenArc B T b

instance (B T b t : Fin M) : Decidable (ArcNested B T b t) := by
  unfold ArcNested; infer_instance

/-- The cyclic interval from `a` to `b` passes from the last index to the first. -/
def tileWrap (a b : Fin M) : ℤ := if b < a then 1 else 0

/-- Containment of intervals in terms of their ends. -/
theorem inTileArc_subset_iff {B T b t : Fin M} (h : B ≠ T) (h' : b ≠ t) :
    (∀ i, InTileArc B T i → InTileArc b t i) ↔ ArcNested B T b t := by
  constructor
  · intro hs
    have h1 := hs T (Or.inr rfl)
    have h2 := hs b
    unfold ArcNested InTileArc InOpenArc at *
    omega
  · intro hn i hi
    unfold ArcNested InTileArc InOpenArc at *
    omega

/-- The indicator of an interval through the order of its ends. -/
theorem inTileArc_eq (a b j : Fin M) (h : a ≠ b) :
    (if InTileArc a b j then 1 else 0 : ℤ) =
      (if j ≤ b then 1 else 0) - (if j ≤ a then 1 else 0) + tileWrap a b := by
  unfold InTileArc InOpenArc tileWrap
  split_ifs <;> omega

/-- Crossing in terms of the ends, for a family without two equal column pairs. -/
theorem tileCrosses_iff {R : E → RectB M}
    (hcol : ∀ s t, (R s).left = (R t).left → (R s).right = (R t).right → s = t) (s t : E) :
    TileCrosses R s t ↔ ArcNested (R s).left (R s).right (R t).left (R t).right ∧
      ArcNested (R t).bottom (R t).top (R s).bottom (R s).top ∧ s ≠ t := by
  have hU : tileU (R s) ⊆ tileU (R t) ↔
      ArcNested (R s).left (R s).right (R t).left (R t).right := by
    rw [← inTileArc_subset_iff (R s).left_ne_right (R t).left_ne_right]
    simp [subset_iff, tileU]
  have hV : tileV (R t) ⊆ tileV (R s) ↔
      ArcNested (R t).bottom (R t).top (R s).bottom (R s).top := by
    rw [← inTileArc_subset_iff (R t).bottom_ne_top (R s).bottom_ne_top]
    simp [subset_iff, tileV]
  unfold TileCrosses
  rw [hU, hV]
  refine and_congr_right fun h1 => and_congr_right fun _ => ⟨?_, fun hst => Or.inl fun he => ?_⟩
  · rintro h rfl
    exact h.elim (fun e => e rfl) fun e => e rfl
  · have h2 : ArcNested (R t).left (R t).right (R s).left (R s).right := by
      rw [← inTileArc_subset_iff (R t).left_ne_right (R s).left_ne_right]
      intro i hi
      have : i ∈ tileU (R t) := mem_filter.2 ⟨mem_univ i, hi⟩
      rw [← he] at this
      exact (mem_filter.1 this).2
    refine hst (hcol s t ?_ ?_) <;>
      · have := (R s).left_ne_right
        have := (R t).left_ne_right
        unfold ArcNested InOpenArc at h1 h2
        omega

/-- Two tiles with a common end at the column `a` cross when `a` is the same end of both and the
rows of the second lie in those of the first. -/
def CrossesAtEnd (R : E → RectB M) (a : Fin M) (s t : E) : Prop :=
  ((R s).left = a ↔ (R t).left = a) ∧
    ArcNested (R t).bottom (R t).top (R s).bottom (R s).top ∧ s ≠ t

instance [DecidableEq E] (R : E → RectB M) (a : Fin M) (s t : E) :
    Decidable (CrossesAtEnd R a s t) := by
  unfold CrossesAtEnd; infer_instance

variable {R : E → RectB M}
  (hfree : ∀ s t p, IsTileCorner (R t) p → ¬ InTileBlock (R s) p)
  (hcol : ∀ s t, (R s).left = (R t).left → (R s).right = (R t).right → s = t)
  (hrow : ∀ s t, (R s).bottom = (R t).bottom → (R s).top = (R t).top → s = t)

include hfree hrow in
/-- When the rows of `t` lie properly in those of `s`, no end of `t` lies inside `s`. -/
theorem not_inOpenArc_of_nested {s t : E} (hst : s ≠ t)
    (h : ArcNested (R t).bottom (R t).top (R s).bottom (R s).top) :
    ¬ InOpenArc (R s).left (R s).right (R t).left ∧
      ¬ InOpenArc (R s).left (R s).right (R t).right := by
  obtain ⟨hB, hT, -⟩ := h
  by_cases hBo : InOpenArc (R s).bottom (R s).top (R t).bottom
  · exact ⟨fun hl => hfree s t (_, _) (Or.inl rfl) ⟨hl, hBo⟩,
      fun hr => hfree s t (_, _) (Or.inr (Or.inr (Or.inr rfl))) ⟨hr, hBo⟩⟩
  · have hTo : InOpenArc (R s).bottom (R s).top (R t).top :=
      hT.resolve_left fun hT' => hst (hrow s t (hB.resolve_right hBo).symm hT'.symm)
    exact ⟨fun hl => hfree s t (_, _) (Or.inr (Or.inr (Or.inl rfl))) ⟨hl, hTo⟩,
      fun hr => hfree s t (_, _) (Or.inr (Or.inl rfl)) ⟨hr, hTo⟩⟩

include hfree hcol hrow in
/-- Crossing of two tiles with a common end is read off the rows. -/
theorem tileCrosses_iff_crossesAtEnd {a : Fin M} {s t : E}
    (hs : (R s).left = a ∨ (R s).right = a) (ht : (R t).left = a ∨ (R t).right = a) :
    TileCrosses R s t ↔ CrossesAtEnd R a s t := by
  rw [tileCrosses_iff hcol]
  have h1 := (R s).left_ne_right
  have h2 := (R t).left_ne_right
  constructor
  · rintro ⟨hU, hV, hst⟩
    refine ⟨?_, hV, hst⟩
    unfold ArcNested InOpenArc at hU
    omega
  · rintro ⟨hside, hV, hst⟩
    obtain ⟨h3, h4⟩ := not_inOpenArc_of_nested hfree hrow hst hV
    refine ⟨?_, hV, hst⟩
    unfold ArcNested InOpenArc at *
    omega

include hfree hrow in
/-- A tile through the column `a` contains the columns of a tile at `a` whose rows contain its
own. -/
theorem nested_of_inOpenArc {a : Fin M} {s t : E} (hs : (R s).left = a ∨ (R s).right = a)
    (ha : InOpenArc (R t).left (R t).right a)
    (hV : ArcNested (R t).bottom (R t).top (R s).bottom (R s).top) :
    ArcNested (R s).left (R s).right (R t).left (R t).right := by
  have hst : s ≠ t := by
    rintro rfl
    have := (R s).left_ne_right
    unfold InOpenArc at ha
    omega
  obtain ⟨h3, h4⟩ := not_inOpenArc_of_nested hfree hrow hst hV
  have h1 := (R s).left_ne_right
  have h2 := (R t).left_ne_right
  unfold ArcNested InOpenArc at *
  omega

include hfree hrow in
/-- A tile at `a` has no columns inside a tile whose interval misses `a`. -/
theorem not_nested_of_not_mem {a : Fin M} {s t : E} (hs : (R s).left = a ∨ (R s).right = a)
    (ha : ¬ InOpenArc (R t).left (R t).right a) (h1 : (R t).left ≠ a) (h2 : (R t).right ≠ a) :
    ¬ (ArcNested (R s).left (R s).right (R t).left (R t).right ∧
      ArcNested (R t).bottom (R t).top (R s).bottom (R s).top) := by
  rintro ⟨hU, hV⟩
  have hst : s ≠ t := by rintro rfl; exact hs.elim h1 h2
  have := not_inOpenArc_of_nested hfree hrow hst hV
  have h3 := (R s).left_ne_right
  unfold ArcNested InOpenArc at *
  omega

section Triangle

variable {a : Fin M} (b : Fin 3 → Fin M) {e : Fin 3 → E} {ε : Fin 3 → ℤ}
  (he : ∀ i, (R (e i)).left = a ∨ (R (e i)).right = a)
  (hb : ∀ i, (ε i = 1 ∧ (R (e i)).bottom = b i ∧ (R (e i)).top = b (i + 1)) ∨
    (ε i = -1 ∧ (R (e i)).top = b i ∧ (R (e i)).bottom = b (i + 1)))

/-- The winding number of three signed row intervals. -/
def windingSum (R : E → RectB M) (e : Fin 3 → E) (ε : Fin 3 → ℤ) : ℤ :=
  ∑ i, ε i * tileWrap (R (e i)).bottom (R (e i)).top

include hb in
/-- Signed intervals round a triangle cover every index as often as they wind. -/
theorem sum_inTileArc_eq_windingSum (j : Fin M) :
    ∑ i, ε i * (if InTileArc (R (e i)).bottom (R (e i)).top j then 1 else 0) =
      windingSum R e ε := by
  have h : ∀ i, ε i * (if InTileArc (R (e i)).bottom (R (e i)).top j then 1 else 0) =
      ε i * tileWrap (R (e i)).bottom (R (e i)).top +
        ((if j ≤ b (i + 1) then 1 else 0) - (if j ≤ b i then 1 else 0)) := by
    intro i
    rw [inTileArc_eq _ _ j (R (e i)).bottom_ne_top]
    rcases hb i with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rw [h1, h2, h3] <;> ring
  rw [sum_congr rfl fun i _ => h i, sum_add_distrib, windingSum, add_eq_left, sum_sub_distrib,
    sub_eq_zero]
  exact Equiv.sum_comp (Equiv.addRight (1 : Fin 3)) fun i => if j ≤ b i then (1 : ℤ) else 0

/-- The step of the potential of a triangle at its column. -/
def stepAt (atLeft : Bool) (k : ℤ) (a c : Fin M) : ℤ :=
  if atLeft then (if a < c then k else 0) else (if a ≤ c then k else 0)

variable [DecidableEq E]

include hfree hcol hrow he hb in
/-- **Crossings of a triangle.**  If on the tiles with an end at `a` the signed crossings with
the triangle, corrected by `d` at its own tiles, give the winding number at one of the two
ends, then on every tile they give the winding number times the wrap plus a coboundary. -/
theorem sum_triangle_eq (d : Fin 3 → ℤ) (atLeft : Bool)
    (hloc : ∀ t, ((R t).left = a ∨ (R t).right = a) →
      ∑ i, ε i * ((if CrossesAtEnd R a (e i) t then 1 else 0) + if e i = t then d i else 0) =
        windingSum R e ε * if atLeft then (if (R t).left = a then 1 else 0)
          else (if (R t).right = a then 1 else 0))
    (t : E) :
    ∑ i, ε i * ((if TileCrosses R (e i) t then 1 else 0) + if e i = t then d i else 0) =
      windingSum R e ε * tileWrap (R t).left (R t).right +
        stepAt atLeft (windingSum R e ε) a (R t).right - stepAt atLeft (windingSum R e ε) a (R t).left := by
  set k := windingSum R e ε with hk
  have hlr := (R t).left_ne_right
  by_cases hend : (R t).left = a ∨ (R t).right = a
  · have h : ∀ i, TileCrosses R (e i) t ↔ CrossesAtEnd R a (e i) t := fun i =>
      tileCrosses_iff_crossesAtEnd hfree hcol hrow (he i) hend
    simp only [h]
    rw [hloc t hend]
    unfold tileWrap stepAt
    split_ifs <;> omega
  rw [not_or] at hend
  obtain ⟨hl, hr⟩ := hend
  have hne : ∀ i, e i ≠ t := fun i h => (he i).elim (h ▸ hl) (h ▸ hr)
  by_cases hin : InOpenArc (R t).left (R t).right a
  · have h : ∀ i, TileCrosses R (e i) t ↔
        InTileArc (R (e i)).bottom (R (e i)).top (R t).top := by
      intro i
      rw [tileCrosses_iff hcol]
      constructor
      · exact fun hc => (inTileArc_subset_iff (R t).bottom_ne_top (R (e i)).bottom_ne_top).2
          hc.2.1 _ (Or.inr rfl)
      · intro hT
        have hb' : ¬ InOpenArc (R t).bottom (R t).top (R (e i)).bottom := fun h' =>
          (he i).elim (fun h'' => hfree t (e i) (_, _) (Or.inl rfl) ⟨h''.symm ▸ hin, h'⟩)
            fun h'' => hfree t (e i) (_, _) (Or.inr (Or.inr (Or.inr rfl))) ⟨h''.symm ▸ hin, h'⟩
        have ht' : ¬ InOpenArc (R t).bottom (R t).top (R (e i)).top := fun h' =>
          (he i).elim
            (fun h'' => hfree t (e i) (_, _) (Or.inr (Or.inr (Or.inl rfl))) ⟨h''.symm ▸ hin, h'⟩)
            fun h'' => hfree t (e i) (_, _) (Or.inr (Or.inl rfl)) ⟨h''.symm ▸ hin, h'⟩
        have hV : ArcNested (R t).bottom (R t).top (R (e i)).bottom (R (e i)).top := by
          have := (R t).bottom_ne_top
          have := (R (e i)).bottom_ne_top
          unfold ArcNested InTileArc InOpenArc at *
          omega
        exact ⟨nested_of_inOpenArc hfree hrow (he i) hin hV, hV, hne i⟩
    simp only [h, hne, if_false, add_zero]
    rw [sum_inTileArc_eq_windingSum b hb]
    unfold InOpenArc at hin
    unfold tileWrap stepAt
    split_ifs <;> omega
  · have h : ∀ i, ¬ TileCrosses R (e i) t := fun i hc => by
      rw [tileCrosses_iff hcol] at hc
      exact not_nested_of_not_mem hfree hrow (he i) hin hl hr ⟨hc.1, hc.2.1⟩
    simp only [h, hne, if_false, add_zero, mul_zero, sum_const_zero]
    unfold InOpenArc at hin
    unfold tileWrap stepAt
    split_ifs <;> omega

end Triangle

end Grid

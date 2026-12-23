/-
The geometry of a flat convex tile swept by a move.
-/
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.ContinuousAffineMap

/-!
# The tile of an elementary move

An elementary move of a polygonal link changes it along the rim of a flat convex tile, a triangle
in the applications.  The tile is given by an affine functional vanishing on its plane and three
affine functionals that are nonnegative on it.  A curve of small translations takes every point
off the plane and every segment off the rim.

## Main definitions

* `LinkHomotopy.Sweep`: the data of a tile, with such a curve of translations.
* `LinkHomotopy.Sweep.crossing`: the point where the line through two points meets the plane.
* `LinkHomotopy.Sweep.Good`: segments in general position with respect to the tile.
-/

open Set Filter Metric
open scoped Topology

namespace LinkHomotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A flat convex tile with a point in its relative interior, and a curve of small translations
in general position. -/
structure Sweep (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The functional vanishing on the plane of the tile. -/
  height : E →ᴬ[ℝ] ℝ
  /-- The functionals that are nonnegative on the tile. -/
  side : Fin 3 → E →ᴬ[ℝ] ℝ
  /-- A point in the relative interior of the tile. -/
  centre : E
  /-- The small translations. -/
  germ : ℝ → E
  height_centre : height centre = 0
  side_centre : ∀ k, 0 < side k centre
  germ_tendsto : Tendsto germ (𝓝[>] 0) (𝓝 0)
  height_germ : ∀ᶠ ε in 𝓝[>] 0, height.contLinear (germ ε) < 0
  germ_generic : ∀ l : E →L[ℝ] ℝ, l ≠ 0 → ∀ᶠ ε in 𝓝[>] 0, l (germ ε) ≠ 0

/-- An affine functional at a translated point. -/
theorem apply_add_eq (f : E →ᴬ[ℝ] ℝ) (x v : E) : f (x + v) = f x + f.contLinear v := by
  rw [add_comm x v, ← vadd_eq_add, f.map_vadd, vadd_eq_add, add_comm]

/-- An affine functional at a point of a line. -/
theorem apply_line_eq (f : E →ᴬ[ℝ] ℝ) (x y : E) (t : ℝ) :
    f (x + t • (y - x)) = f x + t * (f y - f x) := by
  have h := apply_add_eq f x (y - x)
  rw [add_sub_cancel] at h
  rw [apply_add_eq, map_smul, smul_eq_mul, h, add_sub_cancel_left]

/-- An affine functional on a segment takes values between those at its ends. -/
theorem apply_mem_segment (f : E →ᴬ[ℝ] ℝ) {x y z : E} (hz : z ∈ segment ℝ x y) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ z = a • x + b • y ∧ f z = a * f x + b * f y := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  refine ⟨a, b, ha, hb, hab, rfl, ?_⟩
  have : a • x + b • y = x + b • (y - x) := by
    rw [show a = 1 - b by linarith]; module
  rw [this, apply_line_eq, show a = 1 - b by linarith]
  ring

/-- The half space where an affine functional is negative is convex. -/
theorem convex_neg (f : E →ᴬ[ℝ] ℝ) : Convex ℝ {z | f z < 0} :=
  convex_iff_segment_subset.2 fun x hx y hy z hz => by
    obtain ⟨a, b, ha, hb, hab, -, h⟩ := apply_mem_segment f hz
    simp only [mem_ofPred_eq] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; subst hab; simpa [h] using hy
    · nlinarith [mul_neg_of_pos_of_neg ha' hx, mul_nonpos_of_nonneg_of_nonpos hb hy.le]

/-- The half space where an affine functional is positive is convex. -/
theorem convex_pos (f : E →ᴬ[ℝ] ℝ) : Convex ℝ {z | 0 < f z} :=
  convex_iff_segment_subset.2 fun x hx y hy z hz => by
    obtain ⟨a, b, ha, hb, hab, -, h⟩ := apply_mem_segment f hz
    simp only [mem_ofPred_eq] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; subst hab; simpa [h] using hy
    · nlinarith [mul_pos ha' hx, mul_nonneg hb hy.le]

/-- A closed lower half space, cut down on its boundary by a convex condition, is convex. -/
theorem convex_nonpos_inter (f : E →ᴬ[ℝ] ℝ) {P : Set E} (hP : Convex ℝ P) :
    Convex ℝ {z | f z < 0 ∨ f z = 0 ∧ z ∈ P} := by
  refine convex_iff_segment_subset.2 fun x hx y hy z hz => ?_
  obtain ⟨a, b, ha, hb, hab, rfl, h⟩ := apply_mem_segment f hz
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [zero_add] at hab; subst hab; simpa using hy
  rcases eq_or_lt_of_le hb with rfl | hb'
  · rw [add_zero] at hab; subst hab; simpa using hx
  simp only [mem_ofPred_eq] at hx hy ⊢
  rcases hx with hx | ⟨hx, hxP⟩ <;> rcases hy with hy | ⟨hy, hyP⟩
  · exact Or.inl (by rw [h]; nlinarith [mul_neg_of_pos_of_neg ha' hx, mul_neg_of_pos_of_neg hb' hy])
  · exact Or.inl (by rw [h, hy]; nlinarith [mul_neg_of_pos_of_neg ha' hx])
  · exact Or.inl (by rw [h, hx]; nlinarith [mul_neg_of_pos_of_neg hb' hy])
  · exact Or.inr ⟨by rw [h, hx, hy]; ring, hP hxP hyP ha hb hab⟩

namespace Sweep

variable (S : Sweep E)

/-- The tile. -/
def tile : Set E := {z | S.height z = 0 ∧ ∀ k, 0 ≤ S.side k z}

/-- The points where all three side functionals are positive. -/
def inner : Set E := {z | ∀ k, 0 < S.side k z}

/-- The rim of the tile. -/
def rim : Set E := {z | z ∈ S.tile ∧ ∃ k, S.side k z = 0}

/-- The intersection of the line through two points with the plane of the tile. -/
noncomputable def crossing (x y : E) : E :=
  x + (S.height x / (S.height x - S.height y)) • (y - x)

/-- The points `x` and `y` are off the plane and their segment misses the sides of the tile. -/
def Good (x y : E) : Prop :=
  S.height x ≠ 0 ∧ S.height y ≠ 0 ∧
    (S.height x * S.height y < 0 → ∀ k, S.side k (S.crossing x y) ≠ 0)

/-- The tile is closed. -/
theorem isClosed_tile : IsClosed S.tile :=
  (isClosed_eq S.height.continuous continuous_const).inter <| by
    change IsClosed {z : E | ∀ k, 0 ≤ S.side k z}
    simp only [ofPred_forall]
    exact isClosed_iInter fun k => isClosed_le continuous_const (S.side k).continuous

/-- The tile is convex. -/
theorem convex_tile : Convex ℝ S.tile :=
  convex_iff_segment_subset.2 fun x hx y hy z hz => by
    refine ⟨?_, fun k => ?_⟩
    · obtain ⟨a, b, -, -, -, -, h⟩ := apply_mem_segment S.height hz
      rw [h, hx.1, hy.1]; ring
    · obtain ⟨a, b, ha, hb, -, -, h⟩ := apply_mem_segment (S.side k) hz
      rw [h]
      exact add_nonneg (mul_nonneg ha (hx.2 k)) (mul_nonneg hb (hy.2 k))

/-- The relative interior of the tile is convex. -/
theorem convex_inner : Convex ℝ S.inner := by
  simp only [inner, ofPred_forall]
  exact convex_iInter fun k => convex_pos (S.side k)

/-- The centre lies on the tile. -/
theorem centre_mem_tile : S.centre ∈ S.tile :=
  ⟨S.height_centre, fun k => (S.side_centre k).le⟩

/-- The rim lies on the tile. -/
theorem rim_subset_tile : S.rim ⊆ S.tile := fun _ h => h.1

/-- A point of the plane with positive sides is on the tile. -/
theorem mem_tile_of_mem_inner {z : E} (hz : S.height z = 0) (hi : z ∈ S.inner) : z ∈ S.tile :=
  ⟨hz, fun k => (hi k).le⟩

/-- A point with positive sides is off the rim. -/
theorem notMem_rim_of_mem_inner {z : E} (hi : z ∈ S.inner) : z ∉ S.rim :=
  fun ⟨_, k, hk⟩ => (hi k).ne' hk

/-- The crossing point is on the plane. -/
theorem height_crossing {x y : E} (h : S.height x ≠ S.height y) :
    S.height (S.crossing x y) = 0 := by
  have h' : S.height x - S.height y ≠ 0 := sub_ne_zero.2 h
  rw [crossing, apply_line_eq]
  field_simp
  ring

/-- The crossing point does not depend on the order of the two points. -/
theorem crossing_comm {x y : E} (h : S.height x ≠ S.height y) :
    S.crossing y x = S.crossing x y := by
  have h₁ : S.height x - S.height y ≠ 0 := sub_ne_zero.2 h
  have : S.height y / (S.height y - S.height x) = 1 - S.height x / (S.height x - S.height y) := by
    rw [← neg_sub (S.height x) (S.height y)]
    field_simp
    ring
  rw [crossing, crossing, this]
  module

/-- A point of a segment on the plane is the crossing point. -/
theorem eq_crossing {x y z : E} (h : S.height x ≠ S.height y) (hz : z ∈ segment ℝ x y)
    (hz0 : S.height z = 0) : z = S.crossing x y := by
  obtain ⟨a, b, -, -, hab, rfl, hf⟩ := apply_mem_segment S.height hz
  have h₁ : S.height x - S.height y ≠ 0 := sub_ne_zero.2 h
  have hb : b = S.height x / (S.height x - S.height y) := by
    rw [eq_div_iff h₁]
    rw [hz0, show a = 1 - b by linarith] at hf
    linarith
  rw [crossing, ← hb, show a = 1 - b by linarith]
  module

/-- The crossing point of a segment whose ends are on opposite sides is on the segment. -/
theorem crossing_mem_segment {x y : E} (h : S.height x * S.height y < 0) :
    S.crossing x y ∈ segment ℝ x y := by
  rw [segment_eq_image', crossing]
  refine ⟨_, ⟨?_, ?_⟩, rfl⟩
  all_goals rcases mul_neg_iff.1 h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact div_nonneg hx.le (by linarith)
  · exact div_nonneg_of_nonpos hx.le (by linarith)
  · rw [div_le_one (by linarith)]; linarith
  · rw [div_le_one_of_neg (by linarith)]; linarith

/-- A segment in general position misses the rim. -/
theorem Good.disjoint_rim {S : Sweep E} {x y : E} (h : S.Good x y) :
    Disjoint (segment ℝ x y) S.rim := by
  refine Set.disjoint_left.2 fun z hz ⟨⟨hz0, _⟩, k, hk⟩ => ?_
  obtain ⟨a, b, ha, hb, hab, -, hf⟩ := apply_mem_segment S.height hz
  rcases lt_or_gt_of_ne h.1 with hx | hx <;> rcases lt_or_gt_of_ne h.2.1 with hy | hy
  · exact (convex_neg S.height).segment_subset hx hy hz |>.ne hz0
  · exact h.2.2 (mul_neg_of_neg_of_pos hx hy) k
      (S.eq_crossing (hx.trans hy).ne hz hz0 ▸ hk)
  · exact h.2.2 (mul_neg_of_pos_of_neg hx hy) k
      (S.eq_crossing (hy.trans hx).ne' hz hz0 ▸ hk)
  · exact (convex_pos S.height).segment_subset hx hy hz |>.ne' hz0

/-- General position is symmetric. -/
theorem Good.symm {S : Sweep E} {x y : E} (h : S.Good x y) : S.Good y x :=
  ⟨h.2.1, h.1, fun hm k => by
    have hm' : S.height x * S.height y < 0 := by rwa [mul_comm]
    rw [S.crossing_comm fun e => ?_]
    · exact h.2.2 hm' k
    · rw [e] at hm'; exact absurd hm' (mul_self_nonneg _).not_gt⟩

/-- A translation takes a point that is above the plane, or not, to one above or below it. -/
theorem eventually_height (x : E) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (S.height x ≤ 0 → S.height (x + S.germ ε) < 0) ∧
      (0 < S.height x → 0 < S.height (x + S.germ ε)) := by
  have ht : Tendsto (fun ε => S.height (x + S.germ ε)) (𝓝[>] 0) (𝓝 (S.height x)) := by
    simpa [Function.comp_def] using
      (S.height.continuous.tendsto _).comp (S.germ_tendsto.const_add x)
  by_cases hx : 0 < S.height x
  · filter_upwards [ht.eventually_const_lt hx] with ε hε
    exact ⟨fun h => absurd h (not_le_of_gt hx), fun _ => hε⟩
  · filter_upwards [S.height_germ] with ε hε
    exact ⟨fun h => by rw [apply_add_eq]; linarith, fun h => absurd h hx⟩

/-- A translated pair of points is eventually in general position. -/
theorem eventually_good (x y : E) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), S.Good (x + S.germ ε) (y + S.germ ε) := by
  by_cases hxy : S.height x = S.height y
  · filter_upwards [S.eventually_height x, S.eventually_height y] with ε hx hy
    rcases le_or_gt (S.height x) 0 with h | h
    · have h₁ := hx.1 h; have h₂ := hy.1 (hxy ▸ h)
      exact ⟨h₁.ne, h₂.ne, fun hm => absurd hm (mul_pos_of_neg_of_neg h₁ h₂).not_gt⟩
    · have h₁ := hx.2 h; have h₂ := hy.2 (hxy ▸ h)
      exact ⟨h₁.ne', h₂.ne', fun hm => absurd hm (mul_pos h₁ h₂).not_gt⟩
  set D := S.height x - S.height y
  have hD : D ≠ 0 := sub_ne_zero.2 hxy
  set z := S.crossing x y
  -- the crossing of the translated segment moves linearly in the translation
  let P : E →L[ℝ] E := ContinuousLinearMap.id ℝ E +
    (S.height.contLinear).smulRight (D⁻¹ • (y - x))
  have hP : ∀ v, S.crossing (x + v) (y + v) = z + P v := by
    intro v
    simp only [crossing, apply_add_eq, z, P, add_apply, ContinuousLinearMap.coe_id', id_eq,
      ContinuousLinearMap.smulRight_apply, smul_smul]
    rw [show y + v - (x + v) = y - x by abel,
      show S.height x + S.height.contLinear v - (S.height y + S.height.contLinear v) = D by ring,
      show S.height x - S.height y = D from rfl, add_div, div_eq_mul_inv (S.height.contLinear v)]
    module
  have hk : ∀ k, ∀ᶠ ε in 𝓝[>] (0 : ℝ), S.side k (z + P (S.germ ε)) ≠ 0 := by
    intro k
    have ht : Tendsto (fun ε => S.side k (z + P (S.germ ε))) (𝓝[>] 0) (𝓝 (S.side k z)) := by
      simpa [Function.comp_def] using ((S.side k).continuous.tendsto _).comp
        (((P.continuous.tendsto 0).comp S.germ_tendsto).const_add z)
    by_cases hz : S.side k z = 0
    swap
    · exact ht.eventually_ne hz
    have hl : (S.side k).contLinear.comp P ≠ 0 := by
      intro hl
      -- along the plane the functional would be constant, so it would vanish at the centre
      have hc := apply_add_eq (S.side k) z (S.centre - z)
      have hh := apply_add_eq S.height z (S.centre - z)
      rw [add_sub_cancel, hz, zero_add] at hc
      rw [add_sub_cancel, S.height_centre, S.height_crossing hxy, zero_add] at hh
      have := congrArg (fun m : E →L[ℝ] ℝ => m (S.centre - z)) hl
      simp only [P, ContinuousLinearMap.coe_comp, Function.comp_apply, add_apply,
        ContinuousLinearMap.coe_id', id_eq, ContinuousLinearMap.smulRight_apply, ← hh, zero_smul,
        add_zero, zero_apply, ← hc] at this
      exact (S.side_centre k).ne' this
    filter_upwards [S.germ_generic _ hl] with ε hε
    rw [apply_add_eq, hz, zero_add]
    exact hε
  filter_upwards [S.eventually_height x, S.eventually_height y, eventually_all.2 hk]
    with ε hx hy hε
  refine ⟨?_, ?_, fun _ k => by rw [hP]; exact hε k⟩
  · rcases le_or_gt (S.height x) 0 with h | h
    exacts [(hx.1 h).ne, (hx.2 h).ne']
  · rcases le_or_gt (S.height y) 0 with h | h
    exacts [(hy.1 h).ne, (hy.2 h).ne']

/-- Some vector points strictly to the negative side of the plane. -/
theorem exists_height_neg : ∃ d : E, S.height.contLinear d < 0 :=
  S.height_germ.exists.imp' S.germ fun _ h => h

/-- A translated segment eventually stays in an open set containing the segment. -/
theorem eventually_segment_subset {U : Set E} (hU : IsOpen U) {x y : E}
    (h : segment ℝ x y ⊆ U) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ W, Convex ℝ W ∧ W ⊆ U ∧ x ∈ W ∧ y ∈ W ∧ x + S.germ ε ∈ W ∧
      y + S.germ ε ∈ W ∧ segment ℝ (x + S.germ ε) (y + S.germ ε) ⊆ U := by
  have hc : IsCompact (segment ℝ x y) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  obtain ⟨δ, hδ, hsub⟩ := hc.exists_thickening_subset_open hU h
  filter_upwards [S.germ_tendsto.eventually (ball_mem_nhds 0 hδ)] with ε hε
  have hmem : ∀ w ∈ segment ℝ x y, w + S.germ ε ∈ thickening δ (segment ℝ x y) := fun w hw =>
    mem_thickening_iff.2 ⟨w, hw, by simpa [dist_eq_norm] using hε⟩
  have hself := self_subset_thickening hδ (segment ℝ x y)
  have hW : Convex ℝ (thickening δ (segment ℝ x y)) := (convex_segment x y).thickening δ
  have hxs := left_mem_segment ℝ x y
  have hys := right_mem_segment ℝ x y
  exact ⟨_, hW, hsub, hself hxs, hself hys, hmem x hxs, hmem y hys,
    (hW.segment_subset (hmem x hxs) (hmem y hys)).trans hsub⟩

end Sweep

end LinkHomotopy

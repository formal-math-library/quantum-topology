/-
Straight segments of the upper half-space as paths of finite hyperbolic length.
-/
import Canon.Lemmas.Hyperbolic.HalfSpaceModelIsometry
import Canon.Lemmas.Hyperbolic.HyperbolicSpace
import Canon.Lemmas.Topology.Variation.UnitInterval
import Mathlib.Topology.Path

/-!
# Straight segments in the upper half-space

The straight segment between two points of the upper half-space `Uⁿ⁺¹` stays in the upper
half-space, and it is a path of finite hyperbolic length: the hyperbolic distance of two points
is at most their Euclidean distance divided by the smaller of their heights. So every point of
hyperbolic space has arbitrarily small open neighbourhoods each point of which is joined to it,
inside the neighbourhood, by a path of arbitrarily small length.

## Main results

* `Hyperbolic.HalfSpaceModel.dist_le_norm_sub_div`: `d(x, y) ≤ |x - y| / √(xₙ yₙ)`.
* `Hyperbolic.HalfSpaceModel.segment p q`: the straight segment from `p` to `q`, as a path.
* `Hyperbolic.HalfSpaceModel.eVariationOn_segment_le`: its length is at most
  `|p - q| / min pₙ qₙ`.
* `Hyperbolic.Space.exists_isOpen_forall_exists_path_lt`: the neighbourhoods described above.
-/

open Set unitInterval

noncomputable section

namespace Hyperbolic

namespace HalfSpaceModel

variable {n : ℕ}

/-- The hyperbolic distance of two points is at most their Euclidean distance divided by the
geometric mean of their heights. -/
theorem dist_le_norm_sub_div (x y : HalfSpaceModel n) :
    dist x y ≤ ‖x.1 - y.1‖ / √(x.height * y.height) := by
  rw [dist_eq]
  have hpos : 0 < √(x.height * y.height) := Real.sqrt_pos.2 (mul_pos x.2 y.2)
  have h0 : 0 ≤ ‖x.1 - y.1‖ / (2 * √(x.height * y.height)) := by positivity
  have h1 : Real.arsinh (‖x.1 - y.1‖ / (2 * √(x.height * y.height))) ≤
      ‖x.1 - y.1‖ / (2 * √(x.height * y.height)) := by
    rw [← Real.sinh_le_sinh, Real.sinh_arsinh]
    exact Real.self_le_sinh_iff.2 h0
  calc 2 * Real.arsinh (‖x.1 - y.1‖ / (2 * √(x.height * y.height)))
      ≤ 2 * (‖x.1 - y.1‖ / (2 * √(x.height * y.height))) :=
        mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ = ‖x.1 - y.1‖ / √(x.height * y.height) := by
        field_simp

/-- The height of a point of the straight segment between two points is at least the smaller
of their heights. -/
theorem min_height_le_segment (p q : HalfSpaceModel n) (t : I) :
    min p.height q.height ≤ ((1 - (t : ℝ)) • p.1 + (t : ℝ) • q.1) (Fin.last n) := by
  have h1 : ((1 - (t : ℝ)) • p.1 + (t : ℝ) • q.1) (Fin.last n) =
      (1 - (t : ℝ)) * p.height + (t : ℝ) * q.height := by
    simp [height]
  rw [h1]
  nlinarith [min_le_left p.height q.height, min_le_right p.height q.height, t.2.1, t.2.2]

/-- The straight segment from `p` to `q` in the upper half-space, as a path. -/
def segment (p q : HalfSpaceModel n) : Path p q where
  toFun t := ⟨(1 - (t : ℝ)) • p.1 + (t : ℝ) • q.1,
    lt_of_lt_of_le (lt_min p.2 q.2) (min_height_le_segment p q t)⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

theorem segment_apply_coe (p q : HalfSpaceModel n) (t : I) :
    (segment p q t).1 = (1 - (t : ℝ)) • p.1 + (t : ℝ) • q.1 :=
  rfl

/-- The height varies linearly along the straight segment. -/
theorem height_segment (p q : HalfSpaceModel n) (t : I) :
    (segment p q t).height = (1 - (t : ℝ)) * p.height + (t : ℝ) * q.height := by
  change ((1 - (t : ℝ)) • p.1 + (t : ℝ) • q.1) (Fin.last n) = _
  simp [height]

/-- Two points of the straight segment from `p` to `q`, with parameters `s ≤ t`, are at
hyperbolic distance at most `(t - s) |p - q| / min pₙ qₙ`. -/
theorem dist_segment_le (p q : HalfSpaceModel n) {s t : I} (hst : s ≤ t) :
    dist (segment p q t) (segment p q s) ≤
      ‖p.1 - q.1‖ / min p.height q.height * ((t : ℝ) - s) := by
  have hm : 0 < min p.height q.height := lt_min p.2 q.2
  have hst' : (s : ℝ) ≤ t := hst
  have hs := min_height_le_segment p q s
  have ht := min_height_le_segment p q t
  have hsub : (segment p q t).1 - (segment p q s).1 = ((s : ℝ) - t) • (p.1 - q.1) := by
    rw [segment_apply_coe, segment_apply_coe]
    module
  have hnorm : ‖(segment p q t).1 - (segment p q s).1‖ = ‖p.1 - q.1‖ * ((t : ℝ) - s) := by
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst'),
      mul_comm]
  have hsqrt : min p.height q.height ≤
      √((segment p q t).height * (segment p q s).height) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq]
    exact mul_le_mul ht hs hm.le (hm.le.trans ht)
  calc dist (segment p q t) (segment p q s)
      ≤ ‖(segment p q t).1 - (segment p q s).1‖ /
          √((segment p q t).height * (segment p q s).height) := dist_le_norm_sub_div _ _
    _ = ‖p.1 - q.1‖ * ((t : ℝ) - s) / √((segment p q t).height * (segment p q s).height) := by
        rw [hnorm]
    _ ≤ ‖p.1 - q.1‖ * ((t : ℝ) - s) / min p.height q.height :=
        div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) (sub_nonneg.2 hst')) hm hsqrt
    _ = ‖p.1 - q.1‖ / min p.height q.height * ((t : ℝ) - s) := by
        rw [div_mul_eq_mul_div]

/-- The hyperbolic length of the straight segment from `p` to `q` is at most
`|p - q| / min pₙ qₙ`. -/
theorem eVariationOn_segment_le (p q : HalfSpaceModel n) :
    eVariationOn (segment p q) univ ≤
      ENNReal.ofReal (‖p.1 - q.1‖ / min p.height q.height) := by
  have hm : 0 < min p.height q.height := lt_min p.2 q.2
  refine eVariationOn_univ_le_of_edist_le (div_nonneg (norm_nonneg _) hm.le) fun s t hst => ?_
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (dist_segment_le p q hst)

/-- Every open neighbourhood of a point of the upper half-space contains, for each `ε > 0`, an
open neighbourhood each point of which is joined to the point, inside this neighbourhood, by a
path of hyperbolic length less than `ε`. -/
theorem exists_isOpen_forall_exists_path_lt {U : Set (HalfSpaceModel n)} (hU : IsOpen U)
    {x : HalfSpaceModel n} (hx : x ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Set (HalfSpaceModel n), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ∀ y ∈ V, ∃ γ : Path x y, range γ ⊆ V ∧ eVariationOn γ univ < ENNReal.ofReal ε := by
  have hopen : IsOpen (Subtype.val '' U : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    isOpenEmbedding_val.isOpenMap U hU
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.1 hopen x.1 ⟨x, hx, rfl⟩
  have hxh : 0 < x.height := x.2
  set δ : ℝ := min ε₀ (min (x.height / 2) (ε * x.height / 4)) with hδ
  have hδ0 : 0 < δ := lt_min hε₀ (lt_min (by positivity) (by positivity))
  have hδ1 : δ ≤ ε₀ := min_le_left _ _
  have hδ2 : δ ≤ x.height / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ ε * x.height / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hV : ∀ z : HalfSpaceModel n, dist z.1 x.1 < δ → z ∈ U := by
    intro z hz
    obtain ⟨u, hu, huz⟩ := hball (Metric.mem_ball.2 (hz.trans_le hδ1))
    rwa [← Subtype.ext huz]
  refine ⟨{z | dist z.1 x.1 < δ}, ?_, ?_, hV, fun y hy => ⟨segment x y, ?_, ?_⟩⟩
  · exact Metric.isOpen_ball.preimage continuous_subtype_val
  · change dist x.1 x.1 < δ
    rwa [dist_self]
  · rintro _ ⟨t, rfl⟩
    change dist (segment x y t).1 x.1 < δ
    have h1 : (segment x y t).1 - x.1 = (t : ℝ) • (y.1 - x.1) := by
      rw [segment_apply_coe]
      module
    rw [dist_eq_norm, h1, norm_smul, Real.norm_eq_abs, abs_of_nonneg t.2.1, ← dist_eq_norm]
    exact lt_of_le_of_lt (mul_le_of_le_one_left dist_nonneg t.2.2) hy
  · have hy' : ‖y.1 - x.1‖ < δ := by
      rw [← dist_eq_norm]
      exact hy
    have hyh : x.height / 2 ≤ y.height := by
      have h2 : |y.1 (Fin.last n) - x.1 (Fin.last n)| ≤ ‖y.1 - x.1‖ := by
        have h3 := PiLp.norm_apply_le (y.1 - x.1) (Fin.last n)
        rwa [PiLp.sub_apply, Real.norm_eq_abs] at h3
      have h4 := (abs_le.1 h2).1
      change x.1 (Fin.last n) / 2 ≤ y.1 (Fin.last n)
      change 0 < x.1 (Fin.last n) at hxh
      change δ ≤ x.1 (Fin.last n) / 2 at hδ2
      linarith
    have hmin : x.height / 2 ≤ min x.height y.height := le_min (by linarith) hyh
    refine lt_of_le_of_lt (eVariationOn_segment_le x y) ((ENNReal.ofReal_lt_ofReal_iff hε).2 ?_)
    rw [norm_sub_rev]
    calc ‖y.1 - x.1‖ / min x.height y.height ≤ ‖y.1 - x.1‖ / (x.height / 2) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hmin
      _ < δ / (x.height / 2) := div_lt_div_of_pos_right hy' (by positivity)
      _ ≤ (ε * x.height / 4) / (x.height / 2) := div_le_div_of_nonneg_right hδ3 (by positivity)
      _ = ε / 2 := by field_simp; ring
      _ < ε := by linarith

end HalfSpaceModel

namespace Space

/-- Every open neighbourhood of a point of hyperbolic space contains, for each `ε > 0`, an open
neighbourhood each point of which is joined to the point, inside this neighbourhood, by a path
of hyperbolic length less than `ε`. -/
theorem exists_isOpen_forall_exists_path_lt {d : ℕ} {U : Set (Space d)} (hU : IsOpen U)
    {x : Space d} (hx : x ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Set (Space d), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ∀ y ∈ V, ∃ γ : Path x y, range γ ⊆ V ∧ eVariationOn γ univ < ENNReal.ofReal ε := by
  cases d with
  | zero =>
    refine ⟨U, hU, hx, subset_rfl, fun y _ => ?_⟩
    obtain rfl : x = y := Subsingleton.elim _ _
    refine ⟨Path.refl x, ?_, ?_⟩
    · rintro _ ⟨t, rfl⟩
      exact hx
    · rw [eVariationOn.constant_on]
      · exact ENNReal.ofReal_pos.2 hε
      · rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩
        rfl
  | succ n => exact HalfSpaceModel.exists_isOpen_forall_exists_path_lt hU hx hε

/-- Every open neighbourhood of a point of hyperbolic space contains an open neighbourhood each
point of which is joined to the point, inside this neighbourhood, by a path of finite
hyperbolic length. -/
theorem exists_isOpen_forall_exists_path {d : ℕ} {U : Set (Space d)} (hU : IsOpen U)
    {x : Space d} (hx : x ∈ U) :
    ∃ V : Set (Space d), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ∀ y ∈ V, ∃ γ : Path x y, range γ ⊆ V ∧ eVariationOn γ univ ≠ ⊤ := by
  obtain ⟨V, hVo, hxV, hVU, hV⟩ := exists_isOpen_forall_exists_path_lt hU hx one_pos
  exact ⟨V, hVo, hxV, hVU, fun y hy => (hV y hy).imp fun _ h => ⟨h.1, h.2.ne_top⟩⟩

end Space

end Hyperbolic

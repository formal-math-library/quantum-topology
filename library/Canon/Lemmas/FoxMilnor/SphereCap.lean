/-
Round caps of the unit sphere: a cap is contractible and its complement is a cell.
-/
import Canon.Lemmas.SingularHomology.CellComplement
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.Convex.Contractible

/-!
# Round caps of the unit sphere

For a unit vector `v` of a real inner product space and a real number `c`, the *open cap*
`FoxMilnor.sphereCap v c` is the set of the points `q` of the unit sphere with `c < ⟪v, q⟫`.
For the heights `c = (t² - 1) / (t² + 1)`, `t ≥ 1`:

* `FoxMilnor.contractibleSpace_sphereCap`: the cap is contractible: the orthogonal projection
  to the hyperplane orthogonal to `v` identifies it with an open ball;
* `FoxMilnor.exists_continuousMap_range_eq_compl_sphereCap`: the complement of the cap is the
  image of the closed unit ball of the hyperplane orthogonal to `v` under an injective
  continuous map: the stereographic projection from `v` identifies it with a closed ball.

The caps shrink to `v`: `FoxMilnor.norm_sub_sq_le_of_le_inner`,
`FoxMilnor.exists_one_le_setOf_le_inner_subset`.
-/

open Metric Set
open scoped RealInnerProductSpace

namespace FoxMilnor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The open cap of the unit sphere around `v` of height `c`: the points `q` with
`c < ⟪v, q⟫`. -/
def sphereCap (v : E) (c : ℝ) : Set (sphere (0 : E) 1) := {q | c < ⟪v, (q : E)⟫}

/-- A point `q` of the unit sphere lies in the open cap around `v` of height `c` exactly when `c <
⟪v, q⟫`. -/
theorem mem_sphereCap {v : E} {c : ℝ} {q : sphere (0 : E) 1} :
    q ∈ sphereCap v c ↔ c < ⟪v, (q : E)⟫ := Iff.rfl

/-- The closed caps are closed. -/
theorem isClosed_setOf_le_inner (v : E) (c : ℝ) :
    IsClosed {q : sphere (0 : E) 1 | c ≤ ⟪v, (q : E)⟫} :=
  isClosed_le continuous_const (continuous_const.inner continuous_subtype_val)

/-- The centre of a cap of height less than one lies in the cap. -/
theorem mem_sphereCap_self {v : E} (hv : ‖v‖ = 1) {c : ℝ} (hc : c < 1) :
    (⟨v, mem_sphere_zero_iff_norm.2 hv⟩ : sphere (0 : E) 1) ∈ sphereCap v c := by
  rw [mem_sphereCap, real_inner_self_eq_norm_sq, hv, one_pow]
  exact hc

/-- A point of the unit sphere at height at least `c` over the hyperplane orthogonal to the
unit vector `v` is at distance at most `√(2 (1 - c))` from `v`. -/
theorem norm_sub_sq_le_of_le_inner {v : E} (hv : ‖v‖ = 1) {c : ℝ} {q : sphere (0 : E) 1}
    (hq : c ≤ ⟪v, (q : E)⟫) : ‖(q : E) - v‖ ^ 2 ≤ 2 * (1 - c) := by
  have hq1 : ‖(q : E)‖ = 1 := mem_sphere_zero_iff_norm.1 q.2
  rw [norm_sub_sq_real, hq1, hv, real_inner_comm]
  linarith

/-- The closed caps around a unit vector `v` shrink to `v`: every open subset of the sphere that
contains `v` contains the closed cap of height `(t² - 1) / (t² + 1)` for some `t ≥ 1`. -/
theorem exists_one_le_setOf_le_inner_subset {v : E} (hv : ‖v‖ = 1) {V : Set (sphere (0 : E) 1)}
    (hV : IsOpen V) (hvV : (⟨v, mem_sphere_zero_iff_norm.2 hv⟩ : sphere (0 : E) 1) ∈ V) :
    ∃ t : ℝ, 1 ≤ t ∧
      {q : sphere (0 : E) 1 | (t ^ 2 - 1) / (t ^ 2 + 1) ≤ ⟪v, (q : E)⟫} ⊆ V := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV _ hvV
  refine ⟨max 1 (2 / ε), le_max_left _ _, fun q hq => hball ?_⟩
  have h1 := norm_sub_sq_le_of_le_inner hv hq
  have ht : 2 / ε ≤ max 1 (2 / ε) := le_max_right _ _
  have ht1 : 1 ≤ max 1 (2 / ε) := le_max_left _ _
  generalize max 1 (2 / ε) = t at h1 ht ht1
  have h2 : 2 * (1 - (t ^ 2 - 1) / (t ^ 2 + 1)) = 4 / (t ^ 2 + 1) := by
    have h : t ^ 2 + 1 ≠ 0 := by positivity
    field_simp
    ring
  have h3 : 4 / (t ^ 2 + 1) < ε ^ 2 := by
    rw [div_lt_iff₀ (by positivity)]
    have h4 : 2 ≤ t * ε := by rwa [div_le_iff₀ hε] at ht
    nlinarith
  rw [mem_ball, Subtype.dist_eq, dist_eq_norm]
  refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
  change ‖(q : E) - v‖ ^ 2 < ε ^ 2
  linarith

section Height

variable {v : E} (hv : ‖v‖ = 1) {t : ℝ}

/-- The height `(t² - 1) / (t² + 1)` is nonnegative for `t ≥ 1`. -/
theorem capHeight_nonneg (ht : 1 ≤ t) : 0 ≤ (t ^ 2 - 1) / (t ^ 2 + 1) :=
  div_nonneg (by nlinarith) (by positivity)

/-- The height `(t² - 1) / (t² + 1)` is less than one. -/
theorem capHeight_lt_one (t : ℝ) : (t ^ 2 - 1) / (t ^ 2 + 1) < 1 := by
  rw [div_lt_one (by positivity)]
  linarith

/-- The heights `(t² - 1) / (t² + 1)` and the radii `2 t / (t² + 1)` are the coordinates of a
point of the unit circle. -/
theorem capHeight_sq_add (t : ℝ) :
    ((t ^ 2 - 1) / (t ^ 2 + 1)) ^ 2 + (2 * t / (t ^ 2 + 1)) ^ 2 = 1 := by
  have h : t ^ 2 + 1 ≠ 0 := by positivity
  field_simp
  ring

include hv in
/-- The image of the open ball of radius `2 t / (t² + 1)` of the hyperplane orthogonal to `v`
under the hemisphere map is the cap of height `(t² - 1) / (t² + 1)`. -/
theorem range_hemisphereMap_ball (ht : 1 ≤ t)
    (hsub : ball (0 : ↥(ℝ ∙ v)ᗮ) (2 * t / (t ^ 2 + 1)) ⊆ closedBall (0 : ↥(ℝ ∙ v)ᗮ) 1) :
    range (fun y : ball (0 : ↥(ℝ ∙ v)ᗮ) (2 * t / (t ^ 2 + 1)) =>
      hemisphereMap hv (one_pow 2) (inclusion hsub y)) =
      sphereCap v ((t ^ 2 - 1) / (t ^ 2 + 1)) := by
  have hc0 := capHeight_nonneg ht
  have hcρ := capHeight_sq_add t
  have hρ0 : 0 ≤ 2 * t / (t ^ 2 + 1) := div_nonneg (by linarith) (by positivity)
  ext q
  constructor
  · rintro ⟨y, rfl⟩
    rw [mem_sphereCap, inner_hemisphereMap, one_mul, Real.lt_sqrt hc0]
    have hy : ‖(y : ↥(ℝ ∙ v)ᗮ)‖ < 2 * t / (t ^ 2 + 1) := mem_ball_zero_iff.1 y.2
    have hy2 : ‖(y : ↥(ℝ ∙ v)ᗮ)‖ ^ 2 < (2 * t / (t ^ 2 + 1)) ^ 2 :=
      pow_lt_pow_left₀ hy (norm_nonneg _) two_ne_zero
    change ((t ^ 2 - 1) / (t ^ 2 + 1)) ^ 2 < 1 - ‖(y : ↥(ℝ ∙ v)ᗮ)‖ ^ 2
    linarith
  · intro hq
    rw [mem_sphereCap] at hq
    have hmem : q ∈ range (hemisphereMap hv (one_pow 2)) ∪
        range (hemisphereMap hv (s := -1) (by norm_num)) := by
      rw [range_hemisphereMap_union hv]
      exact mem_univ q
    rcases hmem with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [inner_hemisphereMap, one_mul, Real.lt_sqrt hc0] at hq
      have hy : ‖y.1‖ < 2 * t / (t ^ 2 + 1) := by
        refine lt_of_pow_lt_pow_left₀ 2 hρ0 ?_
        linarith
      exact ⟨⟨y.1, mem_ball_zero_iff.2 hy⟩, rfl⟩
    · rw [inner_hemisphereMap] at hq
      have := Real.sqrt_nonneg (1 - ‖y.1‖ ^ 2)
      linarith

include hv in
/-- **Caps are contractible.**  For `t ≥ 1` the open cap of height `(t² - 1) / (t² + 1)` around
a unit vector is contractible: it is homeomorphic to an open ball. -/
theorem contractibleSpace_sphereCap [FiniteDimensional ℝ E] (ht : 1 ≤ t) :
    ContractibleSpace ↥(sphereCap v ((t ^ 2 - 1) / (t ^ 2 + 1))) := by
  have hρ : 0 < 2 * t / (t ^ 2 + 1) := div_pos (by linarith) (by positivity)
  have hρ1 : 2 * t / (t ^ 2 + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg (t - 1)]
  have hsub : ball (0 : ↥(ℝ ∙ v)ᗮ) (2 * t / (t ^ 2 + 1)) ⊆ closedBall (0 : ↥(ℝ ∙ v)ᗮ) 1 :=
    (ball_subset_ball hρ1).trans ball_subset_closedBall
  have : CompactSpace ↥(closedBall (0 : ↥(ℝ ∙ v)ᗮ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hemb : Topology.IsEmbedding
      (fun y : ball (0 : ↥(ℝ ∙ v)ᗮ) (2 * t / (t ^ 2 + 1)) =>
        hemisphereMap hv (one_pow 2) (inclusion hsub y)) :=
    ((hemisphereMap hv (one_pow 2)).continuous.isClosedEmbedding
      (hemisphereMap_injective hv _)).isEmbedding.comp (Topology.IsEmbedding.inclusion hsub)
  have : ContractibleSpace ↥(ball (0 : ↥(ℝ ∙ v)ᗮ) (2 * t / (t ^ 2 + 1))) :=
    (convex_ball _ _).contractibleSpace ⟨0, mem_ball_self hρ⟩
  exact ((hemb.toHomeomorph.trans
    (Homeomorph.setCongr (range_hemisphereMap_ball hv ht hsub))).symm).contractibleSpace

include hv in
/-- The height of the image of a point under the inverse stereographic projection from `v`. -/
theorem inner_stereoInvFun (w : ↥(ℝ ∙ v)ᗮ) :
    ⟪v, (stereoInvFun hv w : E)⟫ = (‖w‖ ^ 2 - 4) / (‖w‖ ^ 2 + 4) := by
  have hw : ⟪v, (w : E)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 w.2
  rw [stereoInvFun_apply, inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right,
    hw, real_inner_self_eq_norm_sq, hv, Submodule.coe_norm]
  field_simp
  ring

include hv in
/-- **The complement of a cap is a cell.**  For `t > 0` the complement of the open cap of height
`(t² - 1) / (t² + 1)` around a unit vector `v` is the image of an injective continuous map from
the closed unit ball of the hyperplane orthogonal to `v`. -/
theorem exists_continuousMap_range_eq_compl_sphereCap (ht : 0 < t) :
    ∃ j : C(↥(closedBall (0 : ↥(ℝ ∙ v)ᗮ) 1), sphere (0 : E) 1), Function.Injective j ∧
      range j = (sphereCap v ((t ^ 2 - 1) / (t ^ 2 + 1)))ᶜ := by
  have h2t : (2 * t) ≠ 0 := by positivity
  refine ⟨⟨fun y => stereoInvFun hv ((2 * t) • (y : ↥(ℝ ∙ v)ᗮ)),
    (continuous_stereoInvFun hv).comp (by fun_prop)⟩, ?_, ?_⟩
  · intro y y' h
    have h' := congrArg (stereoToFun v ∘ fun x : sphere (0 : E) 1 => (x : E)) h
    simp only [ContinuousMap.coe_mk, Function.comp_apply] at h'
    rw [stereo_right_inv hv, stereo_right_inv hv] at h'
    exact Subtype.ext (smul_right_injective _ h2t h')
  · have key : ∀ w : ↥(ℝ ∙ v)ᗮ,
        ⟪v, (stereoInvFun hv w : E)⟫ ≤ (t ^ 2 - 1) / (t ^ 2 + 1) ↔ ‖w‖ ≤ 2 * t := by
      intro w
      rw [inner_stereoInvFun hv, div_le_div_iff₀ (by positivity) (by positivity)]
      constructor
      · intro h
        refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
        nlinarith
      · intro h
        have h2 : ‖w‖ ^ 2 ≤ (2 * t) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
        nlinarith
    ext q
    rw [mem_compl_iff, mem_sphereCap, not_lt]
    constructor
    · rintro ⟨y, rfl⟩
      change ⟪v, (stereoInvFun hv ((2 * t) • (y : ↥(ℝ ∙ v)ᗮ)) : E)⟫ ≤ _
      rw [key, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hy : ‖(y : ↥(ℝ ∙ v)ᗮ)‖ ≤ 1 := mem_closedBall_zero_iff.1 y.2
      nlinarith
    · intro hq
      have hne : (q : E) ≠ v := by
        intro h
        rw [h, real_inner_self_eq_norm_sq, hv, one_pow] at hq
        exact absurd hq (not_le.2 (capHeight_lt_one t))
      have hleft := stereo_left_inv hv hne
      rw [← hleft, key] at hq
      have hy : ‖(2 * t)⁻¹ • stereoToFun v (q : E)‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity),
          mul_one]
        exact hq
      refine ⟨⟨(2 * t)⁻¹ • stereoToFun v (q : E), mem_closedBall_zero_iff.2 hy⟩, ?_⟩
      change stereoInvFun hv ((2 * t) • (2 * t)⁻¹ • stereoToFun v (q : E)) = q
      rw [smul_inv_smul₀ h2t, hleft]

end Height

end FoxMilnor

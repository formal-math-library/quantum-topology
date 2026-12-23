import Canon.Lemmas.Manifold.SphereTriangulationClass
import Mathlib.Analysis.Normed.Module.Ray
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The closed ball as a cone

The cone over the boundary of a tetrahedron, with the apex `1` inside and the vertices `0, 2, 3, 4`
outside, is drawn in space as the closed unit ball.  Along the rays from the apex the distance from
the origin falls from `1` to `0`: near the sphere it depends on the weight of the apex alone, and
near the apex the drawing is linear up to a factor.

## Main definitions

* `FurtherTheory.DualBall.cone`: the complex.
* `FurtherTheory.DualBall.place`: the point of the ball with given weights.

## Main results

* `FurtherTheory.DualBall.injOn_place`, `FurtherTheory.DualBall.length_place`,
  `FurtherTheory.DualBall.exists_place_eq`: the drawing is a bijection onto the closed ball.
* `FurtherTheory.DualBall.contDiffAt_place`, `FurtherTheory.DualBall.eq_zero_of_fderiv_place`: it is
  smooth, with an injective derivative on each simplex.
-/

open Set Filter Topology AbstractSimplicialComplex
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.DualBall

open Manifold (simplexPoint)

/-- A smooth step: `0` up to `0.21` and `1` from `0.23` on. -/
def blend (t : ℝ) : ℝ := Real.smoothTransition (50 * t - 21 / 2)

/-- The combination `(κ 2 - κ 0, κ 3 - κ 0, κ 4 - κ 0)` of the vertices `-(1, 1, 1), e₁, e₂, e₃` by
the weights of `0, 2, 3, 4`. -/
def direction : (Fin 5 → ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  (.proj 2 - .proj 0 : (Fin 5 → ℝ) →L[ℝ] ℝ).prod
    ((.proj 3 - .proj 0 : (Fin 5 → ℝ) →L[ℝ] ℝ).prod (.proj 4 - .proj 0))

/-- The Euclidean length of a vector. -/
def length (p : ℝ × ℝ × ℝ) : ℝ := √(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)

theorem length_le_one_iff {p : ℝ × ℝ × ℝ} : length p ≤ 1 ↔ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1 := by
  simp [length, Real.sqrt_le_iff]

theorem length_lt_one_iff {p : ℝ × ℝ × ℝ} : length p < 1 ↔ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < 1 := by
  simp [length, Real.sqrt_lt' one_pos]

/-- The factor between the combination of the vertices and the place of a point. -/
def factor (κ : Fin 5 → ℝ) : ℝ :=
  (1 - blend (κ 1)) * (1 - κ 1 / 2) / length (direction κ) + blend (κ 1) / (100 * (5 * κ 1 - 1))

/-- The point of the ball with the weights `κ`. -/
def place (κ : Fin 5 → ℝ) : ℝ × ℝ × ℝ := factor κ • direction κ

/-- The radius on the ray through a point of the boundary of the tetrahedron at the distance `ρ`
from the origin, over `ρ`, at the weight `t` of the apex. -/
def radius (ρ t : ℝ) : ℝ :=
  (1 - blend t) * (1 - t / 2) / ρ + blend t * (1 - t) / (100 * (5 * t - 1))

theorem blend_eq_zero {t : ℝ} (ht : t ≤ 21 / 100) : blend t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem blend_eq_one {t : ℝ} (ht : 23 / 100 ≤ t) : blend t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem contDiff_blend : ContDiff ℝ ∞ blend :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem monotone_blend : Monotone blend := fun _ _ h =>
  Real.smoothTransition.monotone (by linarith)

/-- Near the apex the place is the combination of the vertices up to a factor. -/
theorem place_of_le {κ : Fin 5 → ℝ} (h : 23 / 100 ≤ κ 1) :
    place κ = (100 * (5 * κ 1 - 1))⁻¹ • direction κ := by
  simp [place, factor, blend_eq_one h]

/-- The radius falls along a ray. -/
theorem exists_hasDerivAt_radius {ρ : ℝ} (h0 : 0 < ρ) (h2 : ρ ≤ 2) {t : ℝ} (ht : t ≤ 1) :
    ∃ r > 0, HasDerivAt (radius ρ) (-r) t := by
  rcases lt_or_ge t (21 / 100) with h | h
  · refine ⟨1 / 2 / ρ, by positivity, ?_⟩
    refine HasDerivAt.congr_of_eventuallyEq ?_
      ((eventually_lt_nhds h).mono fun s hs => show radius ρ s = (1 - s / 2) / ρ by
        simp [radius, blend_eq_zero hs.le])
    simpa [neg_div] using (((hasDerivAt_id t).div_const 2).const_sub 1).div_const ρ
  · have hb := (contDiff_blend.differentiable (by simp) t).hasDerivAt
    have h5 : 0 < 5 * t - 1 := by linarith
    have hd := (((hb.const_sub 1).mul (((hasDerivAt_id t).div_const 2).const_sub 1)).div_const
      ρ).add ((hb.mul ((hasDerivAt_id t).const_sub 1)).div
        ((((hasDerivAt_id t).const_mul 5).sub_const 1).const_mul 100)
        (by positivity : 100 * (5 * t - 1) ≠ 0))
    have h6 : 0 ≤ (1 - t / 2) / ρ - (1 - t) / (100 * (5 * t - 1)) := by
      rw [sub_nonneg, div_le_div_iff₀ (by positivity) h0]
      nlinarith
    have h7 := hb.nonneg_of_monotone monotone_blend
    have h8 : 0 < (1 - blend t) / (2 * ρ) + blend t / (25 * (5 * t - 1) ^ 2) := by
      rcases (Real.smoothTransition.le_one (50 * t - 21 / 2)).lt_or_eq with h | h
      · exact add_pos_of_pos_of_nonneg (div_pos (sub_pos.2 h) (by positivity))
          (div_nonneg (Real.smoothTransition.nonneg _) (by positivity))
      · rw [show blend t = 1 from h]
        simp only [sub_self, zero_div, zero_add]
        positivity
    refine ⟨_, add_pos_of_nonneg_of_pos (mul_nonneg h7 h6) h8, hd.congr_deriv ?_⟩
    simp only [id, Pi.mul_apply]
    generalize hq : 5 * t - 1 = q at *
    field_simp
    rw [← hq]
    ring

theorem continuousOn_radius {ρ : ℝ} (h0 : 0 < ρ) (h2 : ρ ≤ 2) :
    ContinuousOn (radius ρ) (Icc 0 1) := fun t ht => by
  obtain ⟨r, -, hr⟩ := exists_hasDerivAt_radius h0 h2 ht.2
  exact hr.continuousAt.continuousWithinAt

/-- The radius falls strictly from `1 / ρ` to `0`. -/
theorem strictAntiOn_radius {ρ : ℝ} (h0 : 0 < ρ) (h2 : ρ ≤ 2) :
    StrictAntiOn (radius ρ) (Icc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) (continuousOn_radius h0 h2) fun t ht => ?_
  obtain ⟨r, hr0, hr⟩ := exists_hasDerivAt_radius h0 h2 (interior_subset ht).2
  exact hr.deriv ▸ neg_neg_of_pos hr0

theorem radius_zero (ρ : ℝ) : radius ρ 0 = ρ⁻¹ := by
  simp [radius, blend_eq_zero (show (0 : ℝ) ≤ 21 / 100 by norm_num)]

theorem radius_one (ρ : ℝ) : radius ρ 1 = 0 := by
  simp [radius, blend_eq_one (show (23 : ℝ) / 100 ≤ 1 by norm_num)]

/-! ### The complex -/

/-- The cone with the apex `1` over the boundary of the tetrahedron with the vertices `0, 2, 3, 4`:
the non-empty sets of vertices that do not contain all of these. -/
def cone : AbstractSimplicialComplex (Fin 5) where
  faces := {s | s.Nonempty ∧ ¬ Finset.univ.erase 1 ⊆ s}
  isRelLowerSet_faces s hs := ⟨hs.1, fun t hts ht => ⟨ht, fun h => hs.2 (h.trans hts)⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, fun h =>
    absurd (Finset.card_le_card h) (by simp)⟩

/-- A point of the cone is a point of the simplex with no weight at some outer vertex. -/
theorem mem_cone_iff {κ : Fin 5 → ℝ} : κ ∈ cone.stdRealization ↔
    κ ∈ stdSimplex ℝ (Fin 5) ∧ ∃ k, κ ((1 : Fin 5).succAbove k) = 0 := by
  constructor
  · intro h
    obtain ⟨s, hs, h1, h2⟩ := mem_iUnion₂.1 h
    obtain ⟨i, hi, his⟩ := Finset.not_subset.1 hs.2
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hi)
    exact ⟨h1, k, h2 _ his⟩
  · rintro ⟨h1, k, hk⟩
    refine mem_iUnion₂.2 ⟨Finset.univ.erase ((1 : Fin 5).succAbove k), ⟨⟨1, by simp⟩, fun h => ?_⟩,
      h1, fun j hj => ?_⟩
    · exact absurd (h (Finset.mem_erase.2 ⟨Fin.succAbove_ne 1 k, Finset.mem_univ _⟩)) (by simp)
    · rw [show j = (1 : Fin 5).succAbove k by simpa using hj, hk]

/-- The point at the weight `t` on the segment from the point `μ` opposite the apex to the apex. -/
def join (t : ℝ) (μ : Fin 4 → ℝ) : Fin 5 → ℝ := (1 : Fin 5).insertNth t ((1 - t) • μ)

@[simp] theorem join_apply_one (t : ℝ) (μ : Fin 4 → ℝ) : join t μ 1 = t :=
  Fin.insertNth_apply_same _ _ _

@[simp] theorem join_succAbove (t : ℝ) (μ : Fin 4 → ℝ) (k : Fin 4) :
    join t μ ((1 : Fin 5).succAbove k) = (1 - t) * μ k :=
  Fin.insertNth_apply_succAbove _ _ _ k

theorem direction_join (t : ℝ) (μ : Fin 4 → ℝ) :
    direction (join t μ) = (1 - t) • direction (join 0 μ) := by
  have h (t : ℝ) : direction (join t μ) =
      ((1 - t) * μ 1 - (1 - t) * μ 0, (1 - t) * μ 2 - (1 - t) * μ 0,
        (1 - t) * μ 3 - (1 - t) * μ 0) := rfl
  rw [h, h]
  simp [mul_sub]

theorem length_smul {c : ℝ} (hc : 0 ≤ c) (p : ℝ × ℝ × ℝ) : length (c • p) = c * length p := by
  rw [length, length, ← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring_nf

/-- The points on a ray. -/
theorem place_join {t : ℝ} (ht : t ≤ 1) (μ : Fin 4 → ℝ) :
    place (join t μ) =
      radius (length (direction (join 0 μ))) t • direction (join 0 μ) := by
  rw [place, factor, join_apply_one, direction_join t, length_smul (sub_nonneg.2 ht), smul_smul,
    radius]
  rcases ht.eq_or_lt with rfl | h
  · simp [blend_eq_one (show (23 : ℝ) / 100 ≤ 1 by norm_num)]
  · have := (sub_pos.2 h).ne'
    rw [add_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm (1 - t) (length _),
      mul_div_mul_right _ _ this]

/-- The combination of the vertices in Euclidean space. -/
theorem simplexPoint_two_apply (μ : Fin 4 → ℝ) (k : Fin 3) :
    simplexPoint 2 μ k = μ k.succ - μ 0 :=
  (congrArg (· k) (Manifold.simplexPoint_apply μ)).trans
    (Manifold.sum_smul_simplexVertex_apply 2 μ k)

/-- The weights of the outer vertices. -/
def outer : (Fin 5 → ℝ) →L[ℝ] Fin 4 → ℝ := .pi fun k => .proj ((1 : Fin 5).succAbove k)

theorem outer_join (μ : Fin 4 → ℝ) : outer (join 0 μ) = μ := by
  funext k
  exact (join_succAbove 0 μ k).trans (by simp)

theorem direction_eq (κ : Fin 5 → ℝ) : direction κ =
    (simplexPoint 2 (outer κ) 0, simplexPoint 2 (outer κ) 1, simplexPoint 2 (outer κ) 2) := by
  simp only [simplexPoint_two_apply]
  rfl

theorem length_direction (κ : Fin 5 → ℝ) : length (direction κ) = ‖simplexPoint 2 (outer κ)‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, direction_eq]
  simp [length]

theorem smul_simplexPoint_eq {r r' : ℝ} {μ μ' : Fin 4 → ℝ}
    (h : r • direction (join 0 μ) = r' • direction (join 0 μ')) :
    r • simplexPoint 2 μ = r' • simplexPoint 2 μ' := by
  rw [direction_eq, direction_eq, outer_join, outer_join] at h
  ext k
  fin_cases k
  exacts [congrArg (·.1) h, congrArg (·.2.1) h, congrArg (·.2.2) h]

theorem norm_simplexPoint_le {μ : Fin 4 → ℝ} (hμ : μ ∈ stdSimplex ℝ (Fin 4)) :
    ‖simplexPoint 2 μ‖ ≤ 2 := by
  have h (i) : μ i ≤ 1 := hμ.2 ▸
    Finset.single_le_sum (fun i _ => hμ.1 i) (Finset.mem_univ i)
  have h' (k : Fin 3) : ‖simplexPoint 2 μ k‖ ^ 2 ≤ 1 := by
    rw [simplexPoint_two_apply, Real.norm_eq_abs, sq_abs, sq_le_one_iff_abs_le_one, abs_le]
    constructor <;> linarith [h 0, h k.succ, hμ.1 0, hμ.1 k.succ]
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff, Fin.sum_univ_three]
  exact ⟨by norm_num, by linarith [h' 0, h' 1, h' 2]⟩

/-- Every point of the cone lies on a ray. -/
theorem exists_eq_join {κ : Fin 5 → ℝ} (hκ : κ ∈ cone.stdRealization) :
    κ 1 ∈ Icc (0 : ℝ) 1 ∧ ∃ μ ∈ (simplexBoundaryB 2).stdRealization, κ = join (κ 1) μ := by
  obtain ⟨⟨h0, h1⟩, k, hk⟩ := mem_cone_iff.1 hκ
  rw [Fin.sum_univ_succAbove _ 1] at h1
  have hs := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => h0 ((1 : Fin 5).succAbove i)
  refine ⟨⟨h0 1, by linarith⟩, ?_⟩
  have hj (t : ℝ) (μ : Fin 4 → ℝ) (h : ∀ i, κ ((1 : Fin 5).succAbove i) = (1 - t) * μ i) :
      κ 1 = t → κ = join t μ := fun ht => (Fin.eq_insertNth_iff).2 ⟨ht, funext h⟩
  rcases eq_or_ne (κ 1) 1 with h | h
  · refine ⟨Pi.single 0 1, Manifold.mem_realization_simplexBoundary_iff.2
      ⟨single_mem_stdSimplex ℝ 0, 1, by simp⟩, hj _ _ (fun i => ?_) rfl⟩
    rw [h, sub_self, zero_mul]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => h0 _).1 (by linarith) i (Finset.mem_univ i)
  · have h' : 1 - κ 1 ≠ 0 := sub_ne_zero.2 h.symm
    refine ⟨(1 - κ 1)⁻¹ • κ ∘ (1 : Fin 5).succAbove, Manifold.mem_realization_simplexBoundary_iff.2
      ⟨⟨fun i => mul_nonneg (inv_nonneg.2 (by linarith)) (h0 _), ?_⟩, k, by simp [hk]⟩,
      hj _ _ (fun i => ?_) rfl⟩
    · simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [eq_sub_of_add_eq' h1, inv_mul_cancel₀ h']
    · simp [mul_inv_cancel_left₀ h']

/-- The points of the rays lie in the cone. -/
theorem join_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {μ : Fin 4 → ℝ}
    (hμ : μ ∈ (simplexBoundaryB 2).stdRealization) : join t μ ∈ cone.stdRealization := by
  obtain ⟨⟨h0, h1⟩, k, hk⟩ := Manifold.mem_realization_simplexBoundary_iff.1 hμ
  refine mem_cone_iff.2 ⟨⟨fun i => ?_, ?_⟩, k, by rw [join_succAbove, hk, mul_zero]⟩
  · rcases Fin.eq_self_or_eq_succAbove 1 i with rfl | ⟨i, rfl⟩
    · simpa using ht.1
    · exact join_succAbove t μ i ▸ mul_nonneg (sub_nonneg.2 ht.2) (h0 i)
  · rw [Fin.sum_univ_succAbove _ 1]
    simp [← Finset.mul_sum, h1]

/-! ### The homeomorphism -/

/-- The radius of a point on the ray through a point of the boundary of the tetrahedron. -/
theorem length_pos_le {μ : Fin 4 → ℝ} (hμ : μ ∈ (simplexBoundaryB 2).stdRealization) :
    0 < length (direction (join 0 μ)) ∧ length (direction (join 0 μ)) ≤ 2 := by
  rw [length_direction, outer_join]
  exact ⟨norm_pos_iff.2 (Manifold.simplexPoint_ne_zero hμ),
    norm_simplexPoint_le (Manifold.mem_realization_simplexBoundary_iff.1 hμ).1⟩

theorem join_one (μ μ' : Fin 4 → ℝ) : join 1 μ = join 1 μ' := by simp [join]

/-- Different points of the cone have different places. -/
theorem injOn_place : InjOn place cone.stdRealization := by
  intro κ hκ κ' hκ' h
  obtain ⟨ht, μ, hμ, e⟩ := exists_eq_join hκ
  obtain ⟨ht', μ', hμ', e'⟩ := exists_eq_join hκ'
  have ha := strictAntiOn_radius (length_pos_le hμ).1 (length_pos_le hμ).2
  have ha' := strictAntiOn_radius (length_pos_le hμ').1 (length_pos_le hμ').2
  generalize κ 1 = t at *
  generalize κ' 1 = t' at *
  subst e e'
  rw [place_join ht.2, place_join ht'.2] at h
  have hpos {ρ t : ℝ} (ha : StrictAntiOn (radius ρ) (Icc 0 1)) (ht : t ∈ Icc (0 : ℝ) 1)
      (h1 : t ≠ 1) : 0 < radius ρ t :=
    radius_one ρ ▸ ha ht (right_mem_Icc.2 zero_le_one) (ht.2.lt_of_ne h1)
  have hd {μ : Fin 4 → ℝ} (hμ : μ ∈ (simplexBoundaryB 2).stdRealization) :
      direction (join 0 μ) ≠ 0 := fun h0 => by
    have := (length_pos_le hμ).1
    simp [h0, length] at this
  rcases eq_or_ne t 1 with rfl | h1
  · rw [radius_one, zero_smul, eq_comm, smul_eq_zero_iff_left (hd hμ')] at h
    by_cases h1' : t' = 1
    · rw [h1', join_one]
    · exact absurd h (hpos ha' ht' h1').ne'
  · have hr := hpos ha ht h1
    have h1' : t' ≠ 1 := by
      rintro rfl
      rw [radius_one, zero_smul, smul_eq_zero_iff_left (hd hμ)] at h
      exact hr.ne' h
    have hx : SameRay ℝ (simplexPoint 2 μ) (simplexPoint 2 μ') :=
      Or.inr (Or.inr ⟨_, _, hr, hpos ha' ht' h1', smul_simplexPoint_eq h⟩)
    obtain rfl : μ = μ' := congrArg Subtype.val
      ((Manifold.sphereTriangulation 2).toHomeomorph.injective (a₁ := ⟨μ, hμ⟩) (a₂ := ⟨μ', hμ'⟩)
        (Subtype.ext ((Manifold.coe_sphereTriangulation_toHomeomorph ⟨μ, hμ⟩).trans
          ((hx.inv_norm_smul_eq (Manifold.simplexPoint_ne_zero hμ)
            (Manifold.simplexPoint_ne_zero hμ')).trans
              (Manifold.coe_sphereTriangulation_toHomeomorph ⟨μ', hμ'⟩).symm))))
    rw [ha.injOn ht ht' (smul_left_injective ℝ (hd hμ) h)]

/-- The points of the cone are in the closed ball, and on the sphere only opposite the apex. -/
theorem length_place {κ : Fin 5 → ℝ} (hκ : κ ∈ cone.stdRealization) :
    length (place κ) ≤ 1 ∧ (0 < κ 1 → length (place κ) < 1) := by
  obtain ⟨ht, μ, hμ, e⟩ := exists_eq_join hκ
  obtain ⟨h0, h2⟩ := length_pos_le hμ
  have ha := strictAntiOn_radius h0 h2
  have hr := ha.antitoneOn ht (right_mem_Icc.2 zero_le_one) ht.2
  rw [radius_one] at hr
  rw [e, place_join ht.2, length_smul hr, ← e, ← mul_inv_cancel₀ h0.ne', mul_comm _ (_)⁻¹,
    ← radius_zero]
  exact ⟨mul_le_mul_of_nonneg_right
    (ha.antitoneOn (left_mem_Icc.2 zero_le_one) ht ht.1) h0.le, fun h =>
      mul_lt_mul_of_pos_right (ha (left_mem_Icc.2 zero_le_one) ht h) h0⟩

/-- Every point of the closed ball is the place of a point of the cone. -/
theorem exists_place_eq {p : ℝ × ℝ × ℝ} (hp : length p ≤ 1) :
    ∃ κ ∈ cone.stdRealization, place κ = p := by
  let x : EuclideanSpace ℝ (Fin 3) := !₂[p.1, p.2.1, p.2.2]
  have hx : ‖x‖ = length p := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [length, x]
  obtain ⟨μ, hμ, e⟩ : ∃ μ ∈ (simplexBoundaryB 2).stdRealization,
      x = (length p / length (direction (join 0 μ))) • simplexPoint 2 μ := by
    rcases eq_or_ne x 0 with h | h
    · exact ⟨Pi.single 0 1, Manifold.mem_realization_simplexBoundary_iff.2
        ⟨single_mem_stdSimplex ℝ 0, 1, by simp⟩, by rw [← hx, h]; simp⟩
    · obtain ⟨μ, e⟩ := (Manifold.simplexBoundaryHomeomorphSphere 2).surjective
        ⟨‖x‖⁻¹ • x, by simp [norm_smul, h]⟩
      refine ⟨μ, μ.2, ?_⟩
      rw [← hx, length_direction, outer_join, div_eq_mul_inv, mul_smul, Manifold.simplexPoint_apply,
        ← Manifold.coe_simplexBoundaryHomeomorphSphere, e, smul_inv_smul₀ (norm_ne_zero_iff.2 h)]
  obtain ⟨h0, h2⟩ := length_pos_le hμ
  obtain ⟨t, ht, hr⟩ := intermediate_value_Icc' zero_le_one (continuousOn_radius h0 h2)
    (show length p / length (direction (join 0 μ)) ∈ _ by
      rw [radius_one, radius_zero, ← one_div]
      exact ⟨div_nonneg (Real.sqrt_nonneg _) h0.le, by gcongr⟩)
  refine ⟨_, join_mem ht hμ, ?_⟩
  rw [place_join ht.2, hr]
  generalize length p / length (direction (join 0 μ)) = c at e ⊢
  rw [direction_eq, outer_join]
  exact (Prod.ext (congrArg (· 0) e) (Prod.ext (congrArg (· 1) e) (congrArg (· 2) e))).symm

/-! ### Smoothness -/

theorem direction_ne_zero {κ : Fin 5 → ℝ} (hκ : κ ∈ cone.stdRealization) (h : κ 1 < 1) :
    length (direction κ) ≠ 0 := by
  obtain ⟨ht, μ, hμ, e⟩ := exists_eq_join hκ
  rw [e, direction_join, length_smul (by linarith)]
  exact mul_ne_zero (by linarith) (length_pos_le hμ).1.ne'

theorem factor_pos {κ : Fin 5 → ℝ} (hκ : κ ∈ cone.stdRealization) : 0 < factor κ := by
  have ht := (exists_eq_join hκ).1.2
  have hl : 0 ≤ length (direction κ) := Real.sqrt_nonneg _
  have hb : 0 ≤ 1 - blend (κ 1) := sub_nonneg.2 (Real.smoothTransition.le_one _)
  rcases le_or_gt (κ 1) (21 / 100) with h | h
  · rw [factor, blend_eq_zero h, sub_zero, one_mul, zero_div, add_zero]
    exact div_pos (by linarith) (hl.lt_of_ne' (direction_ne_zero hκ (by linarith)))
  · exact add_pos_of_nonneg_of_pos (div_nonneg (mul_nonneg hb (by linarith)) hl)
      (div_pos (Real.smoothTransition.pos_of_pos (by linarith)) (by linarith))

/-- The factor is smooth at the points of the cone. -/
theorem contDiffAt_factor {κ : Fin 5 → ℝ} (hκ : κ ∈ cone.stdRealization) :
    ContDiffAt ℝ ∞ factor κ := by
  have h1 : ContDiffAt ℝ ∞ (fun κ : Fin 5 → ℝ => κ 1) κ := by fun_prop
  have hb : ContDiffAt ℝ ∞ (fun κ : Fin 5 → ℝ => blend (κ 1)) κ :=
    contDiff_blend.contDiffAt.comp κ h1
  have hl (h : κ 1 < 1) : ContDiffAt ℝ ∞ (fun κ => length (direction κ)) κ := by
    have := direction_ne_zero hκ h
    refine ContDiffAt.sqrt ?_ fun h0 => this (by rw [length, h0, Real.sqrt_zero])
    fun_prop
  have hA (h : κ 1 < 1) : ContDiffAt ℝ ∞ (fun κ : Fin 5 → ℝ =>
      (1 - blend (κ 1)) * (1 - κ 1 / 2) / length (direction κ)) κ :=
    ((contDiffAt_const.sub hb).mul (contDiffAt_const.sub (h1.div_const 2))).div (hl h)
      (direction_ne_zero hκ h)
  have hB (h : 1 / 5 < κ 1) : ContDiffAt ℝ ∞ (fun κ : Fin 5 → ℝ =>
      blend (κ 1) / (100 * (5 * κ 1 - 1))) κ :=
    hb.div (by fun_prop) (by linarith)
  have ht := (exists_eq_join hκ).1.2
  rcases lt_or_ge (κ 1) (21 / 100) with h | h
  · refine (hA (by linarith)).add ((contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_)
    filter_upwards [h1.continuousAt.eventually_lt_const h] with w hw
    rw [blend_eq_zero hw.le, zero_div]
  rcases ht.lt_or_eq with h' | h'
  · exact (hA h').add (hB (by linarith))
  · refine ContDiffAt.add ((contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_) (hB (by linarith))
    filter_upwards [h1.continuousAt.eventually_const_lt (show 23 / 100 < κ 1 by linarith)] with w hw
    rw [blend_eq_one hw.le, sub_self, zero_mul, zero_div]

theorem contDiffAt_place {κ : Fin 5 → ℝ} (hκ : κ ∈ cone.stdRealization) :
    ContDiffAt ℝ ∞ place κ :=
  (contDiffAt_factor hκ).smul direction.contDiff.contDiffAt

theorem join_eq (t : ℝ) (μ : Fin 4 → ℝ) :
    join t μ = join 0 μ + t • (Pi.single 1 1 - join 0 μ) := by
  funext i
  rcases Fin.eq_self_or_eq_succAbove 1 i with rfl | ⟨i, rfl⟩
  · simp
  · simp [Fin.succAbove_ne]
    ring

/-- The derivative of the place is injective on the directions of each simplex. -/
theorem eq_zero_of_fderiv_place {s : Finset (Fin 5)} (hs : s ∈ cone.faces) {κ : Fin 5 → ℝ}
    (hκ : κ ∈ closedFace s) {v : Fin 5 → ℝ} (hv : ∀ i ∉ s, v i = 0) (hv0 : ∑ i, v i = 0)
    (h : fderiv ℝ place κ v = 0) : v = 0 := by
  have hκ' : κ ∈ cone.stdRealization := closedFace_subset_realization _ hs hκ
  have hf := ((contDiffAt_factor hκ').differentiableAt (by simp)).hasFDerivAt
  have hp : HasFDerivAt place _ κ := hf.smul direction.hasFDerivAt
  set c := fderiv ℝ factor κ v with hc
  have hw : direction (factor κ • v + c • κ) = 0 := by
    rw [map_add, map_smul, map_smul, ← h, hp.fderiv]
    simp [hc]
  -- so `v` points along the ray
  have hv' : factor κ • v = c • (Pi.single 1 1 - κ) := by
    set w := factor κ • v + c • κ with hw'
    have h2 : w 2 - w 0 = 0 := congrArg (·.1) hw
    have h3 : w 3 - w 0 = 0 := congrArg (·.2.1) hw
    have h4 : w 4 - w 0 = 0 := congrArg (·.2.2) hw
    have hsum : ∑ i, w i = c := by
      simp [hw', Finset.sum_add_distrib, ← Finset.mul_sum, hv0, hκ.1.2]
    have h0 : w 0 = 0 := by
      obtain ⟨i, hi, his⟩ := Finset.not_subset.1 hs.2
      have hi0 : w i = 0 := by simp [hw', hv i his, hκ.2 i his]
      fin_cases i
      exacts [hi0, absurd rfl (Finset.ne_of_mem_erase hi), (sub_eq_zero.1 h2).symm.trans hi0,
        (sub_eq_zero.1 h3).symm.trans hi0, (sub_eq_zero.1 h4).symm.trans hi0]
    have h1 : w 1 = c := by
      rw [Fin.sum_univ_five] at hsum
      linarith
    rw [smul_sub, eq_sub_iff_add_eq, ← hw']
    funext i
    fin_cases i <;> simp [h1, h0] <;> linarith
  obtain ⟨ht, μ, hμ, e⟩ := exists_eq_join hκ'
  have he : Pi.single 1 1 - κ = (1 - κ 1) • (Pi.single 1 1 - join 0 μ) := by
    conv_lhs => rw [e, join_eq]
    module
  refine (smul_eq_zero_iff_right (factor_pos hκ').ne').1 ?_
  rw [hv']
  rcases ht.2.eq_or_lt with h1 | h1
  · rw [he, h1, sub_self, zero_smul, smul_zero]
  obtain ⟨r, hr0, hr⟩ := exists_hasDerivAt_radius (length_pos_le hμ).1 (length_pos_le hμ).2 ht.2
  have hj : HasDerivAt (fun t => join t μ) (Pi.single 1 1 - join 0 μ) (κ 1) := by
    rw [funext fun t => join_eq t μ]
    simpa using ((hasDerivAt_id (κ 1)).smul_const (Pi.single 1 1 - join 0 μ)).const_add (join 0 μ)
  have hd := ((hr.smul_const (direction (join 0 μ))).congr_of_eventuallyEq
    ((eventually_lt_nhds h1).mono fun t ht => place_join ht.le μ)).unique
      (hp.comp_hasDerivAt_of_eq (κ 1) hj e)
  have h2 := congrArg (fderiv ℝ place κ) hv'
  rw [map_smul, h, smul_zero, he, smul_smul, map_smul, hp.fderiv, ← hd, smul_smul, eq_comm,
    smul_eq_zero] at h2
  rcases h2 with h2 | h2
  · rw [(mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right (neg_ne_zero.2 hr0.ne'))).resolve_right
      (sub_pos.2 h1).ne', zero_smul]
  · have := (length_pos_le hμ).1
    simp [h2, length] at this

end FurtherTheory.DualBall

end

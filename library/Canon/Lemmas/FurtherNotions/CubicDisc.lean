/-
Discs over the flat disc of the four-ball that are smooth, once differentiable or cusped.
-/
import Canon.Knot.Slice
import Canon.Lemmas.Knot.SliceChart
import Canon.Lemmas.Manifold.AdaptedChart
import Mathlib.Analysis.InnerProductSpace.NormPow

/-!
# Discs with a rough centre

For `k = 1, 2, 3` the equations `x₂³ = r²ᵏ (1 - r²)³`, `x₃ = 0`, `r² ≤ 1`, where `r² = x₀² + x₁²`,
describe a disc in the four-ball whose boundary is the great circle `x₂ = x₃ = 0`.  Near the great
circle all three are smooth, and transverse to the sphere.  At the centre the disc is a cusp for
`k = 1`, has a tangent plane that varies continuously for `k = 2`, and is smooth for `k = 3`.  So
`k = 3` gives a slice disc of the unknot, but the two others do not, although they have charts
adapted to the ball that are smooth with a merely continuous inverse, and once differentiable with
such an inverse, respectively.

## Main results

* `FurtherNotions.CubicDisc.isSliceSurface_disc_three`: the disc `k = 3` is a slice disc.
* `FurtherNotions.CubicDisc.not_isSliceSurface_disc`: the two others are no slice surfaces.
* `FurtherNotions.CubicDisc.exists_chart_disc_one`, `FurtherNotions.CubicDisc.exists_chart_disc_two`: the
  charts that these have.
-/

open Knot Metric Set Filter Asymptotics
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.CubicDisc

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-! ### The discs -/

/-- The disc `x₂³ = r²ᵏ (1 - r²)³` of the hyperplane `x₃ = 0` over the flat disc, where `r` is the
distance from the axis `x₀ = x₁ = 0`. -/
def disc (k : ℕ) : Set E4 :=
  {x | x 2 ^ 3 = (x 0 ^ 2 + x 1 ^ 2) ^ k * (1 - (x 0 ^ 2 + x 1 ^ 2)) ^ 3 ∧ x 3 = 0 ∧
    x 0 ^ 2 + x 1 ^ 2 ≤ 1}

/-- The third power, as a homeomorphism of the line. -/
def cube : ℝ ≃ₜ ℝ :=
  ((Odd.strictMono_pow (R := ℝ) ⟨1, rfl⟩ : StrictMono fun t : ℝ => t ^ 3).orderIsoOfSurjective _
    ((continuous_pow 3).surjective (tendsto_pow_atTop three_ne_zero)
      ((tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop three_ne_zero).comp
        tendsto_neg_atBot_atTop)).congr fun t => by simp; ring))).toHomeomorph

/-- The value of the homeomorphism. -/
theorem cube_apply (t : ℝ) : cube t = t ^ 3 := rfl

/-- The height `x₂` of the disc as a function of `r²`. -/
def height (k : ℕ) (t : ℝ) : ℝ := cube.symm (t ^ k) * (1 - t)

/-- The disc is the graph of the height over the flat disc. -/
theorem mem_disc_iff {k : ℕ} {x : E4} : x ∈ disc k ↔
    x 2 = height k (x 0 ^ 2 + x 1 ^ 2) ∧ x 3 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by
  refine and_congr_left fun _ => ?_
  have h : cube (height k (x 0 ^ 2 + x 1 ^ 2)) =
      (x 0 ^ 2 + x 1 ^ 2) ^ k * (1 - (x 0 ^ 2 + x 1 ^ 2)) ^ 3 := by
    rw [cube_apply, height, mul_pow, ← cube_apply (cube.symm _), cube.apply_symm_apply]
  rw [← h, ← cube_apply, cube.injective.eq_iff]

/-- The height is at most `1 - r²`. -/
theorem height_sq_le {k : ℕ} {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : height k t ^ 2 ≤ (1 - t) ^ 2 := by
  have hc : cube (cube.symm (t ^ k)) = t ^ k := cube.apply_symm_apply _
  rw [cube_apply] at hc
  have hc0 : 0 ≤ cube.symm (t ^ k) := by
    by_contra h
    have := Odd.pow_neg (n := 3) ⟨1, rfl⟩ (not_le.1 h)
    linarith [pow_nonneg h0 k]
  have hc1 : cube.symm (t ^ k) ≤ 1 := by
    by_contra h
    have := one_lt_pow₀ (not_le.1 h) three_ne_zero
    linarith [pow_le_one₀ (n := k) h0 h1]
  rw [height, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hc0 hc1)

/-- Off the centre the height is smooth. -/
theorem contDiffOn_height (k : ℕ) : ContDiffOn ℝ ∞ (height k) (Ioi 0) := by
  refine ContDiffOn.mul (fun t ht => ?_) (by fun_prop)
  have ht' : t ^ k ≠ 0 := pow_ne_zero k (ne_of_gt ht)
  have hs : cube.symm (t ^ k) ≠ 0 := fun h => ht' (by
    rw [← cube.apply_symm_apply (t ^ k), h, cube_apply, zero_pow three_ne_zero])
  have h1 : ContDiffAt ℝ ∞ cube.symm (t ^ k) :=
    cube.toOpenPartialHomeomorph.contDiffAt_symm_deriv
      (f₀' := 3 * cube.symm (t ^ k) ^ 2) (by positivity) (mem_univ _)
      (hasDerivAt_pow 3 (cube.symm (t ^ k))) (contDiff_id.pow 3).contDiffAt
  exact (h1.comp t (contDiff_id.pow k).contDiffAt).contDiffWithinAt

/-- The height is continuous. -/
theorem continuous_height (k : ℕ) : Continuous (height k) :=
  (cube.symm.continuous.comp (continuous_pow k)).mul (continuous_const.sub continuous_id)

/-- The points of the disc on the sphere are the great circle `x₂ = x₃ = 0`. -/
theorem disc_inter_sphere {k : ℕ} (hk : k ≠ 0) :
    disc k ∩ sphere 0 1 = Subtype.val '' unknot.toSphere.carrier := by
  rw [coe_image_carrier_unknot_toSphere]
  ext x
  rw [mem_inter_iff, mem_disc_iff, mem_sphere_zero_iff_norm, mem_ofPred_eq]
  have hn := norm_sq_eq_sum_four x
  constructor
  · rintro ⟨⟨h2, h3, h⟩, h1⟩
    have ht : 0 ≤ x 0 ^ 2 + x 1 ^ 2 := by positivity
    have hh := height_sq_le (k := k) ht h
    rw [h1, h3] at hn
    have e : x 0 ^ 2 + x 1 ^ 2 = 1 := by
      rcases ht.eq_or_lt with h0 | h0
      · rw [← h0, height, zero_pow hk, show cube.symm 0 = 0 from
          cube.injective (by rw [cube.apply_symm_apply, cube_apply]; simp)] at h2
        rw [h2] at hn
        linarith
      · rw [← h2] at hh
        by_contra hne
        nlinarith [lt_of_le_of_ne h hne]
    exact ⟨by rw [h2, e, height, sub_self, mul_zero], h3, e⟩
  · rintro ⟨h2, h3, h⟩
    rw [h2, h3] at hn
    refine ⟨⟨by rw [h2, h, height, sub_self, mul_zero], h3, h.le⟩, ?_⟩
    rw [← pow_left_inj₀ (norm_nonneg x) one_pos.le two_ne_zero, hn]
    linarith

/-- The flat disc is carried to the disc by lifting its points. -/
def discHomeomorph (k : ℕ) : flatDisc ≃ₜ disc k where
  toFun x := ⟨!₂[x.1 0, x.1 1, height k (x.1 0 ^ 2 + x.1 1 ^ 2), 0],
    mem_disc_iff.2 (by simpa using x.2.2.2)⟩
  invFun y := ⟨!₂[y.1 0, y.1 1, 0, 0], by simpa [flatDisc] using y.2.2.2⟩
  left_inv x := by
    ext i
    fin_cases i <;> simp [x.2.1, x.2.2.1]
  right_inv y := by
    ext i
    fin_cases i <;> simp [(mem_disc_iff.1 y.2).1, y.2.2.1]
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    have := continuous_height k
    fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i <;> simp <;> fun_prop

/-- The disc is, as a space, a surface of genus zero with one boundary circle. -/
theorem isOfType_disc (k : ℕ) : Surface.IsOfType (disc k) 0 1 0 :=
  isOfType_flatDisc.of_homeomorph (discHomeomorph k)

/-- A point of the disc off its edge lies in the open ball. -/
theorem mem_ball_of_mem_disc {k : ℕ} (hk : k ≠ 0) {p : E4} (hp : p ∈ disc k)
    (h1 : p 0 ^ 2 + p 1 ^ 2 ≠ 1) : p ∈ ball (0 : E4) 1 := by
  obtain ⟨h2, h3, h⟩ := mem_disc_iff.1 hp
  have ht : 0 ≤ p 0 ^ 2 + p 1 ^ 2 := by positivity
  have hn := norm_sq_eq_sum_four p
  have hh := height_sq_le (k := k) ht h
  rw [← h2] at hh
  rw [h3] at hn
  refine mem_ball_zero_iff.2 (lt_of_le_of_ne ?_ fun e => h1 ?_)
  · rw [← pow_le_one_iff_of_nonneg (norm_nonneg p) two_ne_zero]
    nlinarith
  · have := (disc_inter_sphere hk).subset ⟨hp, mem_sphere_zero_iff_norm.2 e⟩
    rw [coe_image_carrier_unknot_toSphere] at this
    exact this.2.2

/-- In the open ball the last condition on the points of the disc is void. -/
theorem mem_disc_iff_of_mem_ball {k : ℕ} {x : E4} (hx : x ∈ ball (0 : E4) 1) :
    x ∈ disc k ↔ x 2 = height k (x 0 ^ 2 + x 1 ^ 2) ∧ x 3 = 0 := by
  rw [mem_disc_iff, and_iff_left_of_imp (a := x 3 = 0) fun _ => ?_]
  have h := norm_sq_eq_sum_four x
  have h1 := mem_ball_zero_iff.1 hx
  nlinarith [sq_nonneg (x 2), sq_nonneg (x 3), norm_nonneg x]

/-! ### Charts -/

/-- The image of a set under an open partial homeomorphism, by membership. -/
theorem image_source_inter_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) {s : Set X} {t : Set Y}
    (h : ∀ x ∈ e.source, x ∈ s ↔ e x ∈ t) : e '' (e.source ∩ s) = e.target ∩ t := by
  rw [image_source_inter_eq_iff]
  intro y hy
  rw [h _ (e.map_target hy), e.right_inv hy]

section Column

variable (κ : ℝ ≃ₜ ℝ) {w : ℝ × ℝ → ℝ} (hw : Continuous w)

/-- The homeomorphism of `ℝ⁴` that straightens the set `κ x₂ = w (x₀, x₁)`, `x₃ = 0` to the plane
`y₂ = y₃ = 0` and moves everything by `2` along the first axis. -/
def straighten : E4 ≃ₜ E4 where
  toFun x := !₂[x 0 + 2, x 1, κ (x 2) - w (x 0, x 1), x 3]
  invFun y := !₂[y 0 - 2, y 1, κ.symm (y 2 + w (y 0 - 2, y 1)), y 3]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv y := by ext i; fin_cases i <;> simp
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop

variable {κ hw} {n : WithTop ℕ∞}

/-- The straightening is as smooth as `κ` and `w`. -/
theorem contDiff_straighten (hκ : ContDiff ℝ n κ) (hw' : ContDiff ℝ n w) :
    ContDiff ℝ n (straighten κ hw) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [straighten] <;> fun_prop

/-- Its inverse is as smooth as the inverse of `κ` and `w`. -/
theorem contDiff_straighten_symm (hκ : ContDiff ℝ n κ.symm) (hw' : ContDiff ℝ n w) :
    ContDiff ℝ n (straighten κ hw).symm := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [straighten] <;> fun_prop

/-- At a point of the open ball the straightening is a chart adapted to the ball and to the set. -/
theorem exists_chart_of_mem_ball {S : Set E4} {p : E4} (hp : p ∈ ball (0 : E4) 1)
    (hS : ∀ x ∈ ball (0 : E4) 1, x ∈ S ↔ κ (x 2) = w (x 0, x 1) ∧ x 3 = 0) :
    ∃ φ : OpenPartialHomeomorph E4 E4, p ∈ φ.source ∧ ⇑φ = straighten κ hw ∧
      ⇑φ.symm = (straighten κ hw).symm ∧
      φ '' (φ.source ∩ closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0} ∧
      φ '' (φ.source ∩ S) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0} := by
  refine ⟨(straighten κ hw).toOpenPartialHomeomorph.restrOpen (ball 0 1) isOpen_ball,
    by simpa using hp, rfl, rfl, image_source_inter_eq _ fun x hx => ?_,
    image_source_inter_eq _ fun x hx => ?_⟩
  all_goals
    have hx' : x ∈ ball (0 : E4) 1 := by simpa using hx
    have h0 : 0 ≤ x 0 + 2 := by
      have := (abs_le.1 ((abs_coord_le_norm x 0).trans (mem_ball_zero_iff.1 hx').le)).1
      linarith
  · simpa [straighten, h0] using (mem_ball_zero_iff.1 hx').le
  · rw [hS x hx']
    simp [straighten, h0, sub_eq_zero]

end Column

/-- At a point of its edge a disc over the flat disc that is smooth near the edge has a smooth chart
adapted to the ball and to it. -/
theorem exists_chart_of_edge {S : Set E4} {p : E4} (h2 : p 2 = 0) (h3 : p 3 = 0)
    (hp : p 0 ^ 2 + p 1 ^ 2 = 1) {u : ℝ → ℝ} {V : Set ℝ} (hV : IsOpen V) (h1V : 1 ∈ V)
    (hu : ContDiffOn ℝ ∞ u V) (hle : ∀ t ∈ V, t ≤ 1 → t + u t ^ 2 ≤ 1)
    (hS : ∀ x : E4, x 0 ^ 2 + x 1 ^ 2 ∈ V →
      (x ∈ S ↔ x 2 = u (x 0 ^ 2 + x 1 ^ 2) ∧ x 3 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1)) :
    ∃ φ : OpenPartialHomeomorph E4 E4, p ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧
      ContDiffOn ℝ ∞ φ.symm φ.target ∧
      φ '' (φ.source ∩ closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0} ∧
      φ '' (φ.source ∩ S) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0} := by
  set B := boundaryChart (p 0) (p 1) hp with hB
  -- the square of the distance from the axis, in the coordinates of the chart of the flat disc
  set q : E4 → ℝ := fun y => 1 - y 0 - y 2 ^ 2 - y 3 ^ 2 with hq
  have hqc : ContDiff ℝ ∞ q := by fun_prop
  have hqB : ∀ x, q (B x) = x 0 ^ 2 + x 1 ^ 2 := fun x => by
    show 1 - (1 - ‖x‖ ^ 2) - x 2 ^ 2 - x 3 ^ 2 = _
    rw [norm_sq_eq_sum_four]
    ring
  have hBp : B p = 0 := by
    have hn : ‖p‖ ^ 2 = 1 := by rw [norm_sq_eq_sum_four, h2, h3]; linarith
    ext i
    fin_cases i
    · show 1 - ‖p‖ ^ 2 = 0
      rw [hn, sub_self]
    · show -p 1 * p 0 + p 0 * p 1 = 0
      ring
    · exact h2
    · exact h3
  let G : E4 → E4 := fun y => y - u (q y) • EuclideanSpace.single 2 1
  have hG : ContDiffOn ℝ ∞ G (q ⁻¹' V) :=
    contDiffOn_id.sub ((hu.comp hqc.contDiffOn fun y hy => hy).smul contDiffOn_const)
  let N : E4 →L[ℝ] E4 :=
    (EuclideanSpace.proj 0 : E4 →L[ℝ] ℝ).smulRight (deriv u 1 • EuclideanSpace.single 2 1)
  have hNN : ∀ v, N (N v) = 0 := fun v => by simp [N]
  let A : E4 ≃L[ℝ] E4 := ContinuousLinearEquiv.equivOfInverse (.id ℝ E4 + N) (.id ℝ E4 - N)
    (fun v => by simp [hNN]) (fun v => by simp [hNN])
  have hA : HasFDerivAt G (A : E4 →L[ℝ] E4) 0 := by
    have hu' : HasDerivAt u (deriv u 1) (q 0) := by
      simpa [hq] using ((hu.contDiffAt (hV.mem_nhds h1V)).differentiableAt (by simp)).hasDerivAt
    have hc : ∀ i : Fin 4, HasFDerivAt (fun y : E4 => y i) (EuclideanSpace.proj i : E4 →L[ℝ] ℝ) 0 :=
      fun i => (EuclideanSpace.proj (𝕜 := ℝ) i : E4 →L[ℝ] ℝ).hasFDerivAt
    have hq' := (((hasFDerivAt_const (1 : ℝ) (0 : E4)).sub (hc 0)).sub ((hc 2).pow 2)).sub
      ((hc 3).pow 2)
    refine ((hasFDerivAt_id (0 : E4)).sub
      ((hu'.comp_hasFDerivAt (0 : E4) hq').smul_const (EuclideanSpace.single 2 1))).congr_fderiv ?_
    ext v i
    simp [A, N]
    ring_nf
  obtain ⟨Γ, h0Γ, hΓV, hΓ, hΓc, hΓc'⟩ := Manifold.exists_openPartialHomeomorph_contDiffOn
    (hV.preimage hqc.continuous) (by simpa [hq] using h1V) hG hA
  have hmaps : ∀ x ∈ (B.trans Γ).source, x ∈ B.source ∧ B x ∈ Γ.source := fun x hx => by
    simpa using hx
  have hval : ∀ x, B.trans Γ x 0 = 1 - ‖x‖ ^ 2 ∧
      B.trans Γ x 2 = x 2 - u (x 0 ^ 2 + x 1 ^ 2) ∧ B.trans Γ x 3 = x 3 := fun x => by
    have e : B.trans Γ x = B x - u (x 0 ^ 2 + x 1 ^ 2) • EuclideanSpace.single 2 1 := by
      rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hΓ]
      simp only [G, hqB]
    have e0 : B x 0 = 1 - ‖x‖ ^ 2 := rfl
    have e2 : B x 2 = x 2 := rfl
    have e3 : B x 3 = x 3 := rfl
    rw [e]
    simp [e0, e2, e3]
  refine ⟨B.trans Γ, ?_, ?_, ?_, image_source_inter_eq _ fun x hx => ?_,
    image_source_inter_eq _ fun x hx => ?_⟩
  · rw [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage, hBp, hB,
      boundaryChart_source]
    exact ⟨by rw [mem_ofPred_eq]; nlinarith, h0Γ⟩
  · exact hΓc.comp ((contDiffOn_boundaryChart _ _ hp).mono fun x hx => (hmaps x hx).1)
      fun x hx => (hmaps x hx).2
  · refine (contDiffOn_boundaryChart_symm _ _ hp).comp (hΓc'.mono fun y hy => ?_) fun y hy => ?_
    · simpa using (by simpa using hy : y ∈ Γ.target ∧ Γ.symm y ∈ B.target).1
    · exact (by simpa using hy : y ∈ Γ.target ∧ Γ.symm y ∈ B.target).2
  · rw [mem_closedBall_zero_iff, ← pow_le_one_iff_of_nonneg (norm_nonneg x) two_ne_zero,
      mem_ofPred_eq, (hval x).1, sub_nonneg]
  · have hx' : x 0 ^ 2 + x 1 ^ 2 ∈ V := hqB x ▸ hΓV (hmaps x hx).2
    obtain ⟨e0, e2, e3⟩ := hval x
    rw [hS x hx', mem_ofPred_eq, e0, e2, e3, sub_eq_zero, sub_nonneg, norm_sq_eq_sum_four]
    constructor
    · rintro ⟨h2, h3, h⟩
      refine ⟨?_, h2, h3⟩
      have := hle _ hx' h
      rw [h2, h3]
      linarith
    · rintro ⟨h, h2, h3⟩
      exact ⟨h2, h3, by nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]⟩

/-- At a point of its edge each of the discs has a smooth chart adapted to the ball and to it. -/
theorem exists_chart_disc_of_edge (k : ℕ) {p : E4} (hp : p ∈ disc k) (h1 : p 0 ^ 2 + p 1 ^ 2 = 1) :
    ∃ φ : OpenPartialHomeomorph E4 E4, p ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧
      ContDiffOn ℝ ∞ φ.symm φ.target ∧
      φ '' (φ.source ∩ closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0} ∧
      φ '' (φ.source ∩ disc k) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0} := by
  obtain ⟨h2, h3, -⟩ := mem_disc_iff.1 hp
  refine exists_chart_of_edge (by rw [h2, h1]; simp [height]) h3 h1 isOpen_Ioi
    (mem_Ioi.2 one_pos)
    (contDiffOn_height k) (fun t h0 h1 => ?_) fun x _ => mem_disc_iff
  have := height_sq_le (k := k) (le_of_lt h0) h1
  have h0' : (0 : ℝ) < t := h0
  nlinarith

/-- At each of its points the disc `k = 3` has a smooth chart adapted to the ball and to it. -/
theorem exists_chart_disc_three {p : E4} (hp : p ∈ disc 3) :
    ∃ φ : OpenPartialHomeomorph E4 E4, p ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧
      ContDiffOn ℝ ∞ φ.symm φ.target ∧
      φ '' (φ.source ∩ closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0} ∧
      φ '' (φ.source ∩ disc 3) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0} := by
  by_cases h1 : p 0 ^ 2 + p 1 ^ 2 = 1
  · exact exists_chart_disc_of_edge 3 hp h1
  have hw : ContDiff ℝ ∞ fun a : ℝ × ℝ => (a.1 ^ 2 + a.2 ^ 2) * (1 - (a.1 ^ 2 + a.2 ^ 2)) := by
    fun_prop
  obtain ⟨φ, hpφ, hφ, hφ', hB, hS⟩ := exists_chart_of_mem_ball (κ := .refl ℝ) (hw := hw.continuous)
    (mem_ball_of_mem_disc three_ne_zero hp h1) fun x hx => by
      rw [mem_disc_iff_of_mem_ball hx, height, ← cube_apply, cube.symm_apply_apply]
      rfl
  exact ⟨φ, hpφ, hφ ▸ (contDiff_straighten contDiff_id hw).contDiffOn,
    hφ' ▸ (contDiff_straighten_symm contDiff_id hw).contDiffOn, hB, hS⟩

/-- The disc `k = 1` has charts that are smooth homeomorphisms, adapted to the ball and to it; at
the cusp their inverses are not smooth. -/
theorem exists_chart_disc_one {p : E4} (hp : p ∈ disc 1) :
    ∃ φ : OpenPartialHomeomorph E4 E4, p ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧
      φ '' (φ.source ∩ closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0} ∧
      φ '' (φ.source ∩ disc 1) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0} := by
  by_cases h1 : p 0 ^ 2 + p 1 ^ 2 = 1
  · obtain ⟨φ, hpφ, hφ, -, h⟩ := exists_chart_disc_of_edge 1 hp h1
    exact ⟨φ, hpφ, hφ, h⟩
  have hw : ContDiff ℝ ∞ fun a : ℝ × ℝ => cube (height 1 (a.1 ^ 2 + a.2 ^ 2)) := by
    simp only [height, cube_apply, mul_pow, ← cube_apply (cube.symm _), cube.apply_symm_apply]
    fun_prop
  obtain ⟨φ, hpφ, hφ, -, hB, hS⟩ := exists_chart_of_mem_ball (κ := cube) (hw := hw.continuous)
    (mem_ball_of_mem_disc one_ne_zero hp h1) fun x hx => by
      rw [mem_disc_iff_of_mem_ball hx, cube.injective.eq_iff]
  exact ⟨φ, hpφ, hφ ▸ (contDiff_straighten (contDiff_id.pow 3) hw).contDiffOn, hB, hS⟩

/-- The disc `k = 2` has once differentiable charts adapted to the ball and to it. -/
theorem exists_chart_disc_two {p : E4} (hp : p ∈ disc 2) :
    ∃ φ : OpenPartialHomeomorph E4 E4, p ∈ φ.source ∧ ContDiffOn ℝ 1 φ φ.source ∧
      ContDiffOn ℝ 1 φ.symm φ.target ∧
      φ '' (φ.source ∩ closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0} ∧
      φ '' (φ.source ∩ disc 2) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0} := by
  by_cases h1 : p 0 ^ 2 + p 1 ^ 2 = 1
  · obtain ⟨φ, hpφ, hφ, hφ', h⟩ := exists_chart_disc_of_edge 2 hp h1
    exact ⟨φ, hpφ, hφ.of_le (by simp), hφ'.of_le (by simp), h⟩
  have hr : ∀ a : ℝ × ℝ, cube.symm ((a.1 ^ 2 + a.2 ^ 2) ^ 2) =
      ‖Complex.equivRealProdCLM.symm a‖ ^ (4 / 3 : ℝ) := fun a => by
    have e : a.1 ^ 2 + a.2 ^ 2 = ‖Complex.equivRealProdCLM.symm a‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [sq]
    rw [e, ← pow_mul, cube.symm_apply_eq, cube_apply, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  have hw : ContDiff ℝ 1 fun a : ℝ × ℝ => height 2 (a.1 ^ 2 + a.2 ^ 2) := by
    simp only [height, hr]
    exact ((contDiff_norm_rpow (by norm_num)).comp
      Complex.equivRealProdCLM.symm.contDiff).mul (by fun_prop)
  obtain ⟨φ, hpφ, hφ, hφ', hB, hS⟩ := exists_chart_of_mem_ball (κ := .refl ℝ) (hw := hw.continuous)
    (mem_ball_of_mem_disc two_ne_zero hp h1) fun x hx => mem_disc_iff_of_mem_ball hx
  exact ⟨φ, hpφ, hφ ▸ (contDiff_straighten contDiff_id hw).contDiffOn,
    hφ' ▸ (contDiff_straighten_symm contDiff_id hw).contDiffOn, hB, hS⟩

/-! ### The rough centre -/

/-- A map that is twice continuously differentiable at a point differs from its linear part there by
at most a multiple of the square of the distance. -/
theorem exists_norm_sub_fderiv_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {p : E} (hf : ContDiffAt ℝ 2 f p) :
    ∃ C, ∀ᶠ x in 𝓝 p, ‖f x - f p - fderiv ℝ f p (x - p)‖ ≤ C * ‖x - p‖ ^ 2 := by
  obtain ⟨K, t, ht, hK⟩ := (hf.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  have hd : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ f x :=
    (hf.eventually (by simp)).mono fun x hx => hx.differentiableAt (by norm_num)
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem ht hd)
  refine ⟨K, Filter.mem_of_superset (ball_mem_nhds p hδ) fun x hx => ?_⟩
  have hsub : closedBall p ‖x - p‖ ⊆ ball p δ :=
    closedBall_subset_ball (by simpa [dist_eq_norm] using hx)
  refine ((convex_closedBall p ‖x - p‖).norm_image_sub_le_of_norm_fderiv_le'
    (φ := fderiv ℝ f p) (C := K * ‖x - p‖) (fun z hz => (hb (hsub hz)).2) (fun z hz => ?_)
    (mem_closedBall_self (norm_nonneg _)) (by simp [dist_eq_norm])).trans_eq (by ring)
  have h := hK.dist_le_mul z (hb (hsub hz)).1 p (hb (mem_ball_self hδ)).1
  rw [dist_eq_norm, dist_eq_norm] at h
  exact h.trans (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hz) K.2)

/-- A number is zero if its multiples by `s ^ m` are of the order of a higher power of `s`. -/
theorem eq_zero_of_isBigO_pow {m n : ℕ} (hmn : m < n) {c : ℝ}
    (h : (fun s : ℝ => c * s ^ m) =O[𝓝 0] fun s => s ^ n) : c = 0 := by
  by_contra hc
  have h' := (isLittleO_const_mul_left_iff hc).1 (h.trans_isLittleO (isLittleO_pow_pow hmn))
  refine isLittleO_irrefl ?_ h'
  refine Frequently.filter_mono ?_ (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := {(0 : ℝ)}ᶜ))
  exact ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := {(0 : ℝ)}ᶜ)).mono
    fun s hs => pow_ne_zero m hs).frequently

/-- A curve on the disc through its centre. -/
def curve (k : ℕ) (v : E4) (s : ℝ) : E4 :=
  s ^ 3 • v + (s ^ (2 * k) * (1 - s ^ 6)) • EuclideanSpace.single 2 1

/-- The curve runs on the disc. -/
theorem curve_mem_disc (k : ℕ) {v : E4} (hv : v 0 ^ 2 + v 1 ^ 2 = 1) (h2 : v 2 = 0) (h3 : v 3 = 0)
    {s : ℝ} (hs : s ^ 6 ≤ 1) : curve k v s ∈ disc k := by
  have hr : (s ^ 3 * v 0) ^ 2 + (s ^ 3 * v 1) ^ 2 = s ^ 6 := by linear_combination s ^ 6 * hv
  refine ⟨?_, ?_, ?_⟩
  · simp [curve, h2, hr]
    ring
  · simp [curve, h3]
  · simpa [curve, hr] using hs

/-- The distance of the points of the curve from the centre of the ball. -/
theorem norm_curve_sq (k : ℕ) {v : E4} (hv : v 0 ^ 2 + v 1 ^ 2 = 1) (h2 : v 2 = 0) (h3 : v 3 = 0)
    (s : ℝ) : ‖curve k v s‖ ^ 2 = s ^ 6 + (s ^ (2 * k) * (1 - s ^ 6)) ^ 2 := by
  rw [norm_sq_eq_sum_four]
  simp [curve, h2, h3]
  linear_combination s ^ 6 * hv

/-- A linear functional that is of second order on the disc `k = 1` or `k = 2` near its centre
vanishes on the first three coordinate axes. -/
theorem apply_single_eq_zero {k : ℕ} (hk : k = 1 ∨ k = 2) {ℓ : E4 →L[ℝ] ℝ} {C : ℝ}
    (h : ∀ᶠ x in 𝓝 (0 : E4), x ∈ disc k → |ℓ x| ≤ C * ‖x‖ ^ 2) :
    ∀ i : Fin 4, i ≠ 3 → ℓ (EuclideanSpace.single i 1) = 0 := by
  have hC : 0 ≤ |C| := abs_nonneg C
  -- the estimate on the two curves in opposite directions
  have key : ∀ v : E4, v 0 ^ 2 + v 1 ^ 2 = 1 → v 2 = 0 → v 3 = 0 → ∀ᶠ s in 𝓝 (0 : ℝ),
      |s| ≤ 1 / 2 ∧ |s ^ 3 * ℓ v + s ^ (2 * k) * (1 - s ^ 6) * ℓ (EuclideanSpace.single 2 1)| ≤
        |C| * (s ^ 6 + (s ^ (2 * k) * (1 - s ^ 6)) ^ 2) := fun v hv h2 h3 => by
    have hc : Tendsto (curve k v) (𝓝 0) (𝓝 0) := by
      have : Continuous (curve k v) := by unfold curve; fun_prop
      refine this.tendsto' _ _ ?_
      rcases hk with rfl | rfl <;> simp [curve]
    have hs : ∀ᶠ s : ℝ in 𝓝 0, |s| ≤ 1 / 2 := by
      filter_upwards [closedBall_mem_nhds (0 : ℝ) one_half_pos] with s hs
      simpa using hs
    filter_upwards [hc.eventually h, hs] with s h1 hs
    refine ⟨hs, ?_⟩
    have hs6 : s ^ 6 ≤ 1 := by
      rw [← Even.pow_abs ⟨3, rfl⟩]
      exact pow_le_one₀ (abs_nonneg s) (hs.trans (by norm_num))
    have h4 := h1 (curve_mem_disc k hv h2 h3 hs6)
    rw [norm_curve_sq k hv h2 h3] at h4
    refine le_trans (le_of_eq ?_) (h4.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
      (by positivity)))
    simp [curve]
  -- both parts are of higher order
  have two : ∀ v : E4, v 0 ^ 2 + v 1 ^ 2 = 1 → v 2 = 0 → v 3 = 0 → ∀ᶠ s in 𝓝 (0 : ℝ),
      |ℓ v * s ^ 3| ≤ 2 * |C| * |s ^ 4| ∧
      |ℓ (EuclideanSpace.single 2 1) * s ^ (2 * k)| ≤ 4 * |C| * |s ^ (2 * k + 1)| :=
    fun v hv h2 h3 => by
    filter_upwards [key v hv h2 h3, key (-v) (by simpa using hv) (by simp [h2]) (by simp [h3])]
      with s ⟨hs, h1⟩ ⟨_, h2⟩
    rw [map_neg] at h2
    generalize ℓ v = a at *
    generalize ℓ (EuclideanSpace.single 2 1) = b at *
    have hpow : ∀ m n : ℕ, m ≤ n → |s| ^ n ≤ |s| ^ m := fun m n h =>
      pow_le_pow_of_le_one (abs_nonneg s) (hs.trans (by norm_num)) h
    have h6 : s ^ 6 = |s| ^ 6 := (Even.pow_abs ⟨3, rfl⟩ s).symm
    have h6' : s ^ 6 ≤ 1 / 2 := by
      rw [h6]
      exact (hpow 1 6 (by norm_num)).trans (by simpa using hs)
    have h60 : 0 ≤ s ^ 6 := by positivity
    have hh : (s ^ (2 * k) * (1 - s ^ 6)) ^ 2 ≤ |s| ^ (4 * k) := by
      rw [mul_pow, ← pow_mul, show 2 * k * 2 = 4 * k by ring,
        ← Even.pow_abs (n := 4 * k) ⟨2 * k, by ring⟩]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by linarith) (by linarith))
    have hsum : |s ^ 3 * a| ≤ |C| * (s ^ 6 + |s| ^ (4 * k)) ∧
        |s ^ (2 * k) * (1 - s ^ 6) * b| ≤ |C| * (s ^ 6 + |s| ^ (4 * k)) := by
      have h5 := mul_le_mul_of_nonneg_left (add_le_add_right hh (s ^ 6)) hC
      have h1' := abs_le.1 (h1.trans h5)
      have h2' := abs_le.1 (h2.trans h5)
      constructor <;> rw [abs_le] <;> constructor <;> linarith
    constructor
    · rw [mul_comm, abs_pow]
      refine hsum.1.trans ?_
      have : s ^ 6 + |s| ^ (4 * k) ≤ 2 * |s| ^ 4 := by
        rw [h6]
        have := hpow 4 6 (by norm_num)
        have := hpow 4 (4 * k) (by rcases hk with rfl | rfl <;> norm_num)
        linarith
      nlinarith
    · have h3 : |s ^ (2 * k) * (1 - s ^ 6) * b| = (1 - s ^ 6) * |b * s ^ (2 * k)| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - s ^ 6)]
        ring
      have h4 := h3 ▸ hsum.2
      have h5 : s ^ 6 + |s| ^ (4 * k) ≤ 2 * |s| ^ (2 * k + 1) := by
        rw [h6]
        have := hpow (2 * k + 1) 6 (by rcases hk with rfl | rfl <;> norm_num)
        have := hpow (2 * k + 1) (4 * k) (by rcases hk with rfl | rfl <;> norm_num)
        linarith
      rw [abs_pow]
      have h7 := abs_nonneg (b * s ^ (2 * k))
      nlinarith [mul_le_mul_of_nonneg_left h5 hC]
  have he2 : ℓ (EuclideanSpace.single 2 1) = 0 :=
    eq_zero_of_isBigO_pow (Nat.lt_succ_self (2 * k)) (IsBigO.of_bound (4 * |C|)
      ((two (EuclideanSpace.single 0 1) (by simp) (by simp) (by simp)).mono fun s hs => hs.2))
  have hv : ∀ v : E4, v 0 ^ 2 + v 1 ^ 2 = 1 → v 2 = 0 → v 3 = 0 → ℓ v = 0 := fun v hv h2 h3 =>
    eq_zero_of_isBigO_pow (by norm_num : 3 < 4) (IsBigO.of_bound (2 * |C|)
      ((two v hv h2 h3).mono fun s hs => hs.1))
  intro i hi
  fin_cases i
  · exact hv _ (by simp) (by simp) (by simp)
  · exact hv _ (by simp) (by simp) (by simp)
  · exact he2
  · exact absurd rfl hi

/-- The centre of the ball is a point of the disc. -/
theorem zero_mem_disc {k : ℕ} (hk : k ≠ 0) : (0 : E4) ∈ disc k := by
  simp [disc, hk]

/-- **The centre of the disc is a rough point** for `k = 1`, a cusp, and for `k = 2`, where the disc
is only once differentiable: no smooth chart of `ℝ⁴` flattens it there. -/
theorem false_of_chart_disc {k : ℕ} (hk : k = 1 ∨ k = 2) {φ : OpenPartialHomeomorph E4 E4}
    (h0 : (0 : E4) ∈ φ.source) (hφ : ContDiffOn ℝ ∞ φ φ.source)
    (hφ' : ContDiffOn ℝ ∞ φ.symm φ.target)
    (hS : φ '' (φ.source ∩ disc k) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0}) : False := by
  have hqt : φ 0 ∈ φ.target := φ.map_source h0
  have hc : ContDiffAt ℝ ∞ φ 0 := (hφ _ h0).contDiffAt (φ.open_source.mem_nhds h0)
  have hd' : DifferentiableAt ℝ φ.symm (φ 0) :=
    ((hφ' _ hqt).contDiffAt (φ.open_target.mem_nhds hqt)).differentiableAt (by simp)
  set A := fderiv ℝ φ 0 with hA
  -- the derivative is injective
  have hinj : ∀ w, A w = 0 → w = 0 := fun w hw => by
    have h1 : HasFDerivAt (φ.symm ∘ φ) ((fderiv ℝ φ.symm (φ 0)).comp A) 0 :=
      hd'.hasFDerivAt.comp 0 (hc.differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (φ.symm ∘ φ) (ContinuousLinearMap.id ℝ _) 0 := by
      refine (hasFDerivAt_id (0 : E4)).congr_of_eventuallyEq ?_
      filter_upwards [φ.open_source.mem_nhds h0] with z hz
      simp [φ.left_inv hz]
    simpa [hw] using (DFunLike.congr_fun (h1.unique h2) w).symm
  have hmem : ∀ x ∈ φ.source, x ∈ disc k → φ x 2 = 0 ∧ φ x 3 = 0 := fun x hx hxS =>
    (hS.subset ⟨x, ⟨hx, hxS⟩, rfl⟩).2.2
  have h0S : (0 : E4) ∈ disc k := zero_mem_disc (by rcases hk with rfl | rfl <;> simp)
  -- its last two coordinates are of second order on the disc, so they vanish on three axes
  obtain ⟨C, hC⟩ := exists_norm_sub_fderiv_le (hc.of_le (m := 2) (WithTop.coe_le_coe.2 le_top))
  have hz : ∀ j : Fin 4, j = 2 ∨ j = 3 → ∀ i : Fin 4, i ≠ 3 →
      A (EuclideanSpace.single i 1) j = 0 := fun j hj =>
    apply_single_eq_zero (ℓ := (EuclideanSpace.proj j).comp A) (C := C) hk (by
      filter_upwards [hC, φ.open_source.mem_nhds h0] with x hx hxs hxS
      rw [sub_zero, ← hA] at hx
      have e : φ x j = 0 ∧ φ 0 j = 0 := by
        have e := hmem x hxs hxS
        have e0 := hmem 0 h0 h0S
        rcases hj with rfl | rfl
        exacts [⟨e.1, e0.1⟩, ⟨e.2, e0.2⟩]
      refine le_trans ?_ hx
      simpa [e.1, e.2] using abs_coord_le_norm (φ x - φ 0 - A x) j)
  -- but three vectors do not fit into a plane
  obtain ⟨c, hc0, hc⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt
    (f := firstTwo ∘ₗ (A : E4 →ₗ[ℝ] E4) ∘ₗ hyperplaneIncl) (by simp))
  have hc' : hyperplaneIncl c = ∑ i : Fin 3, c i • EuclideanSpace.single i.castSucc 1 := by
    ext i
    fin_cases i <;> simp [hyperplaneIncl, Fin.sum_univ_three]
  refine hc (hyperplaneIncl_injective ((hinj _ ?_).trans (map_zero _).symm))
  have h01 : firstTwo (A (hyperplaneIncl c)) = 0 := hc0
  have h23 : ∀ j : Fin 4, j = 2 ∨ j = 3 → A (hyperplaneIncl c) j = 0 := fun j hj => by
    rw [hc', map_sum]
    simp [Fin.sum_univ_three, hz j hj]
  ext j
  fin_cases j
  · simpa [firstTwo] using congrFun h01 0
  · simpa [firstTwo] using congrFun h01 1
  · exact h23 2 (.inl rfl)
  · exact h23 3 (.inr rfl)

/-! ### Slice surfaces -/

/-- The disc `k = 3` is a slice disc of the unknot. -/
theorem isSliceSurface_disc_three : IsSliceSurface unknot.toSphere (disc 3) 0 :=
  ⟨fun _ hp => exists_chart_disc_three hp, disc_inter_sphere three_ne_zero, isOfType_disc 3⟩

/-- The discs `k = 1` and `k = 2` are no slice surfaces. -/
theorem not_isSliceSurface_disc {k : ℕ} (hk : k = 1 ∨ k = 2)
    {K : Link (𝓡 3) (sphere (0 : E4) 1) 1} {g : ℕ} : ¬ IsSliceSurface K (disc k) g := fun h => by
  obtain ⟨φ, h0, hφ, hφ', -, hS⟩ := h.1 0 (zero_mem_disc (by rcases hk with rfl | rfl <;> simp))
  exact false_of_chart_disc hk h0 hφ hφ' hS

end FurtherNotions.CubicDisc

end

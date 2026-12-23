/-
The solid torus with all parametrisations of its boundary torus.
-/
import Canon.Lemmas.BorderedFloer.SolidTorusRepresents.Boundary
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Framed solid tori

The angles of the boundary of the solid torus are changed by an integer matrix `A` of determinant
`1` or `-1`, so that the parametrisation of the boundary by the surface of a pointed matched circle
of genus one becomes another one.

## Main results

* `BorderedFloer.SolidModel.framed`: the parametrisation with the matrix `A`.
* `BorderedFloer.SolidModel.isBorderedManifold_framed_iff`: it makes the solid torus a bordered
  manifold exactly when `A` has determinant `1`.
-/

open scoped Manifold ContDiff Real Topology
open Set Complex ComplexConjugate Module BorderedFloer.PlanarBand
open BorderedFloer.PointedMatchedCircle BorderedFloer.TorusSurface
open BorderedFloer.AnalyticDiagramTest (torusCircle)

noncomputable section

namespace BorderedFloer

/-- In genus one the pairs of a pointed matched circle alternate. -/
theorem PointedMatchedCircle.partner_eq_add_two (Z : PointedMatchedCircle 1) (p : Fin (4 * 1)) :
    Z.partner p = p + 2 := by
  have e1 : ∀ q : Fin (4 * 1), q ≠ q + 1 := by decide
  have e3 : ∀ q : Fin (4 * 1), q = q + 3 + 1 := by decide
  have key : ∀ q, Z.partner q ≠ q + 1 := fun q hq => by
    have hfix : surgeryNext Z.matching q = q := by
      change Z.partner (finRotate (4 * 1) q) = q
      rw [finRotate_apply, ← hq, Z.partner_partner]
    obtain ⟨j, hj⟩ := Z.connected q (q + 1)
    rw [Function.iterate_fixed hfix] at hj
    exact e1 q hj
  have h1 := key p
  have h2 : Z.partner p ≠ p + 3 := fun h => key (p + 3) (by
    rw [← h, Z.partner_partner, h]
    exact e3 p)
  have h3 := Z.partner_ne p
  generalize Z.partner p = r at h1 h2 h3 ⊢
  revert p r
  decide

namespace SolidModel

/-- The linear map of the plane with the matrix `A`. -/
def plane (A : Matrix (Fin 2) (Fin 2) ℤ) (z : ℂ) : ℂ :=
  ⟨A 0 0 * z.re + A 0 1 * z.im, A 1 0 * z.re + A 1 1 * z.im⟩

/-- The identity matrix. -/
theorem plane_one (z : ℂ) : plane 1 z = z := by
  simp [plane]

/-- Products of matrices. -/
theorem plane_mul (A B : Matrix (Fin 2) (Fin 2) ℤ) (z : ℂ) :
    plane (A * B) z = plane A (plane B z) := by
  simp only [plane, Matrix.mul_apply, Fin.sum_univ_two]
  apply Complex.ext <;> push_cast <;> ring

/-- The map depends continuously on the point. -/
theorem continuous_plane (A : Matrix (Fin 2) (Fin 2) ℤ) : Continuous (plane A) := by
  have h : plane A = fun z => ((A 0 0 * z.re + A 0 1 * z.im : ℝ) : ℂ) +
      ((A 1 0 * z.re + A 1 1 * z.im : ℝ) : ℂ) * I := funext fun z => by
    apply Complex.ext <;> simp [plane]
  rw [h]
  fun_prop

/-- Two pairs of angles give one point of the boundary exactly when they differ by full turns. -/
theorem atAngles_one_eq_iff (z z' : ℂ) : atAngles 1 z = atAngles 1 z' ↔
    ∃ m n : ℤ, z.re = z'.re + m * (2 * π) ∧ z.im = z'.im + n * (2 * π) := by
  have key : ∀ x y : ℝ, exp ((x : ℂ) * I) = exp ((y : ℂ) * I) ↔ ∃ m : ℤ, x = y + m * (2 * π) :=
    fun x y => by
      rw [exp_eq_exp_iff_exists_int]
      refine exists_congr fun m => ⟨fun h => ?_, fun h => ?_⟩
      · simpa using congrArg im h
      · rw [h]
        push_cast
        ring
  rw [atAngles_eq_iff one_pos le_rfl one_pos le_rfl, key, key]
  simp

/-- Integer matrices act on the boundary. -/
theorem atAngles_plane_congr (A : Matrix (Fin 2) (Fin 2) ℤ) {z z' : ℂ}
    (h : atAngles 1 z = atAngles 1 z') : atAngles 1 (plane A z) = atAngles 1 (plane A z') := by
  obtain ⟨m, n, h1, h2⟩ := (atAngles_one_eq_iff z z').1 h
  refine (atAngles_one_eq_iff _ _).2 ⟨A 0 0 * m + A 0 1 * n, A 1 0 * m + A 1 1 * n, ?_, ?_⟩ <;>
    simp only [plane, h1, h2] <;> push_cast <;> ring

/-- Glued points of the polygon go to one point of the boundary. -/
theorem atAngles_toAngles_glued (Z : PointedMatchedCircle 1) {x y : Metric.closedBall (0 : ℂ) 1}
    (h : Z.IsGlued x y) : atAngles 1 (toAngles x) = atAngles 1 (toAngles y) :=
  atAngles_glued x y (by
    simpa only [IsGlued, torusCircle.partner_eq_add_two, Z.partner_eq_add_two] using h)

/-- The parametrisation of the boundary of the solid torus by the surface of a pointed matched
circle of genus one, followed by the integer matrix `A` on the angles. -/
def framed (Z : PointedMatchedCircle 1) (A : Matrix (Fin 2) (Fin 2) ℤ) : Z.Surface → SolidModel :=
  Quot.lift (fun x => atAngles 1 (plane A (toAngles x)))
    fun _ _ h => atAngles_plane_congr A (atAngles_toAngles_glued Z h)

/-- With the identity matrix it is the parametrisation `boundaryMap`. -/
theorem framed_one : framed torusCircle 1 = boundaryMap := by
  funext x
  induction x using Quot.ind with
  | mk x => exact congrArg (atAngles 1) (plane_one _)

/-- The point at a radius and a turn of the polygon. -/
theorem framed_polar (Z : PointedMatchedCircle 1) (A : Matrix (Fin 2) (Fin 2) ℤ) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (t : ℝ) : framed Z A (Surface.polar Z r t) =
      atAngles 1 (plane A (toAngles ((r : ℂ) * exp (((2 * π * t : ℝ) : ℂ) * I)))) := by
  rw [Surface.polar, dif_pos hr]
  rfl

/-- The surfaces of two circles of genus one are glued in the same way. -/
theorem isGlued_eq (Z Z' : PointedMatchedCircle 1) : Z.IsGlued = Z'.IsGlued := by
  funext x y
  simp only [IsGlued, Z.partner_eq_add_two, Z'.partner_eq_add_two]

variable {A : Matrix (Fin 2) (Fin 2) ℤ}

/-- For an invertible matrix the parametrisation is an embedding. -/
theorem isEmbedding_framed (Z : PointedMatchedCircle 1) (hA : IsUnit A.det) :
    Topology.IsEmbedding (framed Z A) := by
  have hc : Continuous (framed Z A) := by
    refine continuous_quot_lift _ (continuousOn_univ.1 (continuousOn_point
      (Continuous.continuousOn ?_) fun x _ => ⟨?_, norm_exp_ofReal_mul_I _⟩))
    · have h : Continuous fun z : ℂ => (((1 : ℝ) : ℂ) * exp ((z.re : ℂ) * I),
          exp ((z.im : ℂ) * I)) := by fun_prop
      exact h.comp ((continuous_plane A).comp (continuous_toAngles.comp continuous_subtype_val))
    · rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, norm_one]
  have hi : Function.Injective (framed Z A) := by
    intro a b
    induction a using Quot.ind with
    | mk x =>
      induction b using Quot.ind with
      | mk y =>
        intro e
        have e' := atAngles_plane_congr A⁻¹ e
        rw [← plane_mul, ← plane_mul, Matrix.nonsing_inv_mul A hA, plane_one, plane_one] at e'
        have h : Quot.mk torusCircle.IsGlued x = Quot.mk torusCircle.IsGlued y :=
          isEmbedding_boundaryMap.injective e'
        rwa [isGlued_eq torusCircle Z] at h
  have : CompactSpace Z.Surface := Quot.compactSpace
  exact (hc.isClosedEmbedding hi).isEmbedding

/-- For an invertible matrix the parametrisation covers the boundary. -/
theorem range_framed (Z : PointedMatchedCircle 1) (hA : IsUnit A.det) :
    range (framed Z A) = (𝓡∂ 3).boundary SolidModel := by
  rw [boundary_eq]
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨a, rfl⟩
    induction a using Quot.ind with
    | mk x => exact norm_fst_atAngles zero_le_one le_rfl _
  · obtain ⟨-, h⟩ := angles_spec y
    rw [show ‖(coe y).1‖ = 1 from hy] at h
    have hz : atAngles 1 (plane A⁻¹ (angles y)) ∈ range boundaryMap := by
      rw [range_boundaryMap, boundary_eq]
      exact norm_fst_atAngles zero_le_one le_rfl _
    obtain ⟨a, ha⟩ := hz
    induction a using Quot.ind with
    | mk x =>
      refine ⟨Quot.mk _ x, (atAngles_plane_congr A ha).trans ?_⟩
      rw [← plane_mul, Matrix.mul_nonsing_inv A hA, plane_one, h]

/-! ### Orientation -/

/-- Two continuous angles of one loop turn by the same amount. -/
theorem sub_eq_sub_of_exp_eq {θ θ' : ℝ → ℝ} (hθ : ContinuousOn θ (Icc 0 1))
    (hθ' : ContinuousOn θ' (Icc 0 1))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, exp ((θ t : ℂ) * I) = exp ((θ' t : ℂ) * I)) :
    θ 1 - θ 0 = θ' 1 - θ' 0 := by
  have hT : DiscreteTopology (range ((↑) : ℤ → ℝ)) := by
    have := (Int.isClosedEmbedding_coe_real.isEmbedding.toHomeomorph)
    exact this.symm.isEmbedding.discreteTopology
  obtain ⟨y, -, hy⟩ := isPreconnected_Icc.eqOn_const_of_mapsTo
    (T := range ((↑) : ℤ → ℝ)) (f := fun t => (θ t - θ' t) / (2 * π)) ⟨hT⟩
    ((hθ.sub hθ').div_const _) (fun t ht => by
      obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 (h t ht)
      have hm' : θ t = θ' t + m * (2 * π) := by simpa using congrArg im hm
      exact ⟨m, by simp only [hm']; field_simp; ring⟩) (range_nonempty _)
  have h0 := hy (left_mem_Icc.2 zero_le_one)
  have h1 := hy (right_mem_Icc.2 zero_le_one)
  have e := h0.trans h1.symm
  have hπ := Real.pi_pos
  have e' := (div_left_inj' (by positivity : (2 * π) ≠ 0)).1 e
  linarith

/-- A matrix of determinant one turns angles by a continuous function that grows by a full turn
in each full turn. -/
theorem exists_angle (hA : A.det = 1) : ∃ ψ : ℝ → ℝ, Continuous ψ ∧
    (∀ φ, ψ (φ - 2 * π) = ψ φ - 2 * π) ∧
    ∀ φ : ℝ, plane A (exp ((φ : ℂ) * I)) ≠ 0 ∧ plane A (exp ((φ : ℂ) * I)) =
      (‖plane A (exp ((φ : ℂ) * I))‖ : ℂ) * exp ((ψ φ : ℂ) * I) := by
  set a : ℂ := ⟨(A 0 0 + A 1 1) / 2, (A 1 0 - A 0 1) / 2⟩ with ha
  set b : ℂ := ⟨(A 0 0 - A 1 1) / 2, (A 1 0 + A 0 1) / 2⟩ with hb
  have hdet : (A 0 0 : ℝ) * A 1 1 - A 0 1 * A 1 0 = 1 := by
    rw [Matrix.det_fin_two] at hA
    exact_mod_cast hA
  have hplane : ∀ z : ℂ, plane A z = a * z + b * conj z := fun z => by
    apply Complex.ext <;> simp [plane, ha, hb] <;> ring
  have hab : normSq b < normSq a := by
    simp only [normSq_apply, ha, hb]
    nlinarith
  have ha0 : a ≠ 0 := fun h => by
    rw [h, map_zero] at hab
    exact absurd hab (not_lt.2 (normSq_nonneg b))
  let c : ℝ → ℂ := fun φ => 1 + b / a * exp (((-2 * φ : ℝ) : ℂ) * I)
  have hc : Continuous c := by fun_prop
  have hcs : ∀ φ, c φ ∈ slitPlane := fun φ => by
    refine mem_slitPlane_of_norm_lt_one ?_
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_div, div_lt_one (norm_pos_iff.2 ha0)]
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq] at hab
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hab
  refine ⟨fun φ => a.arg + φ + (c φ).arg, ?_, fun φ => ?_, fun φ => ?_⟩
  · refine (continuous_const.add continuous_id).add (continuous_iff_continuousAt.2 fun φ => ?_)
    exact (continuousAt_arg (hcs φ)).comp hc.continuousAt
  · have : c (φ - 2 * π) = c φ := by
      simp only [c]
      congr 2
      rw [exp_eq_exp_iff_exists_int]
      exact ⟨2, by push_cast; ring⟩
    simp only [this]
    ring
  · have h : plane A (exp ((φ : ℂ) * I)) = a * exp ((φ : ℂ) * I) * c φ := by
      rw [hplane, ← exp_conj, map_mul, conj_ofReal, conj_I]
      simp only [c]
      have : exp (((-2 * φ : ℝ) : ℂ) * I) * exp ((φ : ℂ) * I) = exp ((φ : ℂ) * -I) := by
        rw [← exp_add]
        congr 1
        push_cast
        ring
      rw [← this]
      field_simp
    have hne : plane A (exp ((φ : ℂ) * I)) ≠ 0 := by
      rw [h]
      exact mul_ne_zero (mul_ne_zero ha0 (exp_ne_zero _)) (slitPlane_ne_zero (hcs φ))
    refine ⟨hne, ?_⟩
    rw [h, norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one]
    conv_lhs => rw [← norm_mul_exp_arg_mul_I a, ← norm_mul_exp_arg_mul_I (c φ)]
    push_cast
    rw [add_mul, add_mul, exp_add, exp_add]
    ring

/-- Near the centre of the polygon, read in the chart at its image, the parametrisation is the
matrix applied to small circles run backwards. -/
theorem exists_framed_chart (Z : PointedMatchedCircle 1) (A : Matrix (Fin 2) (Fin 2) ℤ) :
    framed Z A (Surface.polar Z 0 0) = atAngles 1 0 ∧ ∃ δ > 0, ∀ r ∈ Ioo (0 : ℝ) δ, ∀ t,
      framed Z A (Surface.polar Z r t) ∈ (extChartAt (𝓡∂ 3) (atAngles 1 0)).source ∧
      extChartAt (𝓡∂ 3) (atAngles 1 0) (framed Z A (Surface.polar Z r t)) =
        triple 0 (2 * radius * r * (plane A (exp (((π / 4 - 2 * π * t : ℝ) : ℂ) * I))).re)
          (2 * radius * r * (plane A (exp (((π / 4 - 2 * π * t : ℝ) : ℂ) * I))).im) := by
  have hsmul : ∀ (c : ℝ) (z : ℂ), plane A ((c : ℂ) * z) = (c : ℂ) * plane A z := fun c z => by
    apply Complex.ext <;> simp [plane] <;> ring
  have h0 : plane A 0 = 0 := by simpa using hsmul 0 0
  obtain ⟨δ, hδ, hs⟩ := Metric.continuousAt_iff.1
    ((continuous_plane A).continuousAt (x := 0)) 1 one_pos
  simp only [h0, dist_zero_right] at hs
  obtain ⟨hR, hR1⟩ := radius_mem
  refine ⟨?_, min (1 / 2) (δ / 2), lt_min (by norm_num) (half_pos hδ), fun r hr t => ?_⟩
  · rw [framed_polar Z A (by norm_num)]
    simp [toAngles, squareDir, h0]
  have hr1 : r < 1 / 2 := hr.2.trans_le (min_le_left _ _)
  have hr2 : r < δ / 2 := hr.2.trans_le (min_le_right _ _)
  have hval : framed Z A (Surface.polar Z r t) = atAngles 1 (((2 * radius * r : ℝ) : ℂ) *
      plane A (exp (((π / 4 - 2 * π * t : ℝ) : ℂ) * I))) := by
    rw [framed_polar Z A ⟨hr.1.le, by linarith⟩, ← hsmul]
    congr 2
    rw [toAngles, if_pos (by
      rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr.1.le]
      exact hr1.le), squareDir, map_mul, conj_ofReal, ← exp_conj, map_mul, conj_ofReal, conj_I,
      mul_assoc, ← exp_add, ← mul_assoc, ← ofReal_mul]
    congr 2
    push_cast
    ring
  have hlt : ‖((2 * radius * r : ℝ) : ℂ) *
      plane A (exp (((π / 4 - 2 * π * t : ℝ) : ℂ) * I))‖ < 1 := by
    rw [← hsmul]
    refine hs ?_
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
      Real.norm_of_nonneg (mul_nonneg (by linarith) hr.1.le)]
    nlinarith [hr.1]
  rw [hval]
  obtain ⟨h1, h2⟩ := chart_atAngles hlt
  refine ⟨h1, h2.trans ?_⟩
  rw [re_ofReal_mul, im_ofReal_mul]

/-- **Framed solid tori.**  The parametrisation with an invertible matrix makes the solid torus a
bordered manifold exactly when the determinant is one. -/
theorem isBorderedManifold_framed_iff (Z : PointedMatchedCircle 1) (hA : IsUnit A.det) :
    IsBorderedManifold Z orientation (framed Z A) ↔ A.det = 1 := by
  obtain ⟨b, hb, hbo⟩ := exists_negative_frame
  obtain ⟨h0, δ, hδ, hchart⟩ := exists_framed_chart Z A
  obtain ⟨hR, -⟩ := radius_mem
  have h00 : extChartAt (𝓡∂ 3) (atAngles 1 0) (atAngles 1 0) = triple 0 0 0 := by
    simpa using (chart_atAngles (z := 0) (by simp)).2
  -- the loop read in the chart
  have hv : ∀ r ∈ Ioo (0 : ℝ) δ, ∀ t : ℝ, ∀ v, v =
      extChartAt (𝓡∂ 3) (atAngles 1 0) (framed Z A (Surface.polar Z r t)) -
        extChartAt (𝓡∂ 3) (atAngles 1 0) (atAngles 1 0) →
      (⟨v 1, v 2⟩ : ℂ) = ((2 * radius * r : ℝ) : ℂ) *
        plane A (exp (((π / 4 - 2 * π * t : ℝ) : ℂ) * I)) := by
    rintro r hr t v rfl
    rw [(hchart r hr t).2, h00]
    apply Complex.ext <;> simp [triple]
  have hpos : ∀ r ∈ Ioo (0 : ℝ) δ, 0 < 2 * radius * r := fun r hr =>
    mul_pos (by linarith) hr.1
  constructor
  · rintro ⟨-, -, -, h⟩
    refine (Int.isUnit_iff.1 hA).resolve_right fun hdet => ?_
    unfold PreservesBoundaryOrientation at h
    dsimp only at h
    rw [h0] at h
    obtain ⟨b', ε, hb', hε, δ', hδ', hloop⟩ := h
    have hbb : b' = b := Basis.eq_of_apply_eq fun i => by
      have e : i = (i.cast finrank_euclideanSpace_fin).cast finrank_euclideanSpace_fin.symm :=
        Fin.ext rfl
      rw [e, hb', hb]
    have hεn : ε = -1 := (Int.units_eq_one_or ε).resolve_left fun h => hbo (hbb ▸ hε.1 h)
    obtain ⟨r, hr, hr'⟩ : ∃ r ∈ Ioo (0 : ℝ) δ', r < δ :=
      ⟨min (δ' / 2) (δ / 2), ⟨lt_min (by linarith) (by linarith),
        (min_le_left _ _).trans_lt (by linarith)⟩, (min_le_right _ _).trans_lt (by linarith)⟩
    obtain ⟨-, θ, hθ, hdiff, hloop'⟩ := hloop r hr
    set R : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1] with hRdef
    have hRR : R * R = 1 := by
      rw [hRdef]
      decide
    obtain ⟨ψ, hψ, hψp, hψv⟩ := exists_angle (A := A * R) (by
      rw [Matrix.det_mul, hdet, hRdef, Matrix.det_fin_two_of]
      norm_num)
    have hflip : ∀ φ : ℝ, plane A (exp ((φ : ℂ) * I)) =
        plane (A * R) (exp (((-φ : ℝ) : ℂ) * I)) := fun φ => by
      rw [plane_mul]
      congr 1
      apply Complex.ext <;> simp [plane, hRdef, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im,
        -ofReal_neg, Real.cos_neg, Real.sin_neg]
    have key := sub_eq_sub_of_exp_eq hθ.continuousOn
      (θ' := fun t => ψ (2 * π * t - π / 4)) (by fun_prop) fun t ht => by
        obtain ⟨hne, e⟩ := hloop' t ht
        have hp := hpos r ⟨hr.1, hr'⟩
        rw [hv r ⟨hr.1, hr'⟩ t _ rfl, norm_mul, norm_real, Real.norm_of_nonneg hp.le, hflip,
          show -(π / 4 - 2 * π * t) = 2 * π * t - π / 4 by ring] at e
        obtain ⟨hne', e'⟩ := hψv (2 * π * t - π / 4)
        rw [ofReal_mul (2 * radius * r), mul_assoc ((2 * radius * r : ℝ) : ℂ)] at e
        have e2 := mul_left_cancel₀ (ofReal_ne_zero.2 hp.ne') e
        exact (mul_left_cancel₀ (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hne'))
          (e'.symm.trans e2)).symm
    have h1 := hψp (2 * π * 1 - π / 4)
    rw [show 2 * π * 1 - π / 4 - 2 * π = 2 * π * 0 - π / 4 by ring] at h1
    rw [hdiff, hεn, h1] at key
    simp at key
    linarith [Real.pi_pos]
  · intro hdet
    obtain ⟨ψ, hψ, hψp, hψv⟩ := exists_angle hdet
    refine ⟨inferInstance, inferInstance, ⟨isEmbedding_framed Z hA, range_framed Z hA⟩, ?_⟩
    unfold PreservesBoundaryOrientation
    dsimp only
    rw [h0]
    refine ⟨b, -1, hb, ⟨fun h => absurd h (by decide), fun h => absurd h hbo⟩, δ, hδ,
      fun r hr => ⟨fun t => (hchart r hr t).1, fun t => ψ (π / 4 - 2 * π * t), by fun_prop, ?_,
        fun t _ => ?_⟩⟩
    · have h1 := hψp (π / 4 - 2 * π * 0)
      rw [show π / 4 - 2 * π * 0 - 2 * π = π / 4 - 2 * π * 1 by ring] at h1
      simp only [h1]
      push_cast
      ring
    · obtain ⟨hne, e⟩ := hψv (π / 4 - 2 * π * t)
      have hp := hpos r hr
      rw [hv r hr t _ rfl]
      refine ⟨mul_ne_zero (ofReal_ne_zero.2 hp.ne') hne, ?_⟩
      rw [norm_mul, norm_real, Real.norm_of_nonneg hp.le, ofReal_mul (2 * radius * r)]
      exact (congrArg _ e).trans (mul_assoc _ _ _).symm

end SolidModel

end BorderedFloer

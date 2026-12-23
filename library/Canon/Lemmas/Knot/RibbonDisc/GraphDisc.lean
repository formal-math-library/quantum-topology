/-
Discs over the equatorial disc of the four-ball, with prescribed critical points.
-/
import Canon.Lemmas.Knot.FlatDisc
import Canon.Lemmas.Knot.RibbonDisc

/-!
# Graph discs

The graph disc `Knot.RibbonKnotTest.graphDisc a b` lies over the closed unit disc of the plane, at
the heights `a (1 - r²)` and `b x₀ (1 - r²)` in the two normal directions.  For `a² + b² < 1` it
is a slice disc of the unknot.  According to `a` and `b` the radial function on it has one
minimum, a degenerate minimum, two minima and a saddle, or a local maximum.

## Main statements

* `Knot.RibbonKnotTest.isSurface_graphDisc`: it is a slice disc of the unknot.
* `Knot.RibbonKnotTest.eq_zero_or_of_fderiv_radiusSq`: the critical points of the squared radius.
* `Knot.RibbonKnotTest.hessian_radiusSq_injective`: when they are non-degenerate.
* `Knot.RibbonKnotTest.radial_conditions_graphDisc`: when the radial function on it is Morse
  without local maxima.
-/

open scoped Manifold ContDiff Topology
open Metric Set

namespace Knot.RibbonKnotTest

variable {a b : ℝ}

/-- The graph disc: the points over the closed unit disc of the plane at heights `a (1 - r²)` and
`b x₀ (1 - r²)`. -/
def graphDisc (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | x 2 = a * (1 - (x 0 ^ 2 + x 1 ^ 2)) ∧ x 3 = b * x 0 * (1 - (x 0 ^ 2 + x 1 ^ 2)) ∧
    x 0 ^ 2 + x 1 ^ 2 ≤ 1}

/-- The parametrization of the graph disc by the plane. -/
def graphMap (a b : ℝ) (z : ℝ × ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[z.1, z.2, a * (1 - (z.1 ^ 2 + z.2 ^ 2)), b * z.1 * (1 - (z.1 ^ 2 + z.2 ^ 2))]

/-- The squared distance from the centre along the parametrization. -/
def radiusSq (a b : ℝ) (z : ℝ × ℝ) : ℝ :=
  z.1 ^ 2 + z.2 ^ 2 + (a ^ 2 + b ^ 2 * z.1 ^ 2) * (1 - (z.1 ^ 2 + z.2 ^ 2)) ^ 2

theorem contDiff_graphMap : ContDiff ℝ ∞ (graphMap a b) :=
  (contDiff_piLp 2).2 fun i => by fin_cases i <;> simp [graphMap] <;> fun_prop

theorem contDiff_radiusSq {n : WithTop ℕ∞} : ContDiff ℝ n (radiusSq a b) := by
  unfold radiusSq
  fun_prop

theorem norm_sq_graphMap (z : ℝ × ℝ) : ‖graphMap a b z‖ ^ 2 = radiusSq a b z := by
  rw [norm_sq_eq_sum_four]
  simp [graphMap, radiusSq]
  ring

theorem mem_graphDisc_eq {x : EuclideanSpace ℝ (Fin 4)} (h : x ∈ graphDisc a b) :
    x = graphMap a b (x 0, x 1) := by
  ext i
  fin_cases i <;> simp [graphMap, h.1, h.2.1]

theorem norm_sq_of_mem_graph {x : EuclideanSpace ℝ (Fin 4)}
    (h2 : x 2 = a * (1 - (x 0 ^ 2 + x 1 ^ 2)))
    (h3 : x 3 = b * x 0 * (1 - (x 0 ^ 2 + x 1 ^ 2))) :
    ‖x‖ ^ 2 = radiusSq a b (x 0, x 1) := by
  rw [norm_sq_eq_sum_four, h2, h3, radiusSq]
  ring

/-- For `a² + b² < 1` the squared radius is less than one inside the disc, one on the circle and
more than one outside. -/
theorem radiusSq_compare (hab : a ^ 2 + b ^ 2 < 1) (x y : ℝ) :
    (x ^ 2 + y ^ 2 < 1 → radiusSq a b (x, y) < 1) ∧
      (x ^ 2 + y ^ 2 = 1 → radiusSq a b (x, y) = 1) ∧
      (1 < x ^ 2 + y ^ 2 → 1 < radiusSq a b (x, y)) := by
  simp only [radiusSq]
  refine ⟨fun h => ?_, fun h => by rw [h]; ring, fun h => ?_⟩
  · have h1 : b ^ 2 * x ^ 2 ≤ b ^ 2 := by nlinarith [sq_nonneg y, sq_nonneg b]
    have h2 : (1 - (x ^ 2 + y ^ 2)) ^ 2 ≤ 1 - (x ^ 2 + y ^ 2) := by
      nlinarith [sq_nonneg x, sq_nonneg y]
    have h3 : 0 ≤ a ^ 2 + b ^ 2 * x ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 h3]
  · nlinarith [mul_nonneg (add_nonneg (sq_nonneg a) (mul_nonneg (sq_nonneg b) (sq_nonneg x)))
      (sq_nonneg (1 - (x ^ 2 + y ^ 2)))]

theorem graph_norm_le_one_iff (hab : a ^ 2 + b ^ 2 < 1) {x : EuclideanSpace ℝ (Fin 4)}
    (h2 : x 2 = a * (1 - (x 0 ^ 2 + x 1 ^ 2)))
    (h3 : x 3 = b * x 0 * (1 - (x 0 ^ 2 + x 1 ^ 2))) :
    ‖x‖ ≤ 1 ↔ x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by
  rw [← abs_norm, ← sq_le_one_iff_abs_le_one, norm_sq_of_mem_graph h2 h3]
  obtain ⟨hl, he, hg⟩ := radiusSq_compare hab (x 0) (x 1)
  rcases lt_trichotomy (x 0 ^ 2 + x 1 ^ 2) 1 with h | h | h
  · exact iff_of_true (hl h).le h.le
  · exact iff_of_true (he h).le h.le
  · exact iff_of_false (not_le.2 (hg h)) (not_le.2 h)

theorem graph_norm_eq_one_iff (hab : a ^ 2 + b ^ 2 < 1) {x : EuclideanSpace ℝ (Fin 4)}
    (h2 : x 2 = a * (1 - (x 0 ^ 2 + x 1 ^ 2)))
    (h3 : x 3 = b * x 0 * (1 - (x 0 ^ 2 + x 1 ^ 2))) :
    ‖x‖ = 1 ↔ x 0 ^ 2 + x 1 ^ 2 = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg x) two_ne_zero, norm_sq_of_mem_graph h2 h3]
  obtain ⟨hl, he, hg⟩ := radiusSq_compare hab (x 0) (x 1)
  rcases lt_trichotomy (x 0 ^ 2 + x 1 ^ 2) 1 with h | h | h
  · exact iff_of_false (hl h).ne h.ne
  · exact iff_of_true (he h) h
  · exact iff_of_false (hg h).ne' h.ne'

/-! ### It is a slice disc of the unknot -/

/-- An adapted chart from one smooth map with injective derivative that turns the ball and the
surface into the half-space and the half-plane. -/
theorem exists_chart_of_map {f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {W B S : Set (EuclideanSpace ℝ (Fin 4))} {p : EuclideanSpace ℝ (Fin 4)} (hW : IsOpen W)
    (hp : p ∈ W) (hf : ContDiff ℝ ∞ f) (hd : Function.Injective (fderiv ℝ f p))
    (hB : ∀ x ∈ W, (x ∈ B ↔ 0 ≤ f x 0))
    (hS : ∀ x ∈ W, (x ∈ S ↔ 0 ≤ f x 0 ∧ f x 2 = 0 ∧ f x 3 = 0)) :
    ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)),
      p ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      φ '' (φ.source ∩ B) = φ.target ∩ {y | 0 ≤ y 0} ∧
      φ '' (φ.source ∩ S) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0} := by
  let A : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (LinearEquiv.ofInjectiveEndo
      ((fderiv ℝ f p : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) hd).toContinuousLinearEquiv
  have hA : HasFDerivAt f (A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) p :=
    ((hf.differentiable (by simp)) p).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun _ => rfl)
  obtain ⟨φ, hps, hsW, hφeq, hφ, hφ'⟩ :=
    Manifold.exists_openPartialHomeomorph_contDiffOn hW hp hf.contDiffOn hA
  refine ⟨φ, hps, hφ, hφ', OpenPartialHomeomorph.IsImage.image_eq ?_,
    OpenPartialHomeomorph.IsImage.image_eq ?_⟩
  · intro x hx
    show φ x ∈ {y | 0 ≤ y 0} ↔ x ∈ B
    rw [hφeq]
    exact (hB x (hsW hx)).symm
  · intro x hx
    show φ x ∈ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0} ↔ x ∈ S
    rw [hφeq]
    exact (hS x (hsW hx)).symm

/-- Flattening of a graph disc, with the translation by `(2, 0, 0, 0)`. -/
def interiorMap (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[x 0 + 2, x 1, x 2 - a * (1 - (x 0 ^ 2 + x 1 ^ 2)),
    x 3 - b * x 0 * (1 - (x 0 ^ 2 + x 1 ^ 2))]

/-- Flattening of a graph disc near the point `(c, s, 0, 0)` of the circle. -/
def rimMap (a b c s : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[1 - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2), c * x 1 - s * x 0,
    x 2 - a * (1 - (x 0 ^ 2 + x 1 ^ 2)), x 3 - b * x 0 * (1 - (x 0 ^ 2 + x 1 ^ 2))]

theorem contDiff_coord (i : Fin 4) :
    ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) => x i :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff

theorem contDiff_interiorMap : ContDiff ℝ ∞ (interiorMap a b) := by
  have h := contDiff_coord
  refine (contDiff_piLp 2).2 fun i => ?_
  fin_cases i <;> simp [interiorMap] <;> fun_prop

theorem contDiff_rimMap (c s : ℝ) : ContDiff ℝ ∞ (rimMap a b c s) := by
  have h := contDiff_coord
  refine (contDiff_piLp 2).2 fun i => ?_
  fin_cases i <;> simp [rimMap] <;> fun_prop

theorem hasDerivAt_line (x u : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    HasDerivAt (fun t : ℝ => (x + t • u) i) (u i) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u i)).const_add (x i)

theorem fderiv_coord_eq {f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    (hf : ContDiff ℝ ∞ f) (x u : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) {D : ℝ}
    (hD : HasDerivAt (fun t : ℝ => f (x + t • u) i) D 0) : fderiv ℝ f x u i = D := by
  have hl : HasDerivAt (fun t : ℝ => x + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
  have h1 : HasDerivAt (fun t : ℝ => f (x + t • u)) (fderiv ℝ f x u) 0 := by
    have h0 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • u) := by
      simpa using ((hf.differentiable (by simp)) x).hasFDerivAt
    exact h0.comp_hasDerivAt (0 : ℝ) hl
  exact ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) h1).unique hD

theorem injective_fderiv_interiorMap (x : EuclideanSpace ℝ (Fin 4)) :
    Function.Injective (fderiv ℝ (interiorMap a b) x) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have h0 := fderiv_coord_eq (contDiff_interiorMap (a := a) (b := b)) x u 0 (D := u 0) (by
    simpa [interiorMap] using (hasDerivAt_line x u 0).add_const (2 : ℝ))
  have h1 := fderiv_coord_eq (contDiff_interiorMap (a := a) (b := b)) x u 1 (D := u 1) (by
    simpa [interiorMap] using hasDerivAt_line x u 1)
  rw [hu] at h0 h1
  simp only [PiLp.zero_apply] at h0 h1
  have h2 := fderiv_coord_eq (contDiff_interiorMap (a := a) (b := b)) x u 2
    (D := u 2 - a * (-(2 * x 0 * u 0 + 2 * x 1 * u 1))) (by
    have := (hasDerivAt_line x u 2).fun_sub
      (((((hasDerivAt_line x u 0).fun_pow 2).fun_add ((hasDerivAt_line x u 1).fun_pow 2)).const_sub
        1).const_mul a)
    simpa [interiorMap] using this)
  have h3 := fderiv_coord_eq (contDiff_interiorMap (a := a) (b := b)) x u 3
    (D := u 3 - (b * u 0 * (1 - (x 0 ^ 2 + x 1 ^ 2)) +
      b * x 0 * (-(2 * x 0 * u 0 + 2 * x 1 * u 1)))) (by
    have := (hasDerivAt_line x u 3).fun_sub
      (((hasDerivAt_line x u 0).const_mul b).fun_mul
      ((((hasDerivAt_line x u 0).fun_pow 2).fun_add ((hasDerivAt_line x u 1).fun_pow 2)).const_sub
        1))
    simpa [interiorMap] using this)
  rw [hu, ← h0, ← h1] at h2 h3
  simp only [PiLp.zero_apply] at h2 h3
  ext i
  fin_cases i <;> simp <;> nlinarith

theorem injective_fderiv_rimMap {x : EuclideanSpace ℝ (Fin 4)} (h2x : x 2 = 0) (h3x : x 3 = 0)
    (h01 : x 0 ^ 2 + x 1 ^ 2 = 1) :
    Function.Injective (fderiv ℝ (rimMap a b (x 0) (x 1)) x) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have hc := contDiff_rimMap (a := a) (b := b) (x 0) (x 1)
  have hr := ((hasDerivAt_line x u 0).fun_pow 2).fun_add ((hasDerivAt_line x u 1).fun_pow 2)
  have h0 := fderiv_coord_eq hc x u 0 (D := -(2 * x 0 * u 0 + 2 * x 1 * u 1)) (by
    have := ((hr.fun_add ((hasDerivAt_line x u 2).fun_pow 2)).fun_add
      ((hasDerivAt_line x u 3).fun_pow 2)).const_sub 1
    simpa [rimMap, h2x, h3x] using this)
  have h1 := fderiv_coord_eq hc x u 1 (D := x 0 * u 1 - x 1 * u 0) (by
    have := ((hasDerivAt_line x u 1).const_mul (x 0)).fun_sub
      ((hasDerivAt_line x u 0).const_mul (x 1))
    simpa [rimMap] using this)
  rw [hu] at h0 h1
  simp only [PiLp.zero_apply] at h0 h1
  have hu0 : u 0 = 0 := by linear_combination (x 0 / 2) * h0 + x 1 * h1 - u 0 * h01
  have hu1 : u 1 = 0 := by linear_combination (x 1 / 2) * h0 - x 0 * h1 - u 1 * h01
  have h2 := fderiv_coord_eq hc x u 2 (D := u 2) (by
    have := (hasDerivAt_line x u 2).fun_sub ((hr.const_sub 1).const_mul a)
    simpa [rimMap, hu0, hu1] using this)
  have h3 := fderiv_coord_eq hc x u 3 (D := u 3) (by
    have := (hasDerivAt_line x u 3).fun_sub
      (((hasDerivAt_line x u 0).const_mul b).fun_mul (hr.const_sub 1))
    simpa [rimMap, hu0, hu1, h01] using this)
  rw [hu] at h2 h3
  simp only [PiLp.zero_apply] at h2 h3
  ext i
  fin_cases i <;> simp [hu0, hu1, ← h2, ← h3]

theorem exists_chart_graphDisc (hab : a ^ 2 + b ^ 2 < 1) {p : EuclideanSpace ℝ (Fin 4)}
    (hp : p ∈ graphDisc a b) :
    ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)),
      p ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      φ '' (φ.source ∩ closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0} ∧
      φ '' (φ.source ∩ graphDisc a b) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0} := by
  rcases ((graph_norm_le_one_iff hab hp.1 hp.2.1).2 hp.2.2).lt_or_eq with hlt | heq
  · refine exists_chart_of_map isOpen_ball (mem_ball_zero_iff.2 hlt) (contDiff_interiorMap (a := a) (b := b))
      (injective_fderiv_interiorMap p) (fun x hx => ?_) fun x hx => ?_
    all_goals
      have hx1 : ‖x‖ ≤ 1 := (mem_ball_zero_iff.1 hx).le
      have hx0 : 0 ≤ x 0 + 2 := by
        have := abs_le.1 ((abs_coord_le_norm x 0).trans hx1)
        linarith
    · exact iff_of_true (ball_subset_closedBall hx) (by simpa [interiorMap] using hx0)
    · constructor
      · rintro ⟨h2, h3, -⟩
        simp [interiorMap, hx0, h2, h3]
      · rintro ⟨-, h2, h3⟩
        simp only [interiorMap] at h2 h3
        simp [sub_eq_zero] at h2 h3
        exact ⟨h2, h3, (graph_norm_le_one_iff hab h2 h3).1 hx1⟩
  · have h01 := (graph_norm_eq_one_iff hab hp.1 hp.2.1).1 heq
    have h2 : p 2 = 0 := by rw [hp.1, h01]; ring
    have h3 : p 3 = 0 := by rw [hp.2.1, h01]; ring
    have hball : ∀ x : EuclideanSpace ℝ (Fin 4),
        x ∈ closedBall 0 1 ↔ 0 ≤ rimMap a b (p 0) (p 1) x 0 := by
      intro x
      rw [mem_closedBall_zero_iff, ← abs_norm, ← sq_le_one_iff_abs_le_one, norm_sq_eq_sum_four]
      simp [rimMap]
    refine exists_chart_of_map isOpen_univ (mem_univ p) (contDiff_rimMap _ _)
      (injective_fderiv_rimMap h2 h3 h01) (fun x _ => hball x) fun x _ => ?_
    rw [← hball x, mem_closedBall_zero_iff]
    constructor
    · rintro ⟨hx2, hx3, hx⟩
      exact ⟨(graph_norm_le_one_iff hab hx2 hx3).2 hx, by simp [rimMap, hx2],
        by simp [rimMap, hx3]⟩
    · rintro ⟨hx1, hx2, hx3⟩
      simp [rimMap, sub_eq_zero] at hx2 hx3
      exact ⟨hx2, hx3, (graph_norm_le_one_iff hab hx2 hx3).1 hx1⟩

/-- The projection of a graph disc onto the flat disc. -/
noncomputable def graphDiscHomeomorph (a b : ℝ) :
    closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ graphDisc a b where
  toFun x := ⟨graphMap a b ((x : EuclideanSpace ℝ (Fin 2)) 0, (x : EuclideanSpace ℝ (Fin 2)) 1), by
    have hx : ‖(x : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 x.2)
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hx
    exact ⟨by simp [graphMap], by simp [graphMap], by simpa [graphMap] using hx⟩⟩
  invFun p := ⟨!₂[(p : EuclideanSpace ℝ (Fin 4)) 0, (p : EuclideanSpace ℝ (Fin 4)) 1], by
    rw [mem_closedBall_zero_iff, ← abs_norm, ← sq_le_one_iff_abs_le_one,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simpa using p.2.2.2⟩
  left_inv x := by
    ext i
    fin_cases i <;> simp [graphMap]
  right_inv p := Subtype.ext (mem_graphDisc_eq p.2).symm
  continuous_toFun := (contDiff_graphMap.continuous.comp (by fun_prop)).subtype_mk _
  continuous_invFun := by fun_prop

theorem graphDisc_inter_sphere (hab : a ^ 2 + b ^ 2 < 1) :
    graphDisc a b ∩ sphere 0 1 = Subtype.val '' unknot.toSphere.carrier := by
  rw [coe_image_carrier_unknot_toSphere]
  ext x
  simp only [mem_inter_iff, mem_sphere_zero_iff_norm, mem_ofPred_eq, graphDisc]
  constructor
  · rintro ⟨⟨h2, h3, -⟩, hn⟩
    have h01 := (graph_norm_eq_one_iff hab h2 h3).1 hn
    exact ⟨by rw [h2, h01]; ring, by rw [h3, h01]; ring, h01⟩
  · rintro ⟨h2, h3, h01⟩
    have h2' : x 2 = a * (1 - (x 0 ^ 2 + x 1 ^ 2)) := by rw [h2, h01]; ring
    have h3' : x 3 = b * x 0 * (1 - (x 0 ^ 2 + x 1 ^ 2)) := by rw [h3, h01]; ring
    exact ⟨⟨h2', h3', h01.le⟩, (graph_norm_eq_one_iff hab h2' h3').2 h01⟩

/-- For `a² + b² < 1` the graph disc is a slice disc of the unknot. -/
theorem isSurface_graphDisc (hab : a ^ 2 + b ^ 2 < 1) :
    IsSlice.IsSurface unknot.toSphere (graphDisc a b) 0 :=
  ⟨fun _ hp => exists_chart_graphDisc hab hp, graphDisc_inter_sphere hab,
    Surface.isOfType_closedBall_euclidean.of_homeomorph (graphDiscHomeomorph a b)⟩

theorem zero_notMem_graphDisc (ha : a ≠ 0) :
    (0 : EuclideanSpace ℝ (Fin 4)) ∉ graphDisc a b := by
  rintro ⟨h2, -⟩
  simp at h2
  exact ha h2.symm

/-! ### The critical points of the squared radius -/

/-- The derivative of the squared radius in the first direction. -/
def partialX (a b : ℝ) (z : ℝ × ℝ) : ℝ :=
  2 * z.1 * (1 - 2 * (a ^ 2 + b ^ 2 * z.1 ^ 2) * (1 - (z.1 ^ 2 + z.2 ^ 2)) +
    b ^ 2 * (1 - (z.1 ^ 2 + z.2 ^ 2)) ^ 2)

/-- The derivative of the squared radius in the second direction. -/
def partialY (a b : ℝ) (z : ℝ × ℝ) : ℝ :=
  2 * z.2 * (1 - 2 * (a ^ 2 + b ^ 2 * z.1 ^ 2) * (1 - (z.1 ^ 2 + z.2 ^ 2)))

theorem hasFDerivAt_radiusSq (z : ℝ × ℝ) :
    HasFDerivAt (radiusSq a b) (partialX a b z • ContinuousLinearMap.fst ℝ ℝ ℝ +
      partialY a b z • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  have hf : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) z := hasFDerivAt_fst
  have hs : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) z := hasFDerivAt_snd
  have hu := (hf.pow 2).fun_add (hs.pow 2)
  have h := hu.fun_add ((((hf.pow 2).const_mul (b ^ 2)).const_add (a ^ 2)).fun_mul
    ((hu.const_sub 1).pow 2))
  refine h.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun w => ?_
  simp [partialX, partialY]
  ring

theorem fderiv_radiusSq :
    fderiv ℝ (radiusSq a b) = fun z => partialX a b z • ContinuousLinearMap.fst ℝ ℝ ℝ +
      partialY a b z • ContinuousLinearMap.snd ℝ ℝ ℝ :=
  funext fun z => (hasFDerivAt_radiusSq z).fderiv

theorem fderiv_radiusSq_eq_zero_iff (z : ℝ × ℝ) :
    fderiv ℝ (radiusSq a b) z = 0 ↔ partialX a b z = 0 ∧ partialY a b z = 0 := by
  rw [fderiv_radiusSq]
  constructor
  · intro h
    have h1 := congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ => A (1, 0)) h
    have h2 := congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ => A (0, 1)) h
    simp at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    simp [h1, h2]

/-- The Hessian at a point is `diag (p, q)` if these are the derivatives of the two partial
derivatives along the two axes and the mixed derivatives vanish. -/
theorem hessian_injective_of_diag {z : ℝ × ℝ} {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hX : HasFDerivAt (partialX a b) (p • ContinuousLinearMap.fst ℝ ℝ ℝ) z)
    (hY : HasFDerivAt (partialY a b) (q • ContinuousLinearMap.snd ℝ ℝ ℝ) z) :
    Function.Injective (fderiv ℝ (fderiv ℝ (radiusSq a b)) z) := by
  rw [fderiv_radiusSq,
    ((hX.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).fun_add
      (hY.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))).fderiv, injective_iff_map_eq_zero]
  intro u hu
  have h1 := congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ => A (1, 0)) hu
  have h2 := congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ => A (0, 1)) hu
  simp [hp, hq] at h1 h2
  exact Prod.ext h1 h2

/-- A critical point inside the disc is the centre or lies on one axis, on one of two circles of
equation given by the bracket of the corresponding partial derivative. -/
theorem eq_zero_or_of_fderiv_radiusSq {x y : ℝ} (hz : x ^ 2 + y ^ 2 < 1)
    (h : fderiv ℝ (radiusSq a b) (x, y) = 0) :
    (x = 0 ∧ y = 0) ∨
      (x = 0 ∧ y ≠ 0 ∧ 1 - 2 * a ^ 2 * (1 - y ^ 2) = 0) ∨
      (x ≠ 0 ∧ y = 0 ∧ 1 - 2 * (a ^ 2 + b ^ 2 * x ^ 2) * (1 - x ^ 2) +
        b ^ 2 * (1 - x ^ 2) ^ 2 = 0) ∨
      (x ≠ 0 ∧ y ≠ 0 ∧ b = 0 ∧ 1 - 2 * a ^ 2 * (1 - (x ^ 2 + y ^ 2)) = 0) := by
  obtain ⟨hX, hY⟩ := (fderiv_radiusSq_eq_zero_iff _).1 h
  simp only [partialX, partialY, mul_eq_zero] at hX hY
  by_cases hx : x = 0
  · subst hx
    by_cases hy : y = 0
    · exact Or.inl ⟨rfl, hy⟩
    · refine Or.inr (Or.inl ⟨rfl, hy, ?_⟩)
      have := hY.resolve_left (by simp [hy])
      simpa using this
  · have hX' := hX.resolve_left (by simp [hx])
    by_cases hy : y = 0
    · subst hy
      exact Or.inr (Or.inr (Or.inl ⟨hx, rfl, by simpa using hX'⟩))
    · have hY' := hY.resolve_left (by simp [hy])
      have hb : b ^ 2 * (1 - (x ^ 2 + y ^ 2)) ^ 2 = 0 := by linarith
      have hb0 : b = 0 := by
        rcases mul_eq_zero.1 hb with h | h
        · exact pow_eq_zero_iff (two_ne_zero) |>.1 h
        · have := pow_eq_zero_iff (two_ne_zero) |>.1 h
          linarith
      subst hb0
      exact Or.inr (Or.inr (Or.inr ⟨hx, hy, rfl, by simpa using hY'⟩))

theorem hessian_radiusSq_injective_zero (h1 : 1 - 2 * a ^ 2 + b ^ 2 ≠ 0)
    (h2 : 1 - 2 * a ^ 2 ≠ 0) :
    Function.Injective (fderiv ℝ (fderiv ℝ (radiusSq a b)) (0, 0)) := by
  refine hessian_injective_of_diag (mul_ne_zero two_ne_zero h1) (mul_ne_zero two_ne_zero h2) ?_ ?_
  · have hf : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) ((0 : ℝ), (0 : ℝ)) :=
      hasFDerivAt_fst
    have hs : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) ((0 : ℝ), (0 : ℝ)) :=
      hasFDerivAt_snd
    have hw := ((hf.pow 2).fun_add (hs.pow 2)).const_sub 1
    have h := (hf.const_mul 2).fun_mul
      (((((((hf.pow 2).const_mul (b ^ 2)).const_add (a ^ 2)).const_mul 2).fun_mul hw).const_sub
        1).fun_add ((hw.pow 2).const_mul (b ^ 2)))
    refine h.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    simp
    ring
  · have hf : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) ((0 : ℝ), (0 : ℝ)) :=
      hasFDerivAt_fst
    have hs : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) ((0 : ℝ), (0 : ℝ)) :=
      hasFDerivAt_snd
    have hw := ((hf.pow 2).fun_add (hs.pow 2)).const_sub 1
    have h := (hs.const_mul 2).fun_mul
      ((((((hf.pow 2).const_mul (b ^ 2)).const_add (a ^ 2)).const_mul 2).fun_mul hw).const_sub 1)
    refine h.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    simp
    ring

theorem hessian_radiusSq_injective_axisY (hb : b ≠ 0) (ha : a ≠ 0) {y : ℝ} (hy : y ≠ 0)
    (hy1 : y ^ 2 < 1) (he : 1 - 2 * a ^ 2 * (1 - y ^ 2) = 0) :
    Function.Injective (fderiv ℝ (fderiv ℝ (radiusSq a b)) (0, y)) := by
  have hp : (2 * b ^ 2 * (1 - y ^ 2) ^ 2) ≠ 0 :=
    mul_ne_zero (by simp [hb]) (pow_ne_zero 2 (by linarith))
  have hq : 8 * a ^ 2 * y ^ 2 ≠ 0 := by simp [ha, hy]
  refine hessian_injective_of_diag hp hq ?_ ?_
  · have hf : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) ((0 : ℝ), y) :=
      hasFDerivAt_fst
    have hs : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) ((0 : ℝ), y) :=
      hasFDerivAt_snd
    have hw := ((hf.pow 2).fun_add (hs.pow 2)).const_sub 1
    have h := (hf.const_mul 2).fun_mul
      (((((((hf.pow 2).const_mul (b ^ 2)).const_add (a ^ 2)).const_mul 2).fun_mul hw).const_sub
        1).fun_add ((hw.pow 2).const_mul (b ^ 2)))
    refine h.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    simp
    linear_combination (2 * w.1) * he
  · have hf : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) ((0 : ℝ), y) :=
      hasFDerivAt_fst
    have hs : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) ((0 : ℝ), y) :=
      hasFDerivAt_snd
    have hw := ((hf.pow 2).fun_add (hs.pow 2)).const_sub 1
    have h := (hs.const_mul 2).fun_mul
      ((((((hf.pow 2).const_mul (b ^ 2)).const_add (a ^ 2)).const_mul 2).fun_mul hw).const_sub 1)
    refine h.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    simp
    linear_combination (2 * w.2) * he

theorem hessian_radiusSq_injective_axisX (hb : b ≠ 0) (hab : 2 * b ^ 2 < a ^ 2) {x : ℝ} (hx : x ≠ 0)
    (hx1 : x ^ 2 < 1)
    (he : 1 - 2 * (a ^ 2 + b ^ 2 * x ^ 2) * (1 - x ^ 2) + b ^ 2 * (1 - x ^ 2) ^ 2 = 0) :
    Function.Injective (fderiv ℝ (fderiv ℝ (radiusSq a b)) (x, 0)) := by
  have hp : 8 * x ^ 2 * (a ^ 2 + b ^ 2 * x ^ 2 - 2 * b ^ 2 * (1 - x ^ 2)) ≠ 0 := by
    refine mul_ne_zero (by simp [hx]) (ne_of_gt ?_)
    nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg b) (sq_nonneg x)]
  have hq : -(2 * b ^ 2 * (1 - x ^ 2) ^ 2) ≠ 0 :=
    neg_ne_zero.2 (mul_ne_zero (by simp [hb]) (pow_ne_zero 2 (by linarith)))
  refine hessian_injective_of_diag hp hq ?_ ?_
  · have hf : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) (x, (0 : ℝ)) :=
      hasFDerivAt_fst
    have hs : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) (x, (0 : ℝ)) :=
      hasFDerivAt_snd
    have hw := ((hf.pow 2).fun_add (hs.pow 2)).const_sub 1
    have h := (hf.const_mul 2).fun_mul
      (((((((hf.pow 2).const_mul (b ^ 2)).const_add (a ^ 2)).const_mul 2).fun_mul hw).const_sub
        1).fun_add ((hw.pow 2).const_mul (b ^ 2)))
    refine h.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    simp
    linear_combination (2 * w.1) * he
  · have hf : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) (x, (0 : ℝ)) :=
      hasFDerivAt_fst
    have hs : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) (x, (0 : ℝ)) :=
      hasFDerivAt_snd
    have hw := ((hf.pow 2).fun_add (hs.pow 2)).const_sub 1
    have h := (hs.const_mul 2).fun_mul
      ((((((hf.pow 2).const_mul (b ^ 2)).const_add (a ^ 2)).const_mul 2).fun_mul hw).const_sub 1)
    refine h.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    simp
    linear_combination (2 * w.2) * he

/-- The critical points inside the disc are non-degenerate under these conditions on `a`, `b`. -/
theorem hessian_radiusSq_injective (ha : a ≠ 0) (h1 : 1 - 2 * a ^ 2 + b ^ 2 ≠ 0)
    (h2 : 1 - 2 * a ^ 2 ≠ 0) (hb : b = 0 ∧ 2 * a ^ 2 < 1 ∨ b ≠ 0 ∧ 2 * b ^ 2 < a ^ 2)
    {z : ℝ × ℝ} (hz : z.1 ^ 2 + z.2 ^ 2 < 1) (h : fderiv ℝ (radiusSq a b) z = 0) :
    Function.Injective (fderiv ℝ (fderiv ℝ (radiusSq a b)) z) := by
  obtain ⟨x, y⟩ := z
  simp only at hz
  rcases eq_zero_or_of_fderiv_radiusSq hz h with
    ⟨rfl, rfl⟩ | ⟨rfl, hy, he⟩ | ⟨hx, rfl, he⟩ | ⟨hx, hy, rfl, he⟩
  · exact hessian_radiusSq_injective_zero h1 h2
  · rcases hb with ⟨rfl, ha'⟩ | ⟨hb, -⟩
    · exfalso
      nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg y)]
    · exact hessian_radiusSq_injective_axisY hb ha hy (by simpa using hz) he
  · rcases hb with ⟨rfl, ha'⟩ | ⟨hb, hab⟩
    · exfalso
      nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg x)]
    · exact hessian_radiusSq_injective_axisX hb hab hx (by simpa using hz) he
  · exfalso
    rcases hb with ⟨-, ha'⟩ | ⟨hb, -⟩
    · nlinarith [mul_nonneg (sq_nonneg a) (add_nonneg (sq_nonneg x) (sq_nonneg y))]
    · exact hb rfl

/-! ### The criterion for graph discs -/

/-- The open unit disc of `ℝ × ℝ`. -/
def openDisc : Set (ℝ × ℝ) := {z | z.1 ^ 2 + z.2 ^ 2 < 1}

theorem isOpen_openDisc : IsOpen openDisc := isOpen_lt (by fun_prop) continuous_const

theorem graphMap_mem {z : ℝ × ℝ} (hz : z.1 ^ 2 + z.2 ^ 2 ≤ 1) : graphMap a b z ∈ graphDisc a b :=
  ⟨by simp [graphMap], by simp [graphMap], by simpa [graphMap] using hz⟩

theorem injective_fderiv_graphMap (z : ℝ × ℝ) : Function.Injective (fderiv ℝ (graphMap a b) z) := by
  set T : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (0 : Fin 4)).prod (EuclideanSpace.proj (1 : Fin 4))
  have h : (fun w => T (graphMap a b w)) = id := by
    funext w
    simp [T, graphMap]
  have hd := (T.hasFDerivAt.comp z
    ((contDiff_graphMap (a := a) (b := b)).differentiable (by simp) z).hasFDerivAt).fderiv
  rw [show (T ∘ graphMap a b) = id from h, fderiv_id] at hd
  intro u v huv
  have hu : u = T (fderiv ℝ (graphMap a b) z u) :=
    congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ × ℝ => A u) hd
  have hv : v = T (fderiv ℝ (graphMap a b) z v) :=
    congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ × ℝ => A v) hd
  rw [hu, hv, huv]

theorem radiusSq_pos (ha : a ≠ 0) {z : ℝ × ℝ} (hz : z ∈ openDisc) : 0 < radiusSq a b z := by
  rw [← norm_sq_graphMap]
  refine pow_pos (norm_pos_iff.2 fun h => zero_notMem_graphDisc (b := b) ha ?_) 2
  rw [← h]
  exact graphMap_mem (le_of_lt hz)

theorem graphDisc_inter_ball_subset (hab : a ^ 2 + b ^ 2 < 1) :
    graphDisc a b ∩ ball 0 1 ⊆ graphMap a b '' openDisc := by
  rintro x ⟨hx, hlt⟩
  refine ⟨(x 0, x 1), ?_, (mem_graphDisc_eq hx).symm⟩
  rcases hx.2.2.lt_or_eq with h | h
  · exact h
  · exact absurd ((graph_norm_eq_one_iff hab hx.1 hx.2.1).2 h) (mem_ball_zero_iff.1 hlt).ne

/-- On a graph disc whose squared radius has non-degenerate critical points, so has the radial
function. -/
theorem radial_nondegenerate_graphDisc (hab : a ^ 2 + b ^ 2 < 1) (ha : a ≠ 0)
    (hnd : ∀ z ∈ openDisc, fderiv ℝ (radiusSq a b) z = 0 →
      Function.Injective (fderiv ℝ (fderiv ℝ (radiusSq a b)) z))
    (V : Set (ℝ × ℝ)) (φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 4)) :
    IsOpen V → ContDiffOn ℝ ∞ φ V → MapsTo φ V (graphDisc a b) → ∀ q ∈ V,
      Function.Injective (fderiv ℝ φ q) → fderiv ℝ (fun r => ‖φ r‖) q = 0 →
        Function.Injective (fderiv ℝ (fderiv ℝ fun r => ‖φ r‖) q) := by
  refine radial_nondegenerate_of_param (isSurface_graphDisc hab)
    (U := openDisc) (G := graphMap a b) (F := radiusSq a b) (ψ := fun t => √t) isOpen_openDisc
    contDiff_graphMap.contDiffOn (fun z _ => injective_fderiv_graphMap z)
    (graphDisc_inter_ball_subset hab) ?_ (fun _ _ => contDiff_radiusSq.contDiffAt)
    (fun z hz => Real.contDiffAt_sqrt (radiusSq_pos ha hz).ne')
    (fun z hz => ?_) (fun z hz => ?_) hnd V φ
  · intro z _ N hN
    have hc : Continuous fun x : EuclideanSpace ℝ (Fin 4) => (x 0, x 1) := by fun_prop
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2
      ⟨_, hc.continuousAt.preimage_mem_nhds (x := graphMap a b z) (by simpa [graphMap] using hN), ?_⟩
    rintro x ⟨hxN, hx⟩
    exact ⟨_, hxN, (mem_graphDisc_eq hx).symm⟩
  · rw [(Real.hasDerivAt_sqrt (radiusSq_pos ha hz).ne').deriv]
    have := Real.sqrt_pos.2 (radiusSq_pos (b := b) ha hz)
    positivity
  · show ‖graphMap a b z‖ = √(radiusSq a b z)
    rw [← norm_sq_graphMap, Real.sqrt_sq (norm_nonneg _)]

/-- On a graph disc whose squared radius has non-degenerate critical points and no local maximum,
the radial function is Morse without local maxima. -/
theorem radial_conditions_graphDisc (hab : a ^ 2 + b ^ 2 < 1) (ha : a ≠ 0)
    (hnd : ∀ z ∈ openDisc, fderiv ℝ (radiusSq a b) z = 0 →
      Function.Injective (fderiv ℝ (fderiv ℝ (radiusSq a b)) z))
    (hmax : ∀ z ∈ openDisc, ¬ IsLocalMax (radiusSq a b) z) :
    (∀ (V : Set (ℝ × ℝ)) (φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 4)),
      IsOpen V → ContDiffOn ℝ ∞ φ V → MapsTo φ V (graphDisc a b) → ∀ q ∈ V,
        Function.Injective (fderiv ℝ φ q) → fderiv ℝ (fun r => ‖φ r‖) q = 0 →
          Function.Injective (fderiv ℝ (fderiv ℝ fun r => ‖φ r‖) q)) ∧
      ∀ p ∈ graphDisc a b, ‖p‖ < 1 → ¬ IsLocalMaxOn (fun x => ‖x‖) (graphDisc a b) p := by
  refine ⟨radial_nondegenerate_graphDisc hab ha hnd, not_isLocalMaxOn_of_param isOpen_openDisc
    contDiff_graphMap.contDiffOn (fun z hz => graphMap_mem (le_of_lt hz))
    (graphDisc_inter_ball_subset hab) fun z hz hloc => hmax z hz ?_⟩
  filter_upwards [hloc] with r hr
  rw [← norm_sq_graphMap, ← norm_sq_graphMap]
  exact pow_le_pow_left₀ (norm_nonneg _) hr 2

/-- Away from the centre along a ray, at equal or larger bracket, the squared radius grows: no
local maximum of a function that strictly increases with the radius. -/
theorem not_isLocalMax_radiusSq_of_le_half (ha : 2 * a ^ 2 ≤ 1) (z : ℝ × ℝ) :
    ¬ IsLocalMax (radiusSq a 0) z := by
  intro h
  obtain ⟨x, y⟩ := z
  -- a direction in which the radius grows
  obtain ⟨u, v, hgrow⟩ : ∃ u v : ℝ, ∀ t > 0,
      x ^ 2 + y ^ 2 < (x + t * u) ^ 2 + (y + t * v) ^ 2 := by
    by_cases hx : 0 ≤ x
    · exact ⟨1, 0, fun t ht => by nlinarith⟩
    · exact ⟨-1, 0, fun t ht => by nlinarith⟩
  have hc : Continuous fun t : ℝ => (x + t * u, y + t * v) := by fun_prop
  have ht : Filter.Tendsto (fun t : ℝ => (x + t * u, y + t * v)) (𝓝[>] 0) (𝓝 (x, y)) := by
    have := hc.tendsto 0
    simp only [zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨t, hle, ht0⟩ := ((ht.eventually h).and self_mem_nhdsWithin).exists
  have hlt := hgrow t ht0
  simp only [radiusSq] at hle
  generalize hP : x ^ 2 + y ^ 2 = P at hlt hle
  generalize hQ : (x + t * u) ^ 2 + (y + t * v) ^ 2 = Q at hlt hle
  have hP0 : 0 ≤ P := hP ▸ by positivity
  rcases eq_or_ne a 0 with rfl | ha0
  · nlinarith
  · nlinarith [mul_pos (mul_pos (sub_pos.2 hlt) (show 0 < P + Q by linarith))
      (pow_pos (abs_pos.2 ha0) 2), sq_abs a, mul_nonneg (sub_nonneg.2 hlt.le) (sub_nonneg.2 ha)]

end Knot.RibbonKnotTest

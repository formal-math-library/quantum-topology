/-
The image of the exterior of a knot in the closure of a Seifert map, and an odd curve.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.OddCircle

/-!
# An odd curve in the closure of a Seifert map

The closure of a Seifert map has an odd curve that runs through the middle of the annulus.  The
exterior of the knot goes onto one half of the piece of the torus, and its two sides go onto one
half of the surface.

## Main results

* `InstantonKnot.IsSeifertMap.exists_meetsOddly`: the odd curve.
* `InstantonKnot.IsSeifertMap.image_rPlus`: the sides of the exterior.
* `InstantonKnot.IsSeifertMap.inr_mem_range_inclM`: the exterior.
-/

open Set Filter Topology Real Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

open GaugeAnalysis GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior InstantonFloer.Admissible

attribute [local instance] finrank_real_complex_fact'

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {K : Knot.Link (𝓡 3) M 1} {T : Knot.Tube K}

/-- The half of the torus over the square. -/
theorem re_squareInTorus_nonneg (p : Circle) {z : ℂ} (hu : z.re ^ 2 ≤ 1) :
    0 ≤ (torusCoord 1 (squareInTorus p z) : ℂ).re := by
  obtain ⟨h1, h2⟩ := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 hu)
  rw [squareInTorus, torusCoord_one, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  exact cos_nonneg_of_mem_Icc ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩

/-- A point of the torus is given by its square coordinates. -/
theorem exp_squareCoord (y : T3) : Circle.exp (π / 2 * (squareCoord y).re) = torusCoord 1 y ∧
    Circle.exp (π * (squareCoord y).im) = torusCoord 2 y := by
  constructor
  · rw [squareCoord, ← mul_assoc, div_mul_div_cancel₀ two_ne_zero, div_self pi_ne_zero, one_mul,
      Circle.exp_arg]
  · rw [squareCoord, mul_div_cancel₀ _ pi_ne_zero, Circle.exp_arg]

/-- In this half of the torus the first square coordinate is at most `1`. -/
theorem sq_re_squareCoord_le {y : T3} (hy : 0 ≤ (torusCoord 1 y : ℂ).re) :
    (squareCoord y).re ^ 2 ≤ 1 := by
  have h := Complex.abs_arg_le_pi_div_two_iff.2 hy
  rw [sq_le_one_iff_abs_le_one, squareCoord, abs_mul, abs_of_pos (by positivity : 0 < 2 / π),
    div_mul_eq_mul_div, div_le_one pi_pos]
  linarith

/-- A point of the boundary of the exterior over a given point of the boundary of the square. -/
theorem inclM_boundaryPoint {z : ℂ} (hL : squareLevel z = 1) (hu : z.re ^ 2 ≤ 1)
    (hv : z.im ^ 2 ≤ 1) {y : piece} (hy : squareInTorus (torusCoord 0 y.1) z = y.1) :
    squarePoint 1 (Circle.exp (Complex.arg z) : ℂ) = z ∧
      inclM (boundaryPoint T (Complex.arg z) (torusCoord 0 y.1) (Circle.norm_coe _)) =
        (gluing T).inr y := by
  have h0 : z ≠ 0 := fun h ↦ by simp [h, squareLevel] at hL
  have h1 := squarePoint_squareLevel h0 hu hv
  rw [hL, ← coe_phase h0] at h1
  refine ⟨h1, (inclM_of_norm_eq (Circle.norm_coe _) rfl).trans (congrArg _ (Subtype.ext
    ((coe_toPiece_boundary (Circle.norm_coe _)).trans ?_)))⟩
  rw [phase, Circle.exp_arg]
  exact (congrArg (squareInTorus _) h1).trans hy

/-- The points of the closure that come from the boundary of the exterior. -/
theorem exists_of_mem_boundary {x : Shell T} (hx : x ∈ (𝓡∂ 3).boundary (Shell T)) :
    ∃ (t : ℝ) (w : ℂ), ‖w‖ = 1 ∧ x.val = T 0 (t, w) ∧ inclM x = (gluing T).inr (toPiece T x.val) ∧
      (toPiece T x.val).1 = squareInTorus (phase w) (squarePoint 1 (Circle.exp t : ℂ)) := by
  obtain ⟨t, w, hw, e⟩ := (levelFn_eq_zero_iff T _).1 ((Shell.mem_boundary_iff x).1 hx)
  exact ⟨t, w, hw, e.symm, inclM_of_norm_eq hw e.symm, e ▸ coe_toPiece_boundary hw⟩

/-- A side of the exterior goes onto the part of the surface over a half of the second circle. -/
theorem image_inclM_eq {s : ℝ} (hs : s = 1 ∨ s = -1) {A : Set (Shell T)}
    (hA : ∀ (x : Shell T) (t : ℝ) (w : ℂ), ‖w‖ = 1 → x.val = T 0 (t, w) →
      (x ∈ A ↔ (squarePoint 1 (Circle.exp t : ℂ)).im = s))
    (hAb : A ⊆ (𝓡∂ 3).boundary (Shell T)) : inclM '' A =
      (gluing T).inr '' {y | torusCoord 2 y.1 = Circle.exp π ∧ 0 ≤ (torusCoord 1 y.1 : ℂ).re} := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨t, w, hw, e, h1, h2⟩ := exists_of_mem_boundary (hAb hx)
    refine ⟨_, ⟨?_, ?_⟩, h1.symm⟩
    · rw [h2, squareInTorus, torusCoord_two, (hA x t w hw e).1 hx, exp_pi_mul_eq hs]
    · rw [h2]
      exact re_squareInTorus_nonneg _ (squarePoint_mem one_pos le_rfl (circle_re_sq_add _)).1
  · rintro _ ⟨y, ⟨h2, h1⟩, rfl⟩
    obtain ⟨h3, h4⟩ := inclM_boundaryPoint (T := T) (z := ⟨(squareCoord y.1).re, s⟩) (y := y)
      (by simp [squareLevel, hs2]) (sq_re_squareCoord_le h1) hs2.le (by
        rw [squareInTorus, (exp_squareCoord y.1).1, exp_pi_mul_eq hs, ← h2, torusPoint_torusCoord])
    exact ⟨_, (hA _ _ _ (Circle.norm_coe _) rfl).2 (congrArg Complex.im h3), h4⟩

/-- The exterior goes onto the part of the piece over a half of the second circle. -/
theorem inr_mem_range_inclM_iff (y : piece) :
    (gluing T).inr y ∈ range (inclM : Shell T → Closed T) ↔ 0 ≤ (torusCoord 1 y.1 : ℂ).re := by
  constructor
  · rintro ⟨x, hx⟩
    rcases mem_exteriorInterior_or x with h | ⟨t, w, hw, e⟩
    · rw [inclM, dif_pos h] at hx
      obtain ⟨h1, rfl⟩ := (gluing T).inl_eq_inr_iff.1 hx
      exact ((gluing T).σ_mem _ h1).1.le
    · rw [inclM_of_norm_eq hw e, e] at hx
      rw [← (gluing T).inr_injective hx, coe_toPiece_boundary hw]
      exact re_squareInTorus_nonneg _ (squarePoint_mem one_pos le_rfl (circle_re_sq_add _)).1
  · intro h
    by_cases hy : y ∈ (gluing T).V
    · exact ⟨(⟨((gluing T).τ y).1, (mem_exterior_iff T _).2 (le_of_lt ((gluing T).τ y).2)⟩ :
        ↥T.exterior), (dif_pos ((gluing T).τ y).2).trans ((gluing T).inr_of_mem hy).symm⟩
    have hu := sq_re_squareCoord_le h
    have hv : (squareCoord y.1).im ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one, squareCoord, abs_div, abs_of_pos pi_pos, div_le_one pi_pos]
      exact Complex.abs_arg_le_pi _
    have he : squareInTorus (torusCoord 0 y.1) (squareCoord y.1) = y.1 := by
      rw [squareInTorus, (exp_squareCoord y.1).1, (exp_squareCoord y.1).2, torusPoint_torusCoord]
    have e : 1 - squareLevel (squareCoord y.1) =
        (1 - (squareCoord y.1).re ^ 2) * (1 - (squareCoord y.1).im ^ 2) := by
      rw [squareLevel]; ring
    have hL : squareLevel (squareCoord y.1) = 1 := by
      by_contra hL
      refine hy (show y.1 ∈ openSquare from he ▸ squareInTorus_mem_openSquare _
        (hu.lt_of_ne fun h1 ↦ hL ?_) (hv.lt_of_ne fun h1 ↦ hL ?_)) <;> rw [h1] at e <;> linarith
    exact ⟨_, (inclM_boundaryPoint hL hu hv he).2⟩

/-- The side of the exterior is connected. -/
theorem isConnected_rPlus [CompactSpace M] {oM : Manifold.Orientation (𝓡 3) M}
    (hT : T.PreservesOrientation oM) : IsConnected (meridianSutures T oM hT).rPlus := by
  let f (q : Circle × ℝ) : Shell T := boundaryPoint T (q.2 + π / 2) (q.1 : ℂ) (Circle.norm_coe _)
  have hf : Continuous f := Shell.isEmbedding_val.continuous_iff.2 ((T.contMDiff 0).continuous.comp
    ((continuous_snd.add_const _).prodMk (continuous_subtype_val.comp continuous_fst)))
  have hs {s : ℝ} (h : |s| ≤ π) :
      sin (π / 4) ≤ (Circle.exp (s + π / 2) : ℂ).im ↔ s ∈ Icc (-(π / 4)) (π / 4) := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, sin_add_pi_div_two, sin_pi_div_four,
      ← cos_pi_div_four, ← cos_abs s, mem_Icc, ← abs_le]
    exact strictAntiOn_cos.le_iff_ge ⟨by positivity, by linarith [pi_pos]⟩ ⟨abs_nonneg s, h⟩
  suffices h : (meridianSutures T oM hT).rPlus = f '' (univ ×ˢ Icc (-(π / 4)) (π / 4)) from
    h ▸ (isConnected_univ.prod (isConnected_Icc (by linarith [pi_pos]))).image _ hf.continuousOn
  ext x
  constructor
  · intro hx
    obtain ⟨t, w, hw, e, -⟩ := exists_of_mem_boundary hx.1
    have h1 : Circle.exp (Complex.arg (Circle.exp (t - π / 2) : ℂ) + π / 2) = Circle.exp t := by
      rw [Circle.exp_add, Circle.exp_arg, ← Circle.exp_add, sub_add_cancel]
    refine ⟨(⟨w, mem_sphere_zero_iff_norm.2 hw⟩, _), ⟨trivial, (hs (Complex.abs_arg_le_pi _)).1 ?_⟩,
      Shell.isEmbedding_val.injective ((tube_apply_eq_of_exp_eq T h1 w).trans e.symm)⟩
    rw [h1, ← heightFn_of_val e]
    exact hx.2
  · rintro ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩
    refine ⟨mem_boundary_of_val (Circle.norm_coe p) rfl, ?_⟩
    rw [mem_preimage, heightFn_of_val (t := t + π / 2) rfl]
    exact (hs ((abs_le.2 ht).trans (by linarith [pi_pos]))).2 ht

namespace IsSeifertMap

variable [CompactSpace M] {oM : Manifold.Orientation (𝓡 3) M} {F : Set M} {δ : ℝ} {θ : M → ℂ}
  (h : IsSeifertMap T F δ θ oM)
include h

/-- **An odd curve**: the closure of a Seifert map has an odd curve that runs through the middle of
the annulus. -/
theorem exists_meetsOddly :
    ∃ w : Set (Closed T), MeetsOddly (seifertClosure h).closure.fibreSurface w ∧
      ∀ y : piece, (torusCoord 1 y.1 : ℂ).re ≤ 0 →
        ((gluing T).inr y ∈ w ↔ torusCoord 0 y.1 = Circle.exp π ∧ torusCoord 2 y.1 = 1) :=
  ⟨range (oddCircle T), meetsOddly_oddCircle h.preservesOrientation (preserves_seifertClosure h),
    inr_mem_range_oddCircle_iff T⟩

/-- **The two sides of the exterior** have one image in the closure. -/
theorem image_rPlus :
    (seifertClosure h).closure.inclM '' (seifertClosure h).sutures.rPlus =
      (gluing T).inr '' {y | torusCoord 2 y.1 = Circle.exp π ∧ 0 ≤ (torusCoord 1 y.1 : ℂ).re} ∧
    (seifertClosure h).closure.inclM '' (seifertClosure h).sutures.rMinus =
      (gluing T).inr '' {y | torusCoord 2 y.1 = Circle.exp π ∧ 0 ≤ (torusCoord 1 y.1 : ℂ).re} ∧
    IsConnected (seifertClosure h).sutures.rPlus :=
  ⟨image_inclM_eq (.inl rfl) (fun _ _ _ hw ↦
      mem_rPlus_iff_top (hT := h.preservesOrientation) hw) fun _ h ↦ h.1,
    image_inclM_eq (.inr rfl) (fun _ _ _ hw ↦
      mem_rMinus_iff_bottom (hT := h.preservesOrientation) hw) fun _ h ↦ h.1,
    isConnected_rPlus h.preservesOrientation⟩

/-- The image of the exterior in the closure. -/
theorem inr_mem_range_inclM (y : piece) :
    (gluing T).inr y ∈ range (seifertClosure h).closure.inclM ↔ 0 ≤ (torusCoord 1 y.1 : ℂ).re :=
  inr_mem_range_inclM_iff y

end IsSeifertMap

end FurtherProofs.InstantonKnot

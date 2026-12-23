/-
Univalent maps of the upper half-plane, read in the disc about a point.
-/
import Canon.Lemmas.Kleinian.Univalent.Growth
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Half-plane charts and Euclidean discs

Let `h` be a holomorphic injection of the upper half-plane and `τ` a point of it.  The number
`τ.im * ‖h' τ‖` serves as the Euclidean scale at `h τ`: hyperbolic balls about `τ` go into discs
of radii proportional to it, it changes by a bounded factor on each of them, and points well
inside the image are hyperbolically near.

## Main results

* `Kleinian.Univalent.exists_forall_le_of_dist_le`: values and scale on a hyperbolic ball.
* `Kleinian.Univalent.exists_forall_dist_le`: points well inside the image are near in the
  hyperbolic metric.
-/

open Complex Metric Set Filter Topology Function
open scoped UpperHalfPlane ComplexConjugate

noncomputable section

namespace Kleinian.Univalent

variable {h : ℂ → ℂ} {d : ℝ}

/-- The map of the unit disc onto the upper half-plane which takes `0` to `τ`. -/
def discChart (τ : ℍ) (u : ℂ) : ℂ := ((τ : ℂ) - conj (τ : ℂ) * u) / (1 - u)

theorem one_sub_ne_zero {u : ℂ} (hu : ‖u‖ < 1) : 1 - u ≠ 0 :=
  sub_ne_zero.2 fun h => absurd hu (by simp [← h])

theorem discChart_zero (τ : ℍ) : discChart τ 0 = τ := by simp [discChart]

theorem im_discChart (τ : ℍ) (u : ℂ) :
    (discChart τ u).im = τ.im * (1 - ‖u‖ ^ 2) / ‖1 - u‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, discChart, div_im]
  simp only [sub_re, sub_im, mul_re, mul_im, conj_re, conj_im, one_re, one_im,
    UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  rw [← sub_div, normSq_apply u]
  congr 1
  ring

theorem mapsTo_discChart (τ : ℍ) : MapsTo (discChart τ) (ball 0 1) {z : ℂ | 0 < z.im} := fun u hu => by
  rw [mem_ball_zero_iff] at hu
  show 0 < (discChart τ u).im
  rw [im_discChart τ u]
  have h1 : 0 < ‖1 - u‖ := norm_pos_iff.2 (one_sub_ne_zero hu)
  have h2 : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  positivity

theorem hasDerivAt_discChart (τ : ℍ) {u : ℂ} (hu : ‖u‖ < 1) :
    HasDerivAt (discChart τ) (2 * τ.im * I / (1 - u) ^ 2) u := by
  refine ((((hasDerivAt_id u).const_mul (conj (τ : ℂ))).const_sub (τ : ℂ)).div
    ((hasDerivAt_id u).const_sub 1) (one_sub_ne_zero hu)).congr_deriv ?_
  simp only [id, mul_one]
  congr 1
  have : (τ : ℂ) - conj (τ : ℂ) = 2 * τ.im * I := by
    rw [Complex.sub_conj, UpperHalfPlane.coe_im]; push_cast; ring
  linear_combination this

theorem injOn_discChart (τ : ℍ) : InjOn (discChart τ) (ball 0 1) := fun u hu v hv huv => by
  rw [mem_ball_zero_iff] at hu hv
  simp only [discChart, div_eq_div_iff (one_sub_ne_zero hu) (one_sub_ne_zero hv)] at huv
  have hne : (τ : ℂ) - conj (τ : ℂ) ≠ 0 := by
    intro h
    have := congr_arg Complex.im h
    simp at this
    linarith [τ.im_pos]
  exact mul_left_cancel₀ hne (by linear_combination huv)

/-- The disc coordinate of a point of the half-plane about `τ`. -/
def discCoord (τ w : ℍ) : ℂ := ((w : ℂ) - τ) / ((w : ℂ) - conj (τ : ℂ))

theorem norm_discCoord (τ w : ℍ) : ‖discCoord τ w‖ = Real.tanh (dist w τ / 2) := by
  rw [UpperHalfPlane.tanh_half_dist, discCoord, norm_div, Complex.dist_eq, Complex.dist_eq]

theorem discCoord_mem_ball (τ w : ℍ) : discCoord τ w ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_discCoord]
  exact Real.tanh_lt_one _

theorem discChart_discCoord (τ w : ℍ) : discChart τ (discCoord τ w) = w := by
  have h1 : (w : ℂ) - conj (τ : ℂ) ≠ 0 := by
    intro h
    have := congr_arg Complex.im h
    simp at this
    linarith [τ.im_pos, w.im_pos]
  rw [discChart, div_eq_iff (one_sub_ne_zero (mem_ball_zero_iff.1 (discCoord_mem_ball τ w))),
    discCoord]
  field_simp
  ring

theorem discCoord_discChart (τ : ℍ) {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) :
    discCoord τ ⟨discChart τ u, mapsTo_discChart τ hu⟩ = u :=
  injOn_discChart τ (discCoord_mem_ball _ _) hu (discChart_discCoord _ _)

private theorem tanh_le_tanh_iff {a b : ℝ} : Real.tanh a ≤ Real.tanh b ↔ a ≤ b := by
  rw [← Real.artanh_le_artanh_iff ⟨Real.neg_one_lt_tanh a, Real.tanh_lt_one a⟩
    ⟨Real.neg_one_lt_tanh b, Real.tanh_lt_one b⟩, Real.artanh_tanh, Real.artanh_tanh]

/-- A map of the half-plane in the chart about a point is a map of the disc, with derivative at
the centre twice the scale. -/
theorem comp_discChart (hd : DifferentiableOn ℂ h {z : ℂ | 0 < z.im}) (hi : InjOn h {z : ℂ | 0 < z.im}) (τ : ℍ) :
    DifferentiableOn ℂ (h ∘ discChart τ) (ball 0 1) ∧ InjOn (h ∘ discChart τ) (ball 0 1) ∧
      ‖deriv (h ∘ discChart τ) 0‖ = 2 * (τ.im * ‖deriv h τ‖) := by
  refine ⟨hd.comp (fun u hu => (hasDerivAt_discChart τ
    (mem_ball_zero_iff.1 hu)).differentiableAt.differentiableWithinAt) (mapsTo_discChart τ),
    hi.comp (injOn_discChart τ) (mapsTo_discChart τ), ?_⟩
  have hH : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  rw [((hd.differentiableAt (hH.mem_nhds τ.im_pos)).hasDerivAt.comp_of_eq 0
    (hasDerivAt_discChart τ (by simp)) (discChart_zero τ).symm).deriv]
  simp [abs_of_pos τ.im_pos]
  ring

/-- On a hyperbolic ball the values stay within a multiple of the scale, and the scale changes by
a bounded factor. -/
theorem exists_forall_le_of_dist_le (R : ℝ) :
    ∃ C > 0, ∀ h : ℂ → ℂ, DifferentiableOn ℂ h {z : ℂ | 0 < z.im} → InjOn h {z : ℂ | 0 < z.im} → ∀ τ w : ℍ, dist w τ ≤ R →
      ‖h w - h τ‖ ≤ C * (τ.im * ‖deriv h τ‖) ∧
        w.im * ‖deriv h w‖ ≤ C * (τ.im * ‖deriv h τ‖) := by
  obtain ⟨C, hC, hle⟩ := exists_forall_le (Real.tanh_lt_one (R / 2))
  refine ⟨2 * C, by positivity, fun h hd hi τ w hwτ => ?_⟩
  obtain ⟨hgd, hgi, hg0⟩ := comp_discChart hd hi τ
  set u := discCoord τ w with hu
  have hu1 : ‖u‖ < 1 := mem_ball_zero_iff.1 (discCoord_mem_ball τ w)
  obtain ⟨h1, -, h3⟩ := hle _ hgd hgi u (by
    rw [mem_closedBall_zero_iff, hu, norm_discCoord, tanh_le_tanh_iff]; linarith)
  have hS : 0 ≤ τ.im * ‖deriv h τ‖ := mul_nonneg τ.im_pos.le (norm_nonneg _)
  refine ⟨?_, ?_⟩
  · rw [Function.comp_apply, Function.comp_apply, discChart_zero, hu, discChart_discCoord,
      hg0] at h3
    refine h3.trans ((mul_le_of_le_one_right (by positivity) hu1.le).trans_eq ?_)
    ring
  · have hH : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have hder := ((hd.differentiableAt (hH.mem_nhds w.im_pos)).hasDerivAt.comp_of_eq u
      (hasDerivAt_discChart τ hu1) (discChart_discCoord τ w).symm).deriv
    rw [hder, hg0] at h1
    have him : w.im = τ.im * (1 - ‖u‖ ^ 2) / ‖1 - u‖ ^ 2 := by
      rw [← im_discChart τ u, hu, discChart_discCoord, UpperHalfPlane.coe_im]
    have hn : ‖2 * (τ.im : ℂ) * I / (1 - u) ^ 2‖ = 2 * τ.im / ‖1 - u‖ ^ 2 := by
      simp [abs_of_pos τ.im_pos]
    rw [norm_mul, hn] at h1
    calc w.im * ‖deriv h w‖
        = (1 - ‖u‖ ^ 2) / 2 * (‖deriv h w‖ * (2 * τ.im / ‖1 - u‖ ^ 2)) := by rw [him]; ring
      _ ≤ 1 * (C * (2 * (τ.im * ‖deriv h τ‖))) := by
          refine mul_le_mul ?_ h1 (mul_nonneg (norm_nonneg _) ?_) zero_le_one
          · linarith [sq_nonneg ‖u‖]
          · exact div_nonneg (by linarith [τ.im_pos]) (sq_nonneg _)
      _ = 2 * C * (τ.im * ‖deriv h τ‖) := by ring

/-- A point of a disc in the image which is well inside it is the image of a point at bounded
hyperbolic distance. -/
theorem exists_forall_dist_le {θ : ℝ} (hθ : θ < 1) :
    ∃ R, ∀ h : ℂ → ℂ, DifferentiableOn ℂ h {z : ℂ | 0 < z.im} → InjOn h {z : ℂ | 0 < z.im} → ∀ τ w : ℍ, ∀ d > 0,
      ball (h τ) d ⊆ h '' {z : ℂ | 0 < z.im} → ‖h w - h τ‖ ≤ θ * d → dist w τ ≤ R := by
  refine ⟨2 * Real.artanh (max θ 0), fun h hd hi τ w d hd0 hsub hw => ?_⟩
  obtain ⟨hgd, hgi, -⟩ := comp_discChart hd hi τ
  set g := h ∘ discChart τ
  have hg0 : g 0 = h τ := congr_arg h (discChart_zero τ)
  have hsub' : ball (g 0) d ⊆ g '' ball 0 1 := fun v hv => by
    obtain ⟨z, hz, rfl⟩ := hsub (hg0 ▸ hv)
    exact ⟨discCoord τ ⟨z, hz⟩, discCoord_mem_ball _ _,
      congr_arg h (discChart_discCoord τ ⟨z, hz⟩)⟩
  have h00 : invFunOn g (ball 0 1) (g 0) = 0 := hgi.leftInvOn_invFunOn (mem_ball_self one_pos)
  have hgw : g (discCoord τ w) = h w := congr_arg h (discChart_discCoord τ w)
  have hlt : ‖h w - h τ‖ < d := hw.trans_lt (mul_lt_of_lt_one_left hd0 hθ)
  have hle := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    ((Uniformisation.differentiableOn_invFunOn isOpen_ball hgd hgi).mono hsub') (R₂ := 1)
    (z := g (discCoord τ w)) (fun y hy => by
      rw [h00]; exact ball_subset_closedBall (invFunOn_mem (hsub' hy)))
    (by rw [mem_ball_iff_norm, hgw, hg0]; exact hlt)
  rw [h00, hgi.leftInvOn_invFunOn (discCoord_mem_ball τ w), dist_zero_right, dist_eq_norm, hgw,
    hg0, norm_discCoord, div_mul_eq_mul_div, one_mul, le_div_iff₀ hd0] at hle
  have hθ' : max θ 0 ∈ Ioo (-1 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num) (le_max_right θ 0), max_lt hθ one_pos⟩
  have h1 : Real.tanh (dist w τ / 2) ≤ max θ 0 :=
    le_of_mul_le_mul_right (hle.trans (hw.trans (by gcongr; exact le_max_left _ _))) hd0
  rw [← Real.tanh_artanh hθ', tanh_le_tanh_iff] at h1
  linarith

end Kleinian.Univalent

/-
Two great circles and two small meridian circles: a mutation that exchanges components.
-/
import Canon.Knot.ConwayMutation
import Canon.Lemmas.Khovanov.Mutation.MutationAlong
import Canon.Lemmas.Knot.GreatCircleWinding
import Canon.Lemmas.Knot.MutationModel
import Canon.Lemmas.Knot.SpherePlaneRotation
import Canon.Lemmas.Knot.SphereTubeMap
import Canon.Lemmas.Knot.Isotopy

/-!
# Four circles

The great circles `A` and `B` of the 3-sphere cross the ball of the coordinates
`Knot.MutationModel.chart` along the two diagonals, one over the other, and outside they are not
changed by the turns.  A small meridian circle lies in the ball, around `A` in
`FurtherTheory.FourCircles.link false` and around `B` in `link true`; a fourth circle is a
meridian of `A` outside the coordinates.

* The turn about the first axis exchanges the two links and the great circles; the turn about
  the vertical axis takes each link to itself.
* `lk(A, ·)` vanishes nowhere on `link false`; in `link true` there are two pairs that do not
  link, the inner circle with `A` and the outer one with `B`.
-/

open scoped Manifold ContDiff
open Metric Real Knot

noncomputable section

namespace FurtherTheory.FourCircles

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The point of `ℝ⁴` with coordinates `(a / √17, b / √2, c / √2, d / √17)`. -/
def pt (a b c d : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[a / sqrt 17, b / sqrt 2, c / sqrt 2, d / sqrt 17]

/-- The scale of each curve: the small circles are divided by `√101`. -/
def scale : Fin 4 → ℝ := ![1, 1, (sqrt 101)⁻¹, (sqrt 101)⁻¹]

/-- The four curves before they are scaled. -/
def vec (turned : Bool) (i : Fin 4) (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  ![pt (4 * cos t) (sin t) (sin t) (cos t), pt (4 * cos t) (sin t) (-sin t) (-cos t),
    bif turned then pt (40 - sin t) (-cos t) (-cos t) (-10 - 4 * sin t)
      else pt (40 - sin t) (-cos t) (cos t) (10 + 4 * sin t),
    pt (-40 - sin t) (-cos t) (cos t) (-10 + 4 * sin t)] i

/-- The four curves. -/
def curve (turned : Bool) (i : Fin 4) (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  scale i • vec turned i t

/-- The scales are positive. -/
theorem scale_pos (i : Fin 4) : 0 < scale i := by
  fin_cases i <;> simp [scale]

/-- The squared length of a point `pt a b c d`. -/
theorem norm_sq_pt (a b c d : ℝ) :
    ‖pt a b c d‖ ^ 2 = (a ^ 2 + d ^ 2) / 17 + (b ^ 2 + c ^ 2) / 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  simp [pt, div_pow]
  ring

/-- The curves lie on the unit sphere. -/
theorem curve_mem (s : Bool) (i : Fin 4) (t : ℝ) :
    curve s i t ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_sphere_zero_iff_norm, ← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero,
    curve, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, one_pow]
  have := sin_sq_add_cos_sq t
  have h101 : sqrt 101 ^ 2 = 101 := sq_sqrt (by norm_num)
  fin_cases i <;> cases s <;> simp [scale, vec, norm_sq_pt, inv_pow, h101] <;>
    field_simp <;> nlinarith

/-- The curves are smooth. -/
theorem contDiff_curve (s : Bool) (i : Fin 4) : ContDiff ℝ ∞ (curve s i) := by
  refine ContDiff.const_smul (scale i) (contDiff_piLp' 2 fun k => ?_)
  fin_cases i <;> cases s <;> fin_cases k <;> simp [vec, pt] <;> fun_prop

/-- The curves have period `2π`. -/
theorem periodic_curve (s : Bool) (i : Fin 4) : Function.Periodic (curve s i) (2 * π) := fun t => by
  fin_cases i <;> cases s <;> simp [curve, vec]

/-- A coordinate of the derivative of a curve. -/
theorem deriv_curve_apply (s : Bool) (i : Fin 4) (t : ℝ) (k : Fin 4) :
    deriv (curve s i) t k = deriv (fun u => curve s i u k) t := by
  have h := (EuclideanSpace.proj k).hasFDerivAt.comp_hasDerivAt t
    ((contDiff_curve s i).differentiable (by simp) t).hasDerivAt
  exact h.deriv.symm

/-- The curves have nowhere vanishing velocity. -/
theorem deriv_curve_ne_zero (s : Bool) (i : Fin 4) (t : ℝ) : deriv (curve s i) t ≠ 0 := by
  intro h
  have h0 := deriv_curve_apply s i t 0
  have h1 := deriv_curve_apply s i t 1
  rw [h] at h0 h1
  have := sin_sq_add_cos_sq t
  have h17 : sqrt 17 ≠ 0 := by positivity
  have h2 : sqrt 2 ≠ 0 := by positivity
  have h101 : sqrt 101 ≠ 0 := by positivity
  fin_cases i <;> cases s <;> simp [curve, vec, pt, scale, h17, h2, h101] at h0 h1 <;>
    (try field_simp at h0) <;>
    (try field_simp at h1) <;> nlinarith

/-- Multiples of the points `pt a b c d`. -/
theorem smul_pt (r a b c d : ℝ) : r • pt a b c d = pt (r * a) (r * b) (r * c) (r * d) := by
  ext k; fin_cases k <;> simp [pt] <;> ring

/-- The four numbers are determined by the point. -/
theorem pt_inj {a b c d a' b' c' d' : ℝ} (h : pt a b c d = pt a' b' c' d') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) h
  have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h
  simp [pt] at h0 h1 h2 h3
  exact ⟨h0, h1, h2, h3⟩

/-- Two parameters give one point only on one curve, up to whole turns. -/
theorem injective_curve (s : Bool) (i j : Fin 4) (u t : ℝ) (h : curve s i u = curve s j t) :
    i = j ∧ ∃ k : ℤ, u - t = k * (2 * π) := by
  suffices i = j ∧ cos u = cos t ∧ sin u = sin t from
    ⟨this.1, MutationModel.exists_int_of_cos_sin this.2.1 this.2.2⟩
  have hu := sin_sq_add_cos_sq u
  have ht := sin_sq_add_cos_sq t
  have b1 := neg_one_le_sin u
  have b2 := sin_le_one u
  have b3 := neg_one_le_sin t
  have b4 := sin_le_one t
  have hr : (0 : ℝ) < (sqrt 101)⁻¹ := by positivity
  generalize hρ : (sqrt 101)⁻¹ = ρ at hr
  fin_cases i <;> fin_cases j <;> cases s <;>
    (simp [curve, vec, scale, hρ, smul_pt] at h ⊢
     obtain ⟨h0, h1, h2, h3⟩ := pt_inj h
     first
       | exact ⟨by linarith, by linarith⟩
       | exact ⟨mul_left_cancel₀ hr.ne' (by linarith), mul_left_cancel₀ hr.ne' (by linarith)⟩
       | (have hs : sin t = 0 := mul_left_cancel₀ hr.ne' (show ρ * sin t = ρ * 0 by linarith)
          have hc : cos t = 0 := mul_left_cancel₀ hr.ne' (show ρ * cos t = ρ * 0 by linarith)
          rw [hs, hc] at ht; norm_num at ht)
       | (have hs : sin u = 0 := mul_left_cancel₀ hr.ne' (show ρ * sin u = ρ * 0 by linarith)
          have hc : cos u = 0 := mul_left_cancel₀ hr.ne' (show ρ * cos u = ρ * 0 by linarith)
          rw [hs, hc] at hu; norm_num at hu)
       | (have hs : sin u = 0 := by linarith
          have hc : cos u = 0 := by linarith
          rw [hs, hc] at hu; norm_num at hu)
       | nlinarith)

/-- The link of the four circles. -/
def link (turned : Bool) : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 4 :=
  Link.ofSphereCurve (curve turned) (contDiff_curve turned) (curve_mem turned)
    (periodic_curve turned) (deriv_curve_ne_zero turned) (injective_curve turned)

/-- The link is given by its curves. -/
theorem coe_link (s : Bool) (i : Fin 4) (t : ℝ) :
    (link s i t : EuclideanSpace ℝ (Fin 4)) = curve s i t := rfl

open InnerProductGeometry in
/-- The rotation that takes the great circle `A` to the standard one. -/
def unwind : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (coordRotation 0 3 (by decide) (-arctan 4⁻¹)).trans
    (coordRotation 1 2 (by decide) (-(π / 4)))

open InnerProductGeometry in
/-- The half turn of the plane of the last two coordinates; it exchanges the great circles. -/
def flip : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  coordRotation 2 3 (by decide) π

/-- `flip` changes the signs of the last two coordinates. -/
theorem flip_apply (x : EuclideanSpace ℝ (Fin 4)) : flip x = !₂[x 0, x 1, -x 2, -x 3] := by
  ext k
  rw [flip, InnerProductGeometry.coordRotation_apply]
  fin_cases k <;> simp +decide

/-- `flip` on the points `pt a b c d`. -/
theorem flip_pt (a b c d : ℝ) : flip (pt a b c d) = pt a b (-c) (-d) := by
  rw [flip_apply]
  ext k; fin_cases k <;> simp [pt, neg_div]

/-- The rotation `unwind` on the points `pt a b c d`. -/
theorem unwind_pt (a b c d : ℝ) : unwind (pt a b c d) =
    !₂[(4 * a + d) / 17, (b + c) / 2, (c - b) / 2, (4 * d - a) / 17] := by
  have e : sqrt (1 + ((4 : ℝ)⁻¹) ^ 2) = sqrt 17 / 4 := by
    rw [sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow,
      sq_sqrt (show (0 : ℝ) ≤ 17 by norm_num)]
    norm_num
  have hc : cos (arctan 4⁻¹) = 4 / sqrt 17 := by rw [cos_arctan, e, one_div_div]
  have hs : sin (arctan 4⁻¹) = 1 / sqrt 17 := by
    rw [sin_arctan, e]
    field_simp
  have h17 : sqrt 17 ^ 2 = 17 := sq_sqrt (by norm_num)
  have h2 : sqrt 2 ^ 2 = 2 := sq_sqrt (by norm_num)
  ext k
  rw [unwind, LinearIsometryEquiv.trans_apply]
  fin_cases k <;>
    simp +decide [InnerProductGeometry.coordRotation_apply, pt, hc, hs] <;> field_simp <;>
    (try simp only [h17]) <;> ring

/-- A rotation by a path from the identity keeps the links up to isotopy. -/
theorem isotopicB_rotate_unwind {m : ℕ}
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    L.IsotopicB (L.rotate unwind) := by
  rw [unwind, ← Link.rotate_rotate]
  exact (L.isotopic_rotate_coordRotation _ _).trans
    (Link.isotopic_rotate_coordRotation _ _ _)

/-- The winding of the last two coordinates, after a great circle is made standard, is the
linking number. -/
theorem angle_eq_of_standard {R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hR : ∀ L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
      L.IsotopicB (L.rotate R))
    (s : Bool) {i j : Fin 4} (hij : i ≠ j)
    (hG : ∀ u, R (curve s i u) = !₂[cos u, sin u, 0, 0]) (Θ ρ : ℝ → ℝ) (hΘ : Continuous Θ)
    (hρ : ∀ u, 0 < ρ u) (h2 : ∀ u, R (curve s j u) 2 = ρ u * cos (Θ u))
    (h3 : ∀ u, R (curve s j u) 3 = ρ u * sin (Θ u)) :
    Θ (2 * π) = Θ 0 + (link s).sphereLinkingNumber i j * (2 * π) := by
  let f : Fin 2 ↪ Fin 4 :=
    ⟨![i, j], fun a b h => by fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩
  have h := SphereTube.angle_eq_add_sphereLinkingNumber_of_eq_greatCircle
    (((link s).sublink f).rotate R)
    (fun u => Subtype.ext ((hG u).trans (SphereTube.coe_greatCircle 0 u).symm)) Θ ρ hΘ hρ h2 h3
  rwa [← (hR _).sphereLinkingNumber_eq 0 1, Link.sphereLinkingNumber_sublink] at h

/-- After `unwind` the great circle `A` is the standard one. -/
theorem unwind_A (s : Bool) (u : ℝ) : unwind (curve s 0 u) = !₂[cos u, sin u, 0, 0] := by
  cases s <;> (simp [curve, vec, scale, unwind_pt]; ring)

/-- The inner meridian links `A` once. -/
theorem linking_A_inner : (link false).sphereLinkingNumber 0 2 = 1 := by
  have h := angle_eq_of_standard (fun L => isotopicB_rotate_unwind L) false (i := 0) (j := 2)
    (by decide) (unwind_A false) id (fun _ => (sqrt 101)⁻¹) continuous_id (fun _ => by positivity)
    (fun u => by simp [curve, vec, scale, unwind_pt])
    (fun u => by simp [curve, vec, scale, unwind_pt]; ring)
  have hp : (0 : ℝ) < 2 * π := by positivity
  simp only [id, zero_add] at h
  exact_mod_cast (mul_right_cancel₀ hp.ne' (h.symm.trans (one_mul _).symm) :
    ((link false).sphereLinkingNumber 0 2 : ℝ) = 1)

/-- The outer meridian links `A` once. -/
theorem linking_A_outer : (link false).sphereLinkingNumber 0 3 = 1 := by
  have h := angle_eq_of_standard (fun L => isotopicB_rotate_unwind L) false (i := 0) (j := 3)
    (by decide) (unwind_A false) id (fun _ => (sqrt 101)⁻¹) continuous_id (fun _ => by positivity)
    (fun u => by simp [curve, vec, scale, unwind_pt])
    (fun u => by simp [curve, vec, scale, unwind_pt]; ring)
  have hp : (0 : ℝ) < 2 * π := by positivity
  simp only [id, zero_add] at h
  exact_mod_cast (mul_right_cancel₀ hp.ne' (h.symm.trans (one_mul _).symm) :
    ((link false).sphereLinkingNumber 0 3 : ℝ) = 1)

/-- The two great circles link once. -/
theorem linking_A_B : (link false).sphereLinkingNumber 0 1 = -1 := by
  -- the last two coordinates of `B` run once around an ellipse, clockwise
  set X : ℝ → ℝ := fun u => sin u ^ 2 + 8 / 17 * cos u ^ 2 with hXd
  set Y : ℝ → ℝ := fun u => (8 / 17 - 1) * sin u * cos u with hYd
  have hX : ∀ u, 0 < X u := fun u => by
    have := sin_sq_add_cos_sq u
    simp only [hXd]; nlinarith [sq_nonneg (sin u), sq_nonneg (cos u)]
  have hcX : Continuous X := by simp only [hXd]; fun_prop
  have hcY : Continuous Y := by simp only [hYd]; fun_prop
  have hq : Continuous fun u => arctan (Y u / X u) :=
    continuous_arctan.comp (hcY.div hcX fun u => (hX u).ne')
  have hB : ∀ u, unwind (curve false 1 u) =
      !₂[15 / 17 * cos u, 0, -sin u, -(8 / 17 * cos u)] := fun u => by
    simp [curve, vec, scale, unwind_pt]
    exact ⟨by ring, by ring, by ring⟩
  have key : ∀ u, sqrt (1 + (Y u / X u) ^ 2) ≠ 0 := fun u => by positivity
  have h := angle_eq_of_standard (fun L => isotopicB_rotate_unwind L) false (i := 0) (j := 1)
    (by decide) (unwind_A false) (fun u => -(π / 2) - u + arctan (Y u / X u))
    (fun u => X u * sqrt (1 + (Y u / X u) ^ 2)) ((continuous_const.sub continuous_id).add hq)
    (fun u => mul_pos (hX u) (by positivity))
    (fun u => by
      have := sin_sq_add_cos_sq u
      rw [hB, cos_add, cos_arctan, sin_arctan]
      simp only [cos_sub, sin_sub, cos_neg, sin_neg, cos_pi_div_two, sin_pi_div_two]
      have := (hX u).ne'
      have := key u
      simp
      field_simp
      simp only [hXd, hYd]
      linear_combination sin u * sin_sq_add_cos_sq u)
    (fun u => by
      have := sin_sq_add_cos_sq u
      rw [hB, sin_add, cos_arctan, sin_arctan]
      simp only [cos_sub, sin_sub, cos_neg, sin_neg, cos_pi_div_two, sin_pi_div_two]
      have := (hX u).ne'
      have := key u
      simp
      field_simp
      simp only [hXd, hYd]
      linear_combination (8 * cos u) * sin_sq_add_cos_sq u)
  have hY0 : Y (2 * π) = 0 ∧ Y 0 = 0 := by simp [hYd]
  simp only [hY0.1, hY0.2, zero_div, arctan_zero] at h
  have hp : (0 : ℝ) < 2 * π := by positivity
  have h' : ((link false).sphereLinkingNumber 0 1 : ℝ) = -1 :=
    mul_right_cancel₀ hp.ne' (by linarith)
  exact_mod_cast h'

/-- In the turned link the inner meridian does not link `A`. -/
theorem linking_turned_A_inner : (link true).sphereLinkingNumber 0 2 = 0 := by
  have h := angle_eq_of_standard (fun L => isotopicB_rotate_unwind L) true (i := 0) (j := 2)
    (by decide) (unwind_A true) (fun _ => -(π / 2))
    (fun u => (sqrt 101)⁻¹ * ((80 + 15 * sin u) / 17)) continuous_const
    (fun u => mul_pos (by positivity) (div_pos (by linarith [neg_one_le_sin u]) (by norm_num)))
    (fun u => by simp [curve, vec, scale, unwind_pt])
    (fun u => by simp [curve, vec, scale, unwind_pt]; ring)
  simpa [Real.pi_ne_zero] using h

/-- The turned great circle `B` is standard after `flip` and `unwind`. -/
theorem unwind_flip_B (s : Bool) (u : ℝ) :
    flip.trans unwind (curve s 1 u) = !₂[cos u, sin u, 0, 0] := by
  cases s <;> (simp [curve, vec, scale, flip_pt, unwind_pt]; ring)

/-- The outer meridian does not link `B`. -/
theorem linking_turned_B_outer : (link true).sphereLinkingNumber 1 3 = 0 := by
  have h := angle_eq_of_standard (R := flip.trans unwind)
    (fun L => by
      rw [← Link.rotate_rotate]
      exact (L.isotopic_rotate_coordRotation _ _).trans (isotopicB_rotate_unwind _))
    true (i := 1) (j := 3)
    (by decide) (unwind_flip_B true) (fun _ => π / 2)
    (fun u => (sqrt 101)⁻¹ * ((80 - 15 * sin u) / 17)) continuous_const
    (fun u => mul_pos (by positivity) (div_pos (by linarith [sin_le_one u]) (by norm_num)))
    (fun u => by simp [curve, vec, scale, flip_pt, unwind_pt])
    (fun u => by simp [curve, vec, scale, flip_pt, unwind_pt]; ring)
  simpa [Real.pi_ne_zero] using h

open MutationModel (chart coords shift)

/-- A point of the link is a point of the chart exactly when its first coordinate is positive and
its coordinates are the given ones. -/
theorem link_eq_chart_iff {s : Bool} {i : Fin 4} {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    link s i t = chart x ↔ 0 < curve s i t 0 ∧ coords (curve s i t) = x := by
  constructor
  · intro h
    rw [← coe_link, h]
    exact ⟨MutationModel.chart_apply_zero_pos x, MutationModel.coords_chart x⟩
  · rintro ⟨h, rfl⟩
    exact (MutationModel.chart_coords (y := link s i t) h).symm

/-- The height over a diagonal of a great circle in the coordinates. -/
def height (u : ℝ) : ℝ := (1 - shift (2 * u * u)) / 4

/-- The height is between `0` and `1/4`. -/
theorem height_mem (u : ℝ) : 0 ≤ height u ∧ height u ≤ 1 / 4 := by
  obtain ⟨h0, h1⟩ := MutationModel.shift_mem (v := 2 * u * u) (by nlinarith [mul_self_nonneg u])
  exact ⟨by rw [height]; linarith, by rw [height]; linarith⟩

/-- The height vanishes from `u² = 1/4` on. -/
theorem height_eq_zero {u : ℝ} (h : 1 / 4 ≤ u * u) : height u = 0 := by
  rw [height, MutationModel.shift_of_half_le (by linarith), sub_self, zero_div]

/-- The rescaling of the parameter of the great circles. -/
def slope : ℝ := sqrt 17 / (4 * sqrt 2)

/-- The great circles in the coordinates: the two diagonals, one over the other. -/
theorem coords_great (s : Bool) {i : Fin 4} (hi : i = 0 ∨ i = 1) {t : ℝ} (hc : 0 < cos t) :
    0 < curve s i t 0 ∧ coords (curve s i t) =
      !₂[slope * tan t, (if i = 0 then 1 else -1) * (slope * tan t),
        (if i = 0 then 1 else -1) * height (slope * tan t)] := by
  have h17 : (0 : ℝ) < sqrt 17 := by positivity
  have h2 : (0 : ℝ) < sqrt 2 := by positivity
  refine ⟨?_, ?_⟩
  · rcases hi with rfl | rfl <;> simp [curve, vec, scale, pt] <;> positivity
  · have e : 4 / sqrt 17 * cos t ≠ 0 := by positivity
    have hg : Manifold.gnomonicFun (curve s i t) =
        !₂[slope * tan t, (if i = 0 then 1 else -1) * (slope * tan t),
          (if i = 0 then 1 else -1) / 4] := by
      ext k
      rcases hi with rfl | rfl <;> fin_cases k <;>
        simp [curve, vec, scale, pt, Manifold.gnomonicFun, slope, tan_eq_sin_div_cos] <;>
        field_simp
    rw [coords, hg]
    ext k
    rcases hi with rfl | rfl <;> fin_cases k <;>
      simp [MutationModel.unstraighten, height, MutationModel.shift_neg] <;> ring

/-- The great circles meet the hemisphere of the chart where the cosine is positive. -/
theorem cos_pos_of_curve_pos (s : Bool) {i : Fin 4} (hi : i = 0 ∨ i = 1) {t : ℝ}
    (h : 0 < curve s i t 0) : 0 < cos t := by
  rcases hi with rfl | rfl <;> simp [curve, vec, scale, pt] at h <;>
    exact h

/-- The outer meridian lies outside the chart. -/
theorem curve_outer_neg (s : Bool) (t : ℝ) : curve s 3 t 0 < 0 := by
  have h1 : (0 : ℝ) < (sqrt 101)⁻¹ := by positivity
  simp [curve, vec, scale, pt]
  exact mul_neg_of_pos_of_neg h1
    (div_neg_of_neg_of_pos (by linarith [neg_one_le_sin t]) (by positivity))

/-- The inner meridian lies in the chart. -/
theorem curve_inner_pos (s : Bool) (t : ℝ) : 0 < curve s 2 t 0 := by
  have h : 0 < (40 - sin t) / sqrt 17 := div_pos (by linarith [sin_le_one t]) (by positivity)
  cases s <;> simp [curve, vec, scale, pt] <;> linarith [sin_le_one t]

/-- The inner meridian lies deep in the ball. -/
theorem norm_coords_inner_lt (s : Bool) (t : ℝ) : ‖coords (curve s 2 t)‖ < 3 / 4 := by
  have b1 := neg_one_le_sin t
  have b2 := sin_le_one t
  have b3 := neg_one_le_cos t
  have b4 := cos_le_one t
  have h101 : (0 : ℝ) < (sqrt 101)⁻¹ := by positivity
  set g := Manifold.gnomonicFun (vec s 2 t) with hg
  have hgv : Manifold.gnomonicFun (curve s 2 t) = g :=
    MutationModel.gnomonicFun_smul (scale_pos 2).ne' _
  have hK : 0 < sqrt 17 / sqrt 2 ∧ sqrt 17 / sqrt 2 ≤ 3 := by
    refine ⟨by positivity, (div_le_iff₀ (by positivity)).2 ?_⟩
    rw [sqrt_le_iff]
    exact ⟨by positivity, by rw [mul_pow, sq_sqrt (by norm_num)]; norm_num⟩
  have hv : g = !₂[-(sqrt 17 / sqrt 2) * (cos t / (40 - sin t)),
      (bif s then -1 else 1) * (sqrt 17 / sqrt 2 * (cos t / (40 - sin t))),
      (bif s then -1 else 1) * ((10 + 4 * sin t) / (40 - sin t))] := by
    have : (40 - sin t) ≠ 0 := by linarith
    ext k
    cases s <;> fin_cases k <;> simp [hg, Manifold.gnomonicFun, vec, pt] <;> (field_simp; try ring)
  have hD : 0 < 40 - sin t := by linarith
  have hc : |cos t / (40 - sin t)| ≤ 1 / 39 := by
    rw [abs_le, div_le_iff₀ hD, le_div_iff₀ hD]
    constructor <;> linarith
  have hz : |(10 + 4 * sin t) / (40 - sin t)| ≤ 14 / 39 := by
    rw [abs_le, div_le_iff₀ hD, le_div_iff₀ hD]
    constructor <;> linarith
  have hsgn : ∀ x : ℝ, |(bif s then -1 else 1) * x| = |x| := fun x => by
    cases s <;> simp
  have hu : |g 0| ≤ 3 / 39 ∧ |g 1| ≤ 3 / 39 ∧ |g 2| ≤ 14 / 39 := by
    have hKc : |sqrt 17 / sqrt 2 * (cos t / (40 - sin t))| ≤ 3 * (1 / 39) := by
      rw [abs_mul, abs_of_pos hK.1]
      exact mul_le_mul hK.2 hc (abs_nonneg _) (by norm_num)
    rw [hv]
    refine ⟨?_, ?_, ?_⟩
    · simpa [abs_neg, neg_mul] using le_trans hKc (by norm_num)
    · simpa [hsgn] using le_trans hKc (by norm_num)
    · simpa [hsgn] using hz
  have hshift : shift (2 * g 0 * g 1) = 0 := MutationModel.shift_of_abs_le (by
    rw [mul_assoc, abs_mul, abs_mul]
    norm_num
    nlinarith [mul_le_mul hu.1 hu.2.1 (abs_nonneg _) (by norm_num)])
  have e : coords (curve s 2 t) = g := by
    rw [coords, hgv]
    ext k; fin_cases k <;> simp [MutationModel.unstraighten, hshift]
  rw [e, ← pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, ← sq_abs (g 0), ← sq_abs (g 1),
    ← sq_abs (g 2)]
  nlinarith [hu.1, hu.2.1, hu.2.2, abs_nonneg (g 0), abs_nonneg (g 1), abs_nonneg (g 2)]

/-- The slope is positive. -/
theorem slope_pos : 0 < slope := by
  rw [slope]; positivity

/-- Near the sphere of the coordinates the links are four radial segments. -/
theorem radial (s : Bool) {x : EuclideanSpace ℝ (Fin 3)} (hx : |‖x‖ - 1| < 1 / 10) :
    chart x ∈ (link s).carrier ↔ ∃ p ∈ mutationPoints, x = ‖x‖ • p := by
  have hr : 9 / 10 < ‖x‖ := by linarith [(abs_lt.1 hx).1]
  simp only [Link.mem_carrier, link_eq_chart_iff]
  constructor
  · rintro ⟨i, t, hpos, rfl⟩
    have hi : i = 0 ∨ i = 1 := by
      rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (norm_coords_inner_lt s t) (by rw [← h]; linarith)
      · exact absurd (h ▸ hpos) (not_lt.2 (curve_outer_neg s t).le)
    obtain ⟨-, hco⟩ := coords_great s hi (cos_pos_of_curve_pos s hi hpos)
    generalize hσ : (if i = 0 then (1 : ℝ) else -1) = σ at hco
    have hσ2 : σ * σ = 1 := by rw [← hσ]; split_ifs <;> norm_num
    generalize slope * tan t = u at hco
    rw [hco] at hr ⊢
    obtain ⟨h0, h1⟩ := height_mem u
    have hn : ∀ h : ℝ, ‖(!₂[u, σ * u, σ * h] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
        2 * (u * u) + h * h := fun h => by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp
      linear_combination (u * u + h * h) * hσ2
    have hu : 1 / 4 ≤ u * u := by nlinarith [hn (height u)]
    rw [height_eq_zero hu] at hr ⊢
    set r := ‖(!₂[u, σ * u, σ * 0] : EuclideanSpace ℝ (Fin 3))‖ with hrd
    have hr0 : r ≠ 0 := by linarith
    refine ⟨r⁻¹ • !₂[u, σ * u, σ * 0], ?_, by rw [smul_smul, mul_inv_cancel₀ hr0, one_smul]⟩
    have ha : (r⁻¹ * u) ^ 2 = 1 / 2 := by
      field_simp
      nlinarith [hn 0]
    have hb : (r⁻¹ * (σ * u)) ^ 2 = 1 / 2 := by
      rw [← ha]; linear_combination (r⁻¹ * u) ^ 2 * hσ2
    exact ⟨by simpa using MutationModel.abs_eq_inv_sqrt_two ha,
      by simpa using MutationModel.abs_eq_inv_sqrt_two hb, by simp⟩
  · rintro ⟨p, ⟨h0, h1, h2⟩, hxp⟩
    set u := ‖x‖ * p 0 with hu
    have hp : p 0 * p 0 = 1 / 2 := by
      rw [← abs_mul_abs_self (p 0), h0, ← mul_inv, mul_self_sqrt (by norm_num)]; norm_num
    have hu2 : 1 / 4 ≤ u * u := by
      rw [hu, mul_mul_mul_comm, hp]; nlinarith
    have key : ∀ i : Fin 4, (i = 0 ∨ i = 1) → (if i = 0 then (1 : ℝ) else -1) * p 0 = p 1 →
        ∃ t, 0 < curve s i t 0 ∧ coords (curve s i t) = x := by
      intro i hi hp'
      refine ⟨arctan (u / slope), (coords_great s hi (cos_arctan_pos _)).1, ?_⟩
      rw [(coords_great s hi (cos_arctan_pos _)).2, tan_arctan, mul_div_cancel₀ _ slope_pos.ne',
        height_eq_zero hu2]
      conv_rhs => rw [hxp]
      ext k
      fin_cases k <;> simp [hu, ← hp', h2]
    rcases abs_eq_abs.1 (h0.trans h1.symm) with h | h
    · exact ⟨0, key 0 (Or.inl rfl) (by simpa using h)⟩
    · exact ⟨1, key 1 (Or.inr rfl) (by simp [h])⟩

/-- Outside the open ball only the great circles and the outer meridian occur. -/
theorem ne_two_of_outside {s : Bool} {i : Fin 4} {t : ℝ}
    (h : link s i t ∉ chart '' ball 0 1) : i ≠ 2 := by
  rintro rfl
  exact h ⟨coords (curve s 2 t),
    mem_ball_zero_iff.2 (by linarith [norm_coords_inner_lt s t]),
    (link_eq_chart_iff.2 ⟨curve_inner_pos s t, rfl⟩).symm⟩

/-- Off the inner meridian the two links have the same curves. -/
theorem curve_eq_of_ne_two {i : Fin 4} (h : i ≠ 2) (s s' : Bool) : curve s i = curve s' i := by
  funext t
  fin_cases i <;> simp [curve, vec] at h ⊢

/-- Components through one point with equal velocities in `ℝ⁴` have equal velocities. -/
theorem velocity_eq {s s' : Bool} {i j : Fin 4} {t u : ℝ} (h : link s' j u = link s i t)
    (hd : deriv (curve s' j) u = deriv (curve s i) t) :
    (link s').velocity j u = (link s).velocity i t := by
  refine Manifold.injective_mfderiv_coe_sphere (link s' j u) ?_
  refine (Link.deriv_coe_eq_velocity (link s') j u).symm.trans ?_
  rw [h]
  exact hd.trans (Link.deriv_coe_eq_velocity (link s) i t)

/-- The derivative of a curve has period `2π`. -/
theorem periodic_deriv_curve (s : Bool) (i : Fin 4) {u t : ℝ} {k : ℤ}
    (h : u - t = k * (2 * π)) : deriv (curve s i) u = deriv (curve s i) t := by
  obtain rfl : u = t + k * (2 * π) := by linarith
  rw [← deriv_comp_add_const, funext ((periodic_curve s i).int_mul k)]

/-- A symmetry of the coordinates that permutes the curves in the chart gives a mutation. -/
theorem isMutationAlong_of_symmetry
    (T : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) (a : Fin 3)
    (hT : ∀ x, (chart (halfTurn a x)).1 = T (chart x).1) (f : Bool → Bool)
    (hf : ∀ b, f (f b) = b) (σ : Fin 4 → Fin 4) (ε : ℤˣ) (k : Fin 4 → ℝ)
    (hmove : ∀ s i t, i ≠ 3 → T (curve s i t) = curve (f s) (σ i) (((ε : ℤ) : ℝ) * t + k i))
    (s : Bool) : (link s).IsMutationAlong (link (f s)) chart a := by
  -- a point of one link in the chart moves to a point of the other
  have hpt : ∀ s x i t, link s i t = chart x →
      link (f s) (σ i) (((ε : ℤ) : ℝ) * t + k i) = chart (halfTurn a x) ∧ i ≠ 3 := by
    intro s x i t h
    have hi : i ≠ 3 := by
      rintro rfl
      exact absurd (link_eq_chart_iff.1 h).1 (not_lt.2 (curve_outer_neg s t).le)
    refine ⟨Subtype.ext ?_, hi⟩
    rw [coe_link, ← hmove s i t hi, ← coe_link, h, hT]
  have hin : ∀ s x, chart x ∈ (link s).carrier →
      chart (halfTurn a x) ∈ (link (f s)).carrier := fun s x h => by
    obtain ⟨i, t, h⟩ := Link.mem_carrier.1 h
    exact Link.mem_carrier.2 ⟨_, _, (hpt s x i t h).1⟩
  have hhh : ∀ x, halfTurn a (halfTurn a x) = x := fun x => by
    ext l; by_cases h : l = a <;> simp [halfTurn, h]
  have hout : ∀ s s', ∀ q ∉ chart '' ball 0 1, q ∈ (link s).carrier →
      q ∈ (link s').carrier := fun s s' q hq h => by
    obtain ⟨i, t, rfl⟩ := Link.mem_carrier.1 h
    exact Link.mem_carrier.2 ⟨i, t,
      Subtype.ext (congrFun (curve_eq_of_ne_two (ne_two_of_outside hq) s' s) t)⟩
  refine ⟨MutationModel.contMDiff_chart, MutationModel.injective_chart,
    MutationModel.mfderiv_chart_injective, ⟨1 / 10, by norm_num, fun x hx => radial s hx⟩,
    fun q hq => ⟨hout _ _ q hq, hout _ _ q hq⟩, fun x _ => ⟨fun h => ?_, hin s x⟩,
    fun i t j u e hq => ⟨1, one_pos, ?_⟩, ε, fun x _ i t j u w hi hj hw => ⟨1, one_pos, ?_⟩⟩
  · simpa [hf, hhh] using hin (f s) _ h
  · rw [one_smul]
    have hc := curve_eq_of_ne_two (ne_two_of_outside hq) (f s) s
    obtain ⟨rfl, l, hl⟩ := (link (f s)).injective
      (show link (f s) j u = link (f s) i t from
        e.trans (Subtype.ext (congrFun hc t).symm))
    exact velocity_eq e ((periodic_deriv_curve _ _ hl).trans (by rw [hc]))
  · obtain ⟨hm, hi3⟩ := hpt s x i t hi
    obtain ⟨rfl, l, hl⟩ := (link (f s)).injective (hj.trans hm.symm)
    -- the derivative of the moved curve
    have h1 : T (deriv (curve s i) t) =
        ((ε : ℤ) : ℝ) • deriv (curve (f s) (σ i)) (((ε : ℤ) : ℝ) * t + k i) := by
      have hL := (T.toContinuousLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)).hasFDerivAt.comp_hasDerivAt t
          ((contDiff_curve s i).differentiable (by simp) t).hasDerivAt
      have hR := ((contDiff_curve (f s) (σ i)).differentiable (by simp) _).hasDerivAt.scomp t
        (((hasDerivAt_id t).const_mul ((ε : ℤ) : ℝ)).add_const (k i))
      simp only [mul_one, id_eq] at hR
      refine hL.unique ?_
      convert hR using 1
      funext v
      exact hmove s i v hi3
    -- the derivative of the chart after the turn
    have hP : Differentiable ℝ fun z => (chart z).1 :=
      MutationModel.contDiff_coe_chart.differentiable (by simp)
    have h2 : fderiv ℝ (fun z => (chart z).1) (halfTurn a x) (halfTurn a w) =
        T (fderiv ℝ (fun z => (chart z).1) x w) := by
      have hA : HasFDerivAt (fun z => (chart (axisTurn a z)).1)
          ((fderiv ℝ (fun z => (chart z).1) (axisTurn a x)).comp
            (axisTurn a : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))) x :=
        (hP (axisTurn a x)).hasFDerivAt.comp x (axisTurn a).hasFDerivAt
      have hB := (T.toContinuousLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)).hasFDerivAt.comp x
          (hP x).hasFDerivAt
      have he : (fun z => (chart (axisTurn a z)).1) = T ∘ fun z => (chart z).1 := funext fun z => by
        rw [← Link.halfTurn_eq_axisTurn]; exact hT z
      rw [Link.halfTurn_eq_axisTurn, Link.halfTurn_eq_axisTurn]
      exact DFunLike.congr_fun ((he ▸ hA).unique hB) w
    have hw' : fderiv ℝ (fun z => (chart z).1) x w = deriv (curve s i) t := by
      rw [← MutationModel.coe_mfderiv_chart, hw, ← hi]
      exact (Link.deriv_coe_eq_velocity (link s) i t).symm
    have hε : ((ε : ℤ) : ℝ) * ((ε : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
    refine Manifold.injective_mfderiv_coe_sphere (link (f s) (σ i) u) ?_
    refine (Link.deriv_coe_eq_velocity (link (f s)) (σ i) u).symm.trans ?_
    show deriv (curve (f s) (σ i)) u = _
    rw [periodic_deriv_curve _ _ hl, hj]
    refine Eq.trans ?_ (map_smul _ _ _).symm
    refine Eq.trans ?_ (congrArg (fun v : EuclideanSpace ℝ (Fin 4) => (((ε : ℤ) : ℝ) * 1) • v)
      (MutationModel.coe_mfderiv_chart (halfTurn a x) (halfTurn a w)).symm)
    show _ = (((ε : ℤ) : ℝ) * 1) • fderiv ℝ (fun z => (chart z).1) (halfTurn a x) (halfTurn a w)
    rw [h2, hw', h1, smul_smul, mul_one, hε, one_smul]

/-- The half turn of the plane of the second and third coordinates. -/
def spin : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  InnerProductGeometry.coordRotation 1 2 (by decide) π

/-- `spin` changes the signs of the two middle coordinates. -/
theorem spin_apply (x : EuclideanSpace ℝ (Fin 4)) : spin x = !₂[x 0, -x 1, -x 2, x 3] := by
  ext k
  rw [spin, InnerProductGeometry.coordRotation_apply]
  fin_cases k <;> simp +decide

/-- The half turn about the first axis is `flip` in the sphere. -/
theorem chart_halfTurn_zero (x : EuclideanSpace ℝ (Fin 3)) :
    (chart (halfTurn 0 x)).1 = flip (chart x).1 := by
  have hn : ‖MutationModel.straighten (halfTurn 0 x)‖ = ‖MutationModel.straighten x‖ := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, MutationModel.straighten, halfTurn,
      MutationModel.shift_neg]
    ring_nf
  rw [flip_apply]
  simp only [chart, Manifold.gnomonicInvFun, hn]
  ext k
  fin_cases k <;> (simp [MutationModel.straighten, halfTurn, MutationModel.shift_neg]; try ring)

/-- The half turn about the vertical axis is `spin` in the sphere. -/
theorem chart_halfTurn_two (x : EuclideanSpace ℝ (Fin 3)) :
    (chart (halfTurn 2 x)).1 = spin (chart x).1 := by
  have hn : ‖MutationModel.straighten (halfTurn 2 x)‖ = ‖MutationModel.straighten x‖ := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, MutationModel.straighten, halfTurn]
  rw [spin_apply]
  simp only [chart, Manifold.gnomonicInvFun, hn]
  ext k
  fin_cases k <;> simp [MutationModel.straighten, halfTurn]

/-- **The turn about the first axis exchanges the great circles and moves the inner meridian to
the other one.** -/
theorem isMutationAlong_zero (s : Bool) : (link s).IsMutationAlong (link (!s)) chart 0 := by
  refine isMutationAlong_of_symmetry flip 0 chart_halfTurn_zero Bool.not Bool.not_not
    ![1, 0, 2, 3] 1 0 (fun s i t hi => ?_) s
  fin_cases i <;> cases s <;> simp [curve, vec, scale, flip_pt] at hi ⊢ <;> ring_nf

/-- The turn about the vertical axis takes each link to itself, with its orientation. -/
theorem isMutationAlong_two (s : Bool) : (link s).IsMutationAlong (link s) chart 2 := by
  refine isMutationAlong_of_symmetry spin 2 chart_halfTurn_two id (fun _ => rfl)
    id (-1) ![0, 0, π, 0] (fun s i t hi => ?_) s
  rw [spin_apply]
  ext l
  fin_cases i <;> cases s <;> fin_cases l <;>
    simp [curve, vec, scale, pt, neg_div] at hi ⊢

/-- The great circle `A` runs through the points on the first diagonal, `B` through the others. -/
theorem point_mem (s : Bool) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ mutationPoints) :
    chart p ∈ Set.range (link s (if p 0 = p 1 then 0 else 1)) := by
  obtain ⟨h0, h1, h2⟩ := hp
  have hu2 : 1 / 4 ≤ p 0 * p 0 := by
    rw [← abs_mul_abs_self (p 0), h0, ← mul_inv, mul_self_sqrt (by norm_num)]; norm_num
  have key : ∀ i : Fin 4, (i = 0 ∨ i = 1) → (if i = 0 then (1 : ℝ) else -1) * p 0 = p 1 →
      chart p ∈ Set.range (link s i) := by
    intro i hi hp'
    refine ⟨arctan (p 0 / slope), link_eq_chart_iff.2 ⟨(coords_great s hi (cos_arctan_pos _)).1,
      ?_⟩⟩
    rw [(coords_great s hi (cos_arctan_pos _)).2, tan_arctan, mul_div_cancel₀ _ slope_pos.ne',
      height_eq_zero hu2]
    ext k
    fin_cases k <;> simp [← hp', h2]
  split_ifs with h
  · exact key 0 (Or.inl rfl) (by simp [h])
  · refine key 1 (Or.inr rfl) ?_
    rcases abs_eq_abs.1 (h0.trans h1.symm) with e | e
    · exact absurd e h
    · simp [e]

end FurtherTheory.FourCircles

/-
Matrices in the coordinate about a point of an invariant domain.
-/
import Canon.Lemmas.Hyperbolic.Jorgensen
import Canon.Lemmas.Kleinian.Deformation.Moebius
import Canon.Lemmas.Kleinian.Univalent.Growth

/-!
# Entries in the coordinate about a point

In the coordinate `u ↦ s u + w` the entries of a matrix are `a - c w`, `-Q w / s`, `c s`, `c w + d`
with `Q X = c X² + (d - a) X - b`.  If the map preserves the image of a holomorphic injection `h`
of the disc, has no pole there and moves `h 0` to `h u` with `‖u‖` bounded away from one, then in
the coordinate with `w = h 0`, `s = h' 0` all entries are bounded and the lower right one is
bounded away from zero.  Jørgensen's inequality applies in any such coordinate: an element close to
plus or minus the identity there commutes with those whose entries are bounded.

## Main results

* `Kleinian.Gluing.exists_entries_bound`: the bounds.
* `Kleinian.Gluing.jorgensen_lt_of_coordinate`: Jørgensen's quantity in a coordinate.
-/

open Complex Metric Set Matrix Kleinian.Deformation Kleinian.Univalent
open scoped MatrixGroups

noncomputable section

namespace Kleinian.Gluing

/-- The quadratic polynomial whose roots are the finite fixed points of a matrix. -/
def fixedPolynomial (g : SL(2, ℂ)) (w : ℂ) : ℂ :=
  g 1 0 * w ^ 2 + (g 1 1 - g 0 0) * w - g 0 1

/-- Off the pole the value of the polynomial is the displacement times minus the denominator. -/
theorem fixedPolynomial_eq {g : SL(2, ℂ)} {w : ℂ} (hw : g 1 0 * w + g 1 1 ≠ 0) :
    fixedPolynomial g w = (w - moebiusMap g w) * (g 1 0 * w + g 1 1) := by
  rw [moebiusMap, sub_mul, div_mul_cancel₀ _ hw, fixedPolynomial]
  ring

/-- A matrix in the coordinate `u ↦ s u + w`. -/
def coordinateConj (w : ℂ) (s : ℂˣ) (g : SL(2, ℂ)) : SL(2, ℂ) :=
  ⟨!![g 0 0 - g 1 0 * w, -fixedPolynomial g w / (s : ℂ); g 1 0 * (s : ℂ), g 1 0 * w + g 1 1], by
    rw [Matrix.det_fin_two_of, fixedPolynomial]
    field_simp [s.ne_zero]
    linear_combination det_entries g⟩

/-- The entries in a coordinate. -/
theorem coordinateConj_apply (w : ℂ) (s : ℂˣ) (g : SL(2, ℂ)) :
    coordinateConj w s g 0 0 = g 0 0 - g 1 0 * w ∧
      coordinateConj w s g 0 1 = -fixedPolynomial g w / (s : ℂ) ∧
      coordinateConj w s g 1 0 = g 1 0 * (s : ℂ) ∧
      coordinateConj w s g 1 1 = g 1 0 * w + g 1 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Passing to a coordinate is a homomorphism. -/
def inCoordinate (w : ℂ) (s : ℂˣ) : SL(2, ℂ) →* SL(2, ℂ) where
  toFun := coordinateConj w s
  map_one' := by
    obtain ⟨a, b, c, d⟩ := coordinateConj_apply w s 1
    refine Hyperbolic.Jorgensen.ext_two ?_ ?_ ?_ ?_ <;> simp [a, b, c, d, fixedPolynomial]
  map_mul' g h := by
    obtain ⟨a, b, c, d⟩ := coordinateConj_apply w s g
    obtain ⟨a', b', c', d'⟩ := coordinateConj_apply w s h
    obtain ⟨p, q, r, t⟩ := coordinateConj_apply w s (g * h)
    have hs : (s : ℂ) ≠ 0 := s.ne_zero
    refine Hyperbolic.Jorgensen.ext_two ?_ ?_ ?_ ?_ <;>
      simp only [p, q, r, t, Hyperbolic.Jorgensen.mul_apply_two, a, b, c, d, a', b', c', d',
        fixedPolynomial] <;>
      field_simp <;> ring

/-- The entries in a coordinate. -/
theorem inCoordinate_apply (w : ℂ) (s : ℂˣ) (g : SL(2, ℂ)) :
    inCoordinate w s g 0 0 = g 0 0 - g 1 0 * w ∧
      inCoordinate w s g 0 1 = -fixedPolynomial g w / (s : ℂ) ∧
      inCoordinate w s g 1 0 = g 1 0 * (s : ℂ) ∧
      inCoordinate w s g 1 1 = g 1 0 * w + g 1 1 :=
  coordinateConj_apply w s g

/-- The trace does not depend on the coordinate. -/
theorem trace_inCoordinate (w : ℂ) (s : ℂˣ) (g : SL(2, ℂ)) :
    (inCoordinate w s g).val.trace = g.val.trace := by
  obtain ⟨h₀, -, -, h₃⟩ := inCoordinate_apply w s g
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two, h₀, h₃]
  ring

/-- The trace of a commutator minus two is minus the determinant of the additive commutator. -/
theorem trace_commutator_sub_two (g h : SL(2, ℂ)) :
    (g * h * g⁻¹ * h⁻¹ : SL(2, ℂ)).val.trace - 2 = -(g.val * h.val - h.val * g.val).det := by
  have hg := det_entries g
  have hh := det_entries h
  obtain ⟨a, b, c, d⟩ := Hyperbolic.Jorgensen.inv_apply_two g
  obtain ⟨p, q, r, t⟩ := Hyperbolic.Jorgensen.inv_apply_two h
  rw [Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [Hyperbolic.Jorgensen.mul_apply_two, a, b, c, d, p, q, r, t, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination 2 * (h 0 0 * h 1 1 - h 0 1 * h 1 0) * hg + 2 * hh

/-- Jørgensen's quantity of a matrix `n`-close to plus or minus one and a matrix with entries at
most `K`. -/
theorem jorgensen_lt_of_near {g h : SL(2, ℂ)} {n K : ℝ} (hn1 : n ≤ 1)
    (hh : ∀ i j, ‖h i j‖ ≤ K)
    (hg : ∃ e : ℂ, (e = 1 ∨ e = -1) ∧ ∀ i j, ‖g i j - e * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j‖ ≤ n)
    (hsmall : 16 * n + 32 * (K * n) ^ 2 < 1) :
    ‖g.val.trace ^ 2 - 4‖ + ‖(g * h * g⁻¹ * h⁻¹ : SL(2, ℂ)).val.trace - 2‖ < 1 := by
  obtain ⟨e, he, hg⟩ := hg
  have he2 : e ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
  have hen : ‖e‖ = 1 := by rcases he with rfl | rfl <;> norm_num
  set x := g.val - e • (1 : Matrix (Fin 2) (Fin 2) ℂ) with hx
  have hxn : ∀ i j, ‖x i j‖ ≤ n := fun i j => by
    simpa [hx, Matrix.sub_apply, Matrix.smul_apply] using hg i j
  have hn0 : 0 ≤ n := (norm_nonneg _).trans (hg 0 0)
  have hK : 0 ≤ K := (norm_nonneg _).trans (hh 0 0)
  have htr : g.val.trace = 2 * e + (x 0 0 + x 1 1) := by
    simp [hx, Matrix.trace_fin_two]
    ring
  have hτ : ‖g.val.trace ^ 2 - 4‖ ≤ 12 * n := by
    rw [htr, show (2 * e + (x 0 0 + x 1 1)) ^ 2 - 4 = (x 0 0 + x 1 1) * (4 * e + (x 0 0 + x 1 1)) by
      linear_combination 4 * he2, norm_mul]
    have h2 : ‖x 0 0 + x 1 1‖ ≤ 2 * n := by linarith [norm_add_le (x 0 0) (x 1 1), hxn 0 0, hxn 1 1]
    have h6 : ‖4 * e + (x 0 0 + x 1 1)‖ ≤ 6 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, hen]
      norm_num
      linarith
    linarith [mul_le_mul h2 h6 (norm_nonneg _) (by linarith : (0 : ℝ) ≤ 2 * n)]
  have hcomm : g.val * h.val - h.val * g.val = x * h.val - h.val * x := by
    simp [hx, sub_mul, mul_sub]
  have hy : ∀ i j, ‖(x * h.val - h.val * x) i j‖ ≤ 4 * (K * n) := fun i j => by
    have hterm : ∀ a b c d : Fin 2, ‖x a b * h c d‖ ≤ K * n := fun a b c d => by
      rw [norm_mul, mul_comm K]
      exact mul_le_mul (hxn a b) (hh c d) (norm_nonneg _) hn0
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
    refine (norm_sub_le _ _).trans ?_
    refine le_trans (add_le_add (norm_add_le _ _) (norm_add_le _ _)) ?_
    rw [norm_mul (h i 0), norm_mul (h i 1), mul_comm ‖h i 0‖, mul_comm ‖h i 1‖, ← norm_mul,
      ← norm_mul]
    linarith [hterm i 0 0 j, hterm i 1 1 j, hterm 0 j i 0, hterm 1 j i 1]
  have hγ : ‖(g * h * g⁻¹ * h⁻¹ : SL(2, ℂ)).val.trace - 2‖ ≤ 32 * (K * n) ^ 2 := by
    rw [trace_commutator_sub_two, norm_neg, hcomm, Matrix.det_fin_two]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h4 : 0 ≤ 4 * (K * n) := by positivity
    linarith [mul_le_mul (hy 0 0) (hy 1 1) (norm_nonneg _) h4,
      mul_le_mul (hy 0 1) (hy 1 0) (norm_nonneg _) h4]
  linarith

/-- Jørgensen's quantity may be computed in a coordinate. -/
theorem jorgensen_lt_of_coordinate (w : ℂ) (s : ℂˣ) {g h : SL(2, ℂ)} {n K : ℝ} (hn1 : n ≤ 1)
    (hh : ∀ i j, ‖inCoordinate w s h i j‖ ≤ K)
    (hg : ∃ e : ℂ, (e = 1 ∨ e = -1) ∧
      ∀ i j, ‖inCoordinate w s g i j - e * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j‖ ≤ n)
    (hsmall : 16 * n + 32 * (K * n) ^ 2 < 1) :
    ‖g.val.trace ^ 2 - 4‖ + ‖(g * h * g⁻¹ * h⁻¹ : SL(2, ℂ)).val.trace - 2‖ < 1 := by
  have := jorgensen_lt_of_near hn1 hh hg hsmall
  rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul, trace_inCoordinate,
    trace_inCoordinate] at this
  exact this

/-- A map which preserves the image of a holomorphic injection of the disc, has no pole there and
moves the image of the centre a bounded distance has bounded entries in the coordinate about that
image, and the lower right one is bounded away from zero. -/
theorem exists_entries_bound {ρ : ℝ} (hρ : ρ < 1) :
    ∃ C > 0, ∀ (h : ℂ → ℂ) (g : SL(2, ℂ)), DifferentiableOn ℂ h (ball 0 1) →
      InjOn h (ball 0 1) → (∀ ζ ∈ ball (0 : ℂ) 1, g 1 0 * h ζ + g 1 1 ≠ 0) →
      moebiusMap g '' (h '' ball 0 1) = h '' ball 0 1 →
      ∀ u : ℂ, ‖u‖ ≤ ρ → h u = moebiusMap g (h 0) → ∀ s : ℂˣ, (s : ℂ) = deriv h 0 →
        1 / C ≤ ‖inCoordinate (h 0) s g 1 1‖ ∧ ∀ i j, ‖inCoordinate (h 0) s g i j‖ ≤ C := by
  obtain ⟨K, hK, hgrowth⟩ := exists_forall_le hρ
  set L := 320 / (1 - ρ) * K with hL
  have hL0 : 0 < L := by have := sub_pos.2 hρ; positivity
  set A := √L with hA
  have hA0 : 0 < A := Real.sqrt_pos.2 hL0
  set M := √(320 * (2 + K)) with hM
  have hM0 : 0 < M := Real.sqrt_pos.2 (by positivity)
  refine ⟨max (max M (max A (320 * A))) (max (K * A) ((1 + K * A * (320 * A)) * M)), by positivity,
    fun h g hh hinj hpole himage u hu hmove s hs => ?_⟩
  set w := h 0 with hw
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hs0 : 0 < ‖deriv h 0‖ := norm_pos_iff.2
    (StableMappingClass.Moduli.deriv_ne_zero_of_injOn isOpen_ball hh hinj h0)
  have hden := hpole 0 h0
  have hd0 : 0 < ‖g 1 0 * w + g 1 1‖ := norm_pos_iff.2 hden
  have hρ0 : 0 ≤ ρ := (norm_nonneg u).trans hu
  obtain ⟨-, hlow, hlip⟩ := hgrowth h hh hinj u (mem_closedBall_zero_iff.2 hu)
  have hu1 : u ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (hu.trans_lt hρ)
  have hder : ∀ ζ ∈ ball (0 : ℂ) 1, HasDerivAt (moebiusMap g ∘ h)
      (moebiusDeriv g (h ζ) * deriv h ζ) ζ := fun ζ hζ =>
    (hasDerivAt_moebiusMap (hpole ζ hζ)).comp ζ
      (hh.differentiableAt (isOpen_ball.mem_nhds hζ)).hasDerivAt
  have hgi : InjOn (moebiusMap g) (h '' ball 0 1) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    rw [moebiusMap, moebiusMap, div_eq_div_iff (hpole x hx) (hpole y hy)] at hxy
    linear_combination hxy - (h x - h y) * det_entries g
  have hdiff : DifferentiableOn ℂ (moebiusMap g ∘ h) (ball 0 1) :=
    fun ζ hζ => (hder ζ hζ).differentiableAt.differentiableWithinAt
  have hcinj : InjOn (moebiusMap g ∘ h) (ball 0 1) := hgi.comp hinj (mapsTo_image h _)
  have hD : ‖deriv (moebiusMap g ∘ h) 0‖ = ‖deriv h 0‖ / ‖g 1 0 * w + g 1 1‖ ^ 2 := by
    rw [(hder 0 h0).deriv, norm_mul, moebiusDeriv, norm_inv, norm_pow, inv_mul_eq_div]
  -- the denominator from above
  have hup : ‖g 1 0 * w + g 1 1‖ ≤ A := by
    have hsub : ball u (1 - ρ) ⊆ ball 0 1 :=
      ball_subset_ball' (by rw [dist_zero_right]; linarith)
    have hball : ball (h u) ((1 - ρ) * ‖deriv h u‖ / 320) ⊆ h '' ball 0 1 :=
      (ball_subset_image (hh.mono hsub) (hinj.mono hsub)).trans (image_mono hsub)
    have h1 := le_mul_norm_deriv one_pos hdiff hcinj (d := (1 - ρ) * ‖deriv h u‖ / 320) (by
      rw [image_comp, himage, Function.comp_apply, ← hmove]
      exact hball)
    rw [one_mul, hD, le_div_iff₀ (pow_pos hd0 2)] at h1
    refine Real.le_sqrt_of_sq_le (le_of_mul_le_mul_right (a := ‖deriv h 0‖) ?_ hs0)
    rw [hL, show 320 / (1 - ρ) * K * ‖deriv h 0‖ = 320 * K * ‖deriv h 0‖ / (1 - ρ) by ring,
      le_div_iff₀ (sub_pos.2 hρ)]
    nlinarith [mul_le_mul_of_nonneg_left hlow
      (mul_nonneg (sq_nonneg ‖g 1 0 * w + g 1 1‖) (sub_pos.2 hρ).le)]
  -- and from below: some value near `w` is omitted
  have hlo : 1 ≤ M * ‖g 1 0 * w + g 1 1‖ := by
    obtain ⟨v, hv, hvw⟩ := exists_notMem_image hh hinj
    have hv' : v ∉ (moebiusMap g ∘ h) '' ball 0 1 := by rwa [image_comp, himage]
    have h1 := norm_deriv_le_mul_norm_sub hdiff hcinj hv'
    rw [hD, Function.comp_apply, ← hmove, div_le_iff₀ (pow_pos hd0 2)] at h1
    have h2 : ‖v - h u‖ ≤ (2 + K) * ‖deriv h 0‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub v w (h u)
      have : ‖w - h u‖ ≤ K * ‖deriv h 0‖ := by
        rw [norm_sub_rev]
        exact hlip.trans (mul_le_of_le_one_right (by positivity) (hu.trans hρ.le))
      linarith
    rw [← pow_le_pow_iff_left₀ zero_le_one (by positivity) two_ne_zero, one_pow, mul_pow,
      hM, Real.sq_sqrt (by positivity)]
    refine le_of_mul_le_mul_right (a := ‖deriv h 0‖) ?_ hs0
    rw [one_mul]
    refine h1.trans ?_
    calc 320 * ‖v - h u‖ * ‖g 1 0 * w + g 1 1‖ ^ 2
        ≤ 320 * ((2 + K) * ‖deriv h 0‖) * ‖g 1 0 * w + g 1 1‖ ^ 2 := by gcongr
      _ = _ := by ring
  obtain ⟨e₀, e₁, e₂, e₃⟩ := inCoordinate_apply w s g
  have hb : ‖inCoordinate w s g 0 1‖ ≤ K * A := by
    rw [e₁, norm_div, norm_neg, hs, div_le_iff₀ hs0, fixedPolynomial_eq hden,
      norm_mul, ← hmove, norm_sub_rev]
    calc ‖h u - w‖ * ‖g 1 0 * w + g 1 1‖ ≤ (K * ‖deriv h 0‖) * A :=
          mul_le_mul (hlip.trans (mul_le_of_le_one_right (by positivity) (hu.trans hρ.le)))
            hup (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hc : ‖inCoordinate w s g 1 0‖ ≤ 320 * A := by
    rw [e₂, norm_mul, hs]
    rcases eq_or_ne (g 1 0) 0 with hc0 | hc0
    · simp only [hc0, norm_zero, zero_mul]; positivity
    by_contra hlt
    obtain ⟨ζ, hζ, hζe⟩ := (ball_subset_image hh hinj)
      (show -g 1 1 / g 1 0 ∈ ball w (1 * ‖deriv h 0‖ / 320) by
        rw [mem_ball_iff_norm, show -g 1 1 / g 1 0 - w = -(g 1 0 * w + g 1 1) / g 1 0 by
          field_simp; ring, norm_div, norm_neg, one_mul, div_lt_iff₀ (norm_pos_iff.2 hc0)]
        push Not at hlt
        linarith)
    refine hpole ζ hζ ?_
    rw [hζe, mul_div_cancel₀ _ hc0, neg_add_cancel]
  have ha : ‖inCoordinate w s g 0 0‖ ≤ (1 + K * A * (320 * A)) * M := by
    have hdet := det_entries (inCoordinate w s g)
    have h1 : ‖inCoordinate w s g 0 0‖ * ‖g 1 0 * w + g 1 1‖ ≤ 1 + K * A * (320 * A) := by
      rw [← norm_mul, ← e₃, show inCoordinate w s g 0 0 * inCoordinate w s g 1 1 =
        1 + inCoordinate w s g 0 1 * inCoordinate w s g 1 0 by linear_combination hdet]
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_mul]
      gcongr
    calc ‖inCoordinate w s g 0 0‖
        ≤ ‖inCoordinate w s g 0 0‖ * (M * ‖g 1 0 * w + g 1 1‖) :=
          le_mul_of_one_le_right (norm_nonneg _) hlo
      _ = ‖inCoordinate w s g 0 0‖ * ‖g 1 0 * w + g 1 1‖ * M := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hM0.le
  refine ⟨?_, fun i j => ?_⟩
  · rw [e₃, div_le_iff₀ (by positivity)]
    refine hlo.trans ?_
    rw [mul_comm]
    gcongr
    exact (le_max_left _ _).trans (le_max_left _ _)
  · fin_cases i <;> fin_cases j
    · exact ha.trans ((le_max_right _ _).trans (le_max_right _ _))
    · exact hb.trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact hc.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
    · refine (e₃ ▸ hup).trans ?_
      exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))

end Kleinian.Gluing

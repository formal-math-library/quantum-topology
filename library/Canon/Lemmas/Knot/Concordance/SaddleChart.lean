/-
The chart of a flat saddle of a concordance.
-/
import Canon.Lemmas.Knot.Concordance.CriticalShift
import Canon.Lemmas.Knot.LinearIsotopy
import Canon.Lemmas.Diagram.OfLink
import Canon.Diagram.Projection
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The chart of a flat saddle of a concordance

Near a saddle point of its height a concordance can be made flat: the space coordinate is affine
and the height is a quadratic form, the difference `X² - Y²` of the squares of two linear forms.
A projection of space which maps the flat piece by `(X, Y)` turns the level curves near the
critical level, of the height and of the height pushed down by a bump function, into the level
curves of an explicit function of the plane of the diagram.  The results are stated for slab
maps (`Knot.IsSlabMap`), the maps of the plane which are concordances over a set of heights.

## Main definitions

* `Knot.IsSaddleChart`: the data of a projected flat saddle.

## Main results

* `Knot.exists_saddle_coordinates`: an indefinite quadratic form of the plane is `X² - Y²`.
* `Knot.IsSaddleChart.exists_chart`: the points of the diagram of a level link in the disc of
  the chart satisfy the equation of the level.
* `Knot.IsSaddleChart.exists_apply_eq`: every solution of the equation in the disc is a point of
  the diagram.
* `Knot.IsSaddleChart.exists_deriv_eq`: the velocity of the diagram in the disc.
* `Knot.IsSaddleChart.sameParam`: the diagram has no double points in the disc.
* `Knot.IsSaddleChart.exists_common_point`: level links for two bump coefficients agree off the
  disc.
-/

open Set Filter Topology Metric
open scoped ContDiff Manifold

noncomputable section

namespace Knot

/-! ### Coordinates of a saddle -/

/-- A symmetric bilinear form on the plane in coordinates. -/
theorem bilin_apply_eq_of_symm (Q : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ) (hQs : ∀ v w, Q v w = Q w v)
    (x y : ℝ × ℝ) : Q x y = x.1 * y.1 * Q (1, 0) (1, 0) +
      (x.1 * y.2 + x.2 * y.1) * Q (1, 0) (0, 1) + x.2 * y.2 * Q (0, 1) (0, 1) := by
  have hx : x = x.1 • ((1 : ℝ), (0 : ℝ)) + x.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hy : y = y.1 • ((1 : ℝ), (0 : ℝ)) + y.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hx, hy]
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul]
  rw [hQs (0, 1) (1, 0)]
  ring

/-- **Coordinates of a saddle.**  An indefinite symmetric bilinear form on the plane is, up to
the factor `2`, the difference of the squares of two linear forms `X`, `Y`; they can be chosen so
that the pair `(X, Y)` reverses the orientation of the plane. -/
theorem exists_saddle_coordinates (Q : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ) (hQs : ∀ v w, Q v w = Q w v)
    (hneg : ∃ v, Q v v < 0) (hpos : ∃ u, 0 < Q u u) :
    ∃ X Y : ℝ × ℝ →L[ℝ] ℝ, (∀ w, Q w w / 2 = X w ^ 2 - Y w ^ 2) ∧
      X (1, 0) * Y (0, 1) - X (0, 1) * Y (1, 0) < 0 := by
  obtain ⟨v, hv⟩ := hneg
  obtain ⟨u, hu⟩ := hpos
  set a := Q u u with ha
  set b := Q u v with hb
  set d := Q v v with hd
  have hD : 0 < b ^ 2 - a * d := by nlinarith [sq_nonneg b]
  set D := b ^ 2 - a * d with hDdef
  have h2a : 0 < 2 * a := by positivity
  have h2aD : 0 < 2 * a * D := by positivity
  -- the Gram identity of three vectors of the plane
  have hgram : ∀ w, (a * d - b ^ 2) * Q w w =
      a * Q v w ^ 2 - 2 * b * (Q u w * Q v w) + d * Q u w ^ 2 := by
    intro w
    rw [ha, hb, hd, bilin_apply_eq_of_symm Q hQs u u, bilin_apply_eq_of_symm Q hQs u v,
      bilin_apply_eq_of_symm Q hQs v v, bilin_apply_eq_of_symm Q hQs w w,
      bilin_apply_eq_of_symm Q hQs u w, bilin_apply_eq_of_symm Q hQs v w]
    ring
  set X₀ : ℝ × ℝ →L[ℝ] ℝ := (Real.sqrt (2 * a))⁻¹ • Q u with hX₀
  set Y₀ : ℝ × ℝ →L[ℝ] ℝ := (Real.sqrt (2 * a * D))⁻¹ • (b • Q u - a • Q v) with hY₀
  have hX : ∀ w, X₀ w ^ 2 = Q u w ^ 2 / (2 * a) := by
    intro w
    simp only [hX₀, smul_apply, smul_eq_mul]
    rw [mul_pow, inv_pow, Real.sq_sqrt h2a.le]
    field_simp
  have hY : ∀ w, Y₀ w ^ 2 = (b * Q u w - a * Q v w) ^ 2 / (2 * a * D) := by
    intro w
    simp only [hY₀, smul_apply, sub_apply, smul_eq_mul]
    rw [mul_pow, inv_pow, Real.sq_sqrt h2aD.le]
    field_simp
  have hform : ∀ w, Q w w / 2 = X₀ w ^ 2 - Y₀ w ^ 2 := by
    intro w
    rw [hX, hY]
    have h1 := hgram w
    field_simp
    nlinarith [h1]
  -- the two forms are independent
  set N := Q u (1, 0) * Q v (0, 1) - Q u (0, 1) * Q v (1, 0) with hN
  have hN0 : N ≠ 0 := by
    have h1 : N * (u.1 * v.2 - u.2 * v.1) = a * d - b ^ 2 := by
      rw [hN, ha, hb, hd, bilin_apply_eq_of_symm Q hQs u u, bilin_apply_eq_of_symm Q hQs u v,
        bilin_apply_eq_of_symm Q hQs v v, bilin_apply_eq_of_symm Q hQs u (1, 0),
        bilin_apply_eq_of_symm Q hQs u (0, 1), bilin_apply_eq_of_symm Q hQs v (1, 0),
        bilin_apply_eq_of_symm Q hQs v (0, 1)]
      ring
    intro h0
    rw [h0, zero_mul] at h1
    linarith
  have hΔ : X₀ (1, 0) * Y₀ (0, 1) - X₀ (0, 1) * Y₀ (1, 0) =
      -(a * N) * ((Real.sqrt (2 * a))⁻¹ * (Real.sqrt (2 * a * D))⁻¹) := by
    simp only [hX₀, hY₀, smul_apply, sub_apply, smul_eq_mul,
      hN]
    ring
  have hs : 0 < (Real.sqrt (2 * a))⁻¹ * (Real.sqrt (2 * a * D))⁻¹ :=
    mul_pos (inv_pos.2 (Real.sqrt_pos.2 h2a)) (inv_pos.2 (Real.sqrt_pos.2 h2aD))
  rcases lt_or_gt_of_ne hN0 with hNneg | hNpos
  · -- the pair `(X₀, Y₀)` preserves the orientation: change the sign of `Y₀`
    refine ⟨X₀, -Y₀, fun w => ?_, ?_⟩
    · rw [hform w]
      simp
    · have h1 : X₀ (1, 0) * (-Y₀) (0, 1) - X₀ (0, 1) * (-Y₀) (1, 0) =
          -(X₀ (1, 0) * Y₀ (0, 1) - X₀ (0, 1) * Y₀ (1, 0)) := by
        simp only [neg_apply]
        ring
      rw [h1, hΔ]
      have : 0 < -(a * N) := by nlinarith
      nlinarith [mul_pos this hs]
  · refine ⟨X₀, Y₀, hform, ?_⟩
    rw [hΔ]
    have : 0 < a * N := mul_pos hu hNpos
    nlinarith [mul_pos this hs]

/-- A smooth nonincreasing cutoff function on the line: equal to `1` up to `1 / 4` and to `0`
from `1 / 2` on. -/
theorem exists_antitone_cutoff : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ Antitone χ ∧
    (∀ t, t ≤ 1 / 4 → χ t = 1) ∧ (∀ t, 1 / 2 ≤ t → χ t = 0) ∧ ∀ t, 0 ≤ χ t ∧ χ t ≤ 1 := by
  refine ⟨fun t => Real.smoothTransition (2 - 4 * t), ?_, fun s t hst => ?_, fun t ht => ?_,
    fun t ht => ?_, fun t => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩⟩
  · exact Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
  · exact Real.smoothTransition.monotone (by linarith)
  · exact Real.smoothTransition.one_of_one_le (by linarith)
  · exact Real.smoothTransition.zero_of_nonpos (by linarith)


/-- Two independent linear forms on the plane bound the norm: a vector on which the sum of
their squares is at most `t²` has norm at most a constant times `t`. -/
theorem exists_norm_le_of_forms {X Y : ℝ × ℝ →L[ℝ] ℝ}
    (hΔ : X (1, 0) * Y (0, 1) - X (0, 1) * Y (1, 0) ≠ 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ (w : ℝ × ℝ) (t : ℝ), 0 ≤ t → X w ^ 2 + Y w ^ 2 ≤ t ^ 2 → ‖w‖ ≤ K * t := by
  set Δ := X (1, 0) * Y (0, 1) - X (0, 1) * Y (1, 0) with hΔdef
  set M := |X (1, 0)| + |X (0, 1)| + |Y (1, 0)| + |Y (0, 1)| with hM
  have hM0 : 0 ≤ M := by positivity
  have hΔpos : 0 < |Δ| := abs_pos.2 hΔ
  refine ⟨M / |Δ| + 1, by positivity, fun w t ht hw => ?_⟩
  have hXt : |X w| ≤ t := abs_le.2 (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (Y w)]) ht)
  have hYt : |Y w| ≤ t := abs_le.2 (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (X w)]) ht)
  have h1 : w.1 * Δ = X w * Y (0, 1) - Y w * X (0, 1) := by
    rw [clm_apply_eq X w, clm_apply_eq Y w, hΔdef]
    ring
  have h2 : w.2 * Δ = Y w * X (1, 0) - X w * Y (1, 0) := by
    rw [clm_apply_eq X w, clm_apply_eq Y w, hΔdef]
    ring
  have hb1 : |w.1| * |Δ| ≤ t * M := by
    rw [← abs_mul, h1]
    calc |X w * Y (0, 1) - Y w * X (0, 1)| ≤ |X w * Y (0, 1)| + |Y w * X (0, 1)| := abs_sub _ _
      _ = |X w| * |Y (0, 1)| + |Y w| * |X (0, 1)| := by rw [abs_mul, abs_mul]
      _ ≤ t * |Y (0, 1)| + t * |X (0, 1)| := by gcongr
      _ ≤ t * M := by
        rw [hM]
        nlinarith [abs_nonneg (X (1, 0)), abs_nonneg (Y (1, 0))]
  have hb2 : |w.2| * |Δ| ≤ t * M := by
    rw [← abs_mul, h2]
    calc |Y w * X (1, 0) - X w * Y (1, 0)| ≤ |Y w * X (1, 0)| + |X w * Y (1, 0)| := abs_sub _ _
      _ = |Y w| * |X (1, 0)| + |X w| * |Y (1, 0)| := by rw [abs_mul, abs_mul]
      _ ≤ t * |X (1, 0)| + t * |Y (1, 0)| := by gcongr
      _ ≤ t * M := by
        rw [hM]
        nlinarith [abs_nonneg (X (0, 1)), abs_nonneg (Y (0, 1))]
  have hK : t * M / |Δ| ≤ (M / |Δ| + 1) * t := by
    have : t * M / |Δ| = M / |Δ| * t := by ring
    rw [this]
    nlinarith
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  refine max_le ?_ ?_
  · exact ((le_div_iff₀ hΔpos).2 hb1).trans hK
  · exact ((le_div_iff₀ hΔpos).2 hb2).trans hK

/-- The pair of two linear forms on the plane as a continuous linear map to the Euclidean
plane. -/
theorem exists_plane_map (X Y : ℝ × ℝ →L[ℝ] ℝ) :
    ∃ B : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2), ∀ w, B w = !₂[X w, Y w] := by
  refine ⟨X.smulRight (EuclideanSpace.single 0 1) + Y.smulRight (EuclideanSpace.single 1 1),
    fun w => ?_⟩
  ext j
  fin_cases j <;> simp

/-! ### Level links -/


/-- **The velocity of a level link.**  The velocity of a component of a level link of a slab
map is a positive multiple of the image of the Hamiltonian vector of the height under the
derivative of the space coordinate. -/
theorem IsLevelLink.exists_deriv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E × ℝ} {S : Set ℝ} {c : ℝ} {n : ℕ} {L : Link 𝓘(ℝ, E) E n}
    {γ : Fin n → ℝ → ℝ × ℝ} (hF : IsSlabMap F S) (h : IsLevelLink F c L γ) (i : Fin n)
    (s : ℝ) : ∃ r : ℝ, 0 < r ∧ deriv (L i) s =
      r • fderiv ℝ (fun p => (F p).1) (γ i s) (hamiltonian (fun p => (F p).2) (γ i s)) := by
  obtain ⟨r, hr, hd⟩ := h.direction i s
  refine ⟨r, hr, ?_⟩
  have hFd : DifferentiableAt ℝ F (γ i s) := hF.contDiff.differentiable (by simp) _
  have h1 : HasFDerivAt (fun p => (F p).1) (fderiv ℝ (fun p => (F p).1) (γ i s)) (γ i s) :=
    hFd.fst.hasFDerivAt
  have h2 : HasDerivAt (γ i) (deriv (γ i) s) s :=
    ((h.contDiff i).differentiable (by simp) s).hasDerivAt
  have h3 := h1.comp_hasDerivAt s h2
  have h4 : L i = fun s => (F (γ i s)).1 := funext fun s => (h.fst_apply i s).symm
  have h5 : deriv (fun s => (F (γ i s)).1) s =
      fderiv ℝ (fun p => (F p).1) (γ i s) (deriv (γ i) s) := h3.deriv
  rw [h4, h5, hd, map_smul]

/-- The velocity of the image of a link under a continuous linear equivalence. -/
theorem Link.deriv_mapEquiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
    (L : Link 𝓘(ℝ, V) V n) (e : V ≃L[ℝ] V) (i : Fin n) (t : ℝ) :
    deriv (L.mapEquiv e i) t = e (deriv (L i) t) := by
  have h : HasDerivAt (fun s => e (L i s)) (e (deriv (L i) t)) t :=
    (e : V →L[ℝ] V).hasFDerivAt.comp_hasDerivAt t
      ((L.contDiff i).differentiable (by simp) t).hasDerivAt
  exact h.deriv

/-! ### Saddle charts -/

/-- The square of the norm of a vector of the plane in coordinates. -/
theorem plane_norm_sq (z : EuclideanSpace ℝ (Fin 2)) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [sq_abs]

/-- The images under two linear forms `X`, `Y` of the Hamiltonian vector of a function whose
derivative is the combination `a • X + b • Y`. -/
theorem hamiltonian_of_fderiv_eq {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {X Y : ℝ × ℝ →L[ℝ] ℝ} {a b : ℝ}
    (h : fderiv ℝ g p = a • X + b • Y) :
    X (hamiltonian g p) = b * (X (1, 0) * Y (0, 1) - X (0, 1) * Y (1, 0)) ∧
      Y (hamiltonian g p) = -(a * (X (1, 0) * Y (0, 1) - X (0, 1) * Y (1, 0))) := by
  constructor
  · show X (fderiv ℝ g p (0, 1), -fderiv ℝ g p (1, 0)) = _
    rw [clm_apply_eq X (fderiv ℝ g p (0, 1), -fderiv ℝ g p (1, 0)), h]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  · show Y (fderiv ℝ g p (0, 1), -fderiv ℝ g p (1, 0)) = _
    rw [clm_apply_eq Y (fderiv ℝ g p (0, 1), -fderiv ℝ g p (1, 0)), h]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring

/-- The derivative of the model of a bumped saddle in the coordinates `X`, `Y`. -/
theorem hasFDerivAt_saddle_model (X Y : ℝ × ℝ →L[ℝ] ℝ) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (σ τ r : ℝ) (w : ℝ × ℝ) :
    HasFDerivAt (fun w : ℝ × ℝ => σ + (X w ^ 2 - Y w ^ 2) +
        τ * χ ((X w ^ 2 + Y w ^ 2) / r ^ 2))
      ((2 * X w * (1 + τ * deriv χ ((X w ^ 2 + Y w ^ 2) / r ^ 2) / r ^ 2)) • X +
        (-(2 * Y w * (1 - τ * deriv χ ((X w ^ 2 + Y w ^ 2) / r ^ 2) / r ^ 2))) • Y) w := by
  have hX2 : HasFDerivAt (fun w : ℝ × ℝ => X w ^ 2) ((2 * X w) • X) w := by
    have h := X.hasFDerivAt (x := w)
    have h2 := h.mul h
    have e1 : (fun w : ℝ × ℝ => X w ^ 2) = fun w => X w * X w := by
      funext u
      ring
    have e2 : (2 * X w) • X = X w • X + X w • X := by
      rw [← add_smul]
      ring_nf
    rw [e1, e2]
    exact h2
  have hY2 : HasFDerivAt (fun w : ℝ × ℝ => Y w ^ 2) ((2 * Y w) • Y) w := by
    have h := Y.hasFDerivAt (x := w)
    have h2 := h.mul h
    have e1 : (fun w : ℝ × ℝ => Y w ^ 2) = fun w => Y w * Y w := by
      funext u
      ring
    have e2 : (2 * Y w) • Y = Y w • Y + Y w • Y := by
      rw [← add_smul]
      ring_nf
    rw [e1, e2]
    exact h2
  have hχd : HasDerivAt χ (deriv χ ((X w ^ 2 + Y w ^ 2) / r ^ 2)) ((X w ^ 2 + Y w ^ 2) / r ^ 2) :=
    (hχ.differentiable (by simp) _).hasDerivAt
  have hR : HasFDerivAt (fun w : ℝ × ℝ => (X w ^ 2 + Y w ^ 2) / r ^ 2)
      ((r ^ 2)⁻¹ • ((2 * X w) • X + (2 * Y w) • Y)) w := by
    have h := (hX2.add hY2).const_mul (r ^ 2)⁻¹
    have e1 : (fun w : ℝ × ℝ => (X w ^ 2 + Y w ^ 2) / r ^ 2) =
        fun w => (r ^ 2)⁻¹ * (X w ^ 2 + Y w ^ 2) := by
      funext u
      rw [div_eq_inv_mul]
    rw [e1]
    exact h
  have hc := hχd.comp_hasFDerivAt w hR
  have hall := ((hX2.sub hY2).const_add σ).add (hc.const_mul τ)
  refine hall.congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, neg_mul]
  ring

/-- **A saddle chart.**  The data of a projected flat saddle of a concordance `F` at the point
`c` of the parameter plane: on the square of radius `ρ` about `c` the space coordinate of `F` is
the affine map `w ↦ x₀ + A w` and the height is `σ + X² - Y²` for two linear forms `X`, `Y`
which reverse the orientation; `χ` is a cutoff function and `β` a deck-invariant bump function
equal to `χ ((X² + Y²) / r²)` on the square; `Φ` is a linear automorphism of space whose vertical
projection maps the flat piece by `(X, Y)` and whose fibres are the lines of direction `v`, a
direction which is clear of the rest of the surface near the critical level. -/
structure IsSaddleChart (F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ) (c : ℝ × ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (σ : ℝ) (A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (X Y : ℝ × ℝ →L[ℝ] ℝ) (ρ δ r : ℝ) (χ : ℝ → ℝ) (β : ℝ × ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin 3))
    (Φ : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The radius of the disc of the diagram is positive. -/
  pos : 0 < r
  /-- The linear part of the flat piece is injective. -/
  injective : Function.Injective A
  /-- The pair of forms reverses the orientation. -/
  det_neg : X (1, 0) * Y (0, 1) - X (0, 1) * Y (1, 0) < 0
  /-- The concordance is flat on the square. -/
  flat : ∀ w : ℝ × ℝ, ‖w‖ ≤ ρ → F (c + w) = (x₀ + A w, σ + (X w ^ 2 - Y w ^ 2))
  /-- The cutoff function is smooth. -/
  smooth : ContDiff ℝ ∞ χ
  /-- The cutoff function is nonincreasing. -/
  antitone : Antitone χ
  /-- The cutoff function is `1` up to `1 / 4`. -/
  one : ∀ t, t ≤ 1 / 4 → χ t = 1
  /-- The cutoff function vanishes from `1 / 2` on. -/
  zero : ∀ t, 1 / 2 ≤ t → χ t = 0
  /-- The bump function on the squares about the deck translates of `c`. -/
  bump : ∀ (w : ℝ × ℝ) (k : ℤ), ‖w‖ ≤ ρ → β (c + w + deck k) = χ ((X w ^ 2 + Y w ^ 2) / r ^ 2)
  /-- The bump function is bounded by `1`. -/
  abs_bump_le : ∀ p, |β p| ≤ 1
  /-- The bump function is supported in the discs of half the square of the radius about the
  deck translates of `c`. -/
  tsupport_subset : ∀ p ∈ tsupport β, ∃ (w : ℝ × ℝ) (k : ℤ), p = c + w + deck k ∧ ‖w‖ < ρ ∧
    X w ^ 2 + Y w ^ 2 ≤ r ^ 2 / 2
  /-- The disc of the diagram corresponds to a small part of the square. -/
  small : ∀ w : ℝ × ℝ, X w ^ 2 + Y w ^ 2 ≤ r ^ 2 → ‖w‖ ≤ δ ∧ ‖w‖ < ρ
  /-- The direction of projection is transverse to the flat piece. -/
  notMem : v ∉ range A
  /-- The direction of projection is clear. -/
  clear : ∀ p : ℝ × ℝ, (∀ k : ℤ, ρ ≤ ‖p - (c + deck k)‖) → |(F p).2 - σ| ≤ δ →
    ∀ (w : ℝ × ℝ) (t : ℝ), ‖w‖ ≤ δ → (F p).1 ≠ x₀ + A w + t • v
  /-- The projection of the flat piece. -/
  proj : ∀ w, Diagram.vertProj (Φ (A w)) = !₂[X w, Y w]
  /-- The fibres of the projection. -/
  fibre : ∀ p q : EuclideanSpace ℝ (Fin 3),
    Diagram.vertProj (Φ p) = Diagram.vertProj (Φ q) ↔ ∃ t : ℝ, p - q = t • v

namespace IsSaddleChart

variable {F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} {S : Set ℝ} {c : ℝ × ℝ}
  {x₀ : EuclideanSpace ℝ (Fin 3)} {σ : ℝ}
  {A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)} {X Y : ℝ × ℝ →L[ℝ] ℝ} {ρ δ r : ℝ} {χ : ℝ → ℝ}
  {β : ℝ × ℝ → ℝ} {v : EuclideanSpace ℝ (Fin 3)}
  {Φ : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)}

/-- The two forms of a saddle chart are coordinates of the plane: every pair of values is
taken. -/
theorem exists_eq (hS : IsSaddleChart F c x₀ σ A X Y ρ δ r χ β v Φ) (a b : ℝ) :
    ∃ w : ℝ × ℝ, X w = a ∧ Y w = b := by
  have hd := hS.det_neg
  set Δ := X (1, 0) * Y (0, 1) - X (0, 1) * Y (1, 0) with hΔ
  have hΔ0 : Δ ≠ 0 := hd.ne
  refine ⟨((a * Y (0, 1) - b * X (0, 1)) / Δ, (b * X (1, 0) - a * Y (1, 0)) / Δ), ?_, ?_⟩
  · rw [clm_apply_eq X]
    field_simp
    rw [hΔ]
    ring
  · rw [clm_apply_eq Y]
    field_simp
    rw [hΔ]
    ring

/-- The two forms of a saddle chart separate the points of the plane. -/
theorem eq_of_eq (hS : IsSaddleChart F c x₀ σ A X Y ρ δ r χ β v Φ) {w w' : ℝ × ℝ}
    (hX : X w = X w') (hY : Y w = Y w') : w = w' := by
  have hd := hS.det_neg
  set Δ := X (1, 0) * Y (0, 1) - X (0, 1) * Y (1, 0) with hΔ
  have hΔ0 : Δ ≠ 0 := hd.ne
  rw [clm_apply_eq X w, clm_apply_eq X w'] at hX
  rw [clm_apply_eq Y w, clm_apply_eq Y w'] at hY
  have h1 : (w.1 - w'.1) * Δ = 0 := by rw [hΔ]; linear_combination Y (0, 1) * hX - X (0, 1) * hY
  have h2 : (w.2 - w'.2) * Δ = 0 := by rw [hΔ]; linear_combination X (1, 0) * hY - Y (1, 0) * hX
  ext
  · exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right hΔ0)
  · exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hΔ0)

/-- The vertical projection of the flat piece of a saddle chart. -/
theorem vertProj_flat (hS : IsSaddleChart F c x₀ σ A X Y ρ δ r χ β v Φ) (w : ℝ × ℝ) :
    Diagram.vertProj (Φ (x₀ + A w)) = Diagram.vertProj (Φ x₀) + !₂[X w, Y w] := by
  rw [map_add, ← Diagram.vertProjL_apply, map_add, Diagram.vertProjL_apply,
    Diagram.vertProjL_apply, hS.proj]

/-- **The chart of a projected level link.**  A point of the diagram of a level link, at a
height close to the critical value, of the slab map with the bumped height which lies in the
disc of the diagram comes from a point of the square about a deck translate of `c`: its plane
coordinates are `(X w, Y w)`, and they satisfy the equation of the level. -/
theorem exists_chart (hS : IsSaddleChart F c x₀ σ A X Y ρ δ r χ β v Φ)
    (hF : IsSlabMap F S) {τ ε : ℝ} (hε : 0 ≤ ε) (hδ : ε + |τ| ≤ δ) {n : ℕ}
    {Λ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {γ : Fin n → ℝ → ℝ × ℝ}
    (hΛ : IsLevelLink (fun p => ((F p).1, (F p).2 + τ * β p)) (σ - ε) Λ γ)
    {D : Diagram.PlaneDiagram n} (hD : D.IsProjectionOf (Λ.mapEquiv Φ)) {i : Fin n} {s : ℝ}
    (hball : D i s ∈ closedBall (Diagram.vertProj (Φ x₀)) r) :
    ∃ (w : ℝ × ℝ) (k : ℤ), γ i s = c + w + deck k ∧ ‖w‖ < ρ ∧
      D i s = Diagram.vertProj (Φ x₀) + !₂[X w, Y w] ∧
      X w ^ 2 - Y w ^ 2 + τ * χ ((X w ^ 2 + Y w ^ 2) / r ^ 2) = -ε := by
  set p := γ i s with hpdef
  have hp := hΛ.apply i s
  have hp1 : (F p).1 = Λ i s := congrArg Prod.fst hp
  have hp2 : (F p).2 + τ * β p = σ - ε := congrArg Prod.snd hp
  have hDis : D i s = Diagram.vertProj (Φ (F p).1) := by
    rw [hD.1 i s, Link.mapEquiv_apply, hp1]
  set x := Diagram.vertProj (Φ x₀) with hx
  set z := D i s - x with hz
  have hzr : z 0 ^ 2 + z 1 ^ 2 ≤ r ^ 2 := by
    rw [← plane_norm_sq]
    have h1 : ‖z‖ ≤ r := by rwa [mem_closedBall, dist_eq_norm] at hball
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  obtain ⟨w₀, hX0, hY0⟩ := hS.exists_eq (z 0) (z 1)
  have hw₀ := hS.small w₀ (by rw [hX0, hY0]; exact hzr)
  have hzeq : !₂[X w₀, Y w₀] = z := by
    ext j
    fin_cases j <;> simp [hX0, hY0]
  have hproj : Diagram.vertProj (Φ (F p).1) = Diagram.vertProj (Φ (x₀ + A w₀)) := by
    rw [hS.vertProj_flat, hzeq, ← hDis, hz, ← hx]
    abel
  obtain ⟨t, ht⟩ := (hS.fibre _ _).1 hproj
  have hFp : (F p).1 = x₀ + A w₀ + t • v := by
    rw [← ht]
    abel
  have hh : |(F p).2 - σ| ≤ δ := by
    have e : (F p).2 - σ = -ε - τ * β p := by linarith
    rw [e]
    calc |-ε - τ * β p| ≤ |-ε| + |τ * β p| := abs_sub _ _
      _ = ε + |τ| * |β p| := by rw [abs_neg, abs_of_nonneg hε, abs_mul]
      _ ≤ ε + |τ| * 1 := by gcongr; exact hS.abs_bump_le p
      _ ≤ δ := by linarith
  have hex : ∃ k : ℤ, ‖p - (c + deck k)‖ < ρ := by
    by_contra hne
    simp only [not_exists, not_lt] at hne
    exact hS.clear p hne hh w₀ t hw₀.1 hFp
  obtain ⟨k, hk⟩ := hex
  set w := p - (c + deck k) with hw
  have hpw : p = c + w + deck k := by
    rw [hw]
    abel
  have hFpw : F p = (x₀ + A w, σ + (X w ^ 2 - Y w ^ 2)) := by
    rw [hpw, hF.apply_add_deck, hS.flat w hk.le]
  have hA : A (w - w₀) = t • v := by
    have h1 : x₀ + A w = x₀ + A w₀ + t • v := by
      rw [← hFp, hFpw]
    rw [map_sub]
    have h2 : A w = A w₀ + t • v := by
      rw [add_assoc] at h1
      exact add_left_cancel h1
    rw [h2]
    abel
  have ht0 : t = 0 := by
    by_contra h
    apply hS.notMem
    exact ⟨t⁻¹ • (w - w₀), by rw [map_smul, hA, smul_smul, inv_mul_cancel₀ h, one_smul]⟩
  have hww : w = w₀ := by
    rw [ht0, zero_smul] at hA
    exact sub_eq_zero.1 (hS.injective (by rw [hA, map_zero]))
  refine ⟨w, k, hpw, hk, ?_, ?_⟩
  · rw [hww, hzeq, hz]
    abel
  · have hβ := hS.bump w k hk.le
    rw [← hpw] at hβ
    rw [hFpw, hβ] at hp2
    simp only at hp2
    linarith

/-- Two parameters of the diagram of a level link with the same point in the disc of the diagram
are the same point of the circles. -/
theorem sameParam (hS : IsSaddleChart F c x₀ σ A X Y ρ δ r χ β v Φ)
    (hF : IsSlabMap F S) {τ ε : ℝ} (hε : 0 ≤ ε) (hδ : ε + |τ| ≤ δ)
    (hG : IsSlabMap (fun p => ((F p).1, (F p).2 + τ * β p)) S) {n : ℕ}
    {Λ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {γ : Fin n → ℝ → ℝ × ℝ}
    (hΛ : IsLevelLink (fun p => ((F p).1, (F p).2 + τ * β p)) (σ - ε) Λ γ)
    {D : Diagram.PlaneDiagram n} (hD : D.IsProjectionOf (Λ.mapEquiv Φ)) {i j : Fin n} {s t : ℝ}
    (h : D i s = D j t) (hball : D i s ∈ closedBall (Diagram.vertProj (Φ x₀)) r) :
    Diagram.SameParam i j s t := by
  obtain ⟨w, k, hγ, -, hDw, -⟩ := hS.exists_chart hF hε hδ hΛ hD hball
  obtain ⟨w', k', hγ', -, hDw', -⟩ := hS.exists_chart hF hε hδ hΛ hD (h ▸ hball)
  have h1 : !₂[X w, Y w] = !₂[X w', Y w'] := by
    rw [hDw, hDw'] at h
    exact add_left_cancel h
  have hX : X w = X w' := by
    have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) h1
    simpa using this
  have hY : Y w = Y w' := by
    have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) h1
    simpa using this
  have hww := hS.eq_of_eq hX hY
  have h2 : γ i s = γ j t + deck (k - k') := by
    rw [hγ, hγ', hww, sub_eq_add_neg, deck_add, deck_neg]
    abel
  have h3 := hΛ.apply i s
  rw [h2, hG.apply_add_deck, hΛ.apply j t] at h3
  exact Λ.injective (congrArg Prod.fst h3).symm

/-- Every point of the disc of the diagram which satisfies the equation of the level is a point
of the diagram of the level link. -/
theorem exists_apply_eq (hS : IsSaddleChart F c x₀ σ A X Y ρ δ r χ β v Φ)
    (hF : IsSlabMap F S) {τ ε : ℝ} {n : ℕ}
    {Λ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {γ : Fin n → ℝ → ℝ × ℝ}
    (hΛ : IsLevelLink (fun p => ((F p).1, (F p).2 + τ * β p)) (σ - ε) Λ γ)
    {D : Diagram.PlaneDiagram n} (hD : D.IsProjectionOf (Λ.mapEquiv Φ))
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z 0 ^ 2 + z 1 ^ 2 ≤ r ^ 2)
    (hlev : z 0 ^ 2 - z 1 ^ 2 + τ * χ ((z 0 ^ 2 + z 1 ^ 2) / r ^ 2) = -ε) :
    ∃ i s, D i s = Diagram.vertProj (Φ x₀) + z := by
  obtain ⟨w, hXw, hYw⟩ := hS.exists_eq (z 0) (z 1)
  have hw := hS.small w (by rw [hXw, hYw]; exact hz)
  have hFw := hS.flat w hw.2.le
  have hβ := hS.bump w 0 hw.2.le
  rw [deck_zero, add_zero] at hβ
  have hlevel : (F (c + w)).2 + τ * β (c + w) = σ - ε := by
    rw [hFw, hβ, hXw, hYw]
    simp only
    linarith
  obtain ⟨i, s, k, hk⟩ := hΛ.surj (c + w) hlevel
  refine ⟨i, s, ?_⟩
  have h1 : (F (γ i s)).1 = Λ i s := congrArg Prod.fst (hΛ.apply i s)
  have h2 : F (γ i s) = F (c + w) := by
    rw [hk, hF.apply_add_deck]
  rw [hD.1 i s, Link.mapEquiv_apply, ← h1, h2, hFw, hS.vertProj_flat]
  congr 1
  ext j
  fin_cases j <;> simp [hXw, hYw]

/-- **The velocity of a projected level link in a saddle chart.**  At a point of the disc of the
diagram with plane coordinates `z`, the velocity of the diagram of a level link of the slab
map with the bumped height is a positive multiple of the rotated gradient of the model
function `z₀² - z₁² + τ χ ((z₀² + z₁²) / r²)`. -/
theorem exists_deriv_eq (hS : IsSaddleChart F c x₀ σ A X Y ρ δ r χ β v Φ)
    (hF : IsSlabMap F S) {τ ε : ℝ} (hε : 0 ≤ ε) (hδ : ε + |τ| ≤ δ)
    (hG : IsSlabMap (fun p => ((F p).1, (F p).2 + τ * β p)) S) {n : ℕ}
    {Λ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {γ : Fin n → ℝ → ℝ × ℝ}
    (hΛ : IsLevelLink (fun p => ((F p).1, (F p).2 + τ * β p)) (σ - ε) Λ γ)
    {D : Diagram.PlaneDiagram n} (hD : D.IsProjectionOf (Λ.mapEquiv Φ)) {i : Fin n} {s : ℝ}
    (hball : D i s ∈ closedBall (Diagram.vertProj (Φ x₀)) r) :
    ∃ κ : ℝ, 0 < κ ∧ deriv (D i) s = κ • !₂[
      2 * (D i s - Diagram.vertProj (Φ x₀)) 1 *
        (1 - τ * deriv χ (((D i s - Diagram.vertProj (Φ x₀)) 0 ^ 2 +
          (D i s - Diagram.vertProj (Φ x₀)) 1 ^ 2) / r ^ 2) / r ^ 2),
      2 * (D i s - Diagram.vertProj (Φ x₀)) 0 *
        (1 + τ * deriv χ (((D i s - Diagram.vertProj (Φ x₀)) 0 ^ 2 +
          (D i s - Diagram.vertProj (Φ x₀)) 1 ^ 2) / r ^ 2) / r ^ 2)] := by
  obtain ⟨w, k, hγ, hwρ, hDw, -⟩ := hS.exists_chart hF hε hδ hΛ hD hball
  set x := Diagram.vertProj (Φ x₀) with hx
  have hz0 : (D i s - x) 0 = X w := by
    rw [hDw]
    simp
  have hz1 : (D i s - x) 1 = Y w := by
    rw [hDw]
    simp
  rw [hz0, hz1]
  obtain ⟨rd, hrd, hdir⟩ := hΛ.direction i s
  set gτ : ℝ × ℝ → ℝ := fun p => (F p).2 + τ * β p with hgτ
  -- the diagram near the parameter `s`
  set P : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Diagram.vertProjL.comp
      ((Φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp A) with hP
  have hPw : ∀ u, P u = !₂[X u, Y u] := fun u => by
    rw [← hS.proj u]
    rfl
  have hγd : HasDerivAt (γ i) (deriv (γ i) s) s :=
    ((hΛ.contDiff i).differentiable (by simp) s).hasDerivAt
  have hev : D i =ᶠ[𝓝 s] fun s' => x + P (γ i s' - (c + deck k)) := by
    have hcont : Continuous fun s' => ‖γ i s' - (c + deck k)‖ :=
      ((hΛ.contDiff i).continuous.sub continuous_const).norm
    have hs : ‖γ i s - (c + deck k)‖ < ρ := by
      rw [hγ]
      have e : c + w + deck k - (c + deck k) = w := by abel
      rw [e]
      exact hwρ
    filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds hs] with s' hs'
    have h1 : (F (γ i s')).1 = Λ i s' := congrArg Prod.fst (hΛ.apply i s')
    have h2 : γ i s' = c + (γ i s' - (c + deck k)) + deck k := by abel
    have h3 : F (γ i s') = F (c + (γ i s' - (c + deck k))) := by
      conv_lhs => rw [h2]
      rw [hF.apply_add_deck]
    rw [hD.1 i s', Link.mapEquiv_apply, ← h1, h3, hS.flat _ hs'.le, hS.vertProj_flat, hPw]
  have hder : HasDerivAt (fun s' => x + P (γ i s' - (c + deck k))) (P (deriv (γ i) s)) s :=
    (P.hasFDerivAt.comp_hasDerivAt s (hγd.sub_const (c + deck k))).const_add x
  have hDd : deriv (D i) s = P (deriv (γ i) s) := by
    rw [hev.deriv_eq]
    exact hder.deriv
  -- the derivative of the bumped height
  have hgd : fderiv ℝ gτ (γ i s) =
      (2 * X w * (1 + τ * deriv χ ((X w ^ 2 + Y w ^ 2) / r ^ 2) / r ^ 2)) • X +
        (-(2 * Y w * (1 - τ * deriv χ ((X w ^ 2 + Y w ^ 2) / r ^ 2) / r ^ 2))) • Y := by
    rw [hγ, hG.isAnnulusHeight.fderiv_add_deck (c + w) k]
    have h1 := hasFDerivAt_saddle_model X Y hS.smooth σ τ r w
    have h2 : HasFDerivAt (fun p : ℝ × ℝ => p - c) (ContinuousLinearMap.id ℝ (ℝ × ℝ))
        (c + w) := (hasFDerivAt_id _).sub_const c
    have h3 : HasFDerivAt (fun w : ℝ × ℝ => σ + (X w ^ 2 - Y w ^ 2) +
        τ * χ ((X w ^ 2 + Y w ^ 2) / r ^ 2))
        ((2 * X w * (1 + τ * deriv χ ((X w ^ 2 + Y w ^ 2) / r ^ 2) / r ^ 2)) • X +
        (-(2 * Y w * (1 - τ * deriv χ ((X w ^ 2 + Y w ^ 2) / r ^ 2) / r ^ 2))) • Y)
        (c + w - c) := by
      rw [add_sub_cancel_left]
      exact h1
    have h4 := h3.comp (c + w) h2
    rw [ContinuousLinearMap.comp_id] at h4
    refine (h4.congr_of_eventuallyEq ?_).fderiv
    have ho : IsOpen {p : ℝ × ℝ | ‖p - c‖ < ρ} :=
      isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const
    filter_upwards [ho.mem_nhds (show ‖c + w - c‖ < ρ by rwa [add_sub_cancel_left])] with p hp
    have h5 := hS.flat (p - c) (le_of_lt hp)
    have h6 := hS.bump (p - c) 0 (le_of_lt hp)
    rw [add_sub_cancel] at h5
    rw [deck_zero, add_zero, add_sub_cancel] at h6
    show (F p).2 + τ * β p = _
    rw [h5, h6]
    rfl
  obtain ⟨hXh, hYh⟩ := hamiltonian_of_fderiv_eq hgd
  have hΔ := hS.det_neg
  set Δ := X (1, 0) * Y (0, 1) - X (0, 1) * Y (1, 0) with hΔdef
  refine ⟨rd * -Δ, mul_pos hrd (neg_pos.2 hΔ), ?_⟩
  rw [hDd, hdir, map_smul, hPw]
  have hXh' : X (hamiltonian (fun p => ((F p).1, (F p).2 + τ * β p).2) (γ i s)) =
      -(2 * Y w * (1 - τ * deriv χ ((X w ^ 2 + Y w ^ 2) / r ^ 2) / r ^ 2)) * Δ := hXh
  have hYh' : Y (hamiltonian (fun p => ((F p).1, (F p).2 + τ * β p).2) (γ i s)) =
      -(2 * X w * (1 + τ * deriv χ ((X w ^ 2 + Y w ^ 2) / r ^ 2) / r ^ 2) * Δ) := hYh
  rw [hXh', hYh']
  ext j
  fin_cases j
  · simp
    ring
  · simp
    ring

/-- The bump function of a saddle chart vanishes near every point of the parameter plane whose
image is projected off the open disc of the diagram. -/
theorem eventually_bump_eq_zero (hS : IsSaddleChart F c x₀ σ A X Y ρ δ r χ β v Φ)
    (hF : IsSlabMap F S) {p : ℝ × ℝ}
    (hp : Diagram.vertProj (Φ (F p).1) ∉ ball (Diagram.vertProj (Φ x₀)) r) : β =ᶠ[𝓝 p] 0 := by
  rw [← notMem_tsupport_iff_eventuallyEq]
  intro hmem
  obtain ⟨w, k, rfl, hw, hle⟩ := hS.tsupport_subset p hmem
  apply hp
  rw [hF.apply_add_deck, hS.flat w hw.le, hS.vertProj_flat, mem_ball, dist_eq_norm,
    add_sub_cancel_left]
  have hr := hS.pos
  refine lt_of_pow_lt_pow_left₀ 2 hr.le ?_
  rw [plane_norm_sq]
  have e0 : (!₂[X w, Y w] : EuclideanSpace ℝ (Fin 2)) 0 = X w := by simp
  have e1 : (!₂[X w, Y w] : EuclideanSpace ℝ (Fin 2)) 1 = Y w := by simp
  rw [e0, e1]
  nlinarith

/-- **Common points off the disc.**  Level links at the same height of the slab maps whose
heights are bumped with two coefficients `τ₁`, `τ₂` agree off the disc of a saddle chart: a
point of the first whose projection is not in the open disc is a point of the second, with a
lift which differs by a deck translation and with a positively proportional velocity. -/
theorem exists_common_point (hS : IsSaddleChart F c x₀ σ A X Y ρ δ r χ β v Φ)
    (hF : IsSlabMap F S) {τ₁ τ₂ h : ℝ}
    (hG₁ : IsSlabMap (fun p => ((F p).1, (F p).2 + τ₁ * β p)) S)
    (hG₂ : IsSlabMap (fun p => ((F p).1, (F p).2 + τ₂ * β p)) S) {n₁ n₂ : ℕ}
    {Λ₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
    {γ₁ : Fin n₁ → ℝ → ℝ × ℝ}
    {Λ₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₂}
    {γ₂ : Fin n₂ → ℝ → ℝ × ℝ}
    (hΛ₁ : IsLevelLink (fun p => ((F p).1, (F p).2 + τ₁ * β p)) h Λ₁ γ₁)
    (hΛ₂ : IsLevelLink (fun p => ((F p).1, (F p).2 + τ₂ * β p)) h Λ₂ γ₂) {i : Fin n₁} {s : ℝ}
    (hp : Diagram.vertProj (Φ (Λ₁ i s)) ∉ ball (Diagram.vertProj (Φ x₀)) r) :
    ∃ (j : Fin n₂) (t : ℝ) (k : ℤ), γ₁ i s = γ₂ j t + deck k ∧ Λ₂ j t = Λ₁ i s ∧
      ∃ κ : ℝ, 0 < κ ∧ deriv (Λ₂ j) t = κ • deriv (Λ₁ i) s := by
  set p := γ₁ i s with hpdef
  have hp1 : (F p).1 = Λ₁ i s := hΛ₁.fst_apply i s
  have hp2 : (F p).2 + τ₁ * β p = h := hΛ₁.snd_apply i s
  have hev : β =ᶠ[𝓝 p] 0 := hS.eventually_bump_eq_zero hF (by rw [hp1]; exact hp)
  have hβp : β p = 0 := hev.self_of_nhds
  have hlev : (F p).2 + τ₂ * β p = h := by
    rw [hβp, mul_zero] at hp2 ⊢
    exact hp2
  obtain ⟨j, t, k, hk⟩ := hΛ₂.surj p hlev
  have hpt : (F (γ₂ j t)).1 = (F p).1 := by
    have := congrArg Prod.fst (hG₂.apply_add_deck (γ₂ j t) k)
    rw [← hk] at this
    exact this.symm
  have hΛeq : Λ₂ j t = Λ₁ i s := by
    rw [← hp1, ← hpt]
    exact (hΛ₂.fst_apply j t).symm
  refine ⟨j, t, k, hk, hΛeq, ?_⟩
  obtain ⟨r₁, hr₁, hd₁⟩ := hΛ₁.exists_deriv_eq hG₁ i s
  obtain ⟨r₂, hr₂, hd₂⟩ := hΛ₂.exists_deriv_eq hG₂ j t
  -- the two Hamiltonian vectors at `p` are that of the height of `F`
  have hham : ∀ τ : ℝ, hamiltonian (fun q => (F q).2 + τ * β q) p =
      hamiltonian (fun q => (F q).2) p := by
    intro τ
    have e : (fun q => (F q).2 + τ * β q) =ᶠ[𝓝 p] fun q => (F q).2 := by
      filter_upwards [hev] with q hq
      rw [hq]
      simp
    simp only [hamiltonian, e.fderiv_eq]
  have hper : ∀ q, (fun q => (F q).1) (q + deck 1) = (fun q => (F q).1) q := fun q => by
    show (F (q + deck 1)).1 = (F q).1
    rw [hF.apply_add_deck]
  have h1 : fderiv ℝ (fun q => (F q).1) (γ₂ j t) = fderiv ℝ (fun q => (F q).1) p := by
    rw [hk, fderiv_add_deck_of_forall hper]
  have h2 : hamiltonian (fun q => (F q).2 + τ₂ * β q) (γ₂ j t) =
      hamiltonian (fun q => (F q).2) p := by
    rw [← hham τ₂, hk, hG₂.isAnnulusHeight.hamiltonian_add_deck]
  refine ⟨r₂ / r₁, div_pos hr₂ hr₁, ?_⟩
  have hd₁' : deriv (Λ₁ i) s =
      r₁ • fderiv ℝ (fun q => (F q).1) p (hamiltonian (fun q => (F q).2) p) := by
    rw [← hham τ₁]
    exact hd₁
  have hd₂' : deriv (Λ₂ j) t =
      r₂ • fderiv ℝ (fun q => (F q).1) p (hamiltonian (fun q => (F q).2) p) := by
    rw [← h1, ← h2]
    exact hd₂
  rw [hd₁', hd₂', smul_smul, div_mul_cancel₀ _ hr₁.ne']

end IsSaddleChart

end Knot

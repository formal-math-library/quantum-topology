import Canon.Lemmas.FurtherTheory.Grassmannian.ZariskiDensity
import Canon.Lemmas.FurtherNotions.WeightFiltration.TorusQuotient.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# The projective cone of a free torus quotient

A torus `(ℂˣ)^J` acts on a subset `Y` of `ℂ^ι` so that at every point of `Y` and for every factor
`j` some coordinate of weight `e_j` is not zero.  Monomials of one weight `(N, …, N)` map `Y` to
another affine space; the lines through the images are the orbits.  Where the chosen coordinates
`y (a j)` are not zero an orbit has one point with `y (a j) = 1` for all `j`, and its other
coordinates are quotients of two of the monomials.

## Main definitions

* `FurtherNotions.WeightFiltration.quotMap ψ N`: the monomials.
* `FurtherNotions.WeightFiltration.quotCone ψ N Y`: the lines through the images, without `0`.

## Main statements

* `FurtherNotions.WeightFiltration.exists_torusAct_eq_div`: the point of an orbit in a chart.
* `FurtherNotions.WeightFiltration.mem_quotCone_iff`: the cone in a chart.
* `FurtherNotions.WeightFiltration.exists_equations_chart`: the cone is Zariski closed in a chart.
-/

open MvPolynomial Topology

namespace FurtherNotions.WeightFiltration

variable {ι J : Type*} [Fintype J] [DecidableEq J] (ψ : ι → J → ℤ)

/-- A choice of a coordinate of weight `e_j` for every factor `j` of the torus. -/
abbrev Frame : Type _ :=
  ∀ j, {i : ι // ψ i = Pi.single j 1}

/-- The index set of the monomials. -/
abbrev QuotIndex : Type _ :=
  Frame ψ × Option ι

variable {ψ}

/-- A coordinate of weight `e_j` is multiplied by `t_j`. -/
theorem torusAct_frame (t : J → ℂˣ) (y : ι → ℂ) {j : J} (i : {i : ι // ψ i = Pi.single j 1}) :
    torusAct ψ t y i = t j * y i := by
  rw [torusAct, i.2, Finset.prod_eq_single_of_mem j (Finset.mem_univ _) fun l _ hl => by
    rw [Pi.single_eq_of_ne hl, zpow_zero], Pi.single_eq_same, zpow_one]

omit [DecidableEq J] in
/-- The torus acts. -/
theorem torusAct_mul (s t : J → ℂˣ) (y : ι → ℂ) :
    torusAct ψ (s * t) y = torusAct ψ s (torusAct ψ t y) := by
  funext i
  simp only [torusAct, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib, Units.val_mul, mul_assoc]

variable (ψ) in
/-- The monomials of weight `(N, …, N)`: products of powers of the coordinates of a frame, and of
one more coordinate. -/
def quotMap (N : ℕ) (y : ι → ℂ) : QuotIndex ψ → ℂ
  | (a, none) => ∏ j, y (a j) ^ N
  | (a, some i) => y i * ∏ j, y (a j) ^ ((N : ℤ) - ψ i j).toNat

/-- The monomials have the weight `(N, …, N)`. -/
theorem quotMap_torusAct {N : ℕ} (hN : ∀ i j, ψ i j ≤ N) (t : J → ℂˣ) (y : ι → ℂ) :
    quotMap ψ N (torusAct ψ t y) = ((∏ j, t j ^ N : ℂˣ) : ℂ) • quotMap ψ N y := by
  funext ⟨a, o⟩
  cases o with
  | none =>
    simp only [quotMap, torusAct_frame, mul_pow, Finset.prod_mul_distrib, Pi.smul_apply,
      smul_eq_mul, Units.coe_prod, Units.val_pow_eq_pow_val]
  | some i =>
    have h : ((∏ j, t j ^ ψ i j : ℂˣ) : ℂ) * ∏ j, (t j : ℂ) ^ ((N : ℤ) - ψ i j).toNat =
        ((∏ j, t j ^ N : ℂˣ) : ℂ) := by
      rw [Units.coe_prod, Units.coe_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_natCast,
        ← zpow_add₀ (t j).ne_zero, Int.toNat_of_nonneg (sub_nonneg.2 (hN i j))]
      congr 1
      ring
    simp only [quotMap, torusAct_frame, mul_pow, Finset.prod_mul_distrib, Pi.smul_apply,
      smul_eq_mul]
    rw [← h, torusAct]
    ring

/-- **The point of an orbit in a chart.**  Where the coordinate `(a, none)` of a point on the line
of `y` is not zero, the quotients by it of the other coordinates are the coordinates of the point of
the orbit of `y` at which the coordinates of the frame `a` are `1`. -/
theorem exists_torusAct_eq_div {N : ℕ} (hN : ∀ i j, ψ i j ≤ N) (hN0 : N ≠ 0) (a : Frame ψ)
    {y : ι → ℂ} {c : ℂ} {w : QuotIndex ψ → ℂ} (h : w = c • quotMap ψ N y) (hw : w (a, none) ≠ 0) :
    ∃ t, (fun i => w (a, some i) / w (a, none)) = torusAct ψ t y ∧
      (∀ j, torusAct ψ t y (a j) = 1) ∧ w = w (a, none) • quotMap ψ N (torusAct ψ t y) := by
  have hy0 : ∀ j, y (a j) ≠ 0 := fun j hj => hw <| by
    rw [h, Pi.smul_apply, quotMap, Finset.prod_eq_zero (Finset.mem_univ j) (by
      rw [hj, zero_pow hN0]), smul_zero]
  have h1 : ∀ j, torusAct ψ (fun j => (Units.mk0 _ (hy0 j))⁻¹) y (a j) = 1 := fun j => by
    rw [torusAct_frame, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel₀ (hy0 j)]
  set t : J → ℂˣ := fun j => (Units.mk0 _ (hy0 j))⁻¹
  have hn : quotMap ψ N (torusAct ψ t y) (a, none) = 1 := by simp [quotMap, h1]
  have hs : ∀ i, quotMap ψ N (torusAct ψ t y) (a, some i) = torusAct ψ t y i := fun i => by
    simp [quotMap, h1]
  -- the point is a multiple of the image of the new point
  obtain ⟨d, hd⟩ : ∃ d : ℂ, w = d • quotMap ψ N (torusAct ψ t y) :=
    ⟨c * ((∏ j, t j ^ N)⁻¹ : ℂˣ), by
      rw [h, quotMap_torusAct hN, smul_smul, mul_assoc, Units.inv_mul, mul_one]⟩
  have hwd : w (a, none) = d := by rw [hd, Pi.smul_apply, hn, smul_eq_mul, mul_one]
  refine ⟨t, funext fun i => ?_, h1, by rw [hwd, ← hd]⟩
  rw [hwd, hd, Pi.smul_apply, hs, smul_eq_mul, mul_div_cancel_left₀ _ (hwd ▸ hw)]

variable (ψ) in
/-- The lines through the images of the points of `Y` under the monomials, without the origin. -/
def quotCone (N : ℕ) (Y : Set (ι → ℂ)) : Set (QuotIndex ψ → ℂ) :=
  {w | ∃ c : ℂˣ, ∃ y ∈ Y, w = (c : ℂ) • quotMap ψ N y}

/-- **The cone in a chart.**  Where the coordinate `(a, none)` is not zero a point lies on the cone
exactly when the quotients by it are the coordinates of a point of `Y` at which the coordinates of
the frame `a` are `1`, and the point is a multiple of the image of this point. -/
theorem mem_quotCone_iff {N : ℕ} (hN : ∀ i j, ψ i j ≤ N) (hN0 : N ≠ 0) {Y : Set (ι → ℂ)}
    (hT : ∀ t, ∀ y ∈ Y, torusAct ψ t y ∈ Y) (a : Frame ψ) {w : QuotIndex ψ → ℂ}
    (hw : w (a, none) ≠ 0) :
    w ∈ quotCone ψ N Y ↔ (fun i => w (a, some i) / w (a, none)) ∈ Y ∧
      (∀ j, w (a, some (a j)) = w (a, none)) ∧
      w = w (a, none) • quotMap ψ N fun i => w (a, some i) / w (a, none) := by
  refine ⟨fun ⟨c, y, hy, h⟩ => ?_, fun ⟨hz, _, h⟩ => ⟨Units.mk0 _ hw, _, hz, h⟩⟩
  obtain ⟨t, h1, h2, h3⟩ := exists_torusAct_eq_div hN hN0 a h hw
  rw [h1]
  refine ⟨hT t y hy, fun j => ?_, h3⟩
  rw [← div_eq_one_iff_eq hw, ← h2 j, ← h1]

/-- Every point of the cone lies in a chart. -/
theorem exists_ne_zero_of_mem_quotCone {N : ℕ} {Y : Set (ι → ℂ)}
    (h0 : ∀ y ∈ Y, ∀ j, ∃ i, ψ i = Pi.single j 1 ∧ y i ≠ 0) {w : QuotIndex ψ → ℂ}
    (hw : w ∈ quotCone ψ N Y) : ∃ a : Frame ψ, w (a, none) ≠ 0 := by
  obtain ⟨c, y, hy, rfl⟩ := hw
  choose i hi hi0 using h0 y hy
  exact ⟨fun j => ⟨i j, hi j⟩, mul_ne_zero c.ne_zero
    (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hi0 j))⟩

/-- The value of a polynomial at quotients is, up to a power of the denominator, the value of a
homogeneous polynomial. -/
theorem exists_eval_div {τ : Type*} (k₀ : τ) (k : ι → τ) (p : MvPolynomial ι ℂ) :
    ∃ (P : MvPolynomial τ ℂ) (n : ℕ), P.IsHomogeneous n ∧ ∀ w : τ → ℂ, w k₀ ≠ 0 →
      eval w P = w k₀ ^ n * eval (fun i => w (k i) / w k₀) p := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨C c, 0, isHomogeneous_C _ _, fun w _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨P, n, hn, hP⟩ := hp
    obtain ⟨Q, m, hm, hQ⟩ := hq
    refine ⟨X k₀ ^ m * P + X k₀ ^ n * Q, n + m, ?_, fun w hw => ?_⟩
    · exact (add_comm m n ▸ (isHomogeneous_X_pow k₀ m).mul hn).add
        ((isHomogeneous_X_pow k₀ n).mul hm)
    simp only [map_add, map_mul, map_pow, eval_X, hP w hw, hQ w hw]
    ring
  | mul_X p i hp =>
    obtain ⟨P, n, hn, hP⟩ := hp
    refine ⟨P * X (k i), n + 1, hn.mul (isHomogeneous_X _ _), fun w hw => ?_⟩
    simp only [map_mul, eval_X, hP w hw]
    field_simp
    ring

variable (ψ) in
/-- The monomials as polynomials. -/
noncomputable def quotPoly (N : ℕ) : QuotIndex ψ → MvPolynomial ι ℂ
  | (a, none) => ∏ j, X (a j : ι) ^ N
  | (a, some i) => X i * ∏ j, X (a j : ι) ^ ((N : ℤ) - ψ i j).toNat

/-- The values of the polynomials are the monomials. -/
theorem eval_quotPoly (N : ℕ) (y : ι → ℂ) (k : QuotIndex ψ) :
    eval y (quotPoly ψ N k) = quotMap ψ N y k := by
  obtain ⟨a, o⟩ := k
  cases o <;> simp [quotPoly, quotMap]

/-- The cone is Zariski closed in a chart. -/
theorem exists_equations_chart {N : ℕ} (hN : ∀ i j, ψ i j ≤ N) (hN0 : N ≠ 0) {Y : Set (ι → ℂ)}
    (hT : ∀ t, ∀ y ∈ Y, torusAct ψ t y ∈ Y) {P : Set (MvPolynomial ι ℂ)}
    (hP : ∀ y : ι → ℂ, (∀ j, ∃ i, ψ i = Pi.single j 1 ∧ y i ≠ 0) →
      (y ∈ Y ↔ ∀ p ∈ P, eval y p = 0)) (a : Frame ψ) :
    ∃ Q : Set (MvPolynomial (QuotIndex ψ) ℂ), ∀ w : QuotIndex ψ → ℂ, w (a, none) ≠ 0 →
      (w ∈ quotCone ψ N Y ↔ ∀ q ∈ Q, eval w q = 0) := by
  choose H n _ hH using exists_eval_div (ι := ι) (a, none) (fun i => ((a, some i) : QuotIndex ψ))
  refine ⟨H '' P ∪ Set.range (fun j => X (a, some (a j : ι)) - X (a, none)) ∪
    Set.range fun k => X (a, none) ^ n (quotPoly ψ N k) * X k -
      X (a, none) * H (quotPoly ψ N k), fun w hw => ?_⟩
  rw [mem_quotCone_iff hN hN0 hT a hw]
  set z : ι → ℂ := fun i => w (a, some i) / w (a, none) with hz
  have h1 : (∀ j, w (a, some (a j : ι)) = w (a, none)) ↔
      ∀ q ∈ Set.range (fun j => X (a, some (a j : ι)) - X (a, none) :
        J → MvPolynomial (QuotIndex ψ) ℂ), eval w q = 0 := by
    simp [sub_eq_zero]
  have h2 : w = w (a, none) • quotMap ψ N z ↔ ∀ q ∈ Set.range (fun k =>
      X (a, none) ^ n (quotPoly ψ N k) * X k - X (a, none) * H (quotPoly ψ N k) :
        QuotIndex ψ → MvPolynomial (QuotIndex ψ) ℂ), eval w q = 0 := by
    rw [Set.forall_mem_range, funext_iff]
    refine forall_congr' fun k => ?_
    rw [map_sub, map_mul, map_mul, map_pow, eval_X, eval_X, hH _ w hw, eval_quotPoly,
      mul_left_comm, ← mul_sub, mul_eq_zero, or_iff_right (pow_ne_zero _ hw), sub_eq_zero,
      Pi.smul_apply, smul_eq_mul]
  have h3 : (∀ j, w (a, some (a j : ι)) = w (a, none)) →
      (z ∈ Y ↔ ∀ q ∈ H '' P, eval w q = 0) := fun h => by
    rw [hP z fun j => ⟨a j, (a j).2, by rw [hz]; simp only [h j, div_self hw]; exact one_ne_zero⟩,
      Set.forall_mem_image]
    refine forall₂_congr fun p _ => ?_
    rw [hH p w hw, mul_eq_zero, or_iff_right (pow_ne_zero _ hw)]
  simp only [Set.mem_union, or_imp, forall_and]
  rw [← h1, ← h2]
  exact ⟨fun h => ⟨⟨(h3 h.2.1).1 h.1, h.2.1⟩, h.2.2⟩,
    fun h => ⟨(h3 h.1.2).2 h.1.1, h.1.2, h.2⟩⟩

end FurtherNotions.WeightFiltration

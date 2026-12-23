/-
Knots whose height has one maximum are trivial.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.OneBridge.Family
import Canon.Lemmas.Knot.OneBridge.Planar
import Canon.Lemmas.Knot.OneBridge.Rotation
import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-!
# One-bridge knots are trivial

A knot of `ℝ³` whose height function rises on an arc `(a, b)` of the parameter circle and falls
on the complementary arc `(b, a + 2π)` is isotopic to the unknot:
`Knot.OneBridge.isotopic_unknot_of_arcs`.

The isotopy is made of three pieces, each of them a family of knots over the unit interval.

* Every level between the bottom and the top meets the knot in two points, one on each arc.  By
  `Knot.OneBridge.exists_rotation` there is a polynomial `P` in the height such that the rotation
  of the level `h` by the angle `-P h` puts the point of the rising arc to the right of the
  point of the falling arc, in the sense of the first coordinate.  The levels are rotated by the
  angles `-u P h`.
* The first two coordinates are then moved along straight lines to `(cos (t - m) - cos h, 0)`,
  where `m` is the middle of the rising arc and `h` half its length; the first coordinate keeps
  the two points of each level apart.
* The resulting curve lies in the plane `y = 0` and has a cosine for first coordinate; it is
  moved to the round circle in `Knot.OneBridge.isotopic_unknot_of_planar`.
-/

open Set

open scoped Manifold ContDiff

namespace Knot

namespace OneBridge

/-- The derivatives of the two coordinates of a plane curve turned by a variable angle, at a
parameter where the derivative of the angle vanishes. -/
theorem hasDerivAt_rotation {x y φ : ℝ → ℝ} {x' y' t : ℝ} (hx : HasDerivAt x x' t)
    (hy : HasDerivAt y y' t) (hφ : HasDerivAt φ 0 t) :
    HasDerivAt (fun s => x s * Real.cos (φ s) + y s * Real.sin (φ s))
      (x' * Real.cos (φ t) + y' * Real.sin (φ t)) t ∧
    HasDerivAt (fun s => -x s * Real.sin (φ s) + y s * Real.cos (φ s))
      (-x' * Real.sin (φ t) + y' * Real.cos (φ t)) t := by
  have hc := hφ.cos
  have hs := hφ.sin
  constructor
  · exact ((hx.mul hc).add (hy.mul hs)).congr_deriv (by ring)
  · exact ((hx.neg.mul hs).add (hy.mul hc)).congr_deriv (by ring)

/-- A plane vector whose image under a rotation vanishes is zero. -/
theorem eq_zero_of_rotation_eq_zero {p q c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    (h1 : p * c + q * s = 0) (h2 : -p * s + q * c = 0) : p = 0 ∧ q = 0 := by
  constructor
  · linear_combination c * h1 - s * h2 - p * hcs
  · linear_combination s * h1 + c * h2 - q * hcs

/-- **One-bridge knots are trivial.**  A knot of `ℝ³` whose height, the third coordinate, has
positive derivative on an arc `(a, b)` of the parameter circle and negative derivative on the
complementary arc `(b, a + 2π)` is isotopic to the unknot. -/
theorem isotopic_unknot_of_arcs
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) {a b : ℝ}
    (hab : a < b) (hba : b < a + 2 * Real.pi)
    (hup : ∀ t ∈ Ioo a b, 0 < deriv (fun s => K 0 s 2) t)
    (hdown : ∀ t ∈ Ioo b (a + 2 * Real.pi), deriv (fun s => K 0 s 2) t < 0) :
    K.IsotopicB unknot := by
  have hπ := Real.pi_pos
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ → ℝ, x = fun t => K 0 t 0 := ⟨_, rfl⟩
  obtain ⟨y, hydef⟩ : ∃ y : ℝ → ℝ, y = fun t => K 0 t 1 := ⟨_, rfl⟩
  obtain ⟨z, hzdef⟩ : ∃ z : ℝ → ℝ, z = fun t => K 0 t 2 := ⟨_, rfl⟩
  rw [← hzdef] at hup hdown
  have hx : ContDiff ℝ ∞ x := hxdef ▸ contDiff_coord K 0
  have hy : ContDiff ℝ ∞ y := hydef ▸ contDiff_coord K 1
  have hz : ContDiff ℝ ∞ z := hzdef ▸ contDiff_coord K 2
  have hxp : Function.Periodic x (2 * Real.pi) := hxdef ▸ periodic_coord K 0
  have hyp : Function.Periodic y (2 * Real.pi) := hydef ▸ periodic_coord K 1
  have hzp : Function.Periodic z (2 * Real.pi) := hzdef ▸ periodic_coord K 2
  have hreg : ∀ t, deriv x t = 0 → deriv y t = 0 → deriv z t ≠ 0 := by
    rw [hxdef, hydef, hzdef]
    exact deriv_coord_ne_zero K
  have hinj : ∀ s t, x s = x t → y s = y t → z s = z t →
      ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    rw [hxdef, hydef, hzdef]
    exact fun s t => injective_coord K
  have hK : ∀ t, K 0 t = !₂[x t, y t, z t] := by
    intro t
    rw [hxdef, hydef, hzdef]
    ext j
    fin_cases j <;> rfl
  have h1le : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hdx : ∀ t, HasDerivAt x (deriv x t) t := fun t =>
    (hx.differentiable (by simp) t).hasDerivAt
  have hdy : ∀ t, HasDerivAt y (deriv y t) t := fun t =>
    (hy.differentiable (by simp) t).hasDerivAt
  obtain ⟨hz'a, hz'b⟩ := deriv_eq_zero_of_arcs (hz.of_le h1le) hzp hab hba hup hdown
  obtain ⟨P, hP1, hP2, hP3⟩ := exists_rotation (hx.of_le h1le) (hy.of_le h1le) (hz.of_le h1le)
    hxp hyp hzp hreg hinj hab hba hup hdown
  -- the angle of the rotation as a function of the parameter
  obtain ⟨φ, hφdef⟩ : ∃ φ : ℝ → ℝ, φ = fun t => P.eval (z t) := ⟨_, rfl⟩
  have hφt : ∀ t, P.eval (z t) = φ t := fun t => by rw [hφdef]
  simp only [hφt] at hP1 hP2 hP3
  have hφ : ContDiff ℝ ∞ φ := by
    have h : ContDiff ℝ ∞ fun h : ℝ => P.eval h := by
      simpa using P.contDiff_aeval (𝕜 := ℝ) ∞
    rw [hφdef]
    exact h.comp hz
  have hφp : Function.Periodic φ (2 * Real.pi) := fun t => by
    rw [← hφt, ← hφt, hzp t]
  have hφeq : ∀ s t, z s = z t → φ s = φ t := fun s t h => by
    rw [← hφt, ← hφt, h]
  have hφ' : ∀ t, deriv z t = 0 → HasDerivAt φ 0 t := by
    intro t ht
    have h1 : HasDerivAt z 0 t := by
      rw [← ht]
      exact (hz.differentiable (by simp) t).hasDerivAt
    have h2 := (P.hasDerivAt (z t)).comp t h1
    rw [hφdef]
    simpa [Function.comp_def] using h2
  -- first isotopy: rotation of the levels
  obtain ⟨X₁, hX₁⟩ : ∃ X₁ : ℝ → ℝ → ℝ,
      X₁ = fun u t => x t * Real.cos (u * φ t) + y t * Real.sin (u * φ t) := ⟨_, rfl⟩
  obtain ⟨Y₁, hY₁⟩ : ∃ Y₁ : ℝ → ℝ → ℝ,
      Y₁ = fun u t => -x t * Real.sin (u * φ t) + y t * Real.cos (u * φ t) := ⟨_, rfl⟩
  have hX₁s : ContDiff ℝ ∞ fun p : ℝ × ℝ => X₁ p.1 p.2 := by
    rw [hX₁]
    fun_prop
  have hY₁s : ContDiff ℝ ∞ fun p : ℝ × ℝ => Y₁ p.1 p.2 := by
    rw [hY₁]
    fun_prop
  have hX₁p : ∀ u ∈ Icc (0 : ℝ) 1, Function.Periodic (X₁ u) (2 * Real.pi) := by
    intro u _ t
    simp only [hX₁]
    rw [hxp t, hyp t, hφp t]
  have hY₁p : ∀ u ∈ Icc (0 : ℝ) 1, Function.Periodic (Y₁ u) (2 * Real.pi) := by
    intro u _ t
    simp only [hY₁]
    rw [hxp t, hyp t, hφp t]
  have hder₁ : ∀ u t, deriv z t = 0 →
      deriv (X₁ u) t = deriv x t * Real.cos (u * φ t) + deriv y t * Real.sin (u * φ t) ∧
      deriv (Y₁ u) t = -deriv x t * Real.sin (u * φ t) + deriv y t * Real.cos (u * φ t) := by
    intro u t ht
    have h1 : HasDerivAt (fun s => u * φ s) 0 t := by
      simpa using (hφ' t ht).const_mul u
    obtain ⟨g1, g2⟩ := hasDerivAt_rotation (hdx t) (hdy t) h1
    rw [hX₁, hY₁]
    exact ⟨g1.deriv, g2.deriv⟩
  have hpartner₁ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo a b, ∀ s ∈ Ioo b (a + 2 * Real.pi),
      z s = z t → X₁ u s = X₁ u t → Y₁ u s ≠ Y₁ u t := by
    intro u _ t ht s hs hzst hXst hYst
    simp only [hX₁, hY₁, hφeq s t hzst] at hXst hYst
    obtain ⟨e1, e2⟩ := eq_zero_of_rotation_eq_zero (p := x s - x t) (q := y s - y t)
      (Real.cos_sq_add_sin_sq (u * φ t)) (by linarith) (by linarith)
    obtain ⟨k, hk⟩ := hinj s t (by linarith) (by linarith) hzst
    exact ne_int_mul_two_pi (by linarith [ht.2, hs.1]) (by linarith [ht.1, hs.2]) k hk
  have hbottom₁ : ∀ u ∈ Icc (0 : ℝ) 1, deriv (X₁ u) a = 0 → deriv (Y₁ u) a ≠ 0 := by
    intro u _ h1 h2
    obtain ⟨g1, g2⟩ := hder₁ u a hz'a
    rw [g1] at h1
    rw [g2] at h2
    obtain ⟨e1, e2⟩ := eq_zero_of_rotation_eq_zero (Real.cos_sq_add_sin_sq (u * φ a)) h1 h2
    exact hreg a e1 e2 hz'a
  have htop₁ : ∀ u ∈ Icc (0 : ℝ) 1, deriv (X₁ u) b = 0 → deriv (Y₁ u) b ≠ 0 := by
    intro u _ h1 h2
    obtain ⟨g1, g2⟩ := hder₁ u b hz'b
    rw [g1] at h1
    rw [g2] at h2
    obtain ⟨e1, e2⟩ := eq_zero_of_rotation_eq_zero (Real.cos_sq_add_sin_sq (u * φ b)) h1 h2
    exact hreg b e1 e2 hz'b
  have h0₁ : ∀ t, K 0 t = !₂[X₁ 0 t, Y₁ 0 t, z t] := by
    intro t
    rw [hK t, hX₁, hY₁]
    simp
  obtain ⟨K₁, hKK₁, hK₁⟩ := exists_isotopic_of_arcFamily K X₁ Y₁ z hX₁s hY₁s hz hX₁p hY₁p hzp
    hab hba hup hdown hpartner₁ hbottom₁ htop₁ h0₁
  -- the rotated curve
  obtain ⟨x₁, hx₁def⟩ : ∃ x₁ : ℝ → ℝ,
      x₁ = fun t => x t * Real.cos (φ t) + y t * Real.sin (φ t) := ⟨_, rfl⟩
  obtain ⟨y₁, hy₁def⟩ : ∃ y₁ : ℝ → ℝ,
      y₁ = fun t => -x t * Real.sin (φ t) + y t * Real.cos (φ t) := ⟨_, rfl⟩
  have hx₁ : ContDiff ℝ ∞ x₁ := by
    rw [hx₁def]
    fun_prop
  have hy₁ : ContDiff ℝ ∞ y₁ := by
    rw [hy₁def]
    fun_prop
  have hx₁p : Function.Periodic x₁ (2 * Real.pi) := by
    intro t
    simp only [hx₁def]
    rw [hxp t, hyp t, hφp t]
  have hy₁p : Function.Periodic y₁ (2 * Real.pi) := by
    intro t
    simp only [hy₁def]
    rw [hxp t, hyp t, hφp t]
  have hK₁' : ∀ t, K₁ 0 t = !₂[x₁ t, y₁ t, z t] := by
    intro t
    rw [hK₁ t, hX₁, hY₁, hx₁def, hy₁def]
    simp
  have hx₁partner : ∀ t ∈ Ioo a b, ∀ s ∈ Ioo b (a + 2 * Real.pi), z s = z t → x₁ s < x₁ t := by
    intro t ht s hs hzst
    have h := hP1 t ht s hs hzst
    simp only [hx₁def, hφeq s t hzst]
    linarith
  have hx₁' : ∀ t, deriv z t = 0 →
      deriv x₁ t = deriv x t * Real.cos (φ t) + deriv y t * Real.sin (φ t) := by
    intro t ht
    rw [hx₁def]
    exact (hasDerivAt_rotation (hdx t) (hdy t) (hφ' t ht)).1.deriv
  have hx₁a : 0 < deriv x₁ a := by
    rw [hx₁' a hz'a]
    exact hP2
  have hx₁b : deriv x₁ b < 0 := by
    rw [hx₁' b hz'b]
    exact hP3
  -- second isotopy: flattening onto a round circle seen from the side
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (a + b) / 2 := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = (b - a) / 2 := ⟨_, rfl⟩
  have hh0 : 0 < h := by linarith
  have hhπ : h < Real.pi := by linarith
  obtain ⟨X₂, hX₂⟩ : ∃ X₂ : ℝ → ℝ → ℝ,
      X₂ = fun u t => (1 - u) * x₁ t + u * (Real.cos (t - m) - Real.cos h) := ⟨_, rfl⟩
  obtain ⟨Y₂, hY₂⟩ : ∃ Y₂ : ℝ → ℝ → ℝ, Y₂ = fun u t => (1 - u) * y₁ t := ⟨_, rfl⟩
  have hX₂s : ContDiff ℝ ∞ fun p : ℝ × ℝ => X₂ p.1 p.2 := by
    rw [hX₂]
    fun_prop
  have hY₂s : ContDiff ℝ ∞ fun p : ℝ × ℝ => Y₂ p.1 p.2 := by
    rw [hY₂]
    fun_prop
  have hX₂p : ∀ u ∈ Icc (0 : ℝ) 1, Function.Periodic (X₂ u) (2 * Real.pi) := by
    intro u _ t
    simp only [hX₂]
    have e : t + 2 * Real.pi - m = t - m + 2 * Real.pi := by ring
    rw [hx₁p t, e, Real.cos_add_two_pi]
  have hY₂p : ∀ u ∈ Icc (0 : ℝ) 1, Function.Periodic (Y₂ u) (2 * Real.pi) := by
    intro u _ t
    simp only [hY₂]
    rw [hy₁p t]
  have hcospos : ∀ t ∈ Ioo a b, Real.cos h < Real.cos (t - m) := by
    intro t ht
    have h1 : |t - m| < h := by
      rw [abs_lt]
      constructor
      · linarith [ht.1]
      · linarith [ht.2]
    rw [← Real.cos_abs (t - m)]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hhπ.le h1
  have hcosneg : ∀ s ∈ Ioo b (a + 2 * Real.pi), Real.cos (s - m) < Real.cos h := by
    intro s hs
    rcases le_total (s - m) Real.pi with h1 | h1
    · exact Real.cos_lt_cos_of_nonneg_of_le_pi hh0.le h1 (by linarith [hs.1])
    · rw [← Real.cos_two_pi_sub (s - m)]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi hh0.le (by linarith) (by linarith [hs.2])
  have hpartner₂ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo a b, ∀ s ∈ Ioo b (a + 2 * Real.pi),
      z s = z t → X₂ u s = X₂ u t → Y₂ u s ≠ Y₂ u t := by
    intro u hu t ht s hs hzst hXst _
    simp only [hX₂] at hXst
    have h1 := hx₁partner t ht s hs hzst
    have h2 := hcospos t ht
    have h3 := hcosneg s hs
    have h4 : 0 ≤ (1 - u) * (x₁ t - x₁ s) := mul_nonneg (by linarith [hu.2]) (by linarith)
    rcases hu.1.eq_or_lt with h0 | h0
    · rw [← h0] at hXst
      simp only [sub_zero, one_mul, zero_mul, add_zero] at hXst
      linarith
    · have h6 : 0 < u * (Real.cos (t - m) - Real.cos (s - m)) := mul_pos h0 (by linarith)
      linarith
  have hder₂ : ∀ u t, deriv (X₂ u) t = (1 - u) * deriv x₁ t + u * (-Real.sin (t - m)) := by
    intro u t
    have h1 : HasDerivAt x₁ (deriv x₁ t) t := (hx₁.differentiable (by simp) t).hasDerivAt
    have h2 : HasDerivAt (fun s => Real.cos (s - m)) (-Real.sin (t - m)) t := by
      have := (Real.hasDerivAt_cos (t - m)).comp t ((hasDerivAt_id t).sub_const m)
      simpa [Function.comp_def] using this
    have h3 := (h1.const_mul (1 - u)).add ((h2.sub_const (Real.cos h)).const_mul u)
    rw [hX₂]
    exact h3.deriv
  have hsinh : 0 < Real.sin h := Real.sin_pos_of_pos_of_lt_pi hh0 hhπ
  have hbottom₂ : ∀ u ∈ Icc (0 : ℝ) 1, deriv (X₂ u) a = 0 → deriv (Y₂ u) a ≠ 0 := by
    intro u hu h1 _
    rw [hder₂ u a] at h1
    have e : a - m = -h := by linarith
    rw [e, Real.sin_neg, neg_neg] at h1
    have h4 : 0 ≤ (1 - u) * deriv x₁ a := mul_nonneg (by linarith [hu.2]) hx₁a.le
    rcases hu.1.eq_or_lt with h0 | h0
    · rw [← h0] at h1
      simp only [sub_zero, one_mul, zero_mul, add_zero] at h1
      linarith
    · have h6 : 0 < u * Real.sin h := mul_pos h0 hsinh
      linarith
  have htop₂ : ∀ u ∈ Icc (0 : ℝ) 1, deriv (X₂ u) b = 0 → deriv (Y₂ u) b ≠ 0 := by
    intro u hu h1 _
    rw [hder₂ u b] at h1
    have e : b - m = h := by linarith
    rw [e] at h1
    have h4 : (1 - u) * deriv x₁ b ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith [hu.2]) hx₁b.le
    rcases hu.1.eq_or_lt with h0 | h0
    · rw [← h0] at h1
      simp only [sub_zero, one_mul, zero_mul, add_zero] at h1
      linarith
    · have h6 : 0 < u * Real.sin h := mul_pos h0 hsinh
      linarith
  have h0₂ : ∀ t, K₁ 0 t = !₂[X₂ 0 t, Y₂ 0 t, z t] := by
    intro t
    rw [hK₁' t, hX₂, hY₂]
    simp
  obtain ⟨K₂, hK₁K₂, hK₂⟩ := exists_isotopic_of_arcFamily K₁ X₂ Y₂ z hX₂s hY₂s hz hX₂p hY₂p hzp
    hab hba hup hdown hpartner₂ hbottom₂ htop₂ h0₂
  -- the flattened curve and the planar end
  have hK₂x : ∀ t, K₂ 0 t 0 = Real.cos (t - m) - Real.cos h := by
    intro t
    rw [hK₂ t, hX₂]
    simp
  have hK₂y : ∀ t, K₂ 0 t 1 = 0 := by
    intro t
    rw [hK₂ t, hY₂]
    simp
  exact (hKK₁.trans hK₁K₂).trans (isotopic_unknot_of_planar K₂ m (Real.cos h) hK₂x hK₂y)

end OneBridge

end Knot

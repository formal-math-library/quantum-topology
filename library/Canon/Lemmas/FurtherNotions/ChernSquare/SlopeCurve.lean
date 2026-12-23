/-
Circles of rational slope on the torus of two angles.
-/
import Canon.Lemmas.FurtherTheory.LensDegree.StraightDiagram
import Canon.Lemmas.FurtherTheory.TwoHandle.FramedUnknotCurves

/-!
# Circles of rational slope

For coprime `p` and `q > 0` the points with `p x + q y = π / 2` are a simple closed curve of the
torus of two angles `x`, `y`, with the constant velocity `-q + p i` and a connected complement.

## Main definitions

* `FurtherNotions.ChernSquare.slopeCurve p q`: the circle, as a family.

## Main results

* `FurtherNotions.ChernSquare.proj_mem_slopeCurve`: the points of the plane over it.
* `FurtherNotions.ChernSquare.isSmoothEmbedding_slopeCurve`: it is smoothly embedded.
* `FurtherNotions.ChernSquare.isPreconnected_compl_slopeCurve`: it does not separate the torus.
-/

open scoped Manifold ContDiff Real
open Set HeegaardFloer HeegaardFloer.AngleTorus

noncomputable section

namespace FurtherNotions.ChernSquare

open FloerAnalysis FloerAnalysis.FramedUnknot FloerAnalysis.LensDiagram

/-- The circle `p x + q y = π / 2` of the torus of two angles. -/
def slopeCurve (p q : ℕ) (_ : Fin 1) (u : Circle) : AngleTorus :=
  AngleTorus.mk (u ^ (-q : ℤ)) (Circle.exp (π / (2 * q)) * u ^ (p : ℤ))

variable {p q : ℕ}

/-- The circle has constant velocity. -/
theorem isStraight_slopeCurve (p q : ℕ) :
    IsStraight (slopeCurve p q 0) (-(q : ℂ) + p * Complex.I) :=
  ⟨⟨0, π / (2 * q)⟩, fun θ => Prod.ext
    ((exp_zpow _ θ).trans (congrArg Circle.exp (by simp [mul_comm])))
    ((congrArg (Circle.exp (π / (2 * q)) * ·) (exp_zpow _ θ)).trans
      ((Circle.exp_add _ _).symm.trans (congrArg Circle.exp (by simp [mul_comm]))))⟩

/-- The points of the circle. -/
theorem mem_range_slopeCurve (hq : 0 < q) (h : p.Coprime q) {x : AngleTorus} :
    x ∈ range (slopeCurve p q 0) ↔ x.1 ^ (p : ℤ) * x.2 ^ (q : ℤ) = Circle.exp (π / 2) := by
  have hq' : (q : ℝ) ≠ 0 := by positivity
  have he : Circle.exp (π / (2 * q)) ^ (q : ℤ) = Circle.exp (π / 2) := by
    rw [exp_zpow]
    congr 1
    push_cast
    field_simp
  constructor
  · rintro ⟨u, rfl⟩
    show (u ^ (-q : ℤ)) ^ (p : ℤ) * (Circle.exp (π / (2 * q)) * u ^ (p : ℤ)) ^ (q : ℤ) = _
    rw [mul_zpow, he, ← zpow_mul, ← zpow_mul, mul_left_comm, ← zpow_add]
    simp [mul_comm]
  · intro hx
    obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, a * p + b * q = 1 := Int.isCoprime_iff_gcd_eq_one.2 h
    set y : Circle := x.2 * (Circle.exp (π / (2 * q)))⁻¹ with hy
    have hxy : x.1 ^ (p : ℤ) * y ^ (q : ℤ) = 1 := by
      rw [hy, mul_zpow, inv_zpow, he, ← mul_assoc, hx, mul_inv_cancel]
    have h1 : ∀ k : ℤ, y ^ (k * q) = x.1 ^ (-(k * p)) := fun k => by
      rw [mul_comm, zpow_mul, eq_inv_of_mul_eq_one_right hxy, ← zpow_neg, ← zpow_mul]
      congr 1
      ring
    refine ⟨y ^ a * x.1 ^ (-b), Prod.ext ?_ ?_⟩
    · show (y ^ a * x.1 ^ (-b)) ^ (-q : ℤ) = x.1
      rw [mul_zpow, ← zpow_mul, ← zpow_mul, show a * -(q : ℤ) = -a * q by ring, h1, ← zpow_add,
        show -(-a * (p : ℤ)) + -b * -q = 1 by linarith, zpow_one]
    · show Circle.exp (π / (2 * q)) * (y ^ a * x.1 ^ (-b)) ^ (p : ℤ) = x.2
      rw [mul_zpow, ← zpow_mul, ← zpow_mul, neg_mul, ← h1, ← zpow_add, hab, zpow_one, hy,
        mul_left_comm, mul_inv_cancel, mul_one]

/-- The points of the plane over the circle. -/
theorem proj_mem_slopeCurve (hq : 0 < q) (h : p.Coprime q) {z : ℂ} :
    proj z ∈ range (slopeCurve p q 0) ↔ Circle.exp (p * z.re + q * z.im - π / 2) = 1 := by
  rw [mem_range_slopeCurve hq h, Circle.exp_sub, div_eq_one, Circle.exp_add]
  show Circle.exp z.re ^ (p : ℤ) * Circle.exp z.im ^ (q : ℤ) = _ ↔ _
  rw [exp_zpow, exp_zpow]
  rfl

/-- The circle is simple. -/
theorem injective_slopeCurve (h : p.Coprime q) : Function.Injective (slopeCurve p q 0) := by
  intro u v e
  obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, a * p + b * q = 1 := Int.isCoprime_iff_gcd_eq_one.2 h
  have h1 : u ^ (-q : ℤ) = v ^ (-q : ℤ) := congrArg Prod.fst e
  have h2 : u ^ (p : ℤ) = v ^ (p : ℤ) := mul_left_cancel (congrArg Prod.snd e)
  have key : ∀ w : Circle, w = (w ^ (p : ℤ)) ^ a * (w ^ (-q : ℤ)) ^ (-b) := fun w => by
    rw [← zpow_mul, ← zpow_mul, ← zpow_add, show (p : ℤ) * a + -q * -b = 1 by linarith, zpow_one]
  rw [key u, key v, h1, h2]

/-- The velocity is not zero. -/
theorem slope_ne_zero (hq : 0 < q) : -(q : ℂ) + p * Complex.I ≠ 0 := fun e => by
  have := congrArg Complex.re e
  simp at this
  omega

/-- The circle is smoothly embedded. -/
theorem isSmoothEmbedding_slopeCurve (hq : 0 < q) (h : p.Coprime q) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (slopeCurve p q 0) :=
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ AngleTorus := SmoothEmbedding.isManifold_real _
  SmoothEmbedding.isSmoothEmbedding_comp_circle (ι := id) contMDiff_id
    (fun x => by rw [mfderiv_id]; exact fun _ _ h => h) (fun _ => rfl) (injective_slopeCurve h)
    (isStraight_slopeCurve p q).contMDiff fun s hs => slope_ne_zero (p := p) hq
      (((isStraight_slopeCurve p q).velocity_eq s).symm.trans hs)

/-- Translates by whole turns. -/
theorem proj_add_turns (z : ℂ) (m n : ℤ) :
    proj (z + (m * (2 * π) : ℝ) + (n * (2 * π) : ℝ) * Complex.I) = proj z :=
  Prod.ext (Circle.exp_eq_exp.2 ⟨m, by simp⟩) (Circle.exp_eq_exp.2 ⟨n, by simp⟩)

/-- The circle does not separate the torus. -/
theorem isPreconnected_compl_slopeCurve (hq : 0 < q) (h : p.Coprime q) :
    IsPreconnected (range (slopeCurve p q 0))ᶜ := by
  have hπ := Real.pi_pos
  have hs : Convex ℝ {z : ℂ | p * z.re + q * z.im - π / 2 ∈ Ioo 0 (2 * π)} := by
    have hl : IsLinearMap ℝ fun z : ℂ => (p : ℝ) * z.re + q * z.im :=
      ⟨fun x y => by simp; ring, fun c x => by simp; ring⟩
    have e : {z : ℂ | p * z.re + q * z.im - π / 2 ∈ Ioo 0 (2 * π)} =
        (fun z : ℂ => (p : ℝ) * z.re + q * z.im) ⁻¹' Ioo (π / 2) (2 * π + π / 2) := by
      ext z
      exact and_congr sub_pos sub_lt_iff_lt_add
    exact e ▸ (convex_Ioo (π / 2) (2 * π + π / 2)).is_linear_preimage hl
  convert hs.isPreconnected.image _ continuous_proj.continuousOn using 1
  ext x
  obtain ⟨z, rfl⟩ := exists_proj_eq x
  rw [mem_compl_iff, proj_mem_slopeCurve hq h, mem_image]
  constructor
  · intro hz
    obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, a * p + b * q = 1 := Int.isCoprime_iff_gcd_eq_one.2 h
    set s : ℝ := p * z.re + q * z.im - π / 2 with hs
    set n : ℤ := turns s with hn
    refine ⟨z + ((-(n * a) : ℤ) * (2 * π) : ℝ) + ((-(n * b) : ℤ) * (2 * π) : ℝ) * Complex.I, ?_,
      proj_add_turns z _ _⟩
    have hab' : (a : ℝ) * p + b * q = 1 := by exact_mod_cast hab
    have e : p * (z + ((-(n * a) : ℤ) * (2 * π) : ℝ) +
        ((-(n * b) : ℤ) * (2 * π) : ℝ) * Complex.I).re + q * (z + ((-(n * a) : ℤ) * (2 * π) : ℝ) +
        ((-(n * b) : ℤ) * (2 * π) : ℝ) * Complex.I).im - π / 2 = s - n * (2 * π) := by
      simp [hs]
      linear_combination (-(n * (2 * π)) : ℝ) * hab'
    rw [mem_ofPred_eq, e]
    have h1 : (n : ℝ) ≤ s / (2 * π) := Int.floor_le _
    have h2 : s / (2 * π) < n + 1 := Int.lt_floor_add_one _
    rw [le_div_iff₀ (by positivity)] at h1
    rw [div_lt_iff₀ (by positivity)] at h2
    refine ⟨lt_of_le_of_ne (by linarith) fun e0 => hz (Circle.exp_eq_one.2 ⟨n, by linarith⟩),
      by linarith⟩
  · rintro ⟨w, ⟨h1, h2⟩, hw⟩
    rw [← proj_mem_slopeCurve hq h, ← hw, proj_mem_slopeCurve hq h, Circle.exp_eq_one]
    rintro ⟨n, hn⟩
    rw [hn] at h1 h2
    have h3 : (0 : ℝ) < n := by
      by_contra h0
      nlinarith
    have h4 : (n : ℝ) < 1 := by nlinarith
    have h5 : 0 < n := by exact_mod_cast h3
    have h6 : n < 1 := by exact_mod_cast h4
    omega

end FurtherNotions.ChernSquare

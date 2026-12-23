/-
Complex coordinates on the product of two spheres.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Complex coordinates on `S² × S²`

The unit sphere of `ℝ³` is the complex projective line, and `S² × S²` less the two spheres
`{north} × S²` (of square `0`) and the antidiagonal (of square `-2`) is `ℂ²`.  This file has the
chart of this complement and the two charts along the spheres.

## Main definitions

* `Lasagna.SphereSquare.spherePoint`: the point of the sphere with given homogeneous coordinates.
* `Lasagna.SphereSquare.plainChart`: the chart `ℂ² → S² × S²` of the complement.
* `Lasagna.SphereSquare.fibreEndChart`, `Lasagna.SphereSquare.sectionEndChart`: the charts along
  the two spheres.
* `Lasagna.SphereSquare.complexCoords`: `ℝ⁴` as `ℂ²`, and `Lasagna.SphereSquare.unitPoint`: the
  radial projection to the 3-sphere.

## Main results

* `Lasagna.SphereSquare.range_plainChart`: the image of the chart is the complement.
* `Lasagna.SphereSquare.plainChart_eq_fibreEndChart`,
  `Lasagna.SphereSquare.plainChart_eq_sectionEndChart`: the changes of coordinates.
-/

open scoped Manifold ContDiff ComplexConjugate
open Metric Set

noncomputable section

namespace Lasagna.SphereSquare

/-- The vector `(2 z₀ z̄₁, |z₀|² - |z₁|²)` of `ℝ³`, whose length is `|z₀|² + |z₁|²`. -/
def projectiveVec (z : ℂ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * (z.1 * conj z.2).re, 2 * (z.1 * conj z.2).im, Complex.normSq z.1 - Complex.normSq z.2]

/-- The length of `projectiveVec z` is `|z₀|² + |z₁|²`. -/
theorem norm_projectiveVec (z : ℂ × ℂ) :
    ‖projectiveVec z‖ = Complex.normSq z.1 + Complex.normSq z.2 := by
  have h : 0 ≤ Complex.normSq z.1 + Complex.normSq z.2 :=
    add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_iff_eq_sq (by positivity) h, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  simp [projectiveVec, Complex.normSq_apply]
  ring

/-- A nonzero pair has a nonzero vector. -/
theorem projectiveVec_ne_zero {z : ℂ × ℂ} (hz : z ≠ 0) : projectiveVec z ≠ 0 := by
  intro h
  have h' := norm_projectiveVec z
  rw [h, norm_zero] at h'
  have h0 := Complex.normSq_nonneg z.1
  have h1 := Complex.normSq_nonneg z.2
  exact hz (Prod.ext (Complex.normSq_eq_zero.1 (by linarith))
    (Complex.normSq_eq_zero.1 (by linarith)))

/-- The north pole `(0, 0, 1)` of the sphere. -/
def northPole : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨EuclideanSpace.single (2 : Fin 3) 1, by simp⟩

/-- The point of the sphere with homogeneous coordinates `(z₀ : z₁)`, the north pole for `0`. -/
def spherePoint (z : ℂ × ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  if h : z = 0 then northPole else
    ⟨‖projectiveVec z‖⁻¹ • projectiveVec z, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (projectiveVec_ne_zero h))]⟩

/-- The vector of `spherePoint z` for a nonzero pair. -/
theorem coe_spherePoint {z : ℂ × ℂ} (hz : z ≠ 0) :
    (spherePoint z : EuclideanSpace ℝ (Fin 3)) =
      (Complex.normSq z.1 + Complex.normSq z.2)⁻¹ • projectiveVec z := by
  simp [spherePoint, hz, norm_projectiveVec]

/-- Proportional pairs give one point. -/
theorem spherePoint_mul {c : ℂ} (hc : c ≠ 0) (z : ℂ × ℂ) :
    spherePoint (c * z.1, c * z.2) = spherePoint z := by
  by_cases hz : z = 0
  · subst hz
    simp [← Prod.mk_zero_zero]
  have hcz : (c * z.1, c * z.2) ≠ (0 : ℂ × ℂ) := fun h => hz (Prod.ext
    ((mul_eq_zero.1 (Prod.ext_iff.1 h).1).resolve_left hc)
    ((mul_eq_zero.1 (Prod.ext_iff.1 h).2).resolve_left hc))
  have hn : Complex.normSq c ≠ 0 := fun h => hc (Complex.normSq_eq_zero.1 h)
  have hv : projectiveVec (c * z.1, c * z.2) = Complex.normSq c • projectiveVec z := by
    ext i
    fin_cases i <;> simp [projectiveVec, Complex.normSq_apply] <;> ring
  refine Subtype.ext ?_
  rw [coe_spherePoint hcz, coe_spherePoint hz, hv, map_mul, map_mul, ← mul_add, smul_smul,
    mul_inv_rev, mul_assoc, inv_mul_cancel₀ hn, mul_one]

/-- The point `(x : 1)` is not the north pole and determines `x`. -/
theorem spherePoint_one_injective : Function.Injective fun x : ℂ => spherePoint (x, 1) := by
  intro x y h
  have hx : (x, (1 : ℂ)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  have hy : (y, (1 : ℂ)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  have e := congrArg Subtype.val h
  simp only [coe_spherePoint hx, coe_spherePoint hy] at e
  have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e
  have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) e
  have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e
  simp [projectiveVec] at e0 e1 e2
  have hx0 := Complex.normSq_nonneg x
  have hy0 := Complex.normSq_nonneg y
  have hxp : Complex.normSq x + 1 ≠ 0 := by positivity
  have hyp : Complex.normSq y + 1 ≠ 0 := by positivity
  field_simp at e2
  have hs : Complex.normSq x = Complex.normSq y := by linarith
  rw [hs] at e0 e1
  exact Complex.ext (mul_left_cancel₀ (inv_ne_zero hyp) (by linarith))
    (mul_left_cancel₀ (inv_ne_zero hyp) (by linarith))

/-- Every point of the sphere other than the north pole is some `(x : 1)`. -/
theorem exists_spherePoint_one_eq {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hp : p ≠ northPole) : ∃ x : ℂ, spherePoint (x, 1) = p := by
  have hn : ∑ i, (p : EuclideanSpace ℝ (Fin 3)) i ^ 2 = 1 := by
    have h := norm_eq_of_mem_sphere p
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
    simpa [sq_abs] using h
  rw [Fin.sum_univ_three] at hn
  have h2 : (p : EuclideanSpace ℝ (Fin 3)) 2 < 1 := by
    rcases lt_or_eq_of_le (show (p : EuclideanSpace ℝ (Fin 3)) 2 ≤ 1 by
      nlinarith [sq_nonneg ((p : EuclideanSpace ℝ (Fin 3)) 0),
        sq_nonneg ((p : EuclideanSpace ℝ (Fin 3)) 1)]) with h | h
    · exact h
    · refine absurd (Subtype.ext ?_) hp
      rw [h] at hn
      ext i
      fin_cases i <;> simp [northPole] <;> nlinarith [sq_nonneg ((p : EuclideanSpace ℝ (Fin 3)) 0),
        sq_nonneg ((p : EuclideanSpace ℝ (Fin 3)) 1)]
  set a := (p : EuclideanSpace ℝ (Fin 3)) 0
  set b := (p : EuclideanSpace ℝ (Fin 3)) 1
  set c := (p : EuclideanSpace ℝ (Fin 3)) 2
  have hc : 1 - c ≠ 0 := by linarith
  refine ⟨⟨a / (1 - c), b / (1 - c)⟩, Subtype.ext ?_⟩
  rw [coe_spherePoint fun h => one_ne_zero (congrArg Prod.snd h)]
  have hs : Complex.normSq ⟨a / (1 - c), b / (1 - c)⟩ = (1 + c) / (1 - c) := by
    rw [Complex.normSq_apply]
    field_simp
    nlinarith
  have ht : ((1 + c) / (1 - c) + 1)⁻¹ = (1 - c) / 2 := by
    rw [div_add_one hc, inv_div]
    ring
  ext i
  fin_cases i <;> simp [projectiveVec, hs, ht] <;> field_simp <;> ring

/-- No `(x : 1)` is the north pole. -/
theorem spherePoint_one_ne_northPole (x : ℂ) : spherePoint (x, 1) ≠ northPole := by
  intro h
  have e := congrArg (fun v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
    (v : EuclideanSpace ℝ (Fin 3)) 2) h
  simp [coe_spherePoint (show (x, (1 : ℂ)) ≠ 0 from fun h => one_ne_zero (congrArg Prod.snd h)),
    projectiveVec, northPole] at e
  have := Complex.normSq_nonneg x
  field_simp at e
  linarith

/-- The pair `(1, 0)` gives the north pole. -/
theorem spherePoint_one_zero : spherePoint (1, 0) = northPole := by
  refine Subtype.ext ?_
  rw [coe_spherePoint fun h => one_ne_zero (congrArg Prod.fst h)]
  ext i
  fin_cases i <;> simp [projectiveVec, northPole]

/-- A pair with second entry not zero gives a point `(x : 1)`. -/
theorem spherePoint_eq_one {z : ℂ × ℂ} (h : z.2 ≠ 0) :
    spherePoint z = spherePoint (z.1 / z.2, 1) := by
  rw [← spherePoint_mul h (z.1 / z.2, 1)]
  simp [mul_div_cancel₀ _ h]

/-- Nonzero pairs with the same point are proportional. -/
theorem cross_eq_of_spherePoint_eq {a b : ℂ × ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : spherePoint a = spherePoint b) : a.1 * b.2 = b.1 * a.2 := by
  have north : ∀ z : ℂ × ℂ, z ≠ 0 → (spherePoint z = northPole ↔ z.2 = 0) := by
    intro z hz
    refine ⟨fun h' => by_contra fun h2 =>
      spherePoint_one_ne_northPole _ ((spherePoint_eq_one h2).symm.trans h'), fun h2 => ?_⟩
    have h1 : z.1 ≠ 0 := fun h1 => hz (Prod.ext h1 h2)
    rw [← spherePoint_one_zero, ← spherePoint_mul h1 (1, 0)]
    congr 1
    exact Prod.ext (mul_one _).symm (h2.trans (mul_zero _).symm)
  by_cases ha2 : a.2 = 0
  · have hb2 : b.2 = 0 := (north b hb).1 (h.symm.trans ((north a ha).2 ha2))
    rw [ha2, hb2, mul_zero, mul_zero]
  · have hb2 : b.2 ≠ 0 := fun h2 => ha2 ((north a ha).1 (h.trans ((north b hb).2 h2)))
    rw [spherePoint_eq_one ha2, spherePoint_eq_one hb2] at h
    have e : a.1 / a.2 = b.1 / b.2 := spherePoint_one_injective h
    rwa [div_eq_div_iff ha2 hb2] at e

/-- The antipode of `(z₀ : z₁)` is `(-z̄₁ : z̄₀)`. -/
theorem spherePoint_neg {z : ℂ × ℂ} (hz : z ≠ 0) :
    spherePoint (-conj z.2, conj z.1) = -spherePoint z := by
  have hz' : (-conj z.2, conj z.1) ≠ (0 : ℂ × ℂ) := fun h => hz (Prod.ext
    (by simpa using (Prod.ext_iff.1 h).2) (by simpa using (Prod.ext_iff.1 h).1))
  refine Subtype.ext ?_
  rw [coe_neg_sphere, coe_spherePoint hz', coe_spherePoint hz, Complex.normSq_neg,
    Complex.normSq_conj, Complex.normSq_conj, add_comm, ← smul_neg]
  congr 1
  ext i
  fin_cases i <;> simp [projectiveVec] <;> ring

/-- Homogeneous coordinates vary smoothly. -/
theorem contMDiffAt_spherePoint {z : ℂ × ℂ} (hz : z ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡 2) ∞ spherePoint z := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hU : IsOpen {w : ℂ × ℂ | w ≠ 0} := isOpen_ne
  have hf : ContDiffOn ℝ ∞ (fun w : ℂ × ℂ =>
      (Complex.normSq w.1 + Complex.normSq w.2)⁻¹ • projectiveVec w) {w | w ≠ 0} := by
    have hre : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
    have him : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
    have hns : ContDiff ℝ ∞ fun w : ℂ × ℂ => Complex.normSq w.1 + Complex.normSq w.2 := by
      simp only [Complex.normSq_apply]
      fun_prop
    refine (hns.contDiffOn.inv fun w hw => ?_).smul ?_
    · rw [← norm_projectiveVec]
      exact norm_ne_zero_iff.2 (projectiveVec_ne_zero hw)
    · refine ContDiff.contDiffOn ((contDiff_euclidean).2 fun i => ?_)
      fin_cases i <;> simp [projectiveVec, Complex.normSq_apply] <;> fun_prop
  have hg : ContMDiff 𝓘(ℝ, ℂ × ℂ) (𝓡 2) ∞
      (fun w : (⟨_, hU⟩ : TopologicalSpace.Opens (ℂ × ℂ)) => spherePoint w) := by
    refine ContMDiff.codRestrict_sphere (f := fun w : (⟨_, hU⟩ : TopologicalSpace.Opens (ℂ × ℂ)) =>
      (spherePoint (w : ℂ × ℂ) : EuclideanSpace ℝ (Fin 3))) ?_ fun w => (spherePoint _).2
    intro w
    rw [show (fun w : (⟨_, hU⟩ : TopologicalSpace.Opens (ℂ × ℂ)) =>
      (spherePoint (w : ℂ × ℂ) : EuclideanSpace ℝ (Fin 3))) =
      fun w : (⟨_, hU⟩ : TopologicalSpace.Opens (ℂ × ℂ)) =>
        (Complex.normSq (w : ℂ × ℂ).1 + Complex.normSq (w : ℂ × ℂ).2)⁻¹ •
          projectiveVec (w : ℂ × ℂ) from funext fun w => coe_spherePoint w.2]
    exact (contMDiffAt_subtype_iff (f := fun v : ℂ × ℂ =>
      (Complex.normSq v.1 + Complex.normSq v.2)⁻¹ • projectiveVec v)).2
      ((hf.contDiffAt (hU.mem_nhds w.2)).contMDiffAt)
  exact contMDiffAt_subtype_iff.1 (hg ⟨z, hz⟩)

/-- The chart `(x, y) ↦ ((x : 1), (y + x : 1 - x̄ y))` of the complement of
`{north} × S²` and of the antidiagonal. -/
def plainChart (z : ℂ × ℂ) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  (spherePoint (z.1, 1), spherePoint (z.2 + z.1, 1 - conj z.1 * z.2))

/-- The chart `(ξ, w) ↦ ((1 : ξ), (1 : w))` along `{north} × S²`, the sphere being `ξ = 0`. -/
def fibreEndChart (z : ℂ × ℂ) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  (spherePoint (1, z.1), spherePoint (1, z.2))

/-- The chart `(x, v) ↦ ((x : 1), (1 + x v : v - x̄))` along the antidiagonal, which is `v = 0`. -/
def sectionEndChart (z : ℂ × ℂ) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  (spherePoint (z.1, 1), spherePoint (1 + z.1 * z.2, z.2 - conj z.1))

/-- The second pair of the plain chart does not vanish. -/
theorem plainChart_snd_ne_zero (x y : ℂ) : (y + x, 1 - conj x * y) ≠ (0 : ℂ × ℂ) := by
  intro h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
  rw [eq_neg_of_add_eq_zero_left h1, mul_neg, sub_neg_eq_add,
    ← Complex.normSq_eq_conj_mul_self] at h2
  have h3 := congrArg Complex.re h2
  simp at h3
  linarith [Complex.normSq_nonneg x]

/-- The second pair of the chart along the antidiagonal does not vanish. -/
theorem sectionEndChart_snd_ne_zero (x v : ℂ) : (1 + x * v, v - conj x) ≠ (0 : ℂ × ℂ) := by
  intro h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
  rw [sub_eq_zero.1 h2, Complex.mul_conj] at h1
  have h3 := congrArg Complex.re h1
  simp at h3
  linarith [Complex.normSq_nonneg x]

/-- The chart of the complement is injective. -/
theorem plainChart_injective : Function.Injective plainChart := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  obtain rfl : x = x' := spherePoint_one_injective h1
  refine Prod.ext rfl ?_
  simp only [plainChart] at h2
  have key : (y + x) * (1 - conj x * y') = (y' + x) * (1 - conj x * y) := by
    refine cross_eq_of_spherePoint_eq (plainChart_snd_ne_zero x y) (plainChart_snd_ne_zero x y') h2
  have hne : (1 : ℂ) + conj x * x ≠ 0 := fun h => by
    rw [← Complex.normSq_eq_conj_mul_self] at h
    have h3 := congrArg Complex.re h
    simp at h3
    linarith [Complex.normSq_nonneg x]
  exact mul_left_cancel₀ hne (by linear_combination key)

/-- The sphere `{north} × S²`, of square `0`. -/
def fibreEnd :
    Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  {p | p.1 = northPole}

/-- The antidiagonal, of square `-2`. -/
def sectionEnd :
    Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  {p | p.2 = -p.1}

/-- The antipode of `(x : 1)` is `(-1 : x̄)`. -/
theorem spherePoint_neg_one_conj (x : ℂ) : spherePoint (-1, conj x) = -spherePoint (x, 1) := by
  simpa using spherePoint_neg (show (x, (1 : ℂ)) ≠ 0 from fun h => one_ne_zero
    (congrArg Prod.snd h))

/-- The image of the plain chart is the complement of the two spheres. -/
theorem range_plainChart : range plainChart = (fibreEnd ∪ sectionEnd)ᶜ := by
  ext p
  constructor
  · rintro ⟨⟨x, y⟩, rfl⟩ (h | h)
    · exact spherePoint_one_ne_northPole x h
    · have e := cross_eq_of_spherePoint_eq (plainChart_snd_ne_zero x y)
        (show ((-1 : ℂ), conj x) ≠ 0 from fun h => by simpa using congrArg Prod.fst h)
        (h.trans (spherePoint_neg_one_conj x).symm)
      have h0 : (Complex.normSq x : ℂ) + 1 = 0 := by
        rw [Complex.normSq_eq_conj_mul_self]
        linear_combination e
      have := congrArg Complex.re h0
      simp at this
      linarith [Complex.normSq_nonneg x]
  · intro hp
    simp only [mem_compl_iff, mem_union, not_or] at hp
    obtain ⟨x, hx⟩ := exists_spherePoint_one_eq hp.1
    by_cases hq : p.2 = northPole
    · have hx0 : x ≠ 0 := fun h => hp.2 (show p.2 = -p.1 by
        rw [hq, ← hx, h, ← spherePoint_neg_one_conj, map_zero, ← spherePoint_one_zero]
        simpa using (spherePoint_mul (c := (-1 : ℂ)) (by simp) (1, 0)).symm)
      refine ⟨(x, (conj x)⁻¹), Prod.ext hx ?_⟩
      rw [hq, ← spherePoint_one_zero]
      have hc : conj x ≠ 0 := by simpa using hx0
      have h1 : (conj x)⁻¹ + x ≠ 0 := fun h => plainChart_snd_ne_zero x (conj x)⁻¹ (Prod.ext h
        (by simp [mul_inv_cancel₀ hc]))
      show spherePoint ((conj x)⁻¹ + x, 1 - conj x * (conj x)⁻¹) = spherePoint (1, 0)
      rw [← spherePoint_mul h1 (1, 0), mul_inv_cancel₀ hc]
      simp
    · obtain ⟨a, ha⟩ := exists_spherePoint_one_eq hq
      have hd : 1 + a * conj x ≠ 0 := fun h => hp.2 (show p.2 = -p.1 by
        rw [← ha, ← hx, ← spherePoint_neg_one_conj,
          spherePoint_eq_one (z := ((-1 : ℂ), conj x)) (fun h' : conj x = 0 => by simp [h'] at h)]
        congr 1
        refine Prod.ext ?_ rfl
        have hcx : conj x ≠ 0 := fun h' => by simp [h'] at h
        field_simp
        linear_combination h)
      refine ⟨(x, (a - x) / (1 + a * conj x)), Prod.ext hx ?_⟩
      have hk : (1 + conj x * x) / (1 + a * conj x) ≠ 0 := div_ne_zero (fun h => by
        rw [← Complex.normSq_eq_conj_mul_self] at h
        have := congrArg Complex.re h
        simp at this
        linarith [Complex.normSq_nonneg x]) hd
      show spherePoint _ = p.2
      rw [← ha, ← spherePoint_mul hk (a, 1)]
      congr 1
      have hd' : 1 + conj x * a ≠ 0 := by rwa [mul_comm]
      refine Prod.ext ?_ ?_ <;> simp only <;> field_simp <;> ring

/-- The height of the point `(ξ, w)` of the chart along `{north} × S²` in the plain chart. -/
def endHeight (ξ w : ℂ) : ℂ :=
  (ξ - w) * conj ξ / (ξ * (w * conj ξ + 1))

/-- The change from the plain chart to the chart along `{north} × S²`. -/
theorem plainChart_eq_fibreEndChart {ξ w : ℂ} (hξ : ξ ≠ 0) (hw : w * conj ξ + 1 ≠ 0) :
    plainChart (ξ⁻¹, endHeight ξ w) = fibreEndChart (ξ, w) := by
  have hc : conj ξ ≠ 0 := by simpa using hξ
  have h1 : ξ * conj ξ + 1 ≠ 0 := fun h => by
    rw [Complex.mul_conj] at h
    have := congrArg Complex.re h
    simp at this
    linarith [Complex.normSq_nonneg ξ]
  refine Prod.ext ?_ ?_
  · show spherePoint (ξ⁻¹, 1) = spherePoint (1, ξ)
    rw [← spherePoint_mul hξ (ξ⁻¹, 1), mul_inv_cancel₀ hξ, mul_one]
  · have hk : (ξ * conj ξ + 1) / (ξ * (w * conj ξ + 1)) ≠ 0 :=
      div_ne_zero h1 (mul_ne_zero hξ hw)
    show spherePoint (endHeight ξ w + ξ⁻¹, 1 - conj ξ⁻¹ * endHeight ξ w) = spherePoint (1, w)
    rw [← spherePoint_mul hk (1, w), endHeight, map_inv₀]
    congr 1
    obtain ⟨D, hD⟩ : ∃ D, w * conj ξ + 1 = D := ⟨_, rfl⟩
    rw [hD] at hw ⊢
    refine Prod.ext ?_ ?_ <;> simp only <;> field_simp <;> subst hD <;> ring

/-- The change from the plain chart to the chart along the antidiagonal. -/
theorem plainChart_eq_sectionEndChart {x v : ℂ} (hv : v ≠ 0) :
    plainChart (x, v⁻¹) = sectionEndChart (x, v) := by
  refine Prod.ext rfl ?_
  show spherePoint (v⁻¹ + x, 1 - conj x * v⁻¹) = spherePoint (1 + x * v, v - conj x)
  rw [← spherePoint_mul (inv_ne_zero hv) (1 + x * v, v - conj x)]
  congr 1
  refine Prod.ext ?_ ?_ <;> simp only <;> field_simp

/-- The plain chart is smooth. -/
theorem contMDiff_plainChart :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) ((𝓡 2).prod (𝓡 2)) ∞ plainChart := by
  have hc : ContDiff ℝ ∞ (conj : ℂ → ℂ) := Complex.conjCLE.contDiff
  intro z
  refine ContMDiffAt.prodMk ?_ ?_
  · refine ContMDiffAt.comp (f := fun w : ℂ × ℂ => (w.1, (1 : ℂ))) z
      (contMDiffAt_spherePoint fun h => one_ne_zero (congrArg Prod.snd h)) ?_
    exact (ContDiff.contMDiff (by fun_prop)).contMDiffAt
  · refine ContMDiffAt.comp (f := fun w : ℂ × ℂ => (w.2 + w.1, 1 - conj w.1 * w.2)) z
      (contMDiffAt_spherePoint (plainChart_snd_ne_zero z.1 z.2)) ?_
    exact (ContDiff.contMDiff (by fun_prop)).contMDiffAt

/-- The chart along `{north} × S²` is smooth. -/
theorem contMDiff_fibreEndChart :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) ((𝓡 2).prod (𝓡 2)) ∞ fibreEndChart := by
  intro z
  refine ContMDiffAt.prodMk ?_ ?_
  · refine ContMDiffAt.comp (f := fun w : ℂ × ℂ => ((1 : ℂ), w.1)) z
      (contMDiffAt_spherePoint fun h => one_ne_zero (congrArg Prod.fst h)) ?_
    exact (ContDiff.contMDiff (by fun_prop)).contMDiffAt
  · refine ContMDiffAt.comp (f := fun w : ℂ × ℂ => ((1 : ℂ), w.2)) z
      (contMDiffAt_spherePoint fun h => one_ne_zero (congrArg Prod.fst h)) ?_
    exact (ContDiff.contMDiff (by fun_prop)).contMDiffAt

/-- The chart along the antidiagonal is smooth. -/
theorem contMDiff_sectionEndChart :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) ((𝓡 2).prod (𝓡 2)) ∞ sectionEndChart := by
  have hc : ContDiff ℝ ∞ (conj : ℂ → ℂ) := Complex.conjCLE.contDiff
  intro z
  refine ContMDiffAt.prodMk ?_ ?_
  · refine ContMDiffAt.comp (f := fun w : ℂ × ℂ => (w.1, (1 : ℂ))) z
      (contMDiffAt_spherePoint fun h => one_ne_zero (congrArg Prod.snd h)) ?_
    exact (ContDiff.contMDiff (by fun_prop)).contMDiffAt
  · refine ContMDiffAt.comp (f := fun w : ℂ × ℂ => (1 + w.1 * w.2, w.2 - conj w.1)) z
      (contMDiffAt_spherePoint (sectionEndChart_snd_ne_zero z.1 z.2)) ?_
    exact (ContDiff.contMDiff (by fun_prop)).contMDiffAt

/-- `ℝ⁴` as `ℂ²`, by `(p₀ + i p₁, p₂ + i p₃)`. -/
def complexCoords : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] ℂ × ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (⟨p 0, p 1⟩, ⟨p 2, p 3⟩)
      invFun := fun z => !₂[z.1.re, z.1.im, z.2.re, z.2.im]
      map_add' := fun p q => by simp [Prod.ext_iff, Complex.ext_iff]
      map_smul' := fun c p => by simp [Prod.ext_iff, Complex.ext_iff]
      left_inv := fun p => by ext i; fin_cases i <;> simp
      right_inv := fun z => by simp }

/-- The point of the 3-sphere on the ray through a pair, a fixed pole for the pair `0`. -/
def unitPoint (z : ℂ × ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  if h : z = 0 then ⟨EuclideanSpace.single (0 : Fin 4) 1, by simp⟩ else
    ⟨‖complexCoords.symm z‖⁻¹ • complexCoords.symm z, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]
      exact norm_ne_zero_iff.2 fun h' => h (complexCoords.symm.map_eq_zero_iff.1 h')⟩

end Lasagna.SphereSquare

end

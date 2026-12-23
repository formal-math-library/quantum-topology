/-
The Heegaard torus of a lens space with a collar over the plane.
-/
import Canon.Lemmas.FurtherTheory.LensDegree.Coordinates
import Canon.Lemmas.FurtherTheory.LensDegree.PlaneCollar
import Canon.Lemmas.HeegaardFloer.LensTorus
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.Manifold3.LensSpace.Oriented
import Canon.Lemmas.Manifold3.LensSpace.ProjectionSplitting

/-!
# The Heegaard torus of a lens space

Let `f` be a projection of the sphere onto the lens space `L(p, q)`, and `q s ≡ 1` modulo `p`.  The
torus where both complex coordinates of the sphere have the same norm has the coordinates
`(z, w) = (exp (i (x + s y / p)), exp (i y / p)) / √2` over the lens space: the angles `x` and `y`
are those of a torus, on which the circle `y = 0` bounds where `z` is small.

## Main definitions

* `FloerAnalysis.LensDiagram.lensMap f p s`: the map of space in these coordinates.

## Main results

* `FloerAnalysis.LensDiagram.isPlaneCollar_lensMap`: it is a collar over the plane.
-/

open scoped Manifold ContDiff
open Set Function Metric HeegaardFloer Manifold3

noncomputable section

namespace FloerAnalysis.LensDiagram

attribute [local instance] finrank_real_complexPlane_eq_three_add_one

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The first complex coordinate of a point with two angles and a latitude. -/
theorem coordSphere_symm_anglePoint_zero (A B t : ℝ) :
    (coordSphere.symm (anglePoint A B t) : EuclideanSpace ℂ (Fin 2)) 0 =
      (Real.cos (cliffordAngle t) : ℝ) * (Circle.exp A : ℂ) := by
  refine Complex.ext ?_ ?_
  · rw [Complex.re_ofReal_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    rfl
  · rw [Complex.im_ofReal_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    rfl

/-- The second complex coordinate of a point with two angles and a latitude. -/
theorem coordSphere_symm_anglePoint_one (A B t : ℝ) :
    (coordSphere.symm (anglePoint A B t) : EuclideanSpace ℂ (Fin 2)) 1 =
      (Real.sin (cliffordAngle t) : ℝ) * (Circle.exp B : ℂ) := by
  refine Complex.ext ?_ ?_
  · rw [Complex.re_ofReal_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    rfl
  · rw [Complex.im_ofReal_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    rfl

/-- The points of latitude zero are those of the Clifford torus. -/
theorem coordSphere_symm_anglePoint (A B : ℝ) : coordSphere.symm (anglePoint A B 0) =
    LensTorus.sphereTorusPoint (Circle.exp A) (Circle.exp B) := by
  refine ComplexSphere.ext ?_ ?_
  · rw [coordSphere_symm_anglePoint_zero, cliffordAngle_zero, Real.cos_pi_div_four,
      sqrt_two_div_two]
    simp [LensTorus.sphereTorusPoint, div_eq_inv_mul]
  · rw [coordSphere_symm_anglePoint_one, cliffordAngle_zero, Real.sin_pi_div_four,
      sqrt_two_div_two]
    simp [LensTorus.sphereTorusPoint, div_eq_inv_mul]

variable {M : Type*}

/-- The side of the Heegaard torus where the first coordinate is small. -/
def lowerBody (f : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M) : Set M :=
  f '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖}

/-- The side of the Heegaard torus where the second coordinate is small. -/
def upperBody (f : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M) : Set M :=
  f '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖}

/-- The map of space over the lens space in the coordinates `x`, `y` of its Heegaard torus. -/
def lensMap (f : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M) (p : ℕ) (s : ℤ) (v : E3) : M :=
  f (coordSphere.symm (angleMap (s / p) (1 / p) v))

variable [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {p : ℕ} {q s : ℤ} {f : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M}

/-- The points of the lower side. -/
theorem mem_lowerBody_iff (h : IsLensSpaceProjection (𝓡 3) p q f)
    (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) : f x ∈ lowerBody f ↔
      ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ := by
  refine ⟨?_, fun hx => ⟨x, hx, rfl⟩⟩
  rintro ⟨y, hy, hyx⟩
  obtain ⟨h0, h1⟩ := ComplexSphere.norm_eq_of_cyclic h.eq_iff_exists_zpow hyx
  rw [h0, h1]
  exact hy

/-- The points of the upper side. -/
theorem mem_upperBody_iff (h : IsLensSpaceProjection (𝓡 3) p q f)
    (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) : f x ∈ upperBody f ↔
      ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ :=
  ComplexSphere.mem_image_setOf_norm_le_iff h.eq_iff_exists_zpow x

/-- The fibres of the map of space. -/
theorem lensMap_eq_iff (h : IsLensSpaceProjection (𝓡 3) p q f) (hp : 0 < p)
    (hs : q * s ≡ 1 [ZMOD p]) (v w : ℂ × ℝ) :
    lensMap f p s (space v) = lensMap f p s (space w) ↔
      AngleTorus.proj v.1 = AngleTorus.proj w.1 ∧ v.2 = w.2 := by
  have hp' : (p : ℝ) ≠ 0 := by positivity
  obtain ⟨c, hc⟩ := (Int.modEq_iff_dvd.1 hs)
  have hc' : (q * s : ℝ) = 1 - p * c := by exact_mod_cast show q * s = 1 - p * c by linarith
  -- a coordinate in polar form
  have hstep : ∀ (j : ℤ) (r x x' : ℝ), r ≠ 0 →
      ((r : ℂ) * (Circle.exp x' : ℂ) =
        ((Circle.exp (2 * Real.pi / p) ^ j : Circle) : ℂ) * ((r : ℂ) * (Circle.exp x : ℂ)) ↔
        ∃ m : ℤ, x' = x + j * (2 * Real.pi / p) + m * (2 * Real.pi)) := fun j r x x' hr => by
    rw [mul_left_comm, mul_right_inj' (Complex.ofReal_ne_zero.2 hr), ← Circle.coe_mul,
      ← Circle.exp_zsmul, ← Circle.exp_add, Circle.coe_inj, Circle.exp_eq_exp, zsmul_eq_mul,
      add_comm x]
  have hcos := fun t => (cos_cliffordAngle_pos t).ne'
  have hsin := fun t => (sin_cliffordAngle_pos t).ne'
  rw [lensMap, lensMap, h.eq_iff_exists_zpow]
  simp only [angleMap, coordSphere_symm_anglePoint_zero, coordSphere_symm_anglePoint_one,
    space_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · rintro ⟨k, h0, h1⟩
    have ht : v.2 = w.2 := by
      have hn := congrArg norm h0
      simp only [norm_mul, Circle.norm_coe, mul_one, one_mul,
        Complex.norm_of_nonneg (cos_cliffordAngle_pos _).le] at hn
      have hang := Real.injOn_cos
        ⟨(cliffordAngle_pos _).le, by linarith [cliffordAngle_lt w.2, Real.pi_pos]⟩
        ⟨(cliffordAngle_pos _).le, by linarith [cliffordAngle_lt v.2, Real.pi_pos]⟩ hn
      rw [cliffordAngle, cliffordAngle] at hang
      exact Real.arctan_injective (by linarith)
    rw [ht] at h0 h1
    obtain ⟨m, hm⟩ := (hstep _ _ _ _ (hcos _)).1 h0
    obtain ⟨n, hn⟩ := (hstep _ _ _ _ (hsin _)).1 h1
    push_cast at hm hn
    field_simp at hm hn
    refine ⟨Prod.ext (Circle.exp_eq_exp.2 ⟨-(k * c - s * n + m), mul_left_cancel₀ hp' ?_⟩)
      (Circle.exp_eq_exp.2 ⟨-(q * k + n * p), ?_⟩), ht⟩
    · push_cast
      linear_combination -hm + s * hn + 2 * k * Real.pi * hc'
    · push_cast
      linear_combination -hn
  · rintro ⟨h0, h1⟩
    obtain ⟨a, ha⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h0)
    obtain ⟨b, hb⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h0)
    rw [h1]
    refine ⟨-s * b, (hstep _ _ _ _ (hcos _)).2 ⟨-a, ?_⟩, (hstep _ _ _ _ (hsin _)).2 ⟨-c * b, ?_⟩⟩
    · push_cast
      field_simp
      linear_combination -p * ha - s * hb
    · push_cast
      field_simp
      linear_combination -hb + 2 * b * Real.pi * hc'

/-- **The Heegaard torus of a lens space** has a collar over the plane. -/
theorem isPlaneCollar_lensMap [T2Space M] (h : IsLensSpaceProjection (𝓡 3) p q f) (hp : 0 < p)
    (hs : q * s ≡ 1 [ZMOD p]) {o : Manifold.Orientation (𝓡 3) M}
    (ho : (Manifold.sphereOrientation 3).Preserves o (f ∘ coordSphere.symm)) :
    IsPlaneCollar o (lowerBody f) (upperBody f) (lensMap f p s) where
  splitting := (h.isHeegaardSplitting hp).symm
  contMDiff := h.1.contMDiff.comp (coordSphere.symm.contMDiff.comp (contMDiff_angleMap _ _))
  preserves := fun v => Manifold.Orientation.PreservesAt.comp (g := f ∘ coordSphere.symm)
    (f := angleMap (s / p) (1 / p)) (ho _)
    (preserves_angleMap _ (one_div_pos.2 (Nat.cast_pos.2 hp)) v)
    ((h.1.contMDiff.comp coordSphere.symm.contMDiff).mdifferentiable (by simp) _)
    ((contMDiff_angleMap _ _).mdifferentiable (by simp) _)
  eq_iff := lensMap_eq_iff h hp hs
  mem_lower v := by
    rw [lensMap, mem_lowerBody_iff h, angleMap, coordSphere_symm_anglePoint_zero,
      coordSphere_symm_anglePoint_one, norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe,
      mul_one, mul_one, Complex.norm_of_nonneg (cos_cliffordAngle_pos _).le,
      Complex.norm_of_nonneg (sin_cliffordAngle_pos _).le, cos_le_sin_cliffordAngle_iff]
  mem_upper v := by
    rw [lensMap, mem_upperBody_iff h, angleMap, coordSphere_symm_anglePoint_zero,
      coordSphere_symm_anglePoint_one, norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe,
      mul_one, mul_one, Complex.norm_of_nonneg (cos_cliffordAngle_pos _).le,
      Complex.norm_of_nonneg (sin_cliffordAngle_pos _).le, sin_le_cos_cliffordAngle_iff]
  subset_range := by
    intro y hy
    obtain ⟨x, rfl⟩ := h.2.1 y
    have hx := le_antisymm ((mem_lowerBody_iff h x).1 hy.1) ((mem_upperBody_iff h x).1 hy.2)
    have hn := ComplexSphere.norm_sq_add x
    have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
    have hr : ∀ i : Fin 2, (x : EuclideanSpace ℂ (Fin 2)) i =
        (Circle.exp (Complex.arg ((x : EuclideanSpace ℂ (Fin 2)) i)) : ℂ) / (√2 : ℝ) := fun i => by
      have hi : ‖(x : EuclideanSpace ℂ (Fin 2)) i‖ = 1 / √2 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), div_pow, Real.sq_sqrt zero_le_two]
        fin_cases i <;> simp only [Fin.mk_zero, Fin.mk_one] <;> rw [hx] at * <;> linarith
      rw [Circle.coe_exp, div_eq_inv_mul, ← Complex.ofReal_inv, ← one_div, ← hi,
        Complex.norm_mul_exp_arg_mul_I]
    set A := Complex.arg ((x : EuclideanSpace ℂ (Fin 2)) 0)
    set B := Complex.arg ((x : EuclideanSpace ℂ (Fin 2)) 1)
    have hp' : (p : ℝ) ≠ 0 := by positivity
    refine ⟨!₂[A - s * B, p * B, 0], congrArg f ?_⟩
    have e : angleMap (s / p) (1 / p) !₂[A - s * B, p * B, 0] = anglePoint A B 0 := by
      simp only [angleMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      congr 1 <;> field_simp
      ring
    rw [e, coordSphere_symm_anglePoint]
    exact ComplexSphere.ext (hr 0).symm (hr 1).symm

end FloerAnalysis.LensDiagram

end

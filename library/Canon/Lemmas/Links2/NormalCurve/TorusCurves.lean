/-
Closed curves on the triangulated once-punctured torus.
-/
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.Surface.PuncturedTorusTriangulation
import Canon.Skein.TangleLift
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Instances.Int

/-!
# Closed curves on the triangulated once-punctured torus

The once-punctured torus is the square without its corners, with opposite sides glued, and it is cut
into two ideal triangles by the meridian, the longitude and the diagonal
(`Surface.IdealTriangulation.puncturedTorus`).  A curve on it is given by its two angles.  This file
has two families of simple closed curves, for use in examples: the curves parallel to the meridian
and the small circles in the square.  There is also a closed curve on the cylinder which is once
differentiable but not smooth.

## Main definitions

* `Published2.NormalCurve.angleCurve u v h`: the curve with the angles `2π u` and `2π v`.
* `Published2.NormalCurve.level c`: the curve parallel to the meridian at the height `c`.
* `Published2.NormalCurve.smallCircle p q`: the circle of radius `1 / 8` about the point `(p, q)`.
* `Published2.NormalCurve.kink`: the closed curve on the cylinder which is not smooth.
-/

open scoped Manifold ContDiff Topology
open Set Real Surface

attribute [local instance] finrank_real_complex_fact'

namespace Published2.NormalCurve

section Velocity

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E' H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The derivative of a function along a curve is that of its differential on the velocity. -/
theorem mfderiv_velocity {γ : ℝ → S} {φ : S → ℝ} {t d : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) (hφ : MDifferentiableAt I 𝓘(ℝ, ℝ) φ (γ t))
    (h : HasDerivAt (φ ∘ γ) d t) :
    mfderiv I 𝓘(ℝ, ℝ) φ (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) = d := by
  have h1 := mfderiv_comp t hφ hγ
  rw [mfderiv_eq_fderiv, h.hasFDerivAt.fderiv] at h1
  have h2 : (ContinuousLinearMap.toSpanSingleton ℝ d) 1 = d := by simp
  exact (congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h1).symm.trans h2

/-- A curve along which a function has a nonzero derivative has a nonzero velocity. -/
theorem velocity_ne_zero_of_hasDerivAt {γ : ℝ → S} {φ : S → ℝ} {t d : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) (hφ : MDifferentiableAt I 𝓘(ℝ, ℝ) φ (γ t))
    (hd : d ≠ 0) (h : HasDerivAt (φ ∘ γ) d t) : mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) ≠ 0 := by
  intro h0
  refine hd ?_
  rw [← mfderiv_velocity hγ hφ h, h0, map_zero]
  rfl

/-- The velocity of a curve after a change of time. -/
theorem velocity_comp {γ : ℝ → S} {u : ℝ → ℝ} {t d : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (u t)) (hu : HasDerivAt u d t) :
    mfderiv 𝓘(ℝ, ℝ) I (γ ∘ u) t (1 : ℝ) = d • mfderiv 𝓘(ℝ, ℝ) I γ (u t) (1 : ℝ) := by
  rw [mfderiv_comp t hγ hu.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
    hu.hasFDerivAt.fderiv]
  have h : (ContinuousLinearMap.toSpanSingleton ℝ d) 1 = d • (1 : ℝ) := by simp
  exact (congrArg (mfderiv 𝓘(ℝ, ℝ) I γ (u t)) h).trans (map_smul _ _ _)

/-- The imaginary part of the product of a point of the circle with a fixed number. -/
def imagMul (c : ℂ) (z : Circle) : ℝ := ((z : ℂ) * c).im

/-- The imaginary part is a smooth function on the circle. -/
theorem contMDiff_imagMul (c : ℂ) : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (imagMul c) := by
  have h : ContDiff ℝ ∞ fun z : ℂ => (z * c).im :=
    Complex.imCLM.contDiff.comp (contDiff_id.mul contDiff_const)
  exact h.contMDiff.comp (contMDiff_coe_sphere (E := ℂ) (n := 1))

/-- The derivative of the imaginary part along a curve with a given angle. -/
theorem hasDerivAt_imagMul {θ : ℝ → ℝ} {t d : ℝ} (h : HasDerivAt θ d t) :
    HasDerivAt (fun s => imagMul (Circle.exp (-θ t)) (Circle.exp (θ s))) d t := by
  have e : (fun s => imagMul (Circle.exp (-θ t)) (Circle.exp (θ s))) =
      fun s => sin (θ s - θ t) := by
    funext s
    rw [imagMul, ← Circle.coe_mul, ← Circle.exp_add, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
      sub_eq_add_neg]
  rw [e]
  simpa using HasDerivAt.sin (h.sub_const (θ t))

/-- A curve has a nonzero velocity where the angle of a smooth map into the circle has a nonzero
derivative. -/
theorem velocity_ne_zero_of_angle {γ : ℝ → S} {g : S → Circle} {θ : ℝ → ℝ} {t d : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) (hg : ContMDiff I (𝓡 1) ∞ g)
    (hθ : ∀ s, g (γ s) = Circle.exp (θ s)) (h : HasDerivAt θ d t) (hd : d ≠ 0) :
    mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) ≠ 0 := by
  refine velocity_ne_zero_of_hasDerivAt (φ := imagMul (Circle.exp (-θ t)) ∘ g) hγ
    (((contMDiff_imagMul _).comp hg).mdifferentiable (by simp) _) hd ?_
  convert hasDerivAt_imagMul h using 2 with s
  exact congrArg _ (hθ s)

/-- A curve crosses the set where a smooth map into the circle is `1` transversally, when the angle
of this map has a nonzero derivative along the curve. -/
theorem isTransverseAtB_of_angle {γ : ℝ → S} {g : S → Circle} {θ : ℝ → ℝ} {t d : ℝ}
    (hg : ContMDiff I (𝓡 1) ∞ g) (hθ : ∀ s, g (γ s) = Circle.exp (θ s)) (h : HasDerivAt θ d t)
    (hd : d ≠ 0) (ht : g (γ t) = 1) : Skein.IsTransverseAtB I {p | g p = 1} γ t := by
  refine ⟨{p | 0 < (g p : ℂ).re}, ?_, imagMul 1 ∘ g, ((contMDiff_imagMul _).comp hg).contMDiffOn,
    ?_, d, hd, ?_⟩
  · refine IsOpen.mem_nhds ?_ ?_
    · exact isOpen_lt continuous_const
        (Complex.continuous_re.comp (continuous_subtype_val.comp hg.continuous))
    · simp [ht]
  · ext p
    refine ⟨fun ⟨h1, h2⟩ => ⟨h2, ?_⟩, fun ⟨h1, h2⟩ => ⟨?_, h1⟩⟩
    · rw [mem_ofPred_eq] at h1
      simp [imagMul, h1]
    · have h3 : (g p : ℂ).im = 0 := by simpa [imagMul] using h2
      have h4 := Circle.normSq_coe (g p)
      rw [Complex.normSq_apply, h3] at h4
      have h5 : (g p : ℂ).re = 1 := by
        have h1' : 0 < (g p : ℂ).re := h1
        nlinarith
      exact Circle.ext (Complex.ext h5 h3)
  · have h1 := hasDerivAt_imagMul h
    have e : ((Circle.exp (-θ t) : Circle) : ℂ) = 1 := by
      rw [Circle.exp_neg, ← hθ, ht]
      simp
    rw [e] at h1
    convert h1 using 2 with s
    exact congrArg _ (hθ s)

end Velocity

section Angle

/-- Two numbers with the same angle are equal when they are close to each other. -/
theorem eq_of_abs_sub_lt_one {x y : ℝ} (h : Circle.exp (2 * π * x) = Circle.exp (2 * π * y))
    (hxy : |x - y| < 1) : x = y := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have h1 : 2 * π * (x - y - m) = 0 := by linarith
  have h2 := (mul_eq_zero.1 h1).resolve_left (by positivity)
  have h3 : x - y = m := by linarith
  rw [h3, ← Int.cast_abs] at hxy
  have h4 : |m| < 1 := by exact_mod_cast hxy
  rw [Int.abs_lt_one_iff] at h4
  rw [h4] at h3
  simpa [sub_eq_zero] using h3

/-- Two times with the same angle differ by an integer. -/
theorem exists_int_of_exp_eq {s t : ℝ} (h : Circle.exp (2 * π * s) = Circle.exp (2 * π * t)) :
    ∃ k : ℤ, t = s + k := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h.symm
  have h1 : 2 * π * (t - s - m) = 0 := by linarith
  exact ⟨m, by linarith [(mul_eq_zero.1 h1).resolve_left (by positivity)]⟩

/-- The angle of a number strictly between `0` and `1` is not zero. -/
theorem exp_ne_one (c : Ioo (0 : ℝ) 1) : Circle.exp (2 * π * c) ≠ 1 := fun h =>
  ((IdealTriangulation.circle_exp_two_pi_mul_eq_one_iff ⟨c.2.1.le, c.2.2.le⟩).1 h).elim
    c.2.1.ne' c.2.2.ne

/-- Two numbers between `0` and `1` with the same angle are equal if one is not an end. -/
theorem eq_of_exp_eq {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (c : Ioo (0 : ℝ) 1)
    (h : Circle.exp (2 * π * y) = Circle.exp (2 * π * c)) : y = c := by
  rcases (IdealTriangulation.circle_exp_two_pi_mul_eq_iff hy ⟨c.2.1.le, c.2.2.le⟩).1 h with
    h | ⟨-, h⟩ | ⟨-, h⟩
  · exact h
  · exact absurd h c.2.2.ne
  · exact absurd h c.2.1.ne'

/-- A continuous function with the same angle as the time increases like the time. -/
theorem sub_eq_of_exp_eq {y : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hy : ContinuousOn y (Icc a b))
    (h : ∀ t ∈ Icc a b, Circle.exp (2 * π * y t) = Circle.exp (2 * π * t)) :
    y b - y a = b - a := by
  obtain ⟨c, -, hc⟩ := isPreconnected_Icc.eqOn_const_of_mapsTo
    Int.isClosedEmbedding_coe_real.isInducing.isDiscrete_range (hy.sub continuousOn_id)
    (fun t ht => by
      obtain ⟨m, hm⟩ := exists_int_of_exp_eq (h t ht).symm
      exact ⟨m, by simp only [Pi.sub_apply, id_eq]; linarith⟩) (range_nonempty _)
  have h1 : y a - a = c := hc (left_mem_Icc.2 hab)
  have h2 : y b - b = c := hc (right_mem_Icc.2 hab)
  linarith

end Angle

/-- The curve on the once-punctured torus with the angles `2π u` and `2π v`, the second of which is
never that of the meridian. -/
noncomputable def angleCurve (u v : ℝ → ℝ) (h : ∀ t, Circle.exp (2 * π * v t) ≠ 1) (t : ℝ) :
    puncturedTorus :=
  ⟨(Circle.exp (2 * π * u t), Circle.exp (2 * π * v t)), fun e => h t (congrArg Prod.snd e)⟩

/-- A curve with smooth angles is smooth. -/
theorem contMDiff_angleCurve {u v : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (h : ∀ t, Circle.exp (2 * π * v t) ≠ 1) :
    ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ (angleCurve u v h) := by
  rw [Manifold.contMDiff_opens_iff]
  have h1 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ fun t => Circle.exp (2 * π * u t) :=
    contMDiff_circleExp.comp (contDiff_const.mul hu).contMDiff
  have h2 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ fun t => Circle.exp (2 * π * v t) :=
    contMDiff_circleExp.comp (contDiff_const.mul hv).contMDiff
  exact h1.prodMk h2

/-- The two coordinates on the once-punctured torus are smooth. -/
theorem contMDiff_coordinates :
    ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 1) ∞ (fun p : puncturedTorus => p.1.1) ∧
      ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 1) ∞ (fun p : puncturedTorus => p.1.2) :=
  ⟨contMDiff_fst.comp contMDiff_subtype_val, contMDiff_snd.comp contMDiff_subtype_val⟩

/-- A curve which never meets the meridian crosses the edges of the triangulation transversally if
it is not tangent to the longitude and to the diagonal. -/
theorem isTransverseAtB_angleCurve {u v : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (h : ∀ t, Circle.exp (2 * π * v t) ≠ 1)
    (h1 : ∀ t, Circle.exp (2 * π * u t) = 1 → deriv u t ≠ 0)
    (h2 : ∀ t, Circle.exp (2 * π * u t) = Circle.exp (2 * π * v t) → deriv u t ≠ deriv v t)
    (e : Fin 3) (t : ℝ)
    (ht : angleCurve u v h t ∈ IdealTriangulation.puncturedTorus.edgeSet e) :
    Skein.IsTransverseAtB ((𝓡 1).prod (𝓡 1)) (IdealTriangulation.puncturedTorus.edgeSet e)
      (angleCurve u v h) t := by
  have hu' : ∀ t, HasDerivAt u (deriv u t) t := fun t =>
    (hu.differentiable (by simp) t).hasDerivAt
  have hv' : ∀ t, HasDerivAt v (deriv v t) t := fun t =>
    (hv.differentiable (by simp) t).hasDerivAt
  fin_cases e
  · change _ ∈ IdealTriangulation.puncturedTorus.edgeSet 0 at ht
    rw [IdealTriangulation.puncturedTorus_edgeSet_zero] at ht
    exact absurd ht (h t)
  · change _ ∈ IdealTriangulation.puncturedTorus.edgeSet 1 at ht
    change Skein.IsTransverseAtB _ (IdealTriangulation.puncturedTorus.edgeSet 1) _ _
    rw [IdealTriangulation.puncturedTorus_edgeSet_one] at ht ⊢
    exact isTransverseAtB_of_angle contMDiff_coordinates.1 (fun s => rfl)
      ((hu' t).const_mul (2 * π)) (mul_ne_zero (by positivity) (h1 t ht)) ht
  · change _ ∈ IdealTriangulation.puncturedTorus.edgeSet 2 at ht
    change Skein.IsTransverseAtB _ (IdealTriangulation.puncturedTorus.edgeSet 2) _ _
    rw [IdealTriangulation.puncturedTorus_edgeSet_two] at ht ⊢
    have e : {p : puncturedTorus | (p : Circle × Circle).1 = (p : Circle × Circle).2} =
        {p : puncturedTorus | p.1.1 * p.1.2⁻¹ = 1} := by
      ext p
      exact mul_inv_eq_one.symm
    have ht' : (angleCurve u v h t).1.1 = (angleCurve u v h t).1.2 := ht
    rw [e]
    refine isTransverseAtB_of_angle (θ := fun s => 2 * π * (u s - v s))
      (contMDiff_coordinates.1.mul contMDiff_coordinates.2.inv) (fun s => ?_)
      (((hu' t).sub (hv' t)).const_mul (2 * π))
      (mul_ne_zero (by positivity) (sub_ne_zero.2 (h2 t ht))) (by rw [ht', mul_inv_cancel])
    rw [mul_sub, sub_eq_add_neg, Circle.exp_add, Circle.exp_neg]
    rfl

section Level

/-- The closed curve parallel to the meridian of the once-punctured torus at the height `c`. -/
noncomputable def level (c : Ioo (0 : ℝ) 1) : ℝ → puncturedTorus :=
  angleCurve id (fun _ => c) fun _ => exp_ne_one c

/-- The parallel curves are smooth. -/
theorem contMDiff_level (c : Ioo (0 : ℝ) 1) :
    ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ (level c) :=
  contMDiff_angleCurve contDiff_id contDiff_const _

/-- The parallel curves have period one. -/
theorem periodic_level (c : Ioo (0 : ℝ) 1) : Function.Periodic (level c) 1 := fun t => by
  refine Subtype.ext (Prod.ext ?_ rfl)
  change Circle.exp (2 * π * (t + 1)) = Circle.exp (2 * π * t)
  rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]

/-- The parallel curves have nonzero velocities. -/
theorem velocity_level_ne_zero (c : Ioo (0 : ℝ) 1) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (level c) t (1 : ℝ) ≠ 0 :=
  velocity_ne_zero_of_angle ((contMDiff_level c).mdifferentiable (by simp) t)
    contMDiff_coordinates.1 (fun _ => rfl) ((hasDerivAt_id t).const_mul (2 * π)) (by positivity)

/-- The parallel curves are simple and disjoint. -/
theorem eq_of_level_eq {c d : Ioo (0 : ℝ) 1} {s t : ℝ} (h : level c s = level d t) :
    c = d ∧ ∃ k : ℤ, t = s + k := by
  have h' := congrArg Subtype.val h
  exact ⟨Subtype.ext (eq_of_exp_eq ⟨c.2.1.le, c.2.2.le⟩ d (congrArg Prod.snd h')),
    exists_int_of_exp_eq (congrArg Prod.fst h')⟩

/-- The parallel curves meet the longitude. -/
theorem level_zero_mem (c : Ioo (0 : ℝ) 1) :
    level c 0 ∈ IdealTriangulation.puncturedTorus.edgeSet 1 := by
  rw [IdealTriangulation.puncturedTorus_edgeSet_one]
  change Circle.exp (2 * π * 0) = 1
  rw [mul_zero, Circle.exp_zero]

/-- The point over the time `t` of the passage of the curve at the height `c` through the first
face.  The times outside the passage are moved to its ends. -/
noncomputable def levelPassage (c : Ioo (0 : ℝ) 1) (t : ℝ) : idealTriangle :=
  ⟨![1 - max (c : ℝ) (min t 1), max (c : ℝ) (min t 1) - c, c], by
    have h1 : max (c : ℝ) (min t 1) ≤ 1 := max_le c.2.2.le (min_le_right _ _)
    have h2 : (c : ℝ) ≤ max (c : ℝ) (min t 1) := le_max_left _ _
    have h3 := c.2.1
    have h4 := c.2.2
    generalize max (c : ℝ) (min t 1) = m at h1 h2
    refine ⟨⟨fun i => ?_, by simp [Fin.sum_univ_three]⟩, fun i => ne_of_lt ?_⟩ <;>
      fin_cases i <;> simp <;> linarith⟩

/-- Between the times `c` and `1` the curve at the height `c` runs through the first face, from the
diagonal to the longitude. -/
theorem levelPassage_spec (c : Ioo (0 : ℝ) 1) :
    Continuous (levelPassage c) ∧
      (∀ t ∈ Icc (c : ℝ) 1, (levelPassage c t : Fin 3 → ℝ) = ![1 - t, t - c, c]) ∧
      ∀ t ∈ Icc (c : ℝ) 1,
        IdealTriangulation.puncturedTorus.faceMap 0 (levelPassage c t) = level c t := by
  have h1 : ∀ t ∈ Icc (c : ℝ) 1, (levelPassage c t : Fin 3 → ℝ) = ![1 - t, t - c, c] :=
    fun t ht => by
      change ![1 - max (c : ℝ) (min t 1), max (c : ℝ) (min t 1) - c, (c : ℝ)] = _
      rw [min_eq_left ht.2, max_eq_right ht.1]
  refine ⟨?_, h1, fun t ht => ?_⟩
  · refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i <;> simp <;> fun_prop
  · refine Subtype.ext ?_
    rw [IdealTriangulation.puncturedTorus_faceMap_coe, IdealTriangulation.torusMap_zero]
    change (Circle.exp (2 * π * ((levelPassage c t : Fin 3 → ℝ) 1 +
      (levelPassage c t : Fin 3 → ℝ) 2)), Circle.exp (2 * π * (levelPassage c t : Fin 3 → ℝ) 2)) = _
    rw [h1 t ht]
    refine Prod.ext ?_ rfl
    change Circle.exp (2 * π * (t - c + c)) = Circle.exp (2 * π * t)
    rw [sub_add_cancel]

end Level

section SmallCircle

/-- The small circle of radius `1 / 8` about the point with coordinates `p` and `q`, seen in the
square whose opposite sides are glued. -/
noncomputable def smallCircle (p : ℝ) (q : Icc (1 / 4 : ℝ) (3 / 4)) : ℝ → puncturedTorus :=
  angleCurve (fun t => p + cos (2 * π * t) / 8) (fun t => q + sin (2 * π * t) / 8) fun t =>
    exp_ne_one ⟨q + sin (2 * π * t) / 8, by
      have := neg_one_le_sin (2 * π * t)
      have := sin_le_one (2 * π * t)
      have := q.2.1
      have := q.2.2
      constructor <;> linarith⟩

/-- The derivatives of the two coordinates along a small circle. -/
theorem hasDerivAt_smallCircle (p q t : ℝ) :
    HasDerivAt (fun t => p + cos (2 * π * t) / 8) (-sin (2 * π * t) * (2 * π) / 8) t ∧
      HasDerivAt (fun t => q + sin (2 * π * t) / 8) (cos (2 * π * t) * (2 * π) / 8) t := by
  have h : HasDerivAt (fun t => 2 * π * t) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  exact ⟨((HasDerivAt.cos h).div_const 8).const_add p, ((HasDerivAt.sin h).div_const 8).const_add q⟩

variable (p : ℝ) (q : Icc (1 / 4 : ℝ) (3 / 4))

/-- The small circles are smooth. -/
theorem contMDiff_smallCircle : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ (smallCircle p q) :=
  contMDiff_angleCurve (by fun_prop) (by fun_prop) _

/-- The small circles have period one. -/
theorem periodic_smallCircle : Function.Periodic (smallCircle p q) 1 := fun t =>
  Subtype.ext (by simp only [smallCircle, angleCurve, mul_add, mul_one, cos_add_two_pi,
    sin_add_two_pi])

/-- The small circles have nonzero velocities. -/
theorem velocity_smallCircle_ne_zero (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (smallCircle p q) t (1 : ℝ) ≠ 0 := by
  have hs := (contMDiff_smallCircle p q).mdifferentiable (by simp) t
  by_cases h : sin (2 * π * t) = 0
  · have h1 : cos (2 * π * t) ≠ 0 := fun h1 => by
      have := sin_sq_add_cos_sq (2 * π * t)
      rw [h, h1] at this
      norm_num at this
    exact velocity_ne_zero_of_angle hs contMDiff_coordinates.2 (fun s => rfl)
      ((hasDerivAt_smallCircle p q t).2.const_mul (2 * π)) (by positivity)
  · refine velocity_ne_zero_of_angle hs contMDiff_coordinates.1 (fun s => rfl)
      ((hasDerivAt_smallCircle p q t).1.const_mul (2 * π)) ?_
    have := neg_ne_zero.2 h
    positivity

/-- The small circles are simple. -/
theorem exists_int_of_smallCircle_eq {s t : ℝ} (h : smallCircle p q s = smallCircle p q t) :
    ∃ k : ℤ, t = s + k := by
  have h' := congrArg Subtype.val h
  have h1 : cos (2 * π * s) = cos (2 * π * t) := by
    have := eq_of_abs_sub_lt_one (congrArg Prod.fst h') (by
      rw [abs_lt]
      have := neg_one_le_cos (2 * π * s)
      have := cos_le_one (2 * π * s)
      have := neg_one_le_cos (2 * π * t)
      have := cos_le_one (2 * π * t)
      constructor <;> linarith)
    linarith
  have h2 : sin (2 * π * s) = sin (2 * π * t) := by
    have := eq_of_abs_sub_lt_one (congrArg Prod.snd h') (by
      rw [abs_lt]
      have := neg_one_le_sin (2 * π * s)
      have := sin_le_one (2 * π * s)
      have := neg_one_le_sin (2 * π * t)
      have := sin_le_one (2 * π * t)
      constructor <;> linarith)
    linarith
  refine exists_int_of_exp_eq (Circle.ext (Complex.ext ?_ ?_))
  · rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_re, h1]
  · rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
      Complex.exp_ofReal_mul_I_im, h2]

/-- The small circle about the point `(3 / 4, 1 / 4)` lies inside the first face. -/
theorem smallCircle_notMem (t : ℝ) (e : Fin 3) :
    smallCircle (3 / 4) ⟨1 / 4, by norm_num⟩ t ∉ IdealTriangulation.puncturedTorus.edgeSet e := by
  have hc := neg_one_le_cos (2 * π * t)
  have hc' := cos_le_one (2 * π * t)
  have hs := neg_one_le_sin (2 * π * t)
  have hs' := sin_le_one (2 * π * t)
  intro h
  fin_cases e
  · change _ ∈ IdealTriangulation.puncturedTorus.edgeSet 0 at h
    rw [IdealTriangulation.puncturedTorus_edgeSet_zero] at h
    exact exp_ne_one ⟨1 / 4 + sin (2 * π * t) / 8, by constructor <;> linarith⟩ h
  · change _ ∈ IdealTriangulation.puncturedTorus.edgeSet 1 at h
    rw [IdealTriangulation.puncturedTorus_edgeSet_one] at h
    exact exp_ne_one ⟨3 / 4 + cos (2 * π * t) / 8, by constructor <;> linarith⟩ h
  · change _ ∈ IdealTriangulation.puncturedTorus.edgeSet 2 at h
    rw [IdealTriangulation.puncturedTorus_edgeSet_two] at h
    have h1 : 3 / 4 + cos (2 * π * t) / 8 = 1 / 4 + sin (2 * π * t) / 8 :=
      eq_of_abs_sub_lt_one h (by
        rw [abs_lt]
        constructor <;> linarith)
    linarith

end SmallCircle

section Kink

/-- The function `x |x|` has the derivative `2 |x|`. -/
theorem hasDerivAt_mul_abs (x : ℝ) : HasDerivAt (fun x : ℝ => x * |x|) (2 * |x|) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · have h : (fun x : ℝ => x * |x|) =O[𝓝 0] fun x => ‖x - 0‖ ^ 2 :=
      Asymptotics.isBigO_of_le _ fun x => by simp [sq]
    simpa using (h.hasFDerivAt one_lt_two).hasDerivAt
  · have h : HasDerivAt (fun x : ℝ => x * |x|) (1 * |x| + x * (SignType.sign x : ℝ)) x :=
      (hasDerivAt_id x).mul (hasDerivAt_abs hx)
    rwa [self_mul_sign, one_mul, ← two_mul] at h

/-- The closed curve on the cylinder with the height `x |x|` over the angle `2π t`, where `x` is the
sine of this angle.  It is once continuously differentiable, but not twice. -/
noncomputable def kink (t : ℝ) : Circle × ℝ :=
  (Circle.exp (2 * π * t), sin (2 * π * t) * |sin (2 * π * t)|)

/-- The derivative of the height of the kinked curve. -/
theorem hasDerivAt_kink (t : ℝ) : HasDerivAt (fun t => sin (2 * π * t) * |sin (2 * π * t)|)
    (2 * |sin (2 * π * t)| * (cos (2 * π * t) * (2 * π))) t :=
  (hasDerivAt_mul_abs (sin (2 * π * t))).comp t
    (h := fun t => sin (2 * π * t)) (by simpa using ((hasDerivAt_id t).const_mul (2 * π)).sin)

/-- The function `x |x|` is not twice continuously differentiable. -/
theorem not_contDiffAt_mul_abs : ¬ContDiffAt ℝ 2 (fun x : ℝ => x * |x|) 0 := by
  intro h
  have h1 : DifferentiableAt ℝ (fderiv ℝ fun x : ℝ => x * |x|) 0 :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h2 : (fun x => fderiv ℝ (fun x : ℝ => x * |x|) x 1) = fun x : ℝ => 2 * |x| :=
    funext fun x => (hasDerivAt_mul_abs x).deriv
  have h3 := h1.clm_apply (differentiableAt_const (1 : ℝ))
  rw [h2] at h3
  exact not_differentiableAt_abs_zero (by simpa using h3.const_mul (1 / 2))

/-- The kinked curve is not smooth. -/
theorem not_contMDiff_kink : ¬ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ kink := by
  intro h
  have h1 : ContDiff ℝ 2 fun t : ℝ => sin (2 * π * t) * |sin (2 * π * t)| :=
    contDiff_infty.1 (contMDiff_snd.comp h).contDiff 2
  refine not_contDiffAt_mul_abs ((h1.contDiffAt.comp 0 ((contDiffAt_arcsin (by norm_num)
    (by norm_num)).div_const (2 * π))).congr_of_eventuallyEq ?_)
  filter_upwards [Ioo_mem_nhds (a := -1) (b := (1 : ℝ)) (x := 0) (by norm_num) (by norm_num)]
    with x hx
  have e : 2 * π * (arcsin x / (2 * π)) = arcsin x := by field_simp
  simp only [Function.comp_apply, e, sin_arcsin hx.1.le hx.2.le]

/-- The kinked curve has period one. -/
theorem periodic_kink : Function.Periodic kink 1 := fun t => by
  simp only [kink, mul_add, mul_one, sin_add_two_pi, Circle.exp_add, Circle.exp_two_pi]

/-- The kinked curve has a nonzero velocity. -/
theorem velocity_kink_ne_zero (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) kink t (1 : ℝ) ≠ 0 := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ fun t => Circle.exp (2 * π * t) :=
    contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff
  exact velocity_ne_zero_of_angle
    ((h1.mdifferentiable (by simp) t).prodMk (hasDerivAt_kink t).differentiableAt.mdifferentiableAt)
    contMDiff_fst (fun _ => rfl) ((hasDerivAt_id t).const_mul (2 * π)) (by positivity)

/-- The kinked curve is simple. -/
theorem exists_int_of_kink_eq {s t : ℝ} (h : kink s = kink t) : ∃ k : ℤ, t = s + k :=
  exists_int_of_exp_eq (congrArg Prod.fst h)

end Kink

end Published2.NormalCurve

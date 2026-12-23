/-
The pages of a complex function on the 3-sphere: smooth surfaces bounded by its zero set.
-/
import Canon.Knot.Seifert
import Canon.Lemmas.Knot.ComplexNormal
import Canon.Lemmas.Knot.SeifertLevelSet
import Canon.Lemmas.Manifold.SphereIsometry
import Mathlib.Analysis.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The pages of a complex function on the 3-sphere

Let `Φ` be a smooth complex function on `ℝ⁴` whose differential at the points of the unit sphere
kills the radial vector.  The page of `Φ` at a point `z` of the circle is the set of the points
of the sphere where `Φ` is a non-negative multiple of `z`.  If the differential is onto at the
zeros and the argument has non-zero differential elsewhere, a page is a smooth surface with edge
the zero set, cut out by `im (conj z * Φ) = 0` and `re (conj z * Φ) ≥ 0`; the gradient of
`im (conj z * Φ)` gives its unit normal field.

## Main results

* `Knot.isSurfaceAt_anglePage`, `Knot.isSurfaceWithEdgeAt_anglePage`: the charts.
* `Knot.exists_normal_anglePage`: the normal field.

This file contains lemmas and the auxiliary set `Knot.anglePage` only.
-/

open scoped Manifold ContDiff ComplexConjugate
open Metric Set

noncomputable section

namespace Knot

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

variable {Φ : (EuclideanSpace ℝ (Fin 4)) → ℂ}

/-- The page of `Φ` at `z`: the points of the 3-sphere where `Φ` is a non-negative multiple
of `z`. -/
def anglePage (Φ : (EuclideanSpace ℝ (Fin 4)) → ℂ) (z : Circle) : Set (sphere (0 : EuclideanSpace ℝ
    (Fin 4)) 1) :=
  {x | (conj (z : ℂ) * Φ x).im = 0 ∧ 0 ≤ (conj (z : ℂ) * Φ x).re}

/-- A point is on the page at `z` exactly when the value is a non-negative multiple of `z`. -/
theorem mem_anglePage_iff {z : Circle} {x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} :
    x ∈ anglePage Φ z ↔ ∃ r : ℝ, 0 ≤ r ∧ Φ x = r • (z : ℂ) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨_, h2, (eq_smul_iff_conj_mul_eq (Circle.norm_coe z)).2
      (Complex.ext (by simp) (by simp [h1]))⟩
  · rintro ⟨r, hr, hxr⟩
    have h := (eq_smul_iff_conj_mul_eq (Circle.norm_coe z)).1 hxr
    exact ⟨by rw [h, Complex.ofReal_im], by rwa [h, Complex.ofReal_re]⟩

/-- A page is closed. -/
theorem isClosed_anglePage (hΦ : Continuous Φ) (z : Circle) : IsClosed (anglePage Φ z) := by
  have hc : Continuous fun x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) => conj (z : ℂ) * Φ x :=
    continuous_const.mul (hΦ.comp continuous_subtype_val)
  exact (isClosed_eq (Complex.continuous_im.comp hc) continuous_const).inter
    (isClosed_le continuous_const (Complex.continuous_re.comp hc))

/-- A differential that kills the radial vector takes all its values on the vectors orthogonal
to the radius. -/
theorem exists_inner_eq_zero_of_radial {x v : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ (sphere (0 :
    EuclideanSpace ℝ (Fin 4)) 1)) {A : (EuclideanSpace ℝ (Fin 4)) →L[ℝ] ℂ} (hA : A x = 0) :
    ∃ v', inner ℝ x v' = 0 ∧ A v' = A v := by
  refine ⟨v - inner ℝ x v • x, ?_, by simp [map_sub, hA]⟩
  simp [inner_sub_right, inner_smul_right, mem_sphere_zero_iff_norm.1 hx]

/-- A vector orthogonal to the radius is the image of a tangent vector of the sphere, along
which the functions of the ambient space have their ambient derivatives. -/
theorem exists_tangent_fderiv (x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) {v : EuclideanSpace ℝ
    (Fin 4)} (hv : inner ℝ (x : EuclideanSpace ℝ (Fin 4)) v = 0) :
    ∃ u : TangentSpace (𝓡 3) x, ∀ f : (EuclideanSpace ℝ (Fin 4)) → ℝ, ContDiff ℝ ∞ f →
      mfderiv (𝓡 3) 𝓘(ℝ) (fun y : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) => f y) x u = fderiv ℝ
          f x v := by
  have hv' : v ∈ (mfderiv (𝓡 3) 𝓘(ℝ, (EuclideanSpace ℝ (Fin 4))) (Subtype.val : (sphere (0 :
      EuclideanSpace ℝ (Fin 4)) 1) → (EuclideanSpace ℝ (Fin 4))) x).range := by
    have hr : (mfderiv (𝓡 3) 𝓘(ℝ, (EuclideanSpace ℝ (Fin 4))) (Subtype.val : (sphere (0 :
        EuclideanSpace ℝ (Fin 4)) 1) → (EuclideanSpace ℝ (Fin 4))) x :
        TangentSpace (𝓡 3) x →L[ℝ] (EuclideanSpace ℝ (Fin 4))).range = (ℝ ∙ (x : EuclideanSpace ℝ
            (Fin 4)))ᗮ := by
      convert! range_mvfderiv_subtypeVal (n := 3) x
    exact hr.symm ▸ Submodule.mem_orthogonal_singleton_iff_inner_right.2 hv
  obtain ⟨u, hu⟩ := hv'
  refine ⟨u, fun f hf => ?_⟩
  have h := mfderiv_comp x ((hf.differentiable (by simp) (x : EuclideanSpace ℝ (Fin
      4))).mdifferentiableAt)
    ((contMDiff_coe_sphere (m := ∞) (n := 3) x).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h
  rw [show (fun y : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) => f y) = f ∘ Subtype.val from rfl, h]
  exact congrArg (fderiv ℝ f x) hu

/-- The differential of the imaginary and of the real part of `conj z * Φ`. -/
theorem fderiv_im_re_conj_mul (hΦ : ContDiff ℝ ∞ Φ) (z : Circle) (x v : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ (fun y => (conj (z : ℂ) * Φ y).im) x v = (conj (z : ℂ) * fderiv ℝ Φ x v).im ∧
      fderiv ℝ (fun y => (conj (z : ℂ) * Φ y).re) x v = (conj (z : ℂ) * fderiv ℝ Φ x v).re := by
  have h := ((hΦ.differentiable (by simp) x).hasFDerivAt.const_mul (conj (z : ℂ)))
  refine ⟨?_, ?_⟩
  · have h1 : HasFDerivAt (fun y => (conj (z : ℂ) * Φ y).im)
        (Complex.imCLM.comp (conj (z : ℂ) • fderiv ℝ Φ x)) x := Complex.imCLM.hasFDerivAt.comp x h
    rw [h1.fderiv]
    simp
  · have h1 : HasFDerivAt (fun y => (conj (z : ℂ) * Φ y).re)
        (Complex.reCLM.comp (conj (z : ℂ) • fderiv ℝ Φ x)) x := Complex.reCLM.hasFDerivAt.comp x h
    rw [h1.fderiv]
    simp

/-- The two real functions that cut out a page are smooth on the sphere. -/
theorem contMDiff_im_re_conj_mul (hΦ : ContDiff ℝ ∞ Φ) (z : Circle) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (fun y : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) => (conj (z : ℂ) * Φ
        y).im) ∧
      ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (fun y : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) => (conj (z : ℂ) *
          Φ y).re) :=
  ⟨(Complex.imCLM.contDiff.comp (contDiff_const.mul hΦ)).contMDiff.comp contMDiff_coe_sphere,
    (Complex.reCLM.contDiff.comp (contDiff_const.mul hΦ)).contMDiff.comp contMDiff_coe_sphere⟩

/-- At a point of the page off the zeros some tangent vector moves `im (conj z * Φ)`. -/
theorem exists_im_conj_mul_ne_zero (hrad : ∀ x ∈ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), fderiv
    ℝ Φ x x = 0)
    (hsub : ∀ x ∈ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), Φ x = 0 → Function.Surjective (fderiv
        ℝ Φ x))
    (hreg : ∀ x ∈ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), Φ x ≠ 0 → ∃ v, (conj (Φ x) * fderiv ℝ
        Φ x v).im ≠ 0)
    {z : Circle} {x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hx : x ∈ anglePage Φ z) :
    ∃ v, inner ℝ (x : EuclideanSpace ℝ (Fin 4)) v = 0 ∧ (conj (z : ℂ) * fderiv ℝ Φ x v).im ≠ 0 := by
  obtain ⟨v, hv⟩ : ∃ v, (conj (z : ℂ) * fderiv ℝ Φ x v).im ≠ 0 := by
    by_cases h0 : Φ x = 0
    · obtain ⟨v, hv⟩ := hsub x x.2 h0 ((z : ℂ) * Complex.I)
      refine ⟨v, ?_⟩
      rw [hv, ← mul_assoc, Complex.conj_mul', Circle.norm_coe]
      simp
    · obtain ⟨r, -, hr⟩ := mem_anglePage_iff.1 hx
      obtain ⟨v, hv⟩ := hreg x x.2 h0
      refine ⟨v, fun h => hv ?_⟩
      rw [hr, Complex.real_smul, map_mul, Complex.conj_ofReal, mul_assoc, Complex.im_ofReal_mul, h,
        mul_zero]
  obtain ⟨v', hv', hv''⟩ := exists_inner_eq_zero_of_radial (v := v) x.2 (hrad x x.2)
  exact ⟨v', hv', hv''.symm ▸ hv⟩

/-- **A page is a surface** off the zeros of `Φ`. -/
theorem isSurfaceAt_anglePage (hΦ : ContDiff ℝ ∞ Φ) (hrad : ∀ x ∈ (sphere (0 : EuclideanSpace ℝ
    (Fin 4)) 1), fderiv ℝ Φ x x = 0)
    (hsub : ∀ x ∈ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), Φ x = 0 → Function.Surjective (fderiv
        ℝ Φ x))
    (hreg : ∀ x ∈ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), Φ x ≠ 0 → ∃ v, (conj (Φ x) * fderiv ℝ
        Φ x v).im ≠ 0)
    {z : Circle} {x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hx : x ∈ anglePage Φ z) (h0 : Φ x
        ≠ 0) :
    IsSurfaceAt (anglePage Φ z) x := by
  obtain ⟨v, hv, hne⟩ := exists_im_conj_mul_ne_zero hrad hsub hreg hx
  obtain ⟨u, hu⟩ := exists_tangent_fderiv x hv
  obtain ⟨him, hre⟩ := contMDiff_im_re_conj_mul hΦ z
  have hpos : 0 < (conj (z : ℂ) * Φ x).re := by
    refine lt_of_le_of_ne hx.2 fun h => h0 ?_
    exact (mul_eq_zero.1 (Complex.ext h.symm hx.1 : conj (z : ℂ) * Φ x = 0)).resolve_left
      (by simp [Circle.coe_ne_zero])
  refine isSurfaceAt_of_levelSet (U := {y : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) | 0 < (conj
      (z : ℂ) * Φ y).re})
    (isOpen_lt continuous_const hre.continuous) hpos him.contMDiffOn (fun h => hne ?_) ?_
  · exact ((fderiv_im_re_conj_mul hΦ z x v).1.symm.trans
      (hu _ (Complex.imCLM.contDiff.comp (contDiff_const.mul hΦ))).symm).trans
      (congrArg (fun A : TangentSpace (𝓡 3) x →L[ℝ] ℝ => A u) h)
  · ext y
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, le_of_lt h.2⟩, h.2⟩⟩

/-- **A page has the zero set as edge.** -/
theorem isSurfaceWithEdgeAt_anglePage (hΦ : ContDiff ℝ ∞ Φ)
    (hrad : ∀ x ∈ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), fderiv ℝ Φ x x = 0)
    (hsub : ∀ x ∈ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), Φ x = 0 → Function.Surjective (fderiv
        ℝ Φ x))
    (z : Circle) {x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h0 : Φ x = 0) :
    IsSurfaceWithEdgeAt (anglePage Φ z) {y | Φ y = 0} x := by
  obtain ⟨him, hre⟩ := contMDiff_im_re_conj_mul hΦ z
  have key : ∀ c : ℂ, ∃ u : TangentSpace (𝓡 3) x,
      mfderiv (𝓡 3) 𝓘(ℝ) (fun y : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) => (conj (z : ℂ) * Φ
          y).im) x u = c.im ∧
        mfderiv (𝓡 3) 𝓘(ℝ) (fun y : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) => (conj (z : ℂ) * Φ
            y).re) x u = c.re := fun c => by
    obtain ⟨v, hv⟩ := hsub x x.2 h0 ((z : ℂ) * c)
    obtain ⟨v', hv', hv''⟩ := exists_inner_eq_zero_of_radial (v := v) x.2 (hrad x x.2)
    obtain ⟨u, hu⟩ := exists_tangent_fderiv x hv'
    have hc : conj (z : ℂ) * fderiv ℝ Φ x v' = c := by
      rw [hv'', hv, ← mul_assoc, Complex.conj_mul', Circle.norm_coe]
      simp
    exact ⟨u, by rw [← hc, ← (fderiv_im_re_conj_mul hΦ z x v').1]
                 exact hu _ (Complex.imCLM.contDiff.comp (contDiff_const.mul hΦ)),
      by rw [← hc, ← (fderiv_im_re_conj_mul hΦ z x v').2]
         exact hu _ (Complex.reCLM.contDiff.comp (contDiff_const.mul hΦ))⟩
  obtain ⟨v, hv, -⟩ := key Complex.I
  obtain ⟨w, hw, hw'⟩ := key 1
  refine isSurfaceWithEdgeAt_of_levelSet isOpen_univ (mem_univ x) him.contMDiffOn hre.contMDiffOn
    (v := v) (w := w) (by rw [hv]; exact (one_ne_zero : (1 : ℝ) ≠ 0))
    hw (by rw [hw']; exact (one_ne_zero : (1 : ℝ) ≠ 0)) rfl ?_
  ext y
  simp only [inter_univ, mem_ofPred_eq]
  refine ⟨fun h => by simp [h], fun h => ?_⟩
  exact (mul_eq_zero.1 (Complex.ext h.2 h.1 : conj (z : ℂ) * Φ y = 0)).resolve_left
    (by simp [Circle.coe_ne_zero])

/-- **The normal field of a page.**  A smooth field, of length one and tangent to the sphere on
the page, orthogonal to the curves of the page, with a prescribed sign `σ` on the imaginary part
of its image under the differential. -/
theorem exists_normal_anglePage (hΦ : ContDiff ℝ ∞ Φ) (hrad : ∀ x ∈ (sphere (0 : EuclideanSpace ℝ
    (Fin 4)) 1), fderiv ℝ Φ x x = 0)
    (hsub : ∀ x ∈ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), Φ x = 0 → Function.Surjective (fderiv
        ℝ Φ x))
    (hreg : ∀ x ∈ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), Φ x ≠ 0 → ∃ v, (conj (Φ x) * fderiv ℝ
        Φ x v).im ≠ 0)
    (z : Circle) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ ν : (EuclideanSpace ℝ (Fin 4)) → (EuclideanSpace ℝ (Fin 4)), ContDiff ℝ ∞ ν ∧
      (∀ x ∈ anglePage Φ z, ‖ν x‖ = 1 ∧ inner ℝ (ν x) (x : EuclideanSpace ℝ (Fin 4)) = 0) ∧
      ∀ (γ : ℝ → (EuclideanSpace ℝ (Fin 4))) (w : EuclideanSpace ℝ (Fin 4)), (∀ s, 0 ≤ s → γ s ∈
          Subtype.val '' anglePage Φ z) →
        HasDerivWithinAt γ w (Ici 0) 0 →
          inner ℝ (ν (γ 0)) w = 0 ∧ (Φ (γ 0) = 0 →
            0 ≤ σ * (conj (fderiv ℝ Φ (γ 0) w) * fderiv ℝ Φ (γ 0) (ν (γ 0))).im) := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ2
  have hf : ContDiff ℝ ∞ fun y => (conj (z : ℂ) * Φ y).im :=
    Complex.imCLM.contDiff.comp (contDiff_const.mul hΦ)
  set N : (EuclideanSpace ℝ (Fin 4)) → (EuclideanSpace ℝ (Fin 4)) := fun y =>
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 4))).symm
    (fderiv ℝ (fun y => (conj (z : ℂ) * Φ y).im) y) with hNdef
  have hNi : ∀ y v, inner ℝ (N y) v = (conj (z : ℂ) * fderiv ℝ Φ y v).im := fun y v => by
    rw [hNdef, InnerProductSpace.toDual_symm_apply, (fderiv_im_re_conj_mul hΦ z y v).1]
  have hNs : ContDiff ℝ ∞ fun y => σ • N y :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 4))).symm.contDiff.comp
      (hf.fderiv_right (m := ∞) (by simp))).const_smul σ
  have hG : IsClosed (Subtype.val '' anglePage Φ z : Set (EuclideanSpace ℝ (Fin 4))) :=
    ((isClosed_anglePage hΦ.continuous z).isCompact.image continuous_subtype_val).isClosed
  have hN0 : ∀ p ∈ (Subtype.val '' anglePage Φ z : Set (EuclideanSpace ℝ (Fin 4))), σ • N p ≠ 0 :=
      by
    rintro _ ⟨x, hx, rfl⟩ h
    obtain ⟨v, -, hv⟩ := exists_im_conj_mul_ne_zero hrad hsub hreg hx
    exact hv (by rw [← hNi, (smul_eq_zero.1 h).resolve_left hσ0, inner_zero_left])
  obtain ⟨ν, hνs, hν⟩ := exists_contDiff_normalize hNs hG hN0
  refine ⟨ν, hνs, fun x hx => ⟨?_, ?_⟩, fun γ w hγ hw => ?_⟩
  · rw [hν _ ⟨x, hx, rfl⟩, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hN0 _ ⟨x, hx, rfl⟩))]
  · rw [hν _ ⟨x, hx, rfl⟩, inner_smul_left, inner_smul_left, hNi, hrad x x.2]
    simp
  · obtain ⟨x₀, hx₀, hx₀e⟩ := hγ 0 le_rfl
    have hval : ∀ s, 0 ≤ s → (conj (z : ℂ) * Φ (γ s)).im = 0 ∧
        0 ≤ (conj (z : ℂ) * Φ (γ s)).re := fun s hs => by
      obtain ⟨x, hx, hxe⟩ := hγ s hs
      exact hxe ▸ hx
    have hd : HasDerivWithinAt (fun s => conj (z : ℂ) * Φ (γ s))
        (conj (z : ℂ) * fderiv ℝ Φ (γ 0) w) (Ici 0) 0 :=
      ((hΦ.differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivWithinAt 0 hw).const_mul _
    have hdim : (conj (z : ℂ) * fderiv ℝ Φ (γ 0) w).im = 0 :=
      (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _
        (Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt 0 hd)
        ((hasDerivWithinAt_const (0 : ℝ) (Ici (0 : ℝ)) (0 : ℝ)).congr
          (fun s hs => (hval s hs).1) (hval 0 le_rfl).1)
    have hne : σ • N (γ 0) ≠ 0 := hN0 _ (hγ 0 le_rfl)
    refine ⟨?_, fun h0 => ?_⟩
    · rw [hν _ (hγ 0 le_rfl), inner_smul_left, inner_smul_left, hNi, hdim]
      simp
    · have hdre : 0 ≤ (conj (z : ℂ) * fderiv ℝ Φ (γ 0) w).re :=
        nonneg_of_hasDerivWithinAt_Ici (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt 0 hd)
          (by simp [h0]) (eventually_mem_nhdsWithin.mono fun s hs => (hval s hs).2)
      have hB : σ * (conj (z : ℂ) * fderiv ℝ Φ (γ 0) (ν (γ 0))).im = ‖σ • N (γ 0)‖ := by
        rw [← hNi, ← real_inner_smul_left, hν _ (hγ 0 le_rfl), inner_smul_right,
          real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hne), one_mul]
      have huu : (z : ℂ) * conj (z : ℂ) = 1 := by
        rw [Complex.mul_conj', Circle.norm_coe]
        simp
      have hprod : conj (fderiv ℝ Φ (γ 0) w) * fderiv ℝ Φ (γ 0) (ν (γ 0)) =
          conj (conj (z : ℂ) * fderiv ℝ Φ (γ 0) w) *
            (conj (z : ℂ) * fderiv ℝ Φ (γ 0) (ν (γ 0))) := by
        rw [map_mul, Complex.conj_conj]
        linear_combination (-(conj (fderiv ℝ Φ (γ 0) w) * fderiv ℝ Φ (γ 0) (ν (γ 0)))) * huu
      rw [hprod, Complex.mul_im, Complex.conj_re, Complex.conj_im, hdim, neg_zero, zero_mul,
        add_zero, mul_left_comm, hB]
      exact mul_nonneg hdre (norm_nonneg _)

end Knot

/-
A round circle of the Riemann sphere and the same circle shifted by `6 / 5` of its radius.
-/
import Canon.FloerAnalysis.Moves
import Canon.HeegaardFloer.TwoHandleTriple
import Canon.Lemmas.FloerAnalysis.Diagram.PlaneCircles

/-!
# Shifted circles

The circle of radius one about a point `a` of the plane and the one about `a + 6 / 5` cross in the
two points `a + 3 / 5 ± (4 / 5) i`, with opposite signs.  The first is moved to the second by a
shift.

## Main results

* `Published2.SmallTranslate.setOf_planeCircle_eq`, `crossingSign_planeCircle`: the crossings.
* `Published2.SmallTranslate.isSmoothCircleIsotopy_shift`: the isotopy.
-/

open Set FloerAnalysis HeegaardFloer PlaneCircles
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

noncomputable section

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

namespace Published2.SmallTranslate

/-- The point `3 / 5 + (4 / 5) i` of the unit circle. -/
def upperPoint : Circle :=
  ⟨⟨3 / 5, 4 / 5⟩, mem_sphere_zero_iff_norm.2 (by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    norm_num)⟩

/-- The parameters at which the two circles meet. -/
theorem setOf_planeCircle_eq (a : ℂ) :
    {r : Circle × Circle | planeCircle a 1 r.1 = planeCircle (a + 6 / 5) 1 r.2} =
      {(upperPoint, -upperPoint⁻¹), (upperPoint⁻¹, -upperPoint)} := by
  have hu : ((upperPoint : ℂ).re = 3 / 5 ∧ (upperPoint : ℂ).im = 4 / 5) := ⟨rfl, rfl⟩
  ext ⟨u, v⟩
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, planeCircle_apply,
    OnePoint.coe_eq_coe, Complex.ofReal_one, one_mul, add_assoc, add_right_inj]
  have key : ∀ z z' : Circle, z = z' ↔ (z : ℂ).re = (z' : ℂ).re ∧ (z : ℂ).im = (z' : ℂ).im :=
    fun z z' => (Circle.ext_iff).trans Complex.ext_iff
  have h₁ := Circle.normSq_coe u
  have h₂ := Circle.normSq_coe v
  rw [Complex.normSq_apply] at h₁ h₂
  rw [Complex.ext_iff, key u, key v, key u, key v]
  simp only [Complex.add_re, Complex.add_im, Circle.coe_inv_eq_conj, Circle.coe_neg, Complex.neg_re,
    Complex.neg_im, Complex.conj_re, Complex.conj_im, hu]
  norm_num
  constructor
  · rintro ⟨h₃, h₄⟩
    rw [h₃, h₄] at h₁ ⊢
    have h₅ : (v : ℂ).re = -(3 / 5) := by linarith
    have h₆ : ((v : ℂ).im - 4 / 5) * ((v : ℂ).im + 4 / 5) = 0 := by
      rw [h₅] at h₂
      linarith
    rw [h₅]
    rcases mul_eq_zero.1 h₆ with h₇ | h₇
    · exact Or.inl ⟨⟨by norm_num, by linarith⟩, rfl, by linarith⟩
    · exact Or.inr ⟨⟨by norm_num, by linarith⟩, rfl, by linarith⟩
  · rintro (⟨⟨h₃, h₄⟩, h₅, h₆⟩ | ⟨⟨h₃, h₄⟩, h₅, h₆⟩) <;> rw [h₃, h₄, h₅, h₆] <;> norm_num

/-- The circles cross there with opposite signs. -/
theorem crossingSign_planeCircle (a b : ℂ) :
    crossingSign (planeCircle a 1) (planeCircle b 1) upperPoint (-upperPoint⁻¹) = 1 ∧
      crossingSign (planeCircle a 1) (planeCircle b 1) upperPoint⁻¹ (-upperPoint) = -1 := by
  have hs : ∀ s t : Circle, crossingSign (planeCircle a 1) (planeCircle b 1) s t =
      SignType.sign ((s : ℂ).re * (t : ℂ).im - (s : ℂ).im * (t : ℂ).re) := fun s t => by
    rw [crossingSign, velocity_planeCircle, velocity_planeCircle]
    congr 2
    simp
    ring
  have hu : ((upperPoint : ℂ).re = 3 / 5 ∧ (upperPoint : ℂ).im = 4 / 5) := ⟨rfl, rfl⟩
  constructor <;> rw [hs] <;>
    simp only [Circle.coe_inv_eq_conj, Circle.coe_neg, Complex.neg_re, Complex.neg_im,
      Complex.conj_re, Complex.conj_im, hu]
  · rw [sign_pos (by norm_num)]
    rfl
  · rw [sign_neg (by norm_num)]
    rfl

/-- The shift moves the first circle to the second, off every set that the moving circle misses. -/
theorem isSmoothCircleIsotopy_shift {avoid : Set (OnePoint ℂ)} (a : ℂ)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, Disjoint (range (planeCircle (a + (6 / 5 * t : ℝ)) 1)) avoid) :
    IsSmoothCircleIsotopy avoid (fun _ : Fin 1 => planeCircle a 1)
      fun _ : Fin 1 => planeCircle (a + 6 / 5) 1 := by
  refine ⟨fun _ p => planeCircle (a + (6 / 5 * p.1 : ℝ)) 1 p.2, fun _ => ?_, ?_, ?_, fun t ht =>
    ⟨fun _ => ⟨isSmoothEmbedding_planeCircle (a + (6 / 5 * t : ℝ)) one_ne_zero, h t ht⟩,
      fun i j hij => absurd (Subsingleton.elim i j) hij⟩⟩
  · exact contMDiff_movingCircle (c := fun t : ℝ => a + (6 / 5 * t : ℝ)) (r := fun _ => 1)
      (contDiff_const.add (Complex.ofRealCLM.contDiff.comp
        (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => 6 / 5 * t))) contDiff_const
  · simp [Function.comp_def]
  · simp [Function.comp_def]

end Published2.SmallTranslate

end

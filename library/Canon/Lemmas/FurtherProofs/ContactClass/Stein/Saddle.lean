/-
Coordinates near a critical point of a Lefschetz function.
-/
import Canon.Lemmas.Manifold.ComplexModel
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.LefschetzFlow

/-!
# Saddle coordinates

Near a critical point a Lefschetz function is the exponential of the product of two complex
coordinates.  In the coordinates `x`, `y` that a Lefschetz flow stretches and shrinks the exponent
is `‖x‖² - ‖y‖² + 2 i Re (conj x y)`.

## Main definition

* `FurtherProofs.ContactClass.saddleCoord φ q`: the coordinates of the point `q`.
-/

open scoped Manifold ContDiff ComplexConjugate Topology
open Set

noncomputable section

namespace FurtherProofs.ContactClass

variable {V : Type*} [TopologicalSpace V] {φ : OpenPartialHomeomorph V (ℂ × ℂ)}

/-- The coordinates of the point `q` in the chart `φ` that the flow stretches and shrinks. -/
def saddleCoord (φ : OpenPartialHomeomorph V (ℂ × ℂ)) (q : V) : ℂ × ℂ :=
  (((φ q).1 + conj (φ q).2) / 2, ((φ q).1 - conj (φ q).2) / (2 * Complex.I))

/-- The chart at the point with the coordinates `x`, `y`. -/
theorem apply_saddlePoint {x y : ℂ}
    (h : (x + Complex.I * y, conj x + Complex.I * conj y) ∈ φ.target) :
    φ (saddlePoint φ x y) = (x + Complex.I * y, conj x + Complex.I * conj y) :=
  φ.right_inv h

/-- The point with the coordinates `x`, `y` lies in the domain of the chart. -/
theorem saddlePoint_mem_source {x y : ℂ}
    (h : (x + Complex.I * y, conj x + Complex.I * conj y) ∈ φ.target) :
    saddlePoint φ x y ∈ φ.source :=
  φ.map_target h

/-- The coordinates of the point with the coordinates `x`, `y`. -/
theorem saddleCoord_saddlePoint {x y : ℂ}
    (h : (x + Complex.I * y, conj x + Complex.I * conj y) ∈ φ.target) :
    saddleCoord φ (saddlePoint φ x y) = (x, y) := by
  rw [saddleCoord, apply_saddlePoint h]
  simp only [map_add, map_mul, Complex.conj_conj, Complex.conj_I]
  refine Prod.ext (by ring) ?_
  field_simp
  ring

/-- The point with the coordinates of `q`. -/
theorem saddlePoint_saddleCoord {q : V} (h : q ∈ φ.source) :
    saddlePoint φ (saddleCoord φ q).1 (saddleCoord φ q).2 = q := by
  rw [saddlePoint, saddleCoord]
  refine Eq.trans (congrArg φ.symm (Prod.ext ?_ ?_)) (φ.left_inv h)
  · field_simp
    ring
  · simp only [map_div₀, map_add, map_sub, map_mul, Complex.conj_conj, Complex.conj_I,
      Complex.conj_ofNat]
    field_simp
    ring

/-- The exponent in the coordinates `x`, `y`. -/
theorem saddle_mul (x y : ℂ) : (x + Complex.I * y) * (conj x + Complex.I * conj y) =
    ((‖x‖ ^ 2 - ‖y‖ ^ 2 : ℝ) : ℂ) + (2 * (conj x * y).re : ℝ) * Complex.I := by
  have h1 : x * conj x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h2 : y * conj y = ((‖y‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h3 : conj x * y + x * conj y = ((2 * (conj x * y).re : ℝ) : ℂ) := by
    rw [← Complex.add_conj, map_mul, Complex.conj_conj]
  push_cast at h1 h2 h3 ⊢
  linear_combination h1 - h2 + Complex.I * h3 + y * conj y * Complex.I_sq

variable [ChartedSpace (ℂ × ℂ) V]

/-- The point depends smoothly on its coordinates. -/
theorem contMDiffAt_saddlePoint (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ × ℂ) ω V) {z : ℂ × ℂ}
    (h : (z.1 + Complex.I * z.2, conj z.1 + Complex.I * conj z.2) ∈ φ.target) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (fun z : ℂ × ℂ => saddlePoint φ z.1 z.2) z := by
  have h1 := (contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt (φ.open_target.mem_nhds h)
  have h2 : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ φ.symm
      (z.1 + Complex.I * z.2, conj z.1 + Complex.I * conj z.2) :=
    ⟨h1.1, (h1.2.restrict_scalars ℝ).of_le le_top⟩
  refine ContMDiffAt.comp (g := φ.symm) z h2 (ContDiffAt.contMDiffAt ?_)
  have hc : ContDiff ℝ ∞ (conj : ℂ → ℂ) := Complex.conjCLE.contDiff
  exact ((contDiff_fst.add (contDiff_const.mul contDiff_snd)).prodMk
    ((hc.comp contDiff_fst).add (contDiff_const.mul (hc.comp contDiff_snd)))).contDiffAt

/-- The coordinates are smooth functions. -/
theorem contMDiffAt_saddleCoord (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ × ℂ) ω V) {q : V}
    (h : q ∈ φ.source) : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (saddleCoord φ) q := by
  have h1 := (contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt (φ.open_source.mem_nhds h)
  have h2 : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ φ q :=
    ⟨h1.1, (h1.2.restrict_scalars ℝ).of_le le_top⟩
  have hc : ContDiff ℝ ∞ (conj : ℂ → ℂ) := Complex.conjCLE.contDiff
  refine ContMDiffAt.comp (g := fun z : ℂ × ℂ =>
    ((z.1 + conj z.2) / 2, (z.1 - conj z.2) / (2 * Complex.I))) q
      (ContDiff.contMDiff ?_).contMDiffAt h2
  exact ((contDiff_fst.add (hc.comp contDiff_snd)).div_const _).prodMk
    ((contDiff_fst.sub (hc.comp contDiff_snd)).div_const _)

end FurtherProofs.ContactClass

/-
Algebra of endomorphisms of frames and of lifts to SU(2).
-/
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Canon.Lemmas.TopologicalTheories.Excision.FrameHolonomy

/-!
# Endomorphisms of frames and lifts

The algebra of endomorphisms of three-space used in the change of frames of a bifold bundle, the
product rule for their partial derivatives, and the value of a lift at one point.

## Main results

* `GaugeAnalysis.isRotation_mul`: rotations form a monoid.
* `GaugeAnalysis.norm_le_one_of_isRotation`: their norm.
* `GaugeAnalysis.pderiv_mul_end`: the product rule.
* `GaugeAnalysis.lift_self`: a lift at one point.
-/

open scoped ContDiff Manifold Quaternion
open Set InstantonWeb

noncomputable section

namespace GaugeAnalysis

/-- A multiple of an endomorphism times another is the multiple of the product. -/
theorem smul_mul_end3 (c : ℝ) (a b : End3) : (c • a) * b = c • (a * b) :=
  ContinuousLinearMap.smul_comp c a b

/-- An endomorphism times a multiple of another is the multiple of the product. -/
theorem mul_smul_end3 (c : ℝ) (a b : End3) : a * (c • b) = c • (a * b) :=
  ContinuousLinearMap.comp_smul a c b

/-- A negative times an endomorphism is the negative of the product. -/
theorem neg_mul_end3 (a b : End3) : -a * b = -(a * b) := neg_mul a b

/-- An endomorphism times a negative is the negative of the product. -/
theorem mul_neg_end3 (a b : End3) : a * -b = -(a * b) := mul_neg a b

/-- The adjoint of a sum. -/
theorem star_add_end3 (a b : End3) : star (a + b) = star a + star b := star_add a b

/-- A product of rotations is a rotation. -/
theorem isRotation_mul {g h : End3} (hg : IsRotation g) (hh : IsRotation h) :
    IsRotation (g * h) := by
  refine ⟨?_, ?_⟩
  · rw [star_mul, mul_assoc, ← mul_assoc (star g), hg.1, one_mul, hh.1]
  · obtain ⟨-, hg⟩ := hg
    obtain ⟨-, hh⟩ := hh
    simp only [ContinuousLinearMap.det] at hg hh ⊢
    rw [show ((g * h : End3) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      (g : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘ₗ
        (h : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) from rfl, LinearMap.det_comp,
      hg, hh, one_mul]

/-- A rotation has norm at most one. -/
theorem norm_le_one_of_isRotation {v : End3} (hv : IsRotation v) : ‖v‖ ≤ 1 := by
  have h : ‖v‖ * ‖v‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self, hv.1]
    exact ContinuousLinearMap.norm_id_le
  nlinarith [norm_nonneg v]

variable {n : ℕ}

/-- The partial derivative of a product of endomorphisms. -/
theorem pderiv_mul_end {f g : Coord n → End3} {x : Coord n} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (μ : Fin n) :
    pderiv μ (fun y => f y * g y) x = pderiv μ f x * g x + f x * pderiv μ g x := by
  simp only [pderiv]
  rw [fderiv_fun_mul' hf hg]
  exact add_comm _ _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {P : BifoldBundle A} {R : Set M}

/-- The lift from a piece to itself at one point is one. -/
theorem lift_self (L : SpinLift P R) {p : A.Index × Set (Coord n)} (hp : p ∈ L.pieces)
    {x : Coord n} (hx : x ∈ p.2) : L.lift p p x x = 1 := by
  have h := L.lift_comp p hp p hp p hp x hx x hx x hx rfl rfl
  have hn : L.lift p p x x ≠ 0 := fun h0 => by
    simpa [h0] using (L.liftsRotation p hp p hp x hx x hx rfl).1
  exact mul_right_cancel₀ hn (by rw [h, one_mul])

end GaugeAnalysis

end

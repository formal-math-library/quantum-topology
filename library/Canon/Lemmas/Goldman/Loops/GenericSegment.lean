/-
Almost every segment from a given point is transversal to a closed curve in a chart.
-/
import Canon.Lemmas.Goldman.Loops.Velocity
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Generic segments

A segment from a point off a plane curve fails to be transversal to the curve only if it runs
into a critical value of `(u, λ) ↦ a + λ (Z u - a)`, and these form a null set.

* `Goldman.exists_transversal_segment`: endpoints of transversal segments are dense.
* `Goldman.exists_notMem_image`: the complement of a plane curve is dense.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff
open Diagram (planeDet)

noncomputable section

namespace Goldman

/-- The coordinates of the plane are differentiable. -/
theorem hasFDerivAt_coordinate (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => y i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt

/-- The image of the degenerate points of a differentiable map of the plane is null, so that
every nonempty open set has a point outside it. -/
theorem exists_notMem_image_of_not_injective
    {Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {Ψ' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hd : ∀ x ∈ K, HasFDerivAt Ψ (Ψ' x) x)
    (hinj : ∀ x ∈ K, ¬ Function.Injective (Ψ' x)) {N : Set (EuclideanSpace ℝ (Fin 2))}
    (hN : IsOpen N) (hne : N.Nonempty) : ∃ b ∈ N, b ∉ Ψ '' K := by
  by_contra! h
  have h0 : volume (Ψ '' K) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun x hx => (hd x hx).hasFDerivWithinAt) fun x hx => by
        rw [ContinuousLinearMap.det, LinearMap.det_eq_zero_iff_ker_ne_bot]
        exact fun h1 => hinj x hx (LinearMap.ker_eq_bot.1 h1)
  exact (hN.measure_pos volume hne).ne' (measure_mono_null h h0)

/-- The complement of a differentiable plane curve meets every nonempty open set. -/
theorem exists_notMem_image {Z : ℝ → EuclideanSpace ℝ (Fin 2)} {O : Set ℝ}
    (hZ : ∀ u ∈ O, DifferentiableAt ℝ Z u) {N : Set (EuclideanSpace ℝ (Fin 2))}
    (hN : IsOpen N) (hne : N.Nonempty) : ∃ b ∈ N, b ∉ Z '' O := by
  have hd : ∀ x ∈ {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ O}, HasFDerivAt (fun x => Z (x 0))
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv Z (x 0))).comp (EuclideanSpace.proj 0))
      x := fun x hx =>
    ((hZ _ hx).hasDerivAt.hasFDerivAt).comp x (hasFDerivAt_coordinate 0 x)
  obtain ⟨b, hb, hb'⟩ := exists_notMem_image_of_not_injective hd (fun x _ hinj => by
    have h := @hinj (EuclideanSpace.single 1 1) 0 (by simp)
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h) hN hne
  exact ⟨b, hb, fun ⟨u, hu, e⟩ => hb' ⟨EuclideanSpace.single 0 u, by simpa using hu, by simpa⟩⟩

/-- **Transversal segments are dense.**  Near any point there is a point `b` such that the
segment from `a` to `b` is transversal to the curve at every parameter in `(0, 1]`. -/
theorem exists_transversal_segment {Z : ℝ → EuclideanSpace ℝ (Fin 2)} {O : Set ℝ}
    (hZ : ∀ u ∈ O, DifferentiableAt ℝ Z u) (a : EuclideanSpace ℝ (Fin 2))
    {N : Set (EuclideanSpace ℝ (Fin 2))} (hN : IsOpen N) (hne : N.Nonempty) :
    ∃ b ∈ N, ∀ u ∈ O, ∀ σ : ℝ, σ ≠ 0 → Z u = a + σ • (b - a) →
      planeDet (b - a) (deriv Z u) ≠ 0 := by
  set K : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x 0 ∈ O ∧ planeDet (Z (x 0) - a) (deriv Z (x 0)) = 0} with hK
  have hd : ∀ x ∈ K, HasFDerivAt (fun x => a + x 1 • (Z (x 0) - a))
      (x 1 • ((ContinuousLinearMap.toSpanSingleton ℝ (deriv Z (x 0))).comp (EuclideanSpace.proj 0))
        + (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
          (Z (x 0) - a)) x := fun x hx =>
    ((hasFDerivAt_coordinate 1 x).smul
      ((((hZ _ hx.1).hasDerivAt.hasFDerivAt).comp x
        (hasFDerivAt_coordinate 0 x)).sub_const a)).const_add a
  have hninj : ∀ x ∈ K, ¬ Function.Injective
      (x 1 • ((ContinuousLinearMap.toSpanSingleton ℝ (deriv Z (x 0))).comp
          (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
        + (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
          (Z (x 0) - a)) := by
    intro x hx hinj
    obtain ⟨-, hdet⟩ := hx
    set v := Z (x 0) - a
    set d := deriv Z (x 0)
    -- a combination of the two columns vanishes
    have hcomb : ∀ c₀ c₁ : ℝ, (x 1 * c₀) • d + c₁ • v = 0 → c₀ = 0 ∧ c₁ = 0 := by
      intro c₀ c₁ h
      have := @hinj !₂[c₀, c₁] 0 (by simpa [smul_smul] using h)
      exact ⟨by simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) this,
        by simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) this⟩
    simp only [planeDet] at hdet
    by_cases hv : v = 0
    · simpa using (hcomb 0 1 (by simp [hv])).2
    · have hvi : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra! h
        exact hv (by ext i; fin_cases i <;> simp [h.1, h.2])
      rcases hvi with h | h
      · refine h (hcomb (v 0) (-(x 1 * d 0)) ?_).1
        ext i; fin_cases i <;> simp <;>
          first | ring1 | linear_combination (x 1) * hdet
      · refine h (hcomb (v 1) (-(x 1 * d 1)) ?_).1
        ext i; fin_cases i <;> simp <;>
          first | ring1 | linear_combination (-(x 1)) * hdet
  obtain ⟨b, hb, hb'⟩ := exists_notMem_image_of_not_injective hd hninj hN hne
  refine ⟨b, hb, fun u hu σ hσ he hdet => hb' ⟨!₂[u, σ⁻¹], ⟨by simpa using hu, ?_⟩, ?_⟩⟩
  · have : Z u - a = σ • (b - a) := by rw [he]; abel
    simp only [planeDet, Matrix.cons_val_zero, this, PiLp.smul_apply, smul_eq_mul] at hdet ⊢
    linear_combination σ * hdet
  · simp [he, smul_smul, hσ]

end Goldman

end

/-
Upward arcs at different heights one of which is killed.
-/
import Canon.Lemmas.QuantumTrace.SLn.Classical.SeparatedArcs

/-!
# Products of upward arcs one of which is killed

The class of upward arcs which lie wholly above one another is a product.  So an algebra map that
kills one of the arcs kills them all together.

## Main results

* `FurtherTheorems.SLnInjective.map_mk_riseWeb_eq_zero`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace FurtherTheorems.SLnInjective

open Skein Skein.RiseArcs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {o : Manifold.Orientation I S} {R : Type*} [CommRing R]
  {v : Rˣ} {n m : ℕ} {γ : Fin m → ℝ → S} {η : Fin m → ℝ → ℝ} {above : Fin m → Fin m → Prop}

/-- **A family of arcs at different levels is killed with each of its arcs.** -/
theorem map_mk_riseWeb_eq_zero {B : Type*} [Ring B] [Algebra R B]
    (φ : StatedSLnSkein n o R v →ₐ[R] B) (hγ : IsArcs I γ) (h : IsSeparated I γ η above)
    (s : Fin m → Bool → Fin n) {z : Fin m → ℝ} (hz : Function.Injective z)
    (hη : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, η j t = z j) (j₀ : Fin m)
    (h₀ : φ (StatedSLnSkein.mk o R v (riseWeb (hγ.comp fun _ : Fin 1 => j₀)
      (h.comp (Function.injective_of_subsingleton _)) fun _ => s j₀)) = 0) :
    φ (StatedSLnSkein.mk o R v (riseWeb hγ h s)) = 0 := by
  induction m with
  | zero => exact j₀.elim0
  | succ m ih =>
    obtain ⟨j₁, hj₁⟩ := Finite.exists_max z
    rw [mk_riseWeb_eq_mul o R v hγ h s j₁ fun j hj t ht t' ht' => by
      rw [hη j t' ht', hη j₁ t ht]
      exact lt_of_le_of_ne (hj₁ j) (hz.ne hj), map_mul]
    by_cases hj : j₀ = j₁
    · subst hj
      rw [h₀, zero_mul]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
      rw [ih (hγ.comp j₁.succAbove) (h.comp Fin.succAbove_right_injective)
        (fun i => s (j₁.succAbove i)) (hz.comp Fin.succAbove_right_injective)
        (fun i => hη (j₁.succAbove i)) i h₀, mul_zero]

end FurtherTheorems.SLnInjective

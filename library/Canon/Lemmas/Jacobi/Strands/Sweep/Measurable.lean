/-
Measurability and integrability of the integrands of a sweep.
-/
import Canon.Lemmas.Jacobi.Strands.Sweep.Crossing

/-!
# Measurable integrands of a sweep

The densities, transports and indicators of lying between two lines are measurable at measurable
levels, and functions bounded by the products of the bounds of the densities are integrable.

## Main results

* `Jacobi.Strands.Sweep.Field.IsFlat.integrable_single`
* `Jacobi.Strands.Sweep.Field.IsFlat.integrable_pair`
-/

open MeasureTheory Set

noncomputable section

namespace Jacobi.Strands.Sweep.Field

variable {ι A : Type*} {X : ι → Type*} {F : Field ι X A} [∀ i, MeasureSpace (X i)] [Ring A]
  [Algebra ℝ A] [Fintype ι] {U : Set (ℝ × ℝ)} {D : ℕ} {Z : Type*} [MeasurableSpace Z]

theorem measurable_sign : Measurable Real.sign :=
  Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

theorem abs_sign_le (r : ℝ) : |Real.sign r| ≤ 1 := by
  rcases Real.sign_apply_eq r with e | e | e <;> simp [e]

omit [∀ i, MeasureSpace (X i)] [Ring A] [Algebra ℝ A] [Fintype ι] in
theorem abs_inside_le (l c : ℝ × ℝ) (i : ι) (u : X i) (t : ℝ) : |F.inside l c i u t| ≤ 1 := by
  rw [inside]
  split_ifs <;> simp

namespace IsFlat

variable (h : F.IsFlat U D)
include h

theorem measurable_density_comp {i : ι} {t : Z → ℝ} {f : Z → X i} (ht : Measurable t)
    (hf : Measurable f) : Measurable fun z => F.density i (t z) (f z) :=
  (h.measurable_density i).comp (ht.prodMk hf)

theorem measurable_param_comp {i : ι} {t : Z → ℝ} {f : Z → X i} (ht : Measurable t)
    (hf : Measurable f) : Measurable fun z => F.param i (t z) (f z) :=
  (h.measurable_param i).comp (ht.prodMk hf)

theorem measurable_inside_comp (l c : ℝ × ℝ) {i : ι} {t : Z → ℝ} {f : Z → X i}
    (ht : Measurable t) (hf : Measurable f) :
    Measurable fun z => F.inside l c i (f z) (t z) := by
  have hp := h.measurable_param_comp ht hf
  unfold Field.inside lineAt
  exact Measurable.ite ((measurableSet_lt (by fun_prop) hp).inter
    (measurableSet_lt hp (by fun_prop))) measurable_const measurable_const

theorem measurable_transport_comp [∀ i, SigmaFinite (volume : Measure (X i))] (φ : A →ₗ[ℝ] ℝ)
    (N : ℕ) {t a b : Z → ℝ} (ht : Measurable t) (ha : Measurable a) (hb : Measurable b) :
    Measurable fun z => F.transport φ N (t z) (a z) (b z) :=
  (h.measurable_transport φ N).comp (ht.prodMk (ha.prodMk hb))

theorem measurable_crossTime_comp {i k : ι} {f : Z → X i} {g : Z → X k} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun z => F.crossTime (F.line i (f z)) k (g z) := by
  have h1 := (h.measurable_line i).comp hf
  have h2 := (h.measurable_line k).comp hg
  unfold Field.crossTime
  exact ((measurable_fst.comp h1).sub (measurable_fst.comp h2)).div
    ((measurable_snd.comp h2).sub (measurable_snd.comp h1))

/-- A function bounded by the bound of a density is integrable. -/
theorem integrable_single {i : ι} {f : X i → ℝ} (hf : Measurable f)
    (hb : ∃ C, ∀ (B : X i → ℝ), (∀ u t, |F.density i t u| ≤ B u) →
      (∀ u j, |F.size i u j| ≤ B u) → ∀ u, |f u| ≤ C * B u) : Integrable f := by
  obtain ⟨B, hB, hle⟩ := h.bound i
  obtain ⟨C, hC⟩ := hb
  exact (hB.const_mul C).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun u => hC B (fun u t => (hle u).1 t) (fun u j => (hle u).2 j) u)

/-- A function bounded by the product of two densities is integrable. -/
theorem integrable_pair [∀ i, SigmaFinite (volume : Measure (X i))] {i k : ι}
    {f : X i × X k → ℝ} (hf : Measurable f) (t s : X i × X k → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ q, |f q| ≤ C * (|F.density i (t q) q.1| * |F.density k (s q) q.2|)) :
    Integrable f ((volume : Measure (X i)).prod (volume : Measure (X k))) := by
  obtain ⟨B, hB, hle⟩ := h.bound i
  obtain ⟨B', hB', hle'⟩ := h.bound k
  refine ((hB.mul_prod hB').const_mul C).mono' hf.aestronglyMeasurable (ae_of_all _ fun q => ?_)
  refine (hb q).trans (mul_le_mul_of_nonneg_left ?_ hC)
  exact mul_le_mul ((hle q.1).1 _) ((hle' q.2).1 _) (abs_nonneg _)
    ((abs_nonneg _).trans ((hle q.1).1 0))

end IsFlat

end Jacobi.Strands.Sweep.Field

end

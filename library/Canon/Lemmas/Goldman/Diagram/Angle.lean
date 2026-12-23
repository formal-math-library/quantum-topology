/-
A cosine that separates the self-crossings of the curves of a diagram.
-/
import Canon.Lemmas.Goldman.Diagram.Heights
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Heights of a diagram from one cosine

Some of the curves of a diagram form a diagram.  As a diagram has finitely many crossings, one
cosine of the parameter takes different values on the two branches at every crossing of a curve
with itself.

## Main results

* `Goldman.IsDiagram.comp`: some of the curves of a diagram form a diagram.
* `Goldman.IsDiagram.exists_angle`: a cosine separates the self-crossings.
-/

open scoped Manifold ContDiff
open Set Function Module Real

noncomputable section

namespace Goldman

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

namespace IsDiagram

/-- Some of the curves of a diagram form a diagram. -/
theorem comp {n m : ℕ} {γ : Fin n → ℝ → F} (h : IsDiagram J γ) {e : Fin m → Fin n}
    (he : Injective e) : IsDiagram J (γ ∘ e) := by
  have hs : ∀ {i j : Fin m} {t t' : ℝ}, SameParam (e i) t (e j) t' ↔ SameParam i t j t' :=
    fun {i j t t'} => ⟨fun hh => ⟨he hh.1, hh.2⟩, fun hh => ⟨congrArg e hh.1, hh.2⟩⟩
  exact
    { contMDiff := fun i => h.contMDiff (e i)
      periodic := fun i => h.periodic (e i)
      velocity_ne_zero := fun i => h.velocity_ne_zero (e i)
      isInteriorPoint := fun i => h.isInteriorPoint (e i)
      transverse := fun i t j t' heq hne => h.transverse _ t _ t' heq (mt hs.1 hne)
      eq_or_eq := fun i t j t' l t'' h1 h2 hne =>
        (h.eq_or_eq _ t _ t' _ t'' h1 h2 (mt hs.1 hne)).imp hs.1 hs.1 }

/-- **A cosine separates the self-crossings**: some angle `θ` gives the two branches at every
crossing of a curve with itself different values of `cos (2 π (t - θ))`. -/
theorem exists_angle [IsManifold J ∞ F] [FiniteDimensional ℝ E] [T2Space F] {n : ℕ}
    {γ : Fin n → ℝ → F} (h : IsDiagram J γ) :
    ∃ θ : ℝ, ∀ i t t', γ i t = γ i t' → ¬ SameParam i t i t' →
      cos (2 * π * (t - θ)) ≠ cos (2 * π * (t' - θ)) := by
  set S : Set (ℝ × ℝ) := ⋃ i, {q | q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ γ i q.1 = γ i q.2 ∧
    ¬ SameParam i q.1 i q.2} with hS
  have hfin : S.Finite := Set.finite_iUnion fun i => h.finite_meetings i i 0 1
  have hbad : (⋃ q ∈ S, range fun k : ℤ => (q.1 + q.2 - k) / 2).Countable :=
    hfin.countable.biUnion fun q _ => countable_range _
  obtain ⟨θ, hθ⟩ := (hbad.dense_compl ℝ).nonempty
  refine ⟨θ, fun i t t' heq hne hcos => ?_⟩
  obtain ⟨h1, h2⟩ := h.fract_meeting heq hne
  have hmem : (Int.fract t, Int.fract t') ∈ S := mem_iUnion.2 ⟨i,
    ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, Int.fract_nonneg t',
      (Int.fract_lt_one t').le⟩, h1, h2⟩
  obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.1 hcos
  · refine hne ⟨rfl, k, ?_⟩
    have h3 : 2 * π * (t' - θ - (k + (t - θ))) = 0 := by rw [mul_sub, hk]; ring
    have h4 := (mul_eq_zero.1 h3).resolve_left Real.two_pi_pos.ne'
    linarith
  · refine hθ (mem_biUnion hmem ⟨k - ⌊t⌋ - ⌊t'⌋, ?_⟩)
    have h3 : 2 * π * (t' - θ - (k - (t - θ))) = 0 := by rw [mul_sub, hk]; ring
    have h4 := (mul_eq_zero.1 h3).resolve_left Real.two_pi_pos.ne'
    show (Int.fract t + Int.fract t' - ((k - ⌊t⌋ - ⌊t'⌋ : ℤ) : ℝ)) / 2 = θ
    simp only [Int.fract]
    push_cast
    linarith

end IsDiagram

end Goldman

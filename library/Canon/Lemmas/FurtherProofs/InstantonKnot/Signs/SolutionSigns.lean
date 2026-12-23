/-
Orientations of the linearised equations give signs to the solutions with all conditions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.Slice
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Fields

/-!
# The signs of solutions

An orientation of the linearised equations gives signs to the linearised problems with any
conditions.  They have the properties which the invariance of numbers of solutions uses.

## Main results

* `FurtherProofs.InstantonKnot.Orientation.signOf_eq_mul_relSign`: the signs of two operators with
  the same equation.
* `FurtherProofs.InstantonKnot.Orientation.eventually_signOf_eq`: the signs are locally constant.
* `FurtherProofs.InstantonKnot.Problem.Signs.isSign`: the signs of solutions.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter Module

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

section Operators

variable {E F Λ Φ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ] {Z : Type*} [TopologicalSpace Z]
  {D : Z → E →L[ℝ] F} (o : Orientation D) {z : Z} {A B : Λ × E →L[ℝ] F × Φ}

theorem continuous_bordered : Continuous (bordered : (Λ × E →L[ℝ] F × Φ) → _) :=
  continuous_const.clm_comp (continuous_id.clm_comp continuous_const)

/-- **The signs of two operators with the same equation** and different conditions. -/
theorem Orientation.signOf_eq_mul_relSign [CompleteSpace E] [CompleteSpace F]
    (hz : .fst ℝ F Φ ∘L A ∘L .inr ℝ Λ E = D z) (hA : A.IsInvertible) (hB : B.IsInvertible)
    (h : ∀ x, (B x).1 = (A x).1) : o.signOf z B = o.signOf z A * relSign A B := by
  have h1 : B - A ∈ approximable (Λ × E) (F × Φ) := by
    convert comp_mem_approximable (.inr ℝ F Φ) (mem_approximable_of_finiteDimensional
      (.snd ℝ F Φ ∘L (B - A)) (.inr inferInstance)) using 1
    refine ContinuousLinearMap.ext fun x => Prod.ext ?_ rfl
    exact sub_eq_zero.2 (h x)
  have h2 : .fst ℝ F Φ ∘L B ∘L .inr ℝ Λ E = D z :=
    (ContinuousLinearMap.ext fun x => h (0, x)).trans hz
  rw [signOf, signOf, o.sign_eq_mul_relSign ((corner_bordered _).trans hz)
    ((corner_bordered _).trans h2) (isInvertible_bordered hA) (isInvertible_bordered hB)]
  congr 1
  exact (sign_eq_relSign (isInvertible_bordered hA) (isInvertible_bordered hB)
    (bordered_sub_mem h1)).trans (relSign_bordered hA hB h1)

/-- **The signs are locally constant.** -/
theorem Orientation.eventually_signOf_eq (hz : .fst ℝ F Φ ∘L A ∘L .inr ℝ Λ E = D z)
    (hA : A.IsInvertible) : ∀ᶠ x : Z × (Λ × E →L[ℝ] F × Φ) in 𝓝 (z, A),
      .fst ℝ F Φ ∘L x.2 ∘L .inr ℝ Λ E = D x.1 → o.signOf x.1 x.2 = o.signOf z A := by
  have h1 := (continuous_fst.prodMk (continuous_bordered.comp continuous_snd)).continuousAt
    (x := (z, A)) |>.eventually (o.eventually_sign_eq ((corner_bordered A).trans hz)
      (isInvertible_bordered hA))
  exact h1.mono fun x hx hz => hx ((corner_bordered _).trans hz)

end Operators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] {𝒯 : Theory T V D}
  {Λ Φ Ψ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  [NormedAddCommGroup Ψ] [NormedSpace ℝ Ψ] {P : Problem 𝒯 Λ Φ} {Q : Problem 𝒯 Λ Ψ}
  {K : Set (Λ × (M → V))}

/-- The linearised problem without the last condition. -/
theorem Problem.IsLinearization.of_level {u : Λ → (M → V) → ℝ} {a : ℝ} {z : Λ × (M → V)}
    {L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ × ℝ} (h : (P.level u a).IsLinearization z L) :
    P.IsLinearization z
      ((ContinuousLinearMap.id ℝ (Lp D 2 T.volume)).prodMap (.fst ℝ Φ ℝ) ∘L L) := fun l J w hJ =>
  ⟨(h l J w hJ).1, (h l J w hJ).2.fst⟩

variable [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Ψ]

/-- **The signs of the solutions** of a problem `Q` with the same equation as `P` and any
conditions. -/
theorem Problem.Signs.isSign (o : P.Signs K) {S : Type*} [PseudoEMetricSpace S]
    {f : S → T.FieldSpace K} (hf : Continuous f)
    (hQ : ∀ {y L}, Q.IsLinearization (f y).1 L →
      .fst ℝ _ Ψ ∘L L ∘L .inr ℝ Λ _ = P.fieldOperator (f y).1) :
    Q.IsSign (fun y => (f y).1) o.sgn := by
  have hsgn (y : S) (A : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Ψ) :
      o.sgn (f y).1 A = o.signOf (f y) A := dif_pos (f y).2
  have hD {y : S} {L A : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Ψ}
      (hL : Q.IsLinearization (f y).1 L) (hA : ∀ x, (A x).1 = (L x).1) :
      .fst ℝ _ Ψ ∘L A ∘L .inr ℝ Λ _ = P.fieldOperator (f y).1 := by
    rw [← hQ hL]
    exact ContinuousLinearMap.ext fun x => hA (0, x)
  refine ⟨fun {y L A} hL hi hA => ?_, fun {y L A B} hL hA hB h h' => ?_, fun {z L A} hL hi hA => ?_⟩
  · rw [hsgn]
    exact o.sign_eq_one_or ((corner_bordered A).trans (hD hL hA)) (isInvertible_bordered hi)
  · rw [hsgn, hsgn]
    exact o.signOf_eq_mul_relSign (hD hL h) hA hB fun x => (h' x).trans (h x).symm
  · have h1 := o.eventually_signOf_eq (hD hL hA) hi
    have h2 : Tendsto (fun p : S × (Λ × 𝒯.bundle.jets) × (Λ × 𝒯.bundle.jets →L[ℝ]
        Lp D 2 T.volume × Ψ) => (f p.1, p.2.2)) (𝓝 (z, 0, A)) (𝓝 (f z, A)) :=
      ((hf.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)).continuousAt
    filter_upwards [h2.eventually h1] with p hp _ L' hL' hp'
    rw [hsgn, hsgn]
    exact hp (hD hL' hp')

end FurtherProofs.InstantonKnot

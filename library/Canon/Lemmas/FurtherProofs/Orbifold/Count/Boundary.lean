/-
The boundary of a family of solutions of dimension one, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Boundary
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Breaks
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Mean

/-!
# The boundary of a family of dimension one over orbifolds

The solutions of dimension one whose parameters satisfy `φ ≤ 0` form a curve.  Its ends are the
solutions with `φ = 0` and those which lose a trajectory at an end of the four-orbifold, at a given
late time.  Together they are the solutions at which one of finitely many functions has a given
value.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.boundaryFunction`: the functions which have
  given values at the boundary.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.isCondition_clock`: clocks are conditions.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.BreaksAtMostOnce.exists_forall_boundary`: the
  boundary.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.InstantonKnot (contDiff_window window window_eq_zero)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

open FurtherProofs.InstantonKnot.QuaternionBundle.Ends (boundaryValue)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε) {ρ R : ℝ}

/-- **Clocks are conditions.** -/
theorem isCondition_clock [T2Space M] [J.Boundaryless] [I.Boundaryless] {k : κ}
    (S : SliceTerm (N k).bundle) (hR : ρ < R) (Λ : Type*) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] :
    F.theory.IsCondition fun (_ : Λ) A => W.clock S ρ R A := by
  have hw : Continuous fun t => ε k * t - R := by fun_prop
  have h0 {t : ℝ} (ht : window ρ (ε k * t - R) ≠ 0) : |ε k * t - R| < ρ :=
    not_le.1 fun h => ht (window_eq_zero h)
  have hs {t : ℝ} (ht : t ∈ tsupport fun t => window ρ (ε k * t - R)) : |ε k * t - R| ≤ ρ :=
    closure_minimal (s := Function.support fun t => window ρ (ε k * t - R)) (fun t ht => (h0 ht).le)
      (isClosed_le hw.abs continuous_const) ht
  have hε : ε k = 1 ∨ ε k = -1 := mul_self_eq_one_iff.1 (W.sign_mul_self k)
  convert (W.toEnd k).isCondition_mean S (ρ := fun t => window ρ (ε k * t - R))
    (contDiff_window.comp (by fun_prop)) ?_ (fun t ht => ?_) Λ using 3 with l A
  · change ∫ t, window ρ (t - R) * S.function ((W.toEnd k).slice A (ε k * t)) =
      ∫ t, window ρ (ε k * t - R) * S.function ((W.toEnd k).slice A t)
    rcases hε with h | h
    · simp only [h, one_mul]
    · rw [← integral_neg_eq_self]
      simp only [h, neg_mul, one_mul, neg_neg]
  · refine .intro (isCompact_Icc (a := -(R + ρ)) (b := R + ρ)) fun t ht => by_contra fun h => ht ?_
    have h1 := abs_lt.1 (h0 h)
    rcases hε with h | h <;> rw [h] at h1 <;> constructor <;> linarith
  · have h1 := abs_le.1 (hs ht)
    change 0 < ε k * t
    linarith

variable [I.Boundaryless] [J.Boundaryless] {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {P : Problem F.theory Λ Φ} {x : ∀ k, (N k).CriticalClass}

/-- The functions of which one has a given value at the boundary of the family: the clocks and, on
the scale `δ`, the function `φ` of the parameters. -/
def boundaryFunction (S : ∀ k, SliceTerm (N k).bundle) (ρ R : ℝ) (φ : Λ → ℝ) (δ : ℝ) :
    Option κ → Λ → (M → FormSpace) → ℝ
  | none, l, _ => φ l / δ
  | some k, _, A => W.clock (S k) ρ R A

variable {W} {S : ∀ k, SliceTerm (N k).bundle} {φ : Λ → ℝ} {c : ℝ}

open Classical in
/-- **The boundary of a family of dimension one**: the functions have their values at one place at a
time, and inside the family is compact. -/
theorem BreaksAtMostOnce.exists_forall_boundary [T2Space M] [Finite κ]
    (h : W.BreaksAtMostOnce P {l | φ l ≤ c} x) (hc : 0 < c)
    (hS : ∀ k, (N k).IsClock (S k) (x k)) (hρ : 2 < ρ) (hφ : ContDiff ℝ ∞ φ)
    (h0 : ∀ k s, ∀ z ∈ P.solutions (W.ofDimension P (Function.update x k s) 0), φ z.1 ≠ 0) :
    ∃ δ > 0, ∃ R₀, ∀ R ≥ R₀, (∀ i, F.theory.IsCondition (W.boundaryFunction S ρ R φ δ i)) ∧
      (∀ z ∈ P.solutions {z | z ∈ W.ofDimension P x 1 ∧ φ z.1 < δ}, ∀ i,
        boundaryValue κ ρ i - 1 ≤ W.boundaryFunction S ρ R φ δ i z.1 z.2 →
          ∀ j ≠ i, W.boundaryFunction S ρ R φ δ j z.1 z.2 < boundaryValue κ ρ j - 1) ∧
      ∀ z : ℕ → Λ × (M → FormSpace),
        (∀ n, z n ∈ P.solutions {z | z ∈ W.ofDimension P x 1 ∧ φ z.1 < δ} ∧
          ∀ i, W.boundaryFunction S ρ R φ δ i (z n).1 (z n).2 ≤ boundaryValue κ ρ i) →
        ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ z' : Λ × (M → FormSpace),
          Tendsto (fun n => (z (ψ n)).1) atTop (𝓝 z'.1) ∧ W.IsConverging P x (z ∘ ψ) z' := by
  obtain ⟨R₀, δ, hδ, h1⟩ := h.exists_forall_clock (isClosed_le hφ.continuous continuous_const) hS hρ
    (c := 0) hφ.continuous fun k s z hz _ => h0 k s z hz
  have hm : 0 < min δ c := lt_min hδ hc
  refine ⟨min δ c, hm, max R₀ (ρ + 1), fun R hR => ⟨fun i => ?_, fun z hz i hi j hj => ?_,
    fun z hz => ?_⟩⟩
  · cases i with
    | none => exact F.theory.isCondition_of_contDiff (hφ.div_const _)
    | some k => exact W.isCondition_clock (S k) (by linarith [le_max_right R₀ (ρ + 1)]) Λ
  · have hzU : φ z.1 ≤ c := hz.2.2.le.trans (min_le_right _ _)
    have h2 (k) (hk : ρ - 1 ≤ W.clock (S k) ρ R z.2) :=
      (h1 R ((le_max_left _ _).trans hR)).1 z ⟨hz.1, hz.2.1⟩ hzU k hk
    simp only [sub_zero] at h2
    cases i with
    | none =>
      cases j with
      | none => exact absurd rfl hj
      | some k =>
        have h3 : -min δ c ≤ φ z.1 := by
          have := (le_div_iff₀ hm).1 hi
          simpa [boundaryValue] using this
        by_contra! h4
        exact (h2 k h4).1.not_ge (abs_le.2 ⟨(neg_le_neg (min_le_left _ _)).trans h3,
          hz.2.2.le.trans (min_le_left _ _)⟩)
    | some i =>
      cases j with
      | none =>
        change φ z.1 / min δ c < 0 - 1
        rw [div_lt_iff₀ hm]
        rcases lt_abs.1 (h2 i hi).1 with h3 | h3
        · exact absurd (h3.trans hz.2.2) (min_le_left _ _).not_gt
        · linarith [min_le_left δ c]
      | some j => exact (h2 i hi).2 j fun hij => hj (congrArg some hij)
  · exact (h1 R ((le_max_left _ _).trans hR)).2 z fun n => ⟨⟨(hz n).1.1, (hz n).1.2.1⟩,
      (hz n).1.2.2.le.trans (min_le_right _ _), fun k => (hz n).2 (some k)⟩

end FurtherProofs.Orbifold.QuaternionBundle.Ends

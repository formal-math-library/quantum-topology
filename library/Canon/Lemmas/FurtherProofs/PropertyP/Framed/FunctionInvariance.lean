/-
The function of a slice term under gauge transformations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.GradientBound
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Solution

/-!
# Gauge invariance of the function of a slice term

A gauge transformation changes the function whose gradient is a slice term by a constant, as the
gradient is equivariant.  Iterated gauge transformations give its multiples, so it is zero if the
function is bounded.

## Main results

* `FurtherProofs.PropertyP.SliceTerm.function_gaugeTransform`
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold Filter MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N] [CompactSpace N] {G : Type*} [Group G] [MulAction G N]
  {q : G → ℍ[ℝ]} {f : Fin 3 → (y : N) → TangentSpace J y} {hf : IsLocalFrameOn J E ∞ f univ}
  {S : SliceTerm hf q} {A : Fin 3 → N → ℍ[ℝ]} {u : N → ℍ[ℝ]}

/-- The change of the function of a slice term under a gauge transformation does not depend on the
connection. -/
theorem SliceTerm.function_gaugeTransform_sub (ht : IsTwist f q) (hA : IsConnection J q A)
    (hu : u ∈ gaugeGroup J q) : S.function (gaugeTransform f u A) - S.function A =
      S.function (gaugeTransform f u 0) := by
  set z : Fin 3 → N → ℍ[ℝ] := 0
  have h0 : IsConnection J q z := fun i => ⟨contMDiff_const, fun _ => rfl, fun g x => by simp [z]⟩
  have hu0 := h0.gaugeTransform ht hf hu
  set a : Fin 3 → N → ℍ[ℝ] := gaugeTransform f u A - gaugeTransform f u z
  have ha : IsConnection J q a := by
    simpa [a, sub_eq_add_neg] using ((hA.gaugeTransform ht hf hu).line hu0).isConnection (-1)
  have haA : ∀ i y, a i y = (u y)⁻¹ * A i y * u y := fun i y => by simp [a, z, gaugeTransform]
  have hs : ∀ s : ℝ, gaugeTransform f u z + s • a = gaugeTransform f u (z + s • A) := fun s =>
    funext fun i => funext fun y => by simp [haA, z, gaugeTransform, add_comm]
  have h1 (s : ℝ) := (S.hasDerivAt_function_line hu0 ha s).sub (S.hasDerivAt_function_line h0 hA s)
  have h2 := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt)
    (fun s => (h1 s).deriv.trans ?_) 1 0
  · simpa [a, z, function_zero] using h2
  rw [sub_eq_zero]
  refine integral_congr_ae (.of_forall fun y => Finset.sum_congr rfl fun i _ => ?_)
  rw [hs, S.toFun_gaugeTransform ht ((h0.line hA).isConnection s) hu, haA, inner_conj (hu.2.1 y)]

/-- **The function of a slice term is invariant** under gauge transformations if it is bounded. -/
theorem SliceTerm.function_gaugeTransform (ht : IsTwist f q) {β : ℝ}
    (hβ : ∀ A, IsConnection J q A → |S.function A| ≤ β) (hA : IsConnection J q A)
    (hu : u ∈ gaugeGroup J q) : S.function (gaugeTransform f u A) = S.function A := by
  have h0 : IsConnection J q (0 : Fin 3 → N → ℍ[ℝ]) := fun i =>
    ⟨contMDiff_const, fun _ => rfl, fun g x => by simp⟩
  rw [← sub_eq_zero, function_gaugeTransform_sub ht hA hu]
  set c := S.function (gaugeTransform f u 0)
  have h1 : ∀ n : ℕ, S.function (gaugeTransform f (u ^ n) 0) = n * c := fun n => by
    induction n with
    | zero => simp [gaugeTransform_one, function_zero]
    | succ n ih =>
      have hn := pow_mem hu n
      have h2 := function_gaugeTransform_sub (S := S) ht (h0.gaugeTransform ht hf hn) hu
      rw [← gaugeTransform_mul (hn.1.mdifferentiable (by simp)) (hu.1.mdifferentiable (by simp))
        (ne_zero_of_mem_gaugeGroup hn), ← pow_succ, ih] at h2
      push_cast
      linarith
  by_contra hc
  obtain ⟨n, hn⟩ := exists_nat_gt (β / |c|)
  rw [div_lt_iff₀ (abs_pos.2 hc)] at hn
  have h2 := hβ _ (h0.gaugeTransform ht hf (pow_mem hu n))
  rw [h1, abs_mul, Nat.abs_cast] at h2
  exact hn.not_ge h2

end FurtherProofs.PropertyP

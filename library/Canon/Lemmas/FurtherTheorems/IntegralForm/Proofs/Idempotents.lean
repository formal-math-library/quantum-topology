/-
The space of a surface with coloured banded points, made with the Jones–Wenzl idempotents.
-/
import Canon.Lemmas.FurtherTheorems.IntegralForm.Proofs.GluingForm

/-!
# The space of a surface with coloured points, made with idempotents

A banded point of colour `c` is `c` parallel points with the Jones–Wenzl idempotent `f_c` next to
them.  `WRT.PointStateSpace` puts the idempotents in by dividing out the turnbacks.  Here they are
put in by hand, and the space is that of the combinations of 3-manifolds modulo those which `θ_p`
cannot tell from zero once every cable has its idempotent.

## Main results

* `FurtherTheorems.IntegralForm.mem_pointKernel_iff`: a combination orthogonal to the turnbacks has the
  vector zero exactly if `θ_p` cannot tell it from zero.
* `FurtherTheorems.IntegralForm.exists_idempotents`: the two constructions agree.
-/

open BordismB WRT WRT.PointStateSpace
open WRT.PointFilling (Test testValue testEval)

namespace FurtherTheorems.IntegralForm

variable {p : ℕ} {A : ℂˣ} {S : ExtendedSurface} {P : BandedPoints S}

/-- A combination which every test kills is one that `θ_p` cannot tell from zero. -/
theorem mem_pointKernel_of_testEval (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    {a : PointFilling P →₀ ℂ} (h : ∀ t : Test P, testEval p A t a = 0) : a ∈ pointKernel p A P := by
  simp only [pointKernel, Submodule.mem_iInf, LinearMap.mem_ker]
  intro E' N K z
  have hz : z.1 = testValue p A (⟨E', N, K⟩ : Test P) := funext fun F => by
    rcases z.2 F with hF | ⟨hF, hF0⟩
    · exact (PointFilling.testValue_eq hp hA (t := ⟨E', N, K⟩) hF).symm
    · rw [hF0, PointFilling.testValue_eq_zero (t := (⟨E', N, K⟩ : Test P)) hF]
  rw [hz]
  exact h ⟨E', N, K⟩

variable (hp : p.Prime) (hodd : Odd p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
  (hP : ∀ i, P.colour i + 2 ≤ p)

include hp hodd hA hP

/-- A combination orthogonal to the turnbacks has the vector zero exactly if `θ_p` cannot tell it
from zero. -/
theorem mem_pointKernel_iff {a : PointFilling P →₀ ℂ} (ha : a ∈ lifts p A P) :
    a ∈ pointKernel p A P ↔ mkLinear p A P a = 0 := by
  have hp3 := three_le_of_odd_prime hp hodd
  refine ⟨fun h => (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_left h), fun h =>
    mem_pointKernel_of_testEval hp3 hA fun t => ?_⟩
  obtain ⟨G, rfl⟩ := reversedTest_surjective t
  obtain ⟨b, hb, hbG⟩ := exists_orthogonal hp hodd hA hP (mk p A G)
  have h1 : pairWith p A a (Finsupp.single G 1) = 0 := by
    rw [pairWith_congr hp hodd hA hP ha ha rfl
      (show mkLinear p A P (Finsupp.single G 1) = mkLinear p A P b by
        rw [mkLinear_single, one_smul, hbG]), ← conj_pairWith_eq hp hodd hA]
    obtain ⟨Y, hY⟩ := exists_descent hb
    rw [← hY, h, map_zero, map_zero]
  rw [← conj_pairWith_eq hp hodd hA, map_eq_zero] at h1
  simpa [pairWith] using h1

/-- **The construction with the Jones–Wenzl idempotents.**  Idempotents can be put next to the cables
of all 3-manifolds: there is a linear map `e` of combinations of 3-manifolds with tangles whose
values pair to zero with all turnbacks and which, up to what `θ_p` cannot tell from zero, changes
combinations by turnbacks only, kills turnbacks and keeps what `θ_p` cannot tell from zero.  So the
combinations with the vector zero are those that `θ_p` cannot tell from zero once the idempotents are
put in. -/
theorem exists_idempotents :
    ∃ e : (PointFilling P →₀ ℂ) →ₗ[ℂ] PointFilling P →₀ ℂ,
      (∀ x (T : PointFilling P), T.HasTurnback → ∀ v : PointFilling P → ℂ,
        (∀ F : PointFilling P, F.IsGluedValue p A T.2.1.reverse T.2.2.1 (v F)) →
          Finsupp.linearCombination ℂ v (e x) = 0) ∧
      (∀ x, x - e x ∈ pointKernel p A P ⊔ turnbackSpan P) ∧
      (∀ T : PointFilling P, T.HasTurnback → e (Finsupp.single T 1) ∈ pointKernel p A P) ∧
      (∀ x ∈ pointKernel p A P, e x ∈ pointKernel p A P) ∧
      ∀ x, mkLinear p A P x = 0 ↔ e x ∈ pointKernel p A P := by
  have hp3 := three_le_of_odd_prime hp hodd
  choose f hf hfG _ using exists_integral_lift hp hodd hA hP
  let e : (PointFilling P →₀ ℂ) →ₗ[ℂ] PointFilling P →₀ ℂ := Finsupp.linearCombination ℂ f
  have he : ∀ x, e x ∈ lifts p A P := fun x =>
    Submodule.sum_mem _ fun G _ => Submodule.smul_mem _ _ (hf G)
  have hx : ∀ x, mkLinear p A P (e x) = mkLinear p A P x := fun x => by
    induction x using Finsupp.induction_linear with
    | zero => rw [map_zero]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | single F c => rw [Finsupp.linearCombination_single, map_smul, hfG, mkLinear_single]
  have hker : ∀ x, mkLinear p A P x = 0 ↔ x ∈ pointKernel p A P ⊔ turnbackSpan P := fun x =>
    Submodule.Quotient.mk_eq_zero _
  have hiff : ∀ x, mkLinear p A P x = 0 ↔ e x ∈ pointKernel p A P := fun x => by
    rw [mem_pointKernel_iff hp hodd hA hP (he x), hx]
  refine ⟨e, fun x T hT v hv => ?_, fun x => ?_, fun T hT => ?_, fun x h => ?_, hiff⟩
  · have h := he x T hT
    rw [← conj_pairWith_eq hp hodd hA, map_eq_zero] at h
    rw [show v = testValue p A (reversedTest T) from funext fun F =>
      (PointFilling.testValue_eq hp3 hA (t := reversedTest T) (hv F)).symm]
    simpa [pairWith, testEval] using h
  · rw [← hker, map_sub, hx, sub_self]
  · exact (hiff _).1 ((hker _).2 (Submodule.mem_sup_right (Finsupp.single_mem_supported _ _ hT)))
  · exact (hiff _).1 ((hker _).2 (Submodule.mem_sup_left h))

end FurtherTheorems.IntegralForm

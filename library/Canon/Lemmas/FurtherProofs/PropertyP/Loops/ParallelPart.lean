/-
The transport along a path and parallel functions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.ParallelLine
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.LayerTerm
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Perturbation

/-!
# Parallel functions along a path

A function `n` on a path is parallel for `b` if it solves `n' = n b - b n`.  The change of the
transport in the direction of a multiple of `n` is given by the integral of the factor.

## Main results

* `FurtherProofs.PropertyP.IsImaginaryPath.re_transportDeriv_mul`: the part of the first variation
  along a parallel function.
* `FurtherProofs.PropertyP.IsImaginaryPath.transport_add_smul`: the transport of a path plus a
  multiple of a parallel function.
-/

open scoped ContDiff Manifold Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP.IsImaginaryPath

variable {b a n : ℝ → ℍ[ℝ]} {f : ℝ → ℝ} (hb : IsImaginaryPath b)
  (hn : ∀ s, HasDerivAt n (n s * b s - b s * n s) s)
include hb hn

theorem mul_transport (s : ℝ) : n s * transport b s = transport b s * n 0 := by
  have h := hb.eq_transport_mul (u := fun s => n s * transport b s) (fun s => by
    refine ((hn s).mul (hasDerivAt_transport hb.continuous s)).congr_deriv ?_
    noncomm_ring) s
  simpa [transport_zero hb.continuous] using h

theorem dressed_smul (s : ℝ) : dressed b (fun s => f s • n s) s = f s • n 0 := by
  rw [dressed, mul_smul_comm, smul_mul_assoc, mul_assoc, hb.mul_transport hn, ← mul_assoc,
    hb.star_mul_transport, one_mul]

/-- **The first variation along a parallel function**, if the transport is real. -/
theorem re_transportDeriv_mul (ha : IsImaginaryPath a) {σ : ℝ} (hσ : transport b 1 = σ) :
    (transportDeriv b a * n 0).re = -(σ * ∫ s in (0 : ℝ)..1, (a s * n s).re) := by
  have h1 : ∀ s, realPart (dressed b a s * n 0) = (a s * n s).re := fun s => by
    have h2 : dressed b a s * n 0 = star (transport b s) * (a s * n s * transport b s) := by
      rw [dressed, mul_assoc, ← hb.mul_transport hn]
      simp only [mul_assoc]
    rw [realPart_apply, h2, re_mul_comm, mul_assoc, hb.transport_mul_star, mul_one]
  have h2 := (realPart.comp ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip
    (n 0))).intervalIntegral_comp_comm (μ := volume)
      ((hb.dress ha).continuous.intervalIntegrable 0 1)
  have h3 : (∫ s in (0 : ℝ)..1, realPart (dressed b a s * n 0)) =
      ((∫ s in (0 : ℝ)..1, dressed b a s) * n 0).re := h2
  simp only [h1] at h3
  rw [transportDeriv, hσ, Quaternion.coe_mul_eq_smul, neg_mul, smul_mul_assoc, Quaternion.re_neg,
    Quaternion.re_smul, smul_eq_mul, h3]

/-- **The transport of a path plus a multiple of a parallel function.** -/
theorem transport_add_smul (hn0 : ∀ s, (n s).re = 0) (hf : Continuous f) :
    transport (b + fun s => f s • n s) 1 =
      transport b 1 * NormedSpace.exp ((-∫ s in (0 : ℝ)..1, f s) • n 0) := by
  have hnc : Continuous n := continuous_iff_continuousAt.2 fun s => (hn s).continuousAt
  have ha : IsImaginaryPath fun s => f s • n s := ⟨hf.smul hnc, fun s => by simp [hn0]⟩
  have hm : IsImaginaryPath fun s => f s • n 0 := ⟨hf.smul continuous_const, fun s => by simp [hn0]⟩
  have h1 := hm.eq_transport_mul
    (u := fun s => NormedSpace.exp ((-∫ r in (0 : ℝ)..s, f r) • n 0)) (fun s => by
      refine ((hasDerivAt_exp_smul_const' (n 0) _).scomp s
        (hf.integral_hasStrictDerivAt 0 s).hasDerivAt.neg).congr_deriv ?_
      rw [neg_smul, smul_mul_assoc]
      rfl) 1
  rw [hb.transport_add ha, funext (hb.dressed_smul hn), h1]
  simp

/-- If the transports of a path plus all multiples of a parallel function are signs, then they are
equal. -/
theorem transport_add_smul_eq (hn0 : ∀ s, (n s).re = 0) (hf : Continuous f)
    (h : ∀ r : ℝ, transport (b + fun s => (r * f s) • n s) 1 = 1 ∨
      transport (b + fun s => (r * f s) • n s) 1 = -1) (r : ℝ) :
    transport (b + fun s => (r * f s) • n s) 1 = transport b 1 := by
  let E : ℝ → ℍ[ℝ] := fun r => NormedSpace.exp ((-(r * ∫ s in (0 : ℝ)..1, f s)) • n 0)
  have h1 : ∀ r, transport (b + fun s => (r * f s) • n s) 1 = transport b 1 * E r := fun r => by
    rw [hb.transport_add_smul hn hn0 (f := fun s => r * f s) (continuous_const.mul hf),
      intervalIntegral.integral_const_mul]
  have h2 : ∀ r s, E (r + s) = E r * E s := fun r s => by
    let +nondep : NormedAlgebra ℚ ℍ[ℝ] := .restrictScalars ℚ ℝ ℍ[ℝ]
    rw [← NormedSpace.exp_add_of_commute (((Commute.refl (n 0)).smul_left _).smul_right _),
      ← add_smul, ← neg_add, ← add_mul]
  have h0 : transport b 1 = 1 ∨ transport b 1 = -1 := by
    have h0 := h 0
    simp only [zero_mul, zero_smul] at h0
    rwa [show (b + fun _ => 0) = b from add_zero b] at h0
  have h3 : ∀ r, E r * E r = 1 := fun r => by
    have h4 := h r
    rw [h1] at h4
    rcases h0 with h0 | h0 <;> rcases h4 with h4 | h4 <;> rw [h0] at h4
    · rw [← one_mul (E r), h4, mul_one]
    · rw [← one_mul (E r), h4, neg_mul_neg, mul_one]
    · rw [← neg_mul_neg, ← neg_one_mul, h4, mul_one]
    · rw [← neg_mul_neg, ← neg_one_mul, h4, neg_mul_neg, mul_one]
  rw [h1, ← add_halves r, h2, h3, mul_one]

end FurtherProofs.PropertyP.IsImaginaryPath

namespace FurtherProofs.PropertyP.LoopLayer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {e : Fin 3 → (x : N) → TangentSpace I x} {G : Type*} [Group G] [MulAction G N]
  {he : IsLocalFrameOn I E ∞ e univ} {q : G → ℍ[ℝ]} {L : LoopLayer he q} {x : N}
  {A a : Fin 3 → N → ℍ[ℝ]} {n : N → ℍ[ℝ]} {ε : G → ℝ}

/-- A parallel function along a loop. -/
theorem hasDerivAt_parallel (hn : IsParallelFunction e A n) (hx : x ∈ L.region) (s : ℝ) :
    HasDerivAt (fun s => n (L.flow s x))
      (n (L.flow s x) * L.along A x s - L.along A x s * n (L.flow s x)) s :=
  (L.hasDerivAt_comp_flow hx s (hn.contMDiff.mdifferentiable (by simp) _)).congr_deriv (by
    rw [hn.frameDeriv_eq, along, smul_sub, mul_smul_comm, smul_mul_assoc])

variable (hA : IsConnection I q A) (ha : IsConnection I q a) (hx : x ∈ L.region)
include hA ha hx

/-- The part along a parallel function of the first variation of a real holonomy. -/
theorem re_holonomyDeriv_mul (hn : IsParallelFunction e A n) {σ : ℝ} (hσ : L.holonomy A x = σ) :
    (L.holonomyDeriv A a x * n x).re =
      -(σ * ∫ s in (0 : ℝ)..1, (L.along a x s * n (L.flow s x)).re) := by
  have h := (isImaginaryPath_along hA hx).re_transportDeriv_mul (hasDerivAt_parallel hn hx)
    (isImaginaryPath_along ha hx) hσ
  rwa [L.flow_zero hx] at h

/-- The holonomy does not change with the part of a form along a parallel function, if the integral
of this part vanishes. -/
theorem holonomy_add_partAlong (hn : IsParallelLine e A q ε n)
    (h : ∫ s in (0 : ℝ)..1, (L.along a x s * n (L.flow s x)).re = 0) (r : ℝ) :
    L.holonomy (A + r • partAlong n a) x = L.holonomy A x := by
  have h1 : L.along (A + r • partAlong n a) x = L.along A x +
      fun s => (r * (L.along a x s * n (L.flow s x)).re) • n (L.flow s x) := by
    rw [along_add, along_smul]
    refine congrArg _ (funext fun s => ?_)
    simp only [Pi.smul_apply, along, partAlong, smul_mul_assoc, Quaternion.re_smul, smul_smul,
      smul_eq_mul]
  have hnc : Continuous fun s => n (L.flow s x) :=
    hn.isParallelFunction.contMDiff.continuous.comp (L.continuous_flow hx)
  rw [holonomy, h1]
  refine ((isImaginaryPath_along hA hx).transport_add_smul
    (hasDerivAt_parallel hn.isParallelFunction hx) (fun s => hn.re_eq_zero _)
    (f := fun s => r * (L.along a x s * n (L.flow s x)).re) (continuous_const.mul
      (realPart.continuous.comp ((isImaginaryPath_along ha hx).continuous.mul hnc)))).trans ?_
  rw [intervalIntegral.integral_const_mul, h, mul_zero, neg_zero, zero_smul, NormedSpace.exp_zero,
    mul_one]
  rfl

end FurtherProofs.PropertyP.LoopLayer

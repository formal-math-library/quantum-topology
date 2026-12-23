/-
The holonomies round loops near a connection with a trivialisation.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.Trivialisation
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.Hessian
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.ParallelPart

/-!
# Loops and trivialisations

The rotations of a trivialisation undo the parallel transport along the loops of a layer.  If the
holonomies are a sign, the rotations carry their first variation to that at the trivial connection,
up to the sign.

## Main results

* `FurtherProofs.PropertyP.LoopLayer.apply_termDeriv`: the derivative of the gradient.
-/

open scoped ContDiff Manifold Quaternion
open Set Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP.LoopLayer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {e : Fin 3 → (x : N) → TangentSpace I x} {G : Type*} [CommGroup G] [MulAction G N]
  {he : IsLocalFrameOn I E ∞ e univ} {q : G → ℍ[ℝ]} {L : LoopLayer he q} {x : N}
  {A a : Fin 3 → N → ℍ[ℝ]} {T : N → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

variable (hT : IsTrivialisation I e q A univ T) (hA : IsConnection I q A) (hx : x ∈ L.region)
include hT hA hx

/-- The rotations undo the transport along a loop. -/
theorem apply_dressed (a : ℝ → ℍ[ℝ]) (s : ℝ) :
    T x (dressed (L.along A x) a s) = T (L.flow s x) (a s) := by
  set b := L.along A x
  have hb : IsImaginaryPath b := isImaginaryPath_along hA hx
  have hTd : ∀ y, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) T y := fun y =>
    (hT.contMDiffOn.contMDiffAt Filter.univ_mem).mdifferentiableAt (by simp)
  have h1 : ∀ (w : ℍ[ℝ]) (s : ℝ), HasDerivAt (fun s => T (L.flow s x)
      (transport b s * w * star (transport b s))) 0 s := fun w s => by
    have h2 : ∀ v, (L.speed • frameDeriv e L.direction T (L.flow s x)) v =
        T (L.flow s x) ⁅b s, v⁆ := fun v => by
      have h := frameDeriv_clm_apply e L.direction (ContinuousLinearMap.apply ℝ ℍ[ℝ] v)
        (hTd (L.flow s x))
      refine (congrArg (L.speed • ·) (h.symm.trans
        (hT.frameDeriv_eq L.direction (L.flow s x) (mem_univ _) v))).trans ?_
      rw [← map_smul, Ring.lie_def, Ring.lie_def, smul_sub, ← smul_mul_assoc, ← mul_smul_comm]
      rfl
    have h3 := hasDerivAt_transport hb.continuous s
    refine ((L.hasDerivAt_comp_flow hx s (hTd _)).clm_apply ((h3.mul_const w).mul
      (conjugation.hasFDerivAt.comp_hasDerivAt s h3))).congr_deriv ?_
    have h4 : star (b s) = -b s := Quaternion.star_eq_neg.2 (hb.re s)
    rw [h2, ← map_add, conjugation_apply, star_neg, star_mul, h4, Ring.lie_def]
    refine (congrArg _ ?_).trans (map_zero (T (L.flow s x)))
    simp only [Pi.mul_apply, Function.comp_apply, conjugation_apply]
    noncomm_ring
  have h2 := is_const_of_deriv_eq_zero (fun r => (h1 (dressed b a s) r).differentiableAt)
    (fun r => (h1 (dressed b a s) r).deriv) 0 s
  have h3 : transport b s * dressed b a s * star (transport b s) = a s := by
    have h4 := hb.transport_mul_star s
    calc _ = transport b s * star (transport b s) * a s *
          (transport b s * star (transport b s)) := by
          rw [dressed]
          noncomm_ring
      _ = a s := by rw [h4, one_mul, mul_one]
  rwa [h3, L.flow_zero hx, transport_zero hb.continuous, star_one, one_mul, mul_one] at h2

/-- **The first variation of a holonomy** which is a sign. -/
theorem apply_holonomyDeriv (ha : IsConnection I q a) {c : ℝ} (hc : L.holonomy A x = c) :
    T x (L.holonomyDeriv A a x) = c • L.holonomyDeriv 0 (fun i y => T y (a i y)) x := by
  have hb : IsImaginaryPath (L.along A x) := isImaginaryPath_along hA hx
  have hd := (hb.dress (isImaginaryPath_along ha hx)).continuous
  have h1 : ∀ s, T x (dressed (L.along A x) (L.along a x) s) =
      L.along (fun i y => T y (a i y)) x s := fun s => by
    rw [apply_dressed hT hA hx, along, map_smul]
    rfl
  have h2 := (T x).intervalIntegral_comp_comm
    (hd.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
  have h3 : transport (L.along A x) 1 = c := hc
  rw [holonomyDeriv_zero, holonomyDeriv, transportDeriv, h3, Quaternion.coe_mul_eq_smul, map_neg,
    map_smul, ← h2, smul_neg]
  simp only [h1]

/-- **The derivative of the gradient** of a layer round whose loops the holonomies are a sign. -/
theorem apply_termDeriv (ha : IsConnection I q a) {c : ℝ} (hc : L.holonomy A x = c) (i : Fin 3) :
    T x (L.termDeriv A a i x) = c • L.termDeriv 0 (fun i y => T y (a i y)) i x := by
  obtain ⟨p, hp, hTp⟩ := hT.exists_eq x (mem_univ x)
  have h1 : ∀ v : ℍ[ℝ], T x v.im = (T x v).im := fun v => by
    rw [hTp, hTp, im_conj (norm_ne_zero_iff.1 (hp.trans_ne one_ne_zero))]
  unfold termDeriv
  split_ifs
  · rw [map_smul, h1, apply_holonomyDeriv hT hA hx ha hc, Quaternion.im_smul, smul_comm]
  · rw [map_zero, smul_zero]

end FurtherProofs.PropertyP.LoopLayer

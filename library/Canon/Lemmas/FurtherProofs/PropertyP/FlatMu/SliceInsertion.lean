/-
Insertions whose sum of transports is given on a slice of a product.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.End.LiftedPaths
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Basic
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.LineTime

/-!
# Insertions in a slice

Paths and weights in the slice of a product, lifted to a neighbourhood of the slice at the time
zero, with a function for the places of the points, are an insertion.  On the slice its values and
their first variations are those of the sums of transports in the slice.

## Main definition

* `FurtherProofs.PropertyP.IsProductPart.sliceInsertion`: the insertions.

## Main results

* `FurtherProofs.PropertyP.IsProductPart.value_sliceInsertion`: the values in the slice.
* `FurtherProofs.PropertyP.IsProductPart.derivForm_sliceInsertion`: their first variations.
* `FurtherProofs.PropertyP.IsProductPart.isAdmissible_sliceInsertion`
-/

open scoped ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

section Step

variable {b a : ℝ → ℍ[ℝ]}

/-- The transport does not depend on the parameter of the path. -/
private theorem transport_lastStep (hb : IsImaginaryPath b) (s : ℝ) :
    transport (fun r => deriv lastStep r • b (lastStep r)) s = transport b (lastStep s) := by
  have h1 : IsImaginaryPath fun r => deriv lastStep r • b (lastStep r) :=
    ⟨(contDiff_lastStep.continuous_deriv (by simp)).smul
      (hb.continuous.comp contDiff_lastStep.continuous), fun s => by simp [hb.re]⟩
  have h2 := h1.eq_transport_mul (u := fun s => transport b (lastStep s)) (fun s => by
    refine ((hasDerivAt_transport hb.continuous (lastStep s)).scomp s
      (contDiff_lastStep.differentiable (by simp) s).hasDerivAt).congr_deriv ?_
    simp) s
  rw [lastStep_eq_zero (s := 0) (by norm_num), transport_zero hb.continuous, mul_one] at h2
  exact h2.symm

/-- The first variation of the transport does not depend on the parameter of the path. -/
private theorem transportDeriv_lastStep (hb : IsImaginaryPath b) (ha : ContinuousOn a (Icc 0 1)) :
    transportDeriv (fun r => deriv lastStep r • b (lastStep r))
      (fun r => deriv lastStep r • a (lastStep r)) = transportDeriv b a := by
  have hT := continuous_transport hb.continuous
  have h1 : ContinuousOn (dressed b a) (Icc 0 1) :=
    ((continuous_star.comp hT).continuousOn.mul ha).mul hT.continuousOn
  have h2 := intervalIntegral.integral_deriv_smul_comp'' (a := 0) (b := 1) (g := dressed b a)
    contDiff_lastStep.continuous.continuousOn
    (fun s _ => (contDiff_lastStep.differentiable (by simp) s).hasDerivAt.hasDerivWithinAt)
    (contDiff_lastStep.continuous_deriv (by simp)).continuousOn
    (h1.mono (image_subset_iff.2 fun s _ => lastStep_mem s))
  rw [lastStep_eq_zero (s := 0) (by norm_num), lastStep_one] at h2
  rw [transportDeriv, transportDeriv, transport_lastStep hb, lastStep_one, ← h2]
  refine congrArg (fun z => -(transport b 1 * z)) (intervalIntegral.integral_congr fun s _ => ?_)
  simp only [dressed, transport_lastStep hb, mul_smul_comm, smul_mul_assoc, Function.comp_apply]

end Step

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M]
  {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x}
  {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {ι ν Φ : Type*} {y₀ : N}

namespace IsProductPart

variable (h : IsProductPart G f e univ τ R j) (γ : ν → PathSystem f G y₀) (w : ν → N → ℝ)
  (χ : ℝ → ℝ) (O : Set M) (p : M → Φ)

variable (ι) in
/-- Insertions whose sum of transports is given on the slice at the time zero of a product. -/
def sliceInsertion : Insertions e G ι ν Φ where
  base _ := j (0, y₀)
  path _ k := h.liftPaths (a := -1 / 2) (b := 1 / 2) (subset_univ _) (by norm_num) (γ k)
  region _ := {x | |τ x| < 1 / 2}
  domain _ := O
  weight _ k := liftWeight j fun z => χ z.1 * w k z.2
  place _ := p

variable {γ w χ} {q : G → ℍ[ℝ]} {A a : Fin 4 → M → ℍ[ℝ]} {x : ι → M} {i : ι} {y : N}

include h in
/-- Forms which are continuous near the slice are continuous on the slice. -/
private theorem continuous_sliceForm (ha : ∀ k, ContinuousOn (a k) {x | |τ x| < 1 / 2})
    (i : Fin 3) : Continuous (sliceForm R j a 0 i) := by
  show Continuous fun y => ∑ k, R y i.succ k • a k (j (0, y))
  refine continuous_finsetSum _ fun k _ => (h.contMDiff_turn i.succ k).continuous.smul
    ((ha k).comp_continuous (continuous_iff_continuousAt.2 fun y => ?_) fun y => ?_)
  · exact (j.continuousAt (h.mem_source (p := (0, y)) (mem_univ _))).comp
      (f := fun y => (0, y)) (by fun_prop)
  · rw [mem_ofPred_eq, h.height _ (mem_univ _), abs_zero]
    norm_num

include h in
private theorem isImaginaryPath_sliceForm (hA : IsConnection I q A) {k : ν}
    (hy : y ∈ (γ k).source) : IsImaginaryPath ((γ k).along (sliceForm R j A 0) y) :=
  PathSystem.isImaginaryPath_along
    (h.continuous_sliceForm fun k => (hA k).1.continuous.continuousOn) (fun i y =>
      Finset.sum_induction _ (fun z : ℍ[ℝ] => z.re = 0) (fun a b ha hb => by simp [ha, hb]) rfl
        fun k _ => by simp [(hA k).2.1]) hy

/-- The form along a path in the slice. -/
private theorem along_sliceInsertion (A : Fin 4 → M → ℍ[ℝ]) (k : ν) (y : N) :
    ((h.sliceInsertion ι γ w χ O p).path i k).along A (j (0, y)) =
      fun s => deriv lastStep s • (γ k).along (sliceForm R j A 0) y (lastStep s) := by
  funext s
  simp only [PathSystem.along, sliceInsertion, liftPaths, sliceForm, productForm,
    j.left_inv (h.mem_source (p := (0, y)) (mem_univ _)), sub_self, mul_zero, zero_mul, zero_add,
    Finset.sum_smul, Finset.smul_sum, smul_smul, mul_assoc]
  exact Finset.sum_comm

private theorem weight_sliceInsertion (hχ : χ 0 = 1) (k : ν) :
    (h.sliceInsertion ι γ w χ O p).weight i k (j (0, y)) = w k y := by
  refine (liftWeight_apply (j := j) (w := fun z => χ z.1 * w k z.2)
    (h.mem_source (p := (0, y)) (mem_univ _))).trans ?_
  rw [hχ, one_mul]

variable (hw : IsTransportWeight γ w)
include hw

private theorem weights_sliceInsertion [T2Space M] [CompactSpace N] (hχ : ContDiff ℝ ∞ χ)
    (hχs : tsupport χ ⊆ Ioo (-1 / 2) (1 / 2)) (i : ι) :
    IsTransportWeight ((h.sliceInsertion ι γ w χ O p).path i)
      ((h.sliceInsertion ι γ w χ O p).weight i) ∧
    ∀ k, ((h.sliceInsertion ι γ w χ O p).path i k).RunsIn
      (j '' (Ioo (-1 / 2) (1 / 2) ×ˢ univ)) := by
  have hc : HasCompactSupport χ :=
    HasCompactSupport.intro (isCompact_Icc (a := (-1 / 2 : ℝ)) (b := 1 / 2)) fun t ht =>
      image_eq_zero_of_notMem_tsupport fun h => ht (Ioo_subset_Icc_self (hχs h))
  obtain ⟨h1, h2⟩ := h.isTransportWeight_liftPaths (a := -1 / 2) (b := 1 / 2) (t₀ := 0) (γ := γ)
    (w := fun k z => χ z.1 * w k z.2) (subset_univ _) (by norm_num)
    (K := fun k => tsupport χ ×ˢ tsupport (w k))
    (fun k => ⟨hc.isCompact.prod (isClosed_tsupport (w k)).isCompact,
      prod_mono hχs (hw.tsupport_subset k)⟩)
    (fun k _ _ => ((hχ.contMDiff.comp contMDiff_fst).mul
      ((hw.contMDiff k).comp contMDiff_snd)).contMDiffAt) fun k z hz => by
        by_contra h0
        exact hz ⟨subset_tsupport _ (left_ne_zero_of_mul h0),
          subset_tsupport _ (right_ne_zero_of_mul h0)⟩
  exact ⟨h1, fun k => (h2 k).1⟩

/-- The lifted weights are smooth. -/
theorem isTransportWeight_sliceInsertion [T2Space M] [CompactSpace N] (hχ : ContDiff ℝ ∞ χ)
    (hχs : tsupport χ ⊆ Ioo (-1 / 2) (1 / 2)) (i : ι) :
    IsTransportWeight ((h.sliceInsertion ι γ w χ O p).path i)
      ((h.sliceInsertion ι γ w χ O p).weight i) :=
  (h.weights_sliceInsertion O p hw hχ hχs i).1

/-- The insertions are admissible. -/
theorem isAdmissible_sliceInsertion [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace N]
    [NormedAddCommGroup Φ] [NormedSpace ℂ Φ] {P : Perturbation (I := I) e q} (hχ : ContDiff ℝ ∞ χ)
    (hχs : tsupport χ ⊆ Ioo (-1 / 2) (1 / 2)) (hO : IsOpen O) (hOτ : O ⊆ {x | |τ x| < 1 / 2})
    (hp : ContMDiff I 𝓘(ℝ, Φ) ∞ p) (hP : Disjoint {x | |τ x| < 1 / 2} P.support) :
    (h.sliceInsertion ι γ w χ O p).IsAdmissible P := by
  have h1 := h.weights_sliceInsertion (ι := ι) O p hw hχ hχs
  refine ⟨fun i => isOpen_lt h.contMDiff_time.continuous.abs continuous_const, fun _ => hO,
    fun _ => hOτ, fun _ => hP, fun i => (h1 i).1, fun i k x _ hxk s _ => ?_, fun _ => hp⟩
  obtain ⟨z, hz, h3⟩ := (h1 i).2 k x ((h1 i).1.tsupport_subset k hxk) s
  show |τ (((h.sliceInsertion ι γ w χ O p).path i k).point (s, x))| < 1 / 2
  rw [← h3, h.height _ (mem_univ _)]
  exact abs_lt.2 ⟨by linarith [hz.1.1], hz.1.2⟩

variable [Fintype ν] (hχ : χ 0 = 1) (hA : IsConnection I q A)
include hχ hA

/-- The sums of transports in the slice. -/
theorem transportSum_sliceInsertion (i : ι) (y : N) :
    transportSum q ((h.sliceInsertion ι γ w χ O p).path i)
      ((h.sliceInsertion ι γ w χ O p).weight i) A (j (0, y)) =
        transportSum q γ w (sliceForm R j A 0) y := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h.weight_sliceInsertion O p hχ]
  by_cases hy : y ∈ (γ k).source
  · have h1 := h.isImaginaryPath_sliceForm hA hy
    rw [PathSystem.holonomy, PathSystem.holonomy, h.along_sliceInsertion O p, transport_lastStep h1,
      lastStep_one]
    rfl
  · rw [hw.eq_zero hy, zero_smul, zero_smul]

variable (hx : x i = j (0, y))
include hx

/-- The values of the insertions in the slice. -/
theorem value_sliceInsertion : (h.sliceInsertion ι γ w χ O p).value q A x i =
    (transportSum q γ w (sliceForm R j A 0) y, p (j (0, y))) := by
  rw [Insertions.value, hx, h.transportSum_sliceInsertion O p hw hχ hA]
  rfl

/-- The first variations of the values in the slice. -/
theorem derivForm_sliceInsertion [NormedAddCommGroup Φ]
    (ha : ∀ k, ContinuousOn (a k) {x | |τ x| < 1 / 2}) :
    (h.sliceInsertion ι γ w χ O p).derivForm q A a x i =
      (transportSumDeriv q γ w (sliceForm R j A 0) (sliceForm R j a 0) y, 0) := by
  rw [Insertions.derivForm, hx]
  refine Prod.ext (Finset.sum_congr rfl fun k _ => ?_) rfl
  rw [h.weight_sliceInsertion O p hχ]
  by_cases hy : y ∈ (γ k).source
  · have h1 := h.isImaginaryPath_sliceForm hA hy
    rw [PathSystem.holonomyDeriv, PathSystem.holonomyDeriv, h.along_sliceInsertion O p,
      h.along_sliceInsertion O p, transportDeriv_lastStep h1
        (PathSystem.continuous_along (h.continuous_sliceForm ha) hy).continuousOn]
    rfl
  · rw [hw.eq_zero hy, zero_smul, zero_smul]

end IsProductPart

end FurtherProofs.PropertyP

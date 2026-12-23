/-
Parallel fields of imaginary unit quaternions over a cobordism as sections over an orbifold.
-/
import Canon.Lemmas.InstantonFloer.ChangedModel
import Canon.Lemmas.FurtherProofs.Orbifold.Thin.Parallel
import Canon.Lemmas.FurtherProofs.SingularCobordism.GaugeMaps

/-!
# Parallel sections over the surface and the sheet

Let a model connection of singular bundle data over `ℝ × S³` be reducible near a point of the
surface or the sheet.  The parallel field of imaginary unit quaternions is a section over the
orbifold off the surface and the sheet.  These are thin, so the section extends over them.

## Main result

* `FurtherProofs.Orbifold.IsCobordism.exists_isSmoothAt_of_isReducedOn`
-/

open scoped Quaternion Topology
open Filter SingularInstanton
open FurtherProofs.InstantonKnot (surfaceDeriv_single_zero surfaceDeriv_single_succ)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X]
  {T : MetricFrame I X 4} {F : QuaternionBundle T} {S P U : Set (ℝ × ℍ[ℝ])} {G R : Gram4}
  {A : PairPath} {r : X → ℝ × ℍ[ℝ]} {n : ℝ → ℍ[ℝ] → ℍ[ℝ]} {x : X}

namespace IsCobordism

variable (h : IsCobordism (sliceComplement S P) G A R F r) (hU : IsOpen U)
  (hn : IsReducedOn S P U A n)
include h hU hn

/-- The field is a parallel section over the complement. -/
private theorem gradient_eq_zero_of_isReducedOn (hxU : r x ∈ U)
    (hx : (r x).2 ∈ sliceComplement S P (r x).1) :
    F.IsSmoothAt (fun z => n (r z).1 (r z).2) x ∧
      F.gradient (fun z => n (r z).1 (r z).2) x = 0 := by
  have hr : (r x).2 ≠ 0 := norm_ne_zero_iff.1 (by simp [h.norm_eq_one])
  have h1 : ContinuousAt (fun q : ℝ × ℍ[ℝ] => (q.1, ‖q.2‖⁻¹ • q.2)) (r x) :=
    continuousAt_fst.prodMk ((continuousAt_snd.norm.inv₀ (norm_ne_zero_iff.2 hr)).smul
      continuousAt_snd)
  have h2 : {q : ℝ × ℍ[ℝ] | (q.1, ‖q.2‖⁻¹ • q.2) ∈ U ∧
      ‖q.2‖⁻¹ • q.2 ∈ sliceComplement S P q.1} ∈ 𝓝 (r x) :=
    inter_mem (h1.preimage_mem_nhds (hU.mem_nhds (by simpa [h.norm_eq_one] using hxU)))
      (h.isReading.isOpen.mem_nhds (by simpa [h.norm_eq_one] using hx))
  have h3 := (hn.1 _ (mem_of_mem_nhds h2)).contDiffAt h2
  have hs : F.IsSmoothAt (fun z => n (r z).1 (r z).2) x := by
    have h4 : r (proj (lift x : Cover I X)) = r x := congrArg r (proj_lift x)
    refine (h.isSmoothAt_iff (by rwa [h4])).2 ((ContDiffAt.comp_contMDiffAt (h4 ▸ h3)
      h.isReading.contMDiff.contMDiffAt).congr_of_eventuallyEq (.of_forall fun z => ?_))
    simp [h.norm_eq_one]
  refine ⟨hs, PiLp.ext fun i => (h.deriv_eq hx hs i).trans (Finset.sum_eq_zero fun ν _ => ?_)⟩
  obtain ⟨-, -, -, h4, h5⟩ := hn.2.choose_spec.choose_spec.2 _ _ hx hxU
  refine smul_eq_zero_of_right _ (ν.cases ?_ fun k => ?_)
  · rw [surfaceDeriv_single_zero]
    exact h4
  · rw [surfaceDeriv_single_succ]
    exact h5 k

/-- **Parallel fields extend** over the surface and the sheet as sections over the orbifold. -/
theorem exists_isSmoothAt_of_isReducedOn : ∃ ν : X → ℍ[ℝ], ∀ x, r x ∈ U →
    F.IsSmoothAt ν x ∧ (ν x).re = 0 ∧ ‖ν x‖ = 1 ∧ (∀ i, F.deriv i ν x = 0) ∧
      ((r x).2 ∈ sliceComplement S P (r x).1 → ν x = n (r x).1 (r x).2) := by
  have hn' {x : X} (hx : r x ∈ U) (hx' : (r x).2 ∈ sliceComplement S P (r x).1) :
      (n (r x).1 (r x).2).re = 0 ∧ ‖n (r x).1 (r x).2‖ = 1 := by
    obtain ⟨h1, h2, -⟩ := hn.2.choose_spec.choose_spec.2 _ _ hx' hx
    exact ⟨h1, h2⟩
  have hO := hU.preimage h.continuous
  obtain ⟨ν, hν, hνn⟩ := MetricBundle.exists_gradient_eq_zero_of_isThin (F := F.toMetricBundle)
    (D := {x | (r x).2 ∈ sliceComplement S P (r x).1}) h.isThin_complement hO (C := 1)
    (fun x hx => h.gradient_eq_zero_of_isReducedOn hU hn hx.1 hx.2) fun x hx => by
      rw [← ofReal_norm, (hn' hx.1 hx.2).2, ENNReal.ofReal_one, ENNReal.coe_one]
  refine ⟨ν, fun x hx => ?_⟩
  have h1 := InstantonKnot.MetricBundle.IsSmoothAt.eq_of_dense (F := F.onCover.toMetricBundle)
    ((QuaternionBundle.isSmoothAt_mul (hν x hx).1 (hν x hx).1).add
      (QuaternionBundle.isSmooth_one.isSmoothAt x))
    (InstantonKnot.MetricBundle.isSmooth_zero.isSmoothAt _) h.dense <| by
      filter_upwards [(hO.preimage continuous_proj).mem_nhds
        (show r (proj (lift x)) ∈ U by rwa [proj_lift])] with y hy hyW
      obtain ⟨h1, h2⟩ := hn' hy hyW
      rw [Function.comp_apply, hνn ⟨hy, hyW⟩, Pi.zero_apply]
      have h3 := mul_star_of_norm_eq_one h2
      rw [Quaternion.star_eq_neg.2 h1, mul_neg] at h3
      rw [← h3, add_neg_cancel]
  rw [Function.comp_apply, proj_lift, Pi.zero_apply, add_eq_zero_iff_eq_neg] at h1
  have h2 : ‖ν x‖ = 1 := by
    have h2 := congrArg norm h1
    rw [norm_mul, norm_neg, norm_one] at h2
    exact (mul_self_eq_one_iff.1 h2).resolve_right (by linarith [norm_nonneg (ν x)])
  refine ⟨(hν x hx).1, Quaternion.star_eq_neg.1 ?_, h2,
    fun i => congrArg (fun v : PiLp 2 fun _ : Fin 4 => ℍ[ℝ] => v i) (hν x hx).2,
    fun hx' => hνn ⟨hx, hx'⟩⟩
  refine mul_left_cancel₀ (norm_ne_zero_iff.1 (h2.trans_ne one_ne_zero)) ?_
  rw [mul_star_of_norm_eq_one h2, mul_neg, h1, neg_neg]

end IsCobordism

end FurtherProofs.Orbifold

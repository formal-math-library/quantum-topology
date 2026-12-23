/-
Smooth twisted forms with compact support.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.LocalGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Class
import Canon.Lemmas.FurtherProofs.PropertyP.Gluing.NearSolution
import Canon.Lemmas.FurtherProofs.PropertyP.Number.Hessian

/-!
# Test forms

## Main definitions

* `FurtherProofs.PropertyP.IsTestForm I q w`: smooth twisted forms with compact support.

## Main results

* `FurtherProofs.PropertyP.IsTestForm.selfDualForm`: the self-dual curvature remains a test form.
* `FurtherProofs.PropertyP.IsTestForm.covDivergence`: the divergence is a test function.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

variable (I) in
/-- A smooth twisted form with compact support and imaginary values. -/
structure IsTestForm (q : G → ℍ[ℝ]) (w : M → FormSpace) : Prop where
  contMDiff : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w
  hasCompactSupport : HasCompactSupport w
  isCarried : IsCarried (twistForm q) imaginaryForms w

/-- The components of test forms are test functions. -/
theorem isTestForm_iff {w : M → FormSpace} :
    IsTestForm I q w ↔ ∀ i, IsTwistedTest I q (components w i) := by
  refine ⟨fun h i => ⟨?_, ?_, fun x => h.isCarried.mem x i, fun g x => ?_⟩, fun h =>
    ⟨?_, ?_, fun x i => (h i).re_eq_zero x, fun g x => ?_⟩⟩
  · exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i).contDiff.comp_contMDiff h.contMDiff
  · exact h.hasCompactSupport.comp_left (g := fun a : FormSpace => a i) rfl
  · exact congrArg (fun a : FormSpace => a i) (h.isCarried.smul g x)
  · exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm.contDiff.comp_contMDiff
      (contMDiff_pi_space.2 fun i => (h i).contMDiff)
  · refine (isCompact_iUnion fun i => (h i).hasCompactSupport).of_isClosed_subset
      (isClosed_tsupport w) (closure_minimal (fun x hx => ?_)
        (isClosed_iUnion_of_finite fun i => isClosed_tsupport _))
    obtain ⟨i, hi⟩ : ∃ i, w x i ≠ 0 := by
      by_contra! h0
      exact hx (by ext i : 1; exact h0 i)
    exact mem_iUnion.2 ⟨i, subset_tsupport _ hi⟩
  · ext i : 1
    exact (h i).isTwisted g x

namespace IsTestForm

variable {w v : M → FormSpace} (hw : IsTestForm I q w) (hv : IsTestForm I q v)

include hw

/-- The components as a connection. -/
theorem isConnection : IsConnection I q (components w) := fun i =>
  have h := isTestForm_iff.1 hw i
  ⟨h.contMDiff, h.re_eq_zero, h.isTwisted⟩

theorem smul (c : ℝ) : IsTestForm I q (c • w) :=
  isTestForm_iff.2 fun i => (isTestForm_iff.1 hw i).smul c

include hv

theorem add : IsTestForm I q (w + v) :=
  isTestForm_iff.2 fun i => (isTestForm_iff.1 hw i).add (isTestForm_iff.1 hv i)

theorem sub : IsTestForm I q (w - v) := by
  have h := hw.add (hv.smul (-1))
  rwa [neg_one_smul, ← sub_eq_add_neg] at h

omit hv in
/-- The self-dual curvature remains a test form if the connection changes by one. -/
theorem selfDualForm [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M]
    {he : IsLocalFrameOn I E ∞ e univ} {A : Fin 4 → M → ℍ[ℝ]} (ht : IsTwist e q)
    (hA : IsConnection I q A)
    (hF : HasCompactSupport (selfDualForm (selfDualCurvature he A))) :
    IsTestForm I q (selfDualForm (selfDualCurvature he (A + components w))) where
  contMDiff := by
    have h := fun i j => contMDiff_curvature he (fun i => (hA.add hw.isConnection i).1) i j
    exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm.contDiff.comp_contMDiff
      (contMDiff_pi_space.2 (Fin.cases contMDiff_const fun i => (h _ _).add (h _ _)))
  hasCompactSupport := by
    refine HasCompactSupport.intro (hw.hasCompactSupport.isCompact.union hF.isCompact)
      fun x hx => ?_
    have h1 := notMem_tsupport_iff_eventuallyEq.1 fun h => hx (Or.inl h)
    have h2 : ∀ i, (A + components w) i =ᶠ[𝓝 x] A i := fun i => by
      filter_upwards [h1] with y hy
      exact (congrArg (A i y + ·) (congrArg (fun a : FormSpace => a i) hy)).trans (add_zero _)
    have h3 : FurtherProofs.PropertyP.selfDualForm (selfDualCurvature he (A + components w)) x =
        FurtherProofs.PropertyP.selfDualForm (selfDualCurvature he A) x := by
      simp only [FurtherProofs.PropertyP.selfDualForm, selfDualCurvature, selfDual,
        curvature_congr he h2]
    exact h3.trans (image_eq_zero_of_notMem_tsupport fun h => hx (Or.inr h))
  isCarried := by
    have hA' := hA.add hw.isConnection
    refine ⟨fun x i => ?_, fun g x => ?_⟩
    · refine Fin.cases rfl (fun i => ?_) i
      show (curvature he _ _ _ x + curvature he _ _ _ x).re = 0
      rw [Quaternion.re_add, hA'.re_curvature, hA'.re_curvature, add_zero]
    · ext i : 1
      refine Fin.cases (by simp [FurtherProofs.PropertyP.selfDualForm]) (fun i => ?_) i
      exact ((hA'.isTwisted_curvature ht _ _).add (hA'.isTwisted_curvature ht _ _)) g x

end IsTestForm

variable [IsManifold I ∞ M] (he : IsLocalFrameOn I E ∞ e univ) {A : Fin 4 → M → ℍ[ℝ]}
  (ht : IsTwist e q) (hA : IsConnection I q A)

include he ht hA

/-- The covariant derivative of a test function. -/
theorem IsTwistedTest.covDeriv {f : M → ℍ[ℝ]} (hf : IsTwistedTest I q f) (i : Fin 4) :
    IsTwistedTest I q (covDeriv e A f i) where
  contMDiff := contMDiff_covDeriv he (fun i => (hA i).1) hf.contMDiff i
  hasCompactSupport := hasCompactSupport_covDeriv A hf.hasCompactSupport i
  re_eq_zero x := (hf.isCarried_covForm ht fun i => (hA i).2.2).mem x i
  isTwisted g x := congrArg (fun a : FormSpace => a i)
    ((hf.isCarried_covForm ht fun i => (hA i).2.2).smul g x)

/-- The divergence of a test form. -/
theorem IsTestForm.covDivergence [FiniteDimensional ℝ E] {w : M → FormSpace}
    (hw : IsTestForm I q w) : IsTwistedTest I q (covDivergence he A (components w)) := by
  have hw' := isTestForm_iff.1 hw
  have h1 : ∀ i, IsTwistedTest I q fun x => frameDivergence he i x • components w i x := fun i =>
    { contMDiff := (contMDiff_frameDivergence he i).smul (hw' i).contMDiff
      hasCompactSupport := (hw' i).hasCompactSupport.mono fun x hx h0 => hx (by simp [h0])
      re_eq_zero := fun x => by rw [Quaternion.re_smul, (hw' i).re_eq_zero, smul_zero]
      isTwisted := (hw' i).isTwisted.smul fun g x => ht.frameDivergence_smul i g x }
  have h2 := fun i => ((hw' i).covDeriv he ht hA i).add (h1 i)
  refine (congrArg (IsTwistedTest I q) (funext fun x => ?_)).mp
    (((h2 0).add (h2 1)).add ((h2 2).add (h2 3)))
  simp only [FurtherProofs.PropertyP.covDivergence, Fin.sum_univ_four, Pi.add_apply,
    FurtherProofs.PropertyP.covDeriv]
  abel

end FurtherProofs.PropertyP

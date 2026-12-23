/-
Closed two-forms on a manifold of which a finite covering is an open part of `N × V`.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.ClosedForm
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.CoverVolume

/-!
# Closed two-forms and finite coverings

The pull-back of a closed two-form to a covering, with the lifted frame, has the same components and
is closed.  So if a finite covering of `M` is an open part of a product `N × V`, where `V` is a
vector space, then a closed two-form of compact support on `M` has no pairing with itself.

## Main results

* `FurtherProofs.PropertyP.IsClosedTwoForm.comp_covering`: the pull-back is closed.
* `FurtherProofs.PropertyP.IsClosedTwoForm.integral_eq_zero_of_covering`: the pairing is zero.
-/

open scoped Manifold ContDiff Quaternion
open Manifold MeasureTheory Set Function

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M'] {π : M' → M}

/-- **The pull-back of a closed two-form** to a covering is closed. -/
theorem IsClosedTwoForm.comp_covering {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
    {e' : ι → (x : M') → TangentSpace I' x} {he : IsLocalFrameOn I E ∞ e univ}
    {F : ι → ι → M → ℍ[ℝ]} (hF : IsClosedTwoForm he F) (he' : IsLocalFrameOn I' E ∞ e' univ)
    (hπ : IsLocalDiffeomorph I' I ∞ π) (hf : ∀ x i, mfderiv I' I π x (e' i x) = e i (π x)) :
    IsClosedTwoForm he' fun i j x => F i j (π x) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine ⟨fun i j => (hF.contMDiff i j).comp hπ.contMDiff, fun i j x => hF.neg i j (π x),
    fun i j k x => ?_⟩
  obtain ⟨p, hp, hx, hπp⟩ := exists_isFrameIdentification hπ hf x
  have hd : ∀ i j k, frameDeriv e' i (fun y => F j k (π y)) x = frameDeriv e i (F j k) (π x) :=
    fun i j k => by
      have h1 : (fun y => F j k (π y)) =ᶠ[nhds x] F j k ∘ p :=
        hπp.eventuallyEq_of_mem (p.open_source.mem_nhds hx) |>.fun_comp (F j k)
      have h2 := hp.frameDeriv_comp hx i (f := F j k)
        ((hF.contMDiff j k).mdifferentiableAt (by simp))
      rw [← hπp hx] at h2
      exact (congrArg (fun L : TangentSpace I' x →L[ℝ] ℍ[ℝ] => L (e' i x)) h1.mfderiv_eq).trans h2
  have hs : ∀ i j k, structureFunction he' i j k x = structureFunction he i j k (π x) :=
    fun i j k => (hp.structureFunction_eq hx i j k).trans (by rw [← hπp hx])
  rw [hd, hd, hd, hF.closed]
  simp only [hs]

variable [I'.Boundaryless] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace M'] [BorelSpace M'] [T2Space M'] [SigmaCompactSpace M']
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {J : ModelWithCorners ℝ E₁ H₁}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H₁ N] [IsManifold J ∞ N] [T2Space N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
  {j : M' → N × V} {e : Fin 4 → (x : M) → TangentSpace I x}
  {e' : Fin 4 → (x : M') → TangentSpace I' x} {he : IsLocalFrameOn I E ∞ e univ}
  {F : Fin 4 → Fin 4 → M → ℍ[ℝ]}

/-- **A closed two-form of compact support has no pairing with itself** on a manifold of which a
finite covering is an open part of `N × V`. -/
theorem IsClosedTwoForm.integral_eq_zero_of_covering (hF : IsClosedTwoForm he F)
    (hc : ∀ i j, HasCompactSupport (F i j)) (he' : IsLocalFrameOn I' E ∞ e' univ)
    (hπ : IsLocalDiffeomorph I' I ∞ π) (hf : ∀ x i, mfderiv I' I π x (e' i x) = e i (π x))
    {k : ℕ} (hk : 0 < k) (hπk : ∀ y, (π ⁻¹' {y}).ncard = k)
    (hπc : ∀ K, IsCompact K → IsCompact (π ⁻¹' K)) (hj : ContMDiff I' (J.prod 𝓘(ℝ, V)) ∞ j)
    (hinj : Injective j) (hbij : ∀ x, Bijective (mfderiv I' (J.prod 𝓘(ℝ, V)) j x)) :
    ∫ x, ∑ i : Fin 3, inner ℝ (F 0 i.succ x) (F (i + 1).succ (i + 2).succ x) ∂frameVolume e =
      0 := by
  have h1 := (hF.comp_covering he' hπ hf).integral_eq_zero he' hj hinj hbij fun i j =>
    HasCompactSupport.intro (hπc _ (hc i j)) fun x hx => image_eq_zero_of_notMem_tsupport hx
  have h2 := integral_comp_covering hπ hf hk hπk (f := fun x => ∑ i : Fin 3,
    inner ℝ (F 0 i.succ x) (F (i + 1).succ (i + 2).succ x)) (continuous_finsetSum _ fun i _ =>
      (hF.contMDiff _ _).continuous.inner (hF.contMDiff _ _).continuous).aestronglyMeasurable
  rw [h1] at h2
  exact (smul_eq_zero.1 h2.symm).resolve_left (by exact_mod_cast hk.ne')

end FurtherProofs.PropertyP

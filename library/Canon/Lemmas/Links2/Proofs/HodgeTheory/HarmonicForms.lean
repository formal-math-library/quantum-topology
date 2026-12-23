/-
The harmonic one-forms of a frame are the official harmonic forms.
-/
import Canon.Lemmas.Links2.HodgeTheory.ClosedManifold
import Canon.Lemmas.Links2.Proofs.Gauge.FrameSignature

/-!
# Harmonic one-forms of a frame

On a closed three-manifold with a frame the proofs describe a harmonic one-form by its components in
the frame, as a closed and coclosed form.  For the metric and the orientation in which the frame is
orthonormal and positive, these are the components of the official harmonic one-forms, those whose
Laplacian vanishes.

## Main results

* `Published2.Links.HodgeTheory.mem_harmonicForms_iff`: components of harmonic forms.
* `Published2.Links.HodgeTheory.isHarmonic_iff`: harmonic forms and their components.
-/

open Manifold Manifold.FrameHodge Module Set
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.HodgeTheory

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x))
  (o : Manifold.Orientation (𝓡 3) M)
  (hg : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
  (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
    (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)

omit [T2Space M] [CompactSpace M] in
/-- A one-form is given by its components in a frame. -/
theorem ofFrame_apply_eq (η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) :
    ofFrame he (fun i x => η x ![e i x]) = η := by
  funext x
  refine form_ext_frame he fun v => ?_
  have hv : (fun i => e (v i) x) = ![e (v 0) x] := funext fun i => by fin_cases i; rfl
  rw [hv, ofFrame_apply_frame]

omit [T2Space M] [CompactSpace M] in
include hg ho in
/-- The star of a one-form is closed exactly when the components of the form have no
codifferential. -/
theorem extDeriv_hodgeStar_ofFrame_eq_zero_iff {b : Fin 3 → M → ℝ}
    (hb : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (b i)) :
    Manifold.extDeriv (𝓡 3) (Manifold.hodgeStar g o 2 (ofFrame he b)) = 0 ↔
      ∀ x, codifferential he b x = 0 := by
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hd : ∀ x, Manifold.extDeriv (𝓡 3) (Manifold.hodgeStar g o 2 (ofFrame he b)) x
      ![e 0 x, e 1 x, e 2 x] = -codifferential he b x := fun x => by
    have h := Links.Manifold.extDeriv_two_form_apply_frame he
      (_root_.Gauge.hasSmoothStar g o ℝ 1 2 _ (isSmoothForm_ofFrame he hb)) x
    simp only [hodgeStar_one_form_apply_frame g o hdim he hg ho, ofFrame_apply_frame] at h
    rw [h, codifferential, neg_neg]
    rfl
  refine ⟨fun h x => neg_eq_zero.1 ((hd x).symm.trans (by rw [h]; rfl)),
    fun h => funext fun x => ?_⟩
  refine ContinuousAlternatingMap.toAlternatingMap_injective
    ((AlternatingMap.map_basis_eq_zero_iff (he.toBasisAt (mem_univ x)) _).1 ?_)
  have hv : ⇑(he.toBasisAt (mem_univ x)) = ![e 0 x, e 1 x, e 2 x] :=
    funext fun i => by rw [he.toBasisAt_coe]; fin_cases i <;> rfl
  rw [hv]
  exact (hd x).trans (by rw [h x, neg_zero])

include hg ho in
/-- **Harmonic forms in a frame.**  The components `b` in a positive orthonormal frame of a closed
oriented Riemannian three-manifold are harmonic in the sense of the proofs exactly when the one-form
with these components is an official harmonic form. -/
theorem mem_harmonicForms_iff (b : M → Fin 3 → ℝ) :
    b ∈ FrameHodge.harmonicForms he ↔
      Published2.HodgeTheory.IsHarmonic g o (ofFrame he fun i x => b x i) := by
  rw [HodgeTheory.isHarmonic_iff_mem_harmonicForms]
  have hsig : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b → ∀ x,
      (signature he (fun y => SeibergWitten.imQCLM (b y)) x = 0 ↔
        codifferential he (fun i y => b y i) x = 0 ∧
          ∀ k, frameCurl he (fun i y => b y i) k x = 0) := fun hb x => by
    rw [signature_imQCLM he ((hb x).mdifferentiableAt (by simp))]
    constructor
    · intro h
      exact ⟨by simpa using congrArg reCoord h, fun k => by simpa using congrArg (imCoord k) h⟩
    · rintro ⟨h1, h2⟩
      rw [h1, funext h2]
      simpa only [map_zero] using mk_coord 0
  constructor
  · rintro ⟨hb, h⟩
    have hbi := contMDiff_pi_space.1 hb
    exact ⟨isSmoothForm_ofFrame he hbi,
      extDeriv_ofFrame_eq_zero he hbi fun k x => ((hsig hb x).1 (h x)).2 k,
      (extDeriv_hodgeStar_ofFrame_eq_zero_iff he g o hg ho hbi).2
        fun x => ((hsig hb x).1 (h x)).1⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨hb, -, hcurl⟩ := frameCurl_apply_eq_zero he h1 h2
    simp only [ofFrame_apply_frame] at hb hcurl
    exact ⟨hb, fun x => (hsig hb x).2 ⟨(extDeriv_hodgeStar_ofFrame_eq_zero_iff he g o hg ho
      (contMDiff_pi_space.1 hb)).1 h3 x, fun k => hcurl k x⟩⟩

include hg ho in
/-- **Harmonic forms.**  A one-form on a closed oriented Riemannian three-manifold is an official
harmonic form exactly when its components in a positive orthonormal frame are harmonic in the sense
of the proofs. -/
theorem isHarmonic_iff (η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) :
    Published2.HodgeTheory.IsHarmonic g o η ↔ (fun x i => η x ![e i x]) ∈ FrameHodge.harmonicForms he := by
  rw [mem_harmonicForms_iff he g o hg ho, ofFrame_apply_eq]

end Published2.Links.HodgeTheory

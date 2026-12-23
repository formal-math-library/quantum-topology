/-
Exact two-forms for which all monopoles are irreducible and non-degenerate.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.ExactObstruction
import Canon.Lemmas.SeibergWitten.Cylinder.EndGeneric.ExactPerturbations
import Canon.Lemmas.SeibergWitten.Generic.Density
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions

/-!
# Suitable exact perturbations

Exact two-forms do not move a perturbation across the wall, and they reach the cokernel of the
linearised equations at every monopole.  So near a perturbation off the wall Sard's theorem in
finite dimensions gives, by adding an exact two-form, one for which all monopoles are irreducible
and non-degenerate.

## Main definitions

* `FurtherProofs.MonopoleKnot.exactForms`: the exact forms `*dξ`, linear in `ξ`.

## Main results

* `FurtherProofs.MonopoleKnot.add_exactForm_mem_restrictedPerturbations`: exact forms do not cross
  the wall.
* `FurtherProofs.MonopoleKnot.exists_exact_isSuitable`: a suitable exact perturbation.
-/

open Set Filter Topology MeasureTheory Module Quaternion Manifold SeibergWitten
open Manifold.FrameHodge Manifold.SobolevEmbedding ParametrisedTransversality
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherProofs.MonopoleKnot

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

variable (he) in
/-- The exact forms `*dξ` among the co-closed ones, linear in the smooth one-form `ξ`. -/
def exactForms : C^∞⟮𝓡 3, Y; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯ →ₗ[ℝ] coclosedForms he where
  toFun ξ := ⟨exactForm he ξ, contMDiff_exactForm ξ.contMDiff,
    fun x => neg_eq_zero.1 (codifferential_frameCurl he ξ.contMDiff x)⟩
  map_add' ξ ζ := Subtype.ext (funext fun x => funext fun k => by
    simpa [exactForm] using
      Cylinder.frameCurl_add_smul (he := he) ξ.contMDiff ζ.contMDiff 1 k x)
  map_smul' r ξ := Subtype.ext (funext fun x => funext fun k => by
    simpa [exactForm, Cylinder.frameCurl_zero_form] using Cylinder.frameCurl_add_smul (he := he)
      (contMDiff_const (c := (0 : Fin 3 → ℝ))) ξ.contMDiff r k x)

/-- **Exact forms do not cross the wall.** -/
theorem add_exactForm_mem_restrictedPerturbations
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) ∧
      ∀ x, u x ≠ 0) {η : (x : Y) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ} {k : ℕ}
    (hη : η ∈ restrictedPerturbations he u k) {ξ : Y → Fin 3 → ℝ}
    (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ) :
    η + frameTwoForm he (exactForm he ξ) ∈ restrictedPerturbations he u k := by
  have hmem : η + frameTwoForm he (exactForm he ξ) ∈ closedTwoForms he k := by
    have h := smul_add_smul_mem_closedTwoForms 1 1 hη.1
      (frameTwoForm_mem_closedTwoForms (exactForms he ⟨ξ, hξ⟩).2 k)
    rwa [one_smul, one_smul] at h
  refine ⟨hmem, fun h => hη.2 ((exists_reducible_iff_wallCoord he hu.1 hu.2 hη.1).2 fun b hb => ?_)⟩
  obtain ⟨hbs, hbc, -⟩ := (mem_harmonicForms he).1 hb
  have h1 := wallCoord_add_frameTwoForm hu.1 hu.2 hη.1
    (contMDiff_exactForm (he := he) hξ).continuous hbs.continuous
  rw [(exists_reducible_iff_wallCoord he hu.1 hu.2 hmem).1 h b hb] at h1
  exact (sub_eq_zero.1 h1.symm).trans (integral_sum_frameCurl_mul_eq_zero he hξ hbs hbc)

variable [ConnectedSpace Y]

/-- The exact perturbations reach the cokernel, in terms of the constants of the equations. -/
theorem eq_zero_of_fderiv_of_exactForms
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) ∧
      ∀ x, u x ≠ 0) {η : (x : Y) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ k, η ∈ restrictedPerturbations he u k)
    {F : ↥(frameSobolevJets V₈ he) → sliceRange he}
    (hFe : ∀ J, ⇑(F J : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e]
      fun x => tripleEquiv (sliceEquation he u η x (J.1 x)))
    {b : coclosedForms he →ₗ[ℝ] sliceRange he} (hb : ∀ κ : coclosedForms he,
      ⇑(b κ : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e]
        fun x => tripleEquiv ((0, -(κ : Y → Fin 3 → ℝ) x, 0) : V₈))
    {J : ↥(frameSobolevJets V₈ he)} (hJ : ∀ᵐ x ∂frameVolume e, (J.1 x).1.2.2 = 0) (hJ0 : F J = 0)
    {f : StrongDual ℝ (sliceRange he)} (hf : ∀ v, f (fderiv ℝ F J v) = 0)
    (hfb : ∀ ξ, f (b (exactForms he ξ)) = 0) : f = 0 := by
  set w := (InnerProductSpace.toDual ℝ (sliceRange he)).symm f
  have hw (v) : ⟪w, v⟫ = f v := InnerProductSpace.toDual_symm_apply
  have hw0 : w = 0 := eq_zero_of_orthogonal_fderiv_of_orthogonal_exactForm he hu hη hFe hJ hJ0
    (fun v => (hw _).trans (hf v)) fun ξ hξ => by
      let ζ : C^∞⟮𝓡 3, Y; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯ := ⟨ξ, hξ⟩
      refine neg_eq_zero.1 (Eq.trans ?_ ((hw (b (exactForms he ζ))).trans (hfb ζ)))
      rw [Submodule.coe_inner, L2.inner_def, ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [hb (exactForms he ζ)] with x hx
      rw [hx, ← inner_neg_right, ← map_neg]
      exact congrArg _ (congrArg _ (Prod.ext neg_zero (Prod.ext rfl neg_zero)))
  ext v
  rw [← hw, hw0, inner_zero_left]
  rfl

/-- **Small exact perturbations make all monopoles irreducible and non-degenerate**, near any
perturbation off the wall. -/
theorem exists_isSuitable_add_exactForm
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) ∧
      ∀ x, u x ≠ 0) {η : (x : Y) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ k, η ∈ restrictedPerturbations he u k) :
    ∃ ξ : Y → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ ∧
      ∀ k, IsSuitable he u k (η + frameTwoForm he (exactForm he ξ)) := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have := completeSpace_frameSobolevJets (V := V₈) he
  have := secondCountableTopology_of_compact he
  have := isFiniteMeasure_frameVolume he
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have : SecondCountableTopology ↥(frameSobolevJets V₈ he) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  -- the equations in the slice, the perturbations and the piece
  have hηm : MemLp (fun x => (fun k => η x ![e (k + 1) x, e (k + 2) x] : Fin 3 → ℝ)) 2
      (frameVolume e) := memLp_pi_iff.2 fun i => ((hη 0).1.1 _ _).memLp
  obtain ⟨F, hF, hFe, hFred, -⟩ := exists_sliceMap hE he hu hηm
  obtain ⟨G, hG⟩ := exists_monopoleConstLp he hu.1 hu.2 η hηm
  obtain ⟨b, hb⟩ := exists_formValue he
  obtain ⟨n, h, hh, horth, hexp⟩ := exists_harmonic_basis he
  obtain ⟨π, hπ⟩ := exists_harmonicCoordinates hh
  obtain ⟨P, hP⟩ := exists_jetComp he (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))
  obtain ⟨p, hp⟩ := exists_jetComp he tripleToPair
  obtain ⟨q, hq⟩ := exists_jetComp he ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ).comp
    (ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)))
  replace hP : ∀ f : Configuration he, ∀ᵐ x ∂frameVolume e,
      (P f).1 x = ((f.1 x).1.2, fun i => ((f.1 x).2 i).2) := fun f => (hP f).mono fun x hx => hx
  replace hp : ∀ J, ∀ᵐ x ∂frameVolume e, (p J).1 x = pairOfJet (J.1 x) :=
    fun J => (hp J).mono fun x hx => hx
  replace hq : ∀ J, ∀ᵐ x ∂frameVolume e, ((q J).1 x).1 = (J.1 x).1.2.2 :=
    fun J => (hq J).mono fun x hx => congrArg Prod.fst hx
  obtain ⟨R, hR⟩ := exists_gaugeEquivalent_coclosed_coordinates_le hP hE hu hh horth hexp hπ
  let K := {J | q J = 0 ∧ ‖π (P (p J))‖ ≤ R}
  have hKc : IsClosed K :=
    isClosed_piece (π.continuous.comp (P.continuous.comp p.continuous)).norm R
  have hK (J) (hJ : J ∈ K) := (function_jet_eq_zero_iff hq J).1 hJ.1
  -- the zeros in the piece subconverge
  have hsub (κ : ℕ → coclosedForms he) (κ₀ : coclosedForms he)
      (x : ℕ → ↥(frameSobolevJets V₈ he)) (hx : ∀ m, x m ∈ K ∧ F (x m) + b (κ m) = 0)
      (hlim : Tendsto (fun m => b (κ m)) atTop (𝓝 (b κ₀))) :
      ∃ (φ : ℕ → ℕ) (x₀ : ↥(frameSobolevJets V₈ he)),
        StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 x₀) ∧ x₀ ∈ K := by
    obtain ⟨φ, x₀, hφ, hx₀⟩ := exists_subseq_tendsto_slice_zeros hE hu
      (fun _ hd hc h0 => eq_zero_of_harmonicCoordinates_eq_zero hexp hπ hd hc h0) hP hp (J := x)
      (fun m => constant_add_formValue hG hb (κ m))
      (((continuous_subtype_val.tendsto _).comp hlim).const_add _) (fun m => (hx m).1.2)
      (fun m => hK _ (hx m).1) fun m => (sliceEquation_eq_zero_of_value
        (F := fun J => F J + b (κ m)) (value_add_formValue hFe hb (κ m))).1 (hx m).2
    exact ⟨φ, x₀, hφ, hx₀, hKc.mem_of_tendsto hx₀ (Eventually.of_forall fun m => (hx _).1)⟩
  -- a regular combination
  obtain ⟨s, hs⟩ := exists_small_regular_combination (U := univ) isOpen_univ hF.contDiffOn
    (fun J _ => (hFred J).1) (b ∘ₗ exactForms he) (K := K) (subset_univ _)
    (fun s x t t₀ hx ht => hsub _ (exactForms he (∑ i : s, t₀ i • i.1)) x hx (by
      simp only [map_sum, map_smul]
      exact tendsto_finsetSum _ fun i _ => ((tendsto_pi_nhds.1 ht i).smul_const _)))
    fun J hJ hJ0 f hf hfb => eq_zero_of_fderiv_of_exactForms hu hη hFe hb (hK J hJ) hJ0 hf hfb
  obtain ⟨ξ, hreg⟩ : ∃ ξ, ∀ J ∈ K, F J + b (exactForms he ξ) = 0 →
      Function.Surjective (fderiv ℝ F J) := (hs 1 one_pos).elim fun t ht => ⟨_, ht.2⟩
  have hcpt : IsCompact {J | J ∈ K ∧ F J + b (exactForms he ξ) = 0} :=
    IsSeqCompact.isCompact fun x hx => by
      obtain ⟨φ, x₀, hφ, hx₀, hx₀K⟩ := hsub (fun _ => exactForms he ξ) _ x hx tendsto_const_nhds
      exact ⟨x₀, ⟨hx₀K, tendsto_nhds_unique ((hF.continuous.add
        continuous_const).continuousAt.tendsto.comp hx₀) (tendsto_const_nhds.congr
          fun m => ((hx (φ m)).2).symm)⟩, φ, hφ, hx₀⟩
  have hmem (k : ℕ) := add_exactForm_mem_restrictedPerturbations hu (hη k) ξ.contMDiff
  refine ⟨ξ, ξ.contMDiff, fun k => isSuitable_of_regular_piece hE hu (hmem k)
    (hF.add contDiff_const) (value_add_formValue hFe hb (exactForms he ξ)) hp hq hR hcpt
    fun J hJ hJ0 => ?_⟩
  have h := regular_add_const (b (exactForms he ξ)) (hreg J hJ hJ0) ((hFred J).2 (hreg J hJ hJ0))
  exact ⟨h.1, h.2, fun hψ => injective_linearization_of_regular_zero hE hu (hmem k).1
    (value_add_formValue hFe hb (exactForms he ξ)) (hK J hJ) hJ0 hψ h.1⟩

/-- **Small exact perturbations make all monopoles irreducible and non-degenerate.** -/
theorem exists_exact_isSuitable
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) ∧
      ∀ x, u x ≠ 0) (h0 : ∀ k, 0 ∈ restrictedPerturbations he u k) :
    ∃ ξ : Y → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ ∧
      ∀ k, IsSuitable he u k (frameTwoForm he (exactForm he ξ)) := by
  obtain ⟨ξ, hξ, h⟩ := exists_isSuitable_add_exactForm hu h0
  exact ⟨ξ, hξ, fun k => by simpa only [zero_add] using h k⟩

end FurtherProofs.MonopoleKnot

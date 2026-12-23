/-
Isotopic diffeomorphisms carry a Spin^c structure to the same one.
-/
import Canon.Lemmas.HeegaardFloer.SpinClassPushforward
import Canon.Lemmas.Manifold.SmoothIsotopyRefl
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-!
# `Spin^c` structures along smooth families of diffeomorphisms

A smooth family of diffeomorphisms carries a field without zeros to a family of such fields,
continuous in time and point together as the inverses of the members depend continuously on both.
So the ends of the family carry each structure to the same one, and a diffeomorphism smoothly
isotopic to the identity carries each structure to itself.

## Main results

* `FloerAnalysis.continuousOn_pushField_diffeomorph_family`: the family of fields.
* `FloerAnalysis.isCarriedBy_of_family`: the ends carry a structure alike.
* `FloerAnalysis.isCarriedBy_self_of_isSmoothlyIsotopicRefl`: the case of an end at the identity.
-/

open scoped Manifold ContDiff
open Set Topology Bundle
open Manifold (pushField)

noncomputable section

namespace FloerAnalysis

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {Y' : Type} [TopologicalSpace Y'] [T2Space Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']

/-- The images of a field under the members of a smooth family are continuous in time and point
together, for times between zero and one. -/
theorem continuousOn_pushField_diffeomorph_family {Ψ : ℝ → Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y'}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × Y => Ψ p.1 p.2)
    {u : ∀ q : Y, TangentSpace (𝓡 3) q}
    (hu : Continuous fun q : Y => (⟨q, u q⟩ : TangentBundle (𝓡 3) Y)) :
    ContinuousOn (fun p : ℝ × Y' =>
      (⟨p.2, pushField (𝓡 3) (𝓡 3) (Ψ p.1) u p.2⟩ : TangentBundle (𝓡 3) Y'))
      (Icc (0 : ℝ) 1 ×ˢ univ) := by
  set J : ℝ × Y → Y' := fun p => Ψ p.1 p.2 with hJ
  let E : Icc (0 : ℝ) 1 × Y ≃ Icc (0 : ℝ) 1 × Y' :=
    { toFun := fun p => (p.1, Ψ p.1 p.2)
      invFun := fun p => (p.1, (Ψ p.1).symm p.2)
      left_inv := fun p => Prod.ext rfl ((Ψ p.1).symm_apply_apply p.2)
      right_inv := fun p => Prod.ext rfl ((Ψ p.1).apply_symm_apply p.2) }
  have hE : Continuous E := continuous_fst.prodMk
    (hΨ.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  let e := hE.homeoOfEquivCompactToT2
  have hz : Continuous (zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type)) :=
    (contMDiff_zeroSection (n := 0) (IB := 𝓘(ℝ, ℝ)) ℝ (TangentSpace 𝓘(ℝ, ℝ))).continuous
  have hW : Continuous fun p : ℝ × Y =>
      (equivTangentBundleProd 𝓘(ℝ, ℝ) ℝ (𝓡 3) Y).symm
        (zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ)) p.1, ⟨p.2, u p.2⟩) :=
    (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous.comp
      ((hz.comp continuous_fst).prodMk (hu.comp continuous_snd))
  have hT := ((hΨ.continuous_tangentMap (by simp)).comp hW).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd :
      Continuous fun p : Icc (0 : ℝ) 1 × Y => ((p.1 : ℝ), p.2))
  have hG := hT.comp e.symm.continuous
  have hι : ContinuousOn (fun p : ℝ × Y' => ((projIcc 0 1 zero_le_one p.1, p.2) :
      Icc (0 : ℝ) 1 × Y')) (Icc (0 : ℝ) 1 ×ˢ univ) :=
    ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd).continuousOn
  refine (hG.comp_continuousOn hι).congr ?_
  rintro ⟨t, q⟩ ⟨ht, -⟩
  obtain ⟨p, rfl⟩ := surjective_coe (Ψ t) q
  have hpr : (projIcc 0 1 zero_le_one t : Icc (0 : ℝ) 1) = ⟨t, ht⟩ := projIcc_of_mem _ ht
  have hs : e.symm (⟨t, ht⟩, Ψ t p) = (⟨t, ht⟩, p) := by
    rw [Homeomorph.symm_apply_eq]
    rfl
  simp only [Function.comp_apply, hpr]
  erw [hs]
  show (⟨Ψ t p, pushField (𝓡 3) (𝓡 3) (Ψ t) u (Ψ t p)⟩ : TangentBundle (𝓡 3) Y') =
    ⟨J (t, p), mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) J (t, p) ((0 : ℝ), u p)⟩
  refine congrArg (fun v => (⟨Ψ t p, v⟩ : TangentBundle (𝓡 3) Y')) ?_
  rw [pushField_diffeomorph_apply]
  erw [mfderiv_prod_eq_add_apply (hΨ.mdifferentiableAt (by simp)), map_zero, zero_add]

/-- **The ends of a smooth family carry a structure to the same one.** -/
theorem isCarriedBy_of_family {Ψ : ℝ → Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y'}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × Y => Ψ p.1 p.2)
    {s : Manifold.VectorFieldClass (𝓡 3) Y} {s' : Manifold.VectorFieldClass (𝓡 3) Y'}
    (hs : IsCarriedBy (Ψ 0) s s') : IsCarriedBy (Ψ 1) s s' := by
  obtain ⟨t, ht⟩ := exists_isCarriedBy (Ψ 1) s
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quotient.exists_rep s
  have hs' := mk_pushField_eq_of_isCarriedBy (Ψ 0) hs hu rfl
  have ht' := mk_pushField_eq_of_isCarriedBy (Ψ 1) ht hu rfl
  suffices t = s' by rwa [← this]
  rw [← hs', ← ht']
  exact (Quotient.sound fun x => ⟨fun r => pushField (𝓡 3) (𝓡 3) (Ψ r) u,
    (continuousOn_pushField_diffeomorph_family hΨ hu.1).mono
      (prod_mono subset_rfl (subset_univ _)),
    fun r _ y _ => ⟨(isRelativeVectorField_pushField (Ψ r) hu).2.1 y,
      fun hy => by simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hy⟩,
    fun y _ => ⟨rfl, rfl⟩⟩).symm

omit [CompactSpace Y] in
/-- The identity carries every structure to itself. -/
theorem isCarriedBy_self_of_forall_eq {e : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} (he : ∀ q, e q = q)
    (s : Manifold.VectorFieldClass (𝓡 3) Y) : IsCarriedBy e s s := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quotient.exists_rep s
  refine ⟨u, hu, u, hu, rfl, rfl, fun q => ?_⟩
  have hd : mfderiv (𝓡 3) (𝓡 3) e q = ContinuousLinearMap.id ℝ _ := by
    rw [show (e : Y → Y) = id from funext he]
    exact mfderiv_id
  rw [he q, hd]
  rfl

/-- **A diffeomorphism smoothly isotopic to the identity carries every structure to itself.** -/
theorem isCarriedBy_self_of_isSmoothlyIsotopicRefl [T2Space Y] {φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
    (h : Manifold.IsSmoothlyIsotopicRefl φ) (s : Manifold.VectorFieldClass (𝓡 3) Y) :
    IsCarriedBy φ s s := by
  obtain ⟨Ψ, hΨ, h0, h1⟩ := h.exists_family
  have e1 : Ψ 1 = φ := DFunLike.ext _ _ h1
  exact e1 ▸ isCarriedBy_of_family hΨ (isCarriedBy_self_of_forall_eq h0 s)

end FloerAnalysis

end

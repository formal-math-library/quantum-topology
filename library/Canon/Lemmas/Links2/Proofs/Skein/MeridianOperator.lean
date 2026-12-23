import Canon.Bridge.Proofs.Skein.LocalizedSkein

/-!
# The operator that adds a meridian of a knot

On the skein module of the complement of a knot in the `3`-sphere the proofs on localized skein
modules build an endomorphism that adds a meridian, from a tube around the knot.  Thickening links
identifies this skein module with the official one, and then the endomorphism is the one that
officially adds a meridian.

## Main results

* `Published2.Links.MeridianOperator.exists_equiv_isMeridianOperator_iff`
-/

open Set Function
open scoped Manifold ContDiff

namespace Published2.Links.MeridianOperator

open _root_.Skein _root_.Skein.OtherBridge

variable {K : Canon.Knot} {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}

/-- Let `K` be a knot with a tube `τ`, and `K'` an official knot of the `3`-sphere with the same
image.  Thickening links is an isomorphism `Ψ` of the skein modules of their complements, and an
endomorphism `μ` of the official one officially adds a meridian of the knot if and only if `Ψ`
carries the endomorphism of the proofs that adds a meridian to `μ`. -/
theorem exists_equiv_isMeridianOperator_iff
    (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ) (hi : Injective τ)
    (ho : Canon.IsOrientationPreserving Canon.SolidTorus.orientation (Canon.standardOrientation 3)
      τ)
    (hcore : range (fun z : Circle => τ (z, 0)) = K.1.image) {R : Type*} [CommRing R] (A : Rˣ)
    {K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K'.carrier = K.1.sphereImage) :
    ∃ Ψ : Canon.SkeinModule K.complementOrientation R A ≃ₗ[R]
        SkeinModule ((Manifold.sphereOrientation 3).restrictOpens K'.complement) R A,
      (∀ (L : Canon.FramedLink (𝓡 3) K.sphereComplement)
          (U : FramedLink (𝓡 3) K.sphereComplement) (V : FramedLink (𝓡 3) K'.complement),
        linkClass L = Quotient.mk (FramedLink.isotopySetoid (𝓡 3) K.sphereComplement) U →
        Subtype.val '' (V : Set K'.complement) = Subtype.val '' (U : Set K.sphereComplement) →
          Ψ (Canon.SkeinModule.mk _ R A L) = SkeinModule.mk _ R A V) ∧
      ∀ μ, IsMeridianOperator K' ((Manifold.sphereOrientation 3).restrictOpens K'.complement) A μ ↔
        ∀ z, Ψ (Canon.Knot.meridianAction hτ hi ho hcore A z) = μ (Ψ z) := by
  have hg : Diffeomorph.refl (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞ ''
      K'.carrier = K.1.sphereImage := by simpa using hK
  obtain ⟨φ, hφ⟩ := exists_complementDiffeo _ hg
  have hφo := preserves_complementDiffeo _ (Manifold.Orientation.preserves_diffeomorph_refl _) φ hφ
  obtain ⟨Φ, hΦ⟩ := exists_complementSkeinEquiv K A
  have hval : ∀ V : Set K'.complement, Subtype.val '' (φ '' V) = Subtype.val '' V := fun V => by
    rw [image_image]
    exact image_congr fun x _ => hφ x
  have hΨ : ∀ (L : Canon.FramedLink (𝓡 3) K.sphereComplement)
      (U : FramedLink (𝓡 3) K.sphereComplement) (V : FramedLink (𝓡 3) K'.complement),
      linkClass L = Quotient.mk (FramedLink.isotopySetoid (𝓡 3) K.sphereComplement) U →
      Subtype.val '' (V : Set K'.complement) = Subtype.val '' (U : Set K.sphereComplement) →
      (Φ.trans (SkeinModule.mapEquiv φ hφo).symm) (Canon.SkeinModule.mk _ R A L) =
        SkeinModule.mk _ R A V := fun L U V h hV => by
    rw [LinearEquiv.trans_apply, hΦ L U h, LinearEquiv.symm_apply_eq]
    exact (SkeinModule.map_mk_of_coe_eq φ.contMDiff φ.injective hφo
      (Subtype.val_injective.image_injective ((hval _).trans hV)).symm).symm
  have key : ∀ μ, IsMeridianOperator K' _ A μ → ∀ z,
      (Φ.trans (SkeinModule.mapEquiv φ hφo).symm) (Canon.Knot.meridianAction hτ hi ho hcore A z) =
        μ ((Φ.trans (SkeinModule.mapEquiv φ hφo).symm) z) := fun μ hμ z => by
    induction z using Canon.SkeinModule.induction_on with
    | h0 => simp only [map_zero]
    | hadd u v hu hv => simp only [map_add, hu, hv]
    | hmk r L =>
      obtain ⟨U, T, δ, L₁, L₂, hext, hδ, hδπ, hL₁, hL₂, hdis, himg⟩ :=
        exists_meridianExtension_linkClass _ hg L
      have hcoe : ∀ V : FramedLink (𝓡 3) K.sphereComplement,
          Subtype.val '' ((V.map φ.symm : FramedLink (𝓡 3) K'.complement) : Set K'.complement) =
            Subtype.val '' (V : Set K.sphereComplement) := fun V => by
        rw [FramedLink.coe_map φ.symm.contMDiff φ.symm.injective hφo.diffeomorph_symm, ← hval]
        exact congrArg _ (φ.toEquiv.image_symm_image _)
      have hrefl : ∀ S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
          (Diffeomorph.refl (𝓡 3) _ ∞).symm '' S = S := fun S => image_id S
      rw [hrefl] at hdis
      rw [hrefl, hrefl] at himg
      simp only [map_smul, Canon.Knot.meridianAction_mk hτ hi ho hcore A hext,
        hΨ L L₁ _ hL₁ (hcoe L₁), hΨ U L₂ _ hL₂ (hcoe L₂)]
      refine congrArg (r • ·) (hμ T δ _ _ hδ hδπ ?_ ?_).symm
      · rwa [hcoe]
      · rw [hcoe, hcoe, himg]
  refine ⟨_, hΨ, fun μ => ⟨key μ, fun h => ?_⟩⟩
  obtain ⟨μ₀, hμ₀⟩ := exists_isMeridianOperator K' _ A
  convert hμ₀
  refine LinearMap.ext fun y => ?_
  obtain ⟨z, rfl⟩ := (Φ.trans (SkeinModule.mapEquiv φ hφo).symm).surjective y
  exact (h z).symm.trans (key μ₀ hμ₀ z)

end Published2.Links.MeridianOperator

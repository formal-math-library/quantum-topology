import Canon.Lemmas.ClassicalLanglands.DModule.Cotangent
import Canon.Lemmas.FurtherNotions.CotangentBundle.SymmetricSymbols

/-!
# One-forms as sections of the cotangent bundle

Over an affine open `U` of a smooth scheme in characteristic zero the sections of the cotangent
bundle are the one-forms on `U`: along the section of a form `ω` the symbol of a vector field `θ`
restricts to the function `ω(θ)`.

## Main results

* `FurtherNotions.CotangentBundle.formSection`: the section of a one-form.
* `FurtherNotions.CotangentBundle.existsUnique_formSection_eq`: every section is that of one form.
-/

universe u

noncomputable section

namespace FurtherNotions.CotangentBundle

open AlgebraicGeometry CategoryTheory ClassicalLanglands DerivedGeometry KaehlerDifferential

attribute [local instance] sectionsAlgebra operatorsRing symbolRingCommRing

/-- The functions on the preimage of an affine open with a chart. -/
theorem exists_iso_of_chart {X Y : Scheme.{u}} (π : Y ⟶ X) {U : X.Opens} (hU : IsAffineOpen U)
    {R : CommRingCat.{u}} (φ : Γ(X, U) ⟶ R) (f : Spec R ⟶ Y) [IsOpenImmersion f]
    (hf : f.opensRange = π ⁻¹ᵁ U) (h : f ≫ π = Spec.map φ ≫ hU.fromSpec) :
    ∃ e : Γ(Y, π ⁻¹ᵁ U) ≅ R, π.app U ≫ e.hom = φ := by
  have hle : f ⁻¹ᵁ π ⁻¹ᵁ U = ⊤ := by rw [← hf, Scheme.Hom.preimage_opensRange]
  have := f.isIso_app _ hf.ge
  refine ⟨asIso (f.app (π ⁻¹ᵁ U)) ≪≫ (Spec R).presheaf.mapIso (eqToIso hle).op.symm ≪≫
    Scheme.ΓSpecIso R, ?_⟩
  have e : π.app U ≫ f.app (π ⁻¹ᵁ U) = (Spec.map φ ≫ hU.fromSpec).app U ≫
      (Spec R).presheaf.map (eqToHom (by rw [← h]; rfl)).op := Scheme.Hom.congr_app h U
  have e' : (Spec.map φ ≫ hU.fromSpec).app U = φ ≫ (Scheme.ΓSpecIso R).inv ≫
      (Spec R).presheaf.map (eqToHom (by
        rw [Scheme.Hom.comp_preimage, hU.fromSpec_preimage_self, Scheme.Hom.preimage_top])).op := by
    rw [Scheme.Hom.comp_app, hU.fromSpec_app_self, Category.assoc, (Spec.map φ).naturality,
      reassoc_of% Scheme.ΓSpecIso_inv_naturality φ]
    rfl
  simp only [Iso.trans_hom, asIso_hom, reassoc_of% e, e', Category.assoc]
  refine (congrArg (φ ≫ (Scheme.ΓSpecIso R).inv ≫ ·) ?_).trans
    ((congrArg (φ ≫ ·) (Scheme.ΓSpecIso R).inv_hom_id).trans (Category.comp_id φ))
  rw [Functor.mapIso_hom, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
    Subsingleton.elim (_ ≫ _) (𝟙 _), CategoryTheory.Functor.map_id, Category.id_comp]

/-- If the one-forms are a finite projective module, they are the linear forms on the
derivations. -/
theorem bijective_formPairing {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    [Module.Finite A Ω[A⁄k]] [Module.Projective A Ω[A⁄k]] :
    Function.Bijective (formPairing (k := k) (A := A)) :=
  ((linearMapEquivDerivation k A).congrLeft A A).bijective.comp
    (Module.bijective_dual_eval A Ω[A⁄k])

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {U : X.left.Opens}

/-- The values of the symbols along a one-form `ω`: a function has itself as value and a derivation
`θ` has the value `ω(θ)`. -/
def formValue (hU : IsAffineOpen U) (ω : Ω[Γ(X.left, U)⁄k]) : SymbolRing X U →+* Γ(X.left, U) :=
  (SymmetricAlgebra.lift (formPairing ω)).toRingHom.comp (symmetricSymbols hU).symm.toRingHom

theorem formValue_functionSymbol (hU : IsAffineOpen U) (ω : Ω[Γ(X.left, U)⁄k]) (a : Γ(X.left, U)) :
    formValue hU ω (functionSymbol X U a) = a := by
  refine (congrArg (SymmetricAlgebra.lift (formPairing ω)) ((RingEquiv.symm_apply_eq _).2
    (symmetricSymbols_algebraMap hU a).symm)).trans ?_
  exact AlgHom.commutes _ a

theorem formValue_derivationSymbol (hU : IsAffineOpen U) (ω : Ω[Γ(X.left, U)⁄k])
    (θ : Derivation k Γ(X.left, U) Γ(X.left, U)) :
    formValue hU ω (derivationSymbol hU θ) = formPairing ω θ :=
  (congrArg (SymmetricAlgebra.lift (formPairing ω)) ((RingEquiv.symm_apply_eq _).2
    (symmetricSymbols_ι hU θ).symm)).trans (SymmetricAlgebra.lift_ι_apply _ θ)

/-- Every map from the symbols to the functions which fixes the functions is given by exactly one
one-form. -/
theorem existsUnique_formValue_eq (hU : IsAffineOpen U) {ψ : SymbolRing X U →+* Γ(X.left, U)}
    (hψ : ∀ a, ψ (functionSymbol X U a) = a) : ∃! ω, formValue hU ω = ψ := by
  have := SmoothCrystals.smooth_functions (k := k) hU
  have hs (a : Γ(X.left, U)) (θ) :
      ψ (derivationSymbol hU (a • θ)) = a * ψ (derivationSymbol hU θ) :=
    (congrArg ψ ((congrArg (vectorSymbol X U)
      ((vectorFieldsEquivDerivation hU).symm.map_smul a θ)).trans (vectorSymbol_smul a _))).trans
        ((map_mul ψ _ _).trans (congrArg (· * _) (hψ a)))
  let l : Derivation k Γ(X.left, U) Γ(X.left, U) →ₗ[Γ(X.left, U)] Γ(X.left, U) :=
    { ψ.toAddMonoidHom.comp (derivationSymbol hU) with map_smul' := hs }
  obtain ⟨ω, hω⟩ := bijective_formPairing.surjective l
  have hω' (θ) : formPairing ω θ = ψ (derivationSymbol hU θ) := LinearMap.congr_fun hω θ
  refine ⟨ω, ?_, fun ω' h => bijective_formPairing.injective (LinearMap.ext fun θ => ?_)⟩
  · let F : SymmetricAlgebra Γ(X.left, U) (Derivation k Γ(X.left, U) Γ(X.left, U)) →ₐ[Γ(X.left, U)]
        Γ(X.left, U) :=
      { ψ.comp (symmetricSymbols hU).toRingHom with
        commutes' := fun a => (congrArg ψ (symmetricSymbols_algebraMap hU a)).trans (hψ a) }
    have hF : SymmetricAlgebra.lift (formPairing ω) = F :=
      SymmetricAlgebra.algHom_ext <| LinearMap.ext fun θ =>
        (SymmetricAlgebra.lift_ι_apply _ θ).trans
          ((hω' θ).trans (congrArg ψ (symmetricSymbols_ι hU θ).symm))
    exact RingHom.ext fun s => (DFunLike.congr_fun hF _).trans
      (congrArg ψ ((symmetricSymbols hU).apply_symm_apply s))
  · rw [hω', ← h, formValue_derivationSymbol]

variable (U : X.left.affineOpens)

/-- The section of the cotangent bundle over an affine open given by a one-form. -/
def formSection (ω : Ω[Γ(X.left, U.1)⁄k]) : U.1.toScheme ⟶ cotangentBundle X :=
  U.2.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (formValue U.2 ω)) ≫ cotangentChartHom X U

theorem specMap_formValue_comp (ω : Ω[Γ(X.left, U.1)⁄k]) :
    Spec.map (CommRingCat.ofHom (formValue U.2 ω)) ≫
      Spec.map (CommRingCat.ofHom (functionSymbol X U.1)) = 𝟙 _ := by
  rw [← Spec.map_comp, ← Spec.map_id]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (formValue_functionSymbol U.2 ω)))

theorem formSection_projection (ω : Ω[Γ(X.left, U.1)⁄k]) :
    formSection U ω ≫ cotangentProjection X = U.1.ι := by
  rw [formSection, Category.assoc, Category.assoc, (isPullback_cotangentChartHom U).w,
    Category.assoc, reassoc_of% specMap_formValue_comp U ω, Iso.hom_inv_id_assoc]

/-- **The sections of the cotangent bundle** over an affine open are the one-forms. -/
theorem existsUnique_formSection_eq {s : U.1.toScheme ⟶ cotangentBundle X}
    (hs : s ≫ cotangentProjection X = U.1.ι) : ∃! ω, formSection U ω = s := by
  have h := isPullback_cotangentChartHom U
  let t := h.lift s (𝟙 _) (hs.trans (Category.id_comp _).symm)
  have ht : t ≫ cotangentChartHom X U = s := h.lift_fst _ _ _
  have ht' : t ≫ Spec.map (CommRingCat.ofHom (functionSymbol X U.1)) = U.2.isoSpec.hom := by
    rw [← cancel_mono U.2.isoSpec.inv, Category.assoc, Iso.hom_inv_id]
    exact h.lift_snd _ _ _
  let ψ := Spec.preimage (U.2.isoSpec.inv ≫ t)
  have hψ : Spec.map ψ = U.2.isoSpec.inv ≫ t := Spec.map_preimage _
  have hψ' : CommRingCat.ofHom (functionSymbol X U.1) ≫ ψ = 𝟙 _ := Spec.map_injective (by
    rw [Spec.map_comp, hψ, Category.assoc, ht', Iso.inv_hom_id]
    exact (Spec.map_id _).symm)
  obtain ⟨ω, hω, huniq⟩ := existsUnique_formValue_eq U.2 (ψ := ψ.hom) fun a =>
    congrArg (fun f => f.hom a) hψ'
  refine ⟨ω, ?_, fun ω' h' => huniq ω' ?_⟩
  · dsimp only
    rw [formSection, hω, CommRingCat.ofHom_hom, hψ, Category.assoc, Iso.hom_inv_id_assoc, ht]
  · have e : U.2.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (formValue U.2 ω')) = t :=
      h.hom_ext (by rw [Category.assoc, ht]; exact h') (by
        rw [Category.assoc, reassoc_of% specMap_formValue_comp U ω', Iso.hom_inv_id]
        exact (h.lift_snd _ _ _).symm)
    have e' : CommRingCat.ofHom (formValue U.2 ω') = ψ := Spec.map_injective (by
      rw [hψ, ← e, Iso.inv_hom_id_assoc])
    exact congrArg CommRingCat.Hom.hom e'

end FurtherNotions.CotangentBundle

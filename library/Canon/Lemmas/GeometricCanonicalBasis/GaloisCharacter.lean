import Canon.Lemmas.GeometricCanonicalBasis.Comparison.AffineCover
import Canon.Lemmas.GeometricCanonicalBasis.FrobeniusCharacter
import Canon.Lemmas.GeometricCanonicalBasis.GaloisDifference
import Canon.Lemmas.GeometricCanonicalBasis.Generation.Separable
import Canon.Lemmas.GeometricCanonicalBasis.UnitExtension
import Canon.FurtherNotions.GeometricCanonicalBasis.AdicSheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

/-!
# The cohomology class of a character of the Galois group

A continuous homomorphism from the Galois group of a field to `ℚ_ℓ` gives a map from the constant
sheaf `ℚ̄_ℓ` on the spectrum of the field to its shift. The map is not zero if the homomorphism is
not. In particular the constant sheaf on a finite field has cohomology in degree one.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- A continuous function with values in `ℚ_ℓ` as a section of the constant sheaf `ℚ̄_ℓ`. -/
noncomputable def padicFunction {T : Type*} [TopologicalSpace T] {c : T → ℚ_[ℓ]}
    (hc : Continuous c) : adicFunctions ℓ T :=
  ⟨⟨fun t ↦ algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (c t), (continuous_algebraMap _ _).comp hc⟩,
    fun _ ↦ ⟨⊥, inferInstance, .of_forall fun _ ↦ IntermediateField.algebraMap_mem _ _⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- A non-zero continuous character of the Galois group gives a non-zero map from the constant sheaf
to its shift. -/
theorem exists_constant_hom_shift_ne_zero {k K : Type u} [Field k] [Field K] [Algebra k K]
    [IsGalois k K] {χ : Gal(K/k) → ℚ_[ℓ]} (hχ : Continuous χ)
    (hm : ∀ σ τ, χ (σ * τ) = χ σ + χ τ) {σ : Gal(K/k)} (hσ : χ σ ≠ 0) :
    ∃ φ : AdicComplex.constant ℓ (Spec (.of k)) ⟶ (AdicComplex.constant ℓ _)⟦(1 : ℤ)⟧, φ ≠ 0 := by
  by_contra! h
  let f : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  have : WeaklyEtale f := (weaklyEtale_SpecMap_iff k K).2 inferInstance
  have : Surjective f := ⟨fun _ ↦ ⟨default, Subsingleton.elim (α := Spec (.of k)) _ _⟩⟩
  let U : (Spec (.of k)).ProEt := .mk f
  let T : (Spec (.of k)).ProEt := .mk (𝟙 _)
  have hT : IsTerminal T := MorphismProperty.Over.mkIdTerminal _ _
  have hU : Sieve.generate (Presieve.singleton (hT.from U)) ∈ Scheme.ProEt.topology _ T := by
    have : Surjective (hT.from U).left :=
      ⟨fun _ ↦ ⟨(default : Spec (.of K)), Subsingleton.elim (α := Spec (.of k)) _ _⟩⟩
    exact generate_singleton_mem _ (inferInstanceAs (IsAffine (Spec _)))
      (inferInstanceAs (IsAffine (Spec _)))
  let fst (W : (Spec (.of k)).ProEt) := proEtBaseChangeFst f W
  let snd (W : (Spec (.of k)).ProEt) := ((proEtBaseChange f).obj W).hom
  have hsq (W : (Spec (.of k)).ProEt) : fst W ≫ W.hom = snd W ≫ f := pullback.condition
  let M := (AdicSheaf.pushforward ℓ f).obj (SheafOfModules.unit _)
  let η : SheafOfModules.unit (coefficientSheaf ℓ (Spec (.of k))) ⟶ M :=
    SheafOfModules.unitToPushforwardObjUnit (coefficientMap ℓ f)
  have : Mono η := by
    refine (SheafOfModules.forget _).mono_of_mono_map
      (PresheafOfModules.mono_of_injective fun W c c' h ↦ ?_)
    have hW : Surjective (fst W.unop) := inferInstanceAs (Surjective (pullback.fst _ f))
    refine ULift.down_injective (Subtype.ext (ContinuousMap.ext fun y ↦ ?_))
    obtain ⟨z, rfl⟩ := hW.surj y
    exact congrArg (fun c ↦ c.down.1 z) h
  let x : M.val.presheaf.obj (op U) :=
    ⟨padicFunction (hχ.comp (continuous_galoisDifference (hsq U)))⟩
  obtain ⟨j, c, hc⟩ := exists_sub_mem_range hT (hT.from U) hU h η x fun W a b ↦ by
    have hab : a.left ≫ f = b.left ≫ f := (Over.w a.hom).trans (Over.w b.hom).symm
    refine ⟨⟨padicFunction (hχ.comp (continuous_galoisDifference hab))⟩,
      ULift.down_injective (Subtype.ext (ContinuousMap.ext fun z ↦ ?_))⟩
    change algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (χ (galoisDifference hab (fst W z))) =
      algebraMap _ _ (χ (galoisDifference (hsq U) (((proEtBaseChange f).map a).left z))) -
        algebraMap _ _ (χ (galoisDifference (hsq U) (((proEtBaseChange f).map b).left z)))
    rw [galoisDifference_apply_eq_mul (hsq U) _ _ hab (isPullback_proEtBaseChangeFst f a).w
      (isPullback_proEtBaseChangeFst f b).w ((Over.w ((proEtBaseChange f).map a).hom).trans
        (Over.w ((proEtBaseChange f).map b).hom).symm), hm, map_add, add_sub_cancel_right]
  have : Subsingleton ((proEtBaseChange f).obj T).left :=
    (Scheme.Hom.homeomorph (pullback.snd (𝟙 (Spec (.of k))) f)).injective.subsingleton
  let s (τ : Gal(K/k)) : Spec (.of K) ⟶ ((proEtBaseChange f).obj U).left :=
    pullback.lift (𝟙 _) (Spec.map (CommRingCat.ofHom (τ : K →+* K))) (by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact (Category.id_comp f).trans (congrArg (Spec.map <| CommRingCat.ofHom ·)
        (RingHom.ext fun x ↦ (τ.commutes x).symm)))
  have hs (τ : Gal(K/k)) : galoisDifference (hsq U) (s τ default) = τ :=
    galoisDifference_apply_eq (hsq U) (s τ) τ (pullback.lift_fst _ _ _)
      ((pullback.lift_snd _ _ _).trans (Category.id_comp _).symm) _
  have hs' (τ : Gal(K/k)) : c.down.1 (fst U (s τ default)) =
      algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (χ (galoisDifference (hsq U) (s τ default))) -
        j.down.1 (((proEtBaseChange f).map (hT.from U)).left (s τ default)) :=
    congrArg (fun c ↦ c.down.1 (s τ default)) hc
  have h₁ := (hs' σ).symm.trans
    ((congrArg c.down.1 (Subsingleton.elim (α := Spec (.of K)) _ _)).trans (hs' 1))
  rw [hs, hs, Subsingleton.elim (((proEtBaseChange f).map (hT.from U)).left (s σ default))
    (((proEtBaseChange f).map (hT.from U)).left (s 1 default)), sub_left_inj] at h₁
  exact hσ (((algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).injective h₁).trans
    (left_eq_add.1 ((congrArg χ (one_mul 1).symm).trans (hm 1 1))))

/-- The constant sheaf on a finite field has cohomology in degree one. -/
theorem exists_constant_hom_shift_ne_zero_of_finite (k : Type u) [Field k] [Finite k] :
    ∃ φ : AdicComplex.constant ℓ (Spec (.of k)) ⟶ (AdicComplex.constant ℓ _)⟦(1 : ℤ)⟧, φ ≠ 0 := by
  have := Fintype.ofFinite k
  obtain ⟨χ, hχ, hm, h⟩ := exists_frobeniusCharacter (k := k) (K := AlgebraicClosure k) ℓ
  refine exists_constant_hom_shift_ne_zero (K := AlgebraicClosure k) (χ := fun σ ↦ χ σ)
    (continuous_subtype_val.comp hχ) (fun σ τ ↦ ?_)
    (σ := FiniteField.frobeniusAlgEquivOfAlgebraic k _) ?_
  · simp [hm]
  · simp [h]

end ComparisonTheorems.GeometricCanonicalBasis

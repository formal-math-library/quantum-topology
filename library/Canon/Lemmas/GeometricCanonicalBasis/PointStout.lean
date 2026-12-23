import Canon.Lemmas.GeometricCanonicalBasis.AdicAbelian
import Canon.Lemmas.GeometricCanonicalBasis.PerversePoint
import Canon.Lemmas.GeometricCanonicalBasis.Stout

/-!
# The constant sheaf on a geometric point is stout

Stoutness is invariant under isomorphisms of complexes and of schemes, and the constant sheaf on an
algebraically closed field is stout.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated DerivedCategory

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime]

section Iso

variable {X Y : Scheme.{u}}

/-- A complex that is isomorphic to a stout perverse sheaf is stout. -/
theorem isStout_of_iso {K K' : AdicComplex ℓ X} (e : K ≅ K') (h : K.IsStout) : K'.IsStout where
  isPerverse := isPerverse_of_iso e h.isPerverse
  not_isZero h' := h.not_isZero (h'.of_iso e)
  supportLE {L C} f g d hT hL hL' hf := by
    refine h.supportLE (f ≫ e.inv) (e.hom ≫ g) d (isomorphic_distinguished _ hT _
      (Triangle.isoMk _ _ (Iso.refl L) e (Iso.refl C) ?_ ?_ ?_)) hL hL' fun h' ↦ hf ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) e.inv_hom_id).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm))
    · exact Category.comp_id _
    · exact (congrArg (d ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm)
    · rwa [← cancel_mono e.inv, zero_comp]

/-- The direct image of a stout perverse sheaf along an isomorphism is stout. -/
theorem isStout_pushforward (f : Y ⟶ X) [IsIso f] {K : AdicComplex ℓ Y} (h : K.IsStout) :
    AdicComplex.IsStout ((AdicComplex.pushforward ℓ f).obj K) where
  isPerverse := isPerverse_pushforward f h.isPerverse
  not_isZero h' := h.not_isZero (isZero_of_isZero_pushforward f h')
  supportLE {L C} a b d hT hL hL' ha := by
    have h' := isStout_of_iso ((AdicComplex.pushforwardHomInvIso f).symm.app K) h
    have h₁ := supportLE_pushforward f (h'.supportLE _ _ _
      ((AdicComplex.pushforward ℓ (inv f)).map_distinguished _ hT)
      (isConstructible_complex_pushforward _ hL) (supportLE_pushforward _ hL')
      fun h ↦ ha ((AdicComplex.pushforward ℓ (inv f)).map_injective
        (h.trans (Functor.map_zero _ _ _).symm)))
    refine supportLE_of_iso ?_ h₁
    exact (AdicComplex.pushforwardComp ℓ (inv f) f ≪≫ eqToIso (by rw [IsIso.inv_hom_id]) ≪≫
      AdicComplex.pushforwardId ℓ).app C

end Iso

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- A nonzero morphism from a constructible sheaf to the constant sheaf on a point is onto. -/
theorem epi_of_isConstructible {F : AdicSheaf ℓ (Spec (.of k))} (hF : F.IsConstructible)
    (f : F ⟶ SheafOfModules.unit _) (hf : f ≠ 0) : Epi f := by
  obtain ⟨I, hI, ⟨e⟩⟩ := exists_iso_free_of_isLisse (isLisse_of_isConstructible hF)
  obtain ⟨i, hi⟩ : ∃ i, SheafOfModules.ιFree i ≫ e.inv ≫ f ≠ 0 := by
    by_contra! h
    exact hf ((cancel_epi e.inv).1 (Cofan.IsColimit.hom_ext
      (SheafOfModules.isColimitFreeCofan I) _ _ fun i ↦
        (h i).trans ((congrArg _ comp_zero).trans comp_zero).symm))
  have := isIso_of_ne_zero hi
  have : Epi ((SheafOfModules.ιFree i ≫ e.inv) ≫ f) := by
    rw [Category.assoc]
    infer_instance
  exact epi_of_epi (SheafOfModules.ιFree i ≫ e.inv) f

/-- The constant sheaf on an algebraically closed field is stout. -/
theorem isStout_constant : (AdicComplex.constant ℓ (Spec (.of k))).IsStout where
  isPerverse := isSimplePerverse_constant.isPerverse
  not_isZero := isSimplePerverse_constant.not_isZero
  supportLE {L C} f g h hT hL hL' hf := by
    have hL₀ := (plus_isLE_iff L 0).1 (supportLE_point_iff.1 hL')
    have : L.IsLE 0 := supportLE_point_iff.1 hL'
    have : Plus.IsGE (AdicComplex.constant ℓ (Spec (.of k))) 0 :=
      inferInstanceAs (Plus.IsGE ((Plus.singleFunctor _ 0).obj _) 0)
    let H := Plus.homologyFunctor (AdicSheaf ℓ (Spec (.of k)))
    let e : (H 0).obj (AdicComplex.constant ℓ _) ≅ SheafOfModules.unit _ := homologySingleIso _ 0
    have h₀ : Epi ((H 0).map f ≫ e.hom) := epi_of_isConstructible (hL.2 0) _ fun h ↦
      hf (plus_eq_zero_of_homologyMap_eq_zero 0 f ((cancel_mono e.hom).1 (h.trans zero_comp.symm)))
    refine supportLE_point_iff.2 ((plus_isLE_iff C (-1)).2 fun i hi ↦ ?_)
    have h₁ : Epi ((H i).map f) := by
      obtain rfl | hi := eq_or_ne i 0
      · exact (epi_comp_iff_of_isIso _ e.hom).1 h₀
      · exact ⟨fun _ _ _ ↦ (isZero_homology_single _ hi).eq_of_src _ _⟩
    have : Epi ((H i).map g) := ((H 0).homologySequence_epi_shift_map_mor₂_iff _ hT i (i + 1) rfl).2
      ((hL₀ (i + 1) (by lia)).eq_of_tgt _ _)
    exact IsZero.of_epi_eq_zero ((H i).map g)
      (((H 0).homologySequence_epi_shift_map_mor₁_iff _ hT i).1 h₁)

end ComparisonTheorems.GeometricCanonicalBasis

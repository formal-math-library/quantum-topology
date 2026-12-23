import Canon.Lemmas.GeometricCanonicalBasis.Comparison.ValuationProduct
import Canon.Lemmas.GeometricCanonicalBasis.Generation.Extension
import Canon.Lemmas.GeometricCanonicalBasis.Generation.Idempotents
import Canon.Lemmas.GeometricCanonicalBasis.OpenCover
import Canon.Lemmas.GeometricCanonicalBasis.WeaklyEtale

/-!
# Adic functions on the generic fibre

Let `A` be integrally closed in a field `K`. The adic functions on the fibre over `K` of a weakly
étale scheme over `A` extend to the scheme.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TensorProduct

namespace ComparisonTheorems.GeometricCanonicalBasis

variable (ℓ : ℕ) [Fact ℓ.Prime]

variable {A K : Type u} [CommRing A] [Field K] [Algebra A K] [IsIntegrallyClosedIn A K]

/-- The adic functions on a weakly étale algebra over a normal ring are those on its generic
fibre. -/
theorem bijective_adicFunctionsComp_includeRight (B : Type u) [CommRing B] [Algebra A B]
    [Algebra.WeaklyEtale A B] :
    Function.Bijective (adicFunctionsComp.{u + 1} ℓ (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : B →ₐ[A] K ⊗[A] B).toRingHom)).base.hom) := by
  have h : Function.Injective (Algebra.TensorProduct.includeRight : B →ₐ[A] K ⊗[A] B) :=
    Algebra.TensorProduct.includeRight_injective (IsIntegralClosure.algebraMap_injective A A K)
  refine bijective_adicFunctionsComp ℓ _ (fun e _ he ↦ h (he.trans (map_zero _).symm)) fun e he ↦ ?_
  obtain ⟨b, rfl⟩ := WeaklyEtale.exists_one_tmul_eq he
  exact ⟨b, h ((map_mul _ _ _).trans he), rfl⟩

/-- The adic functions on an affine scheme that is weakly étale over a normal ring are those on its
generic fibre. -/
theorem bijective_adicFunctionsComp_of_isPullback {P W : Scheme.{u}} [IsAffine W] {f : P ⟶ W}
    {q : P ⟶ Spec (.of K)} {g : W ⟶ Spec (.of A)} [WeaklyEtale g]
    (h : IsPullback f q g (Spec.map (CommRingCat.ofHom (algebraMap A K)))) :
    Function.Bijective (adicFunctionsComp.{u + 1} ℓ f.base.hom) := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (W.isoSpec.inv ≫ g)
  algebraize [φ.hom]
  have : Algebra.WeaklyEtale A Γ(W, ⊤) := by
    rw [← weaklyEtale_SpecMap_iff]
    change WeaklyEtale (Spec.map φ)
    rw [hφ]
    infer_instance
  have h₁ := (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct A K Γ(W, ⊤))).flip
  have h₂ : IsPullback (f ≫ W.isoSpec.hom) q (Spec.map φ)
      (Spec.map (CommRingCat.ofHom (algebraMap A K))) :=
    h.of_iso (Iso.refl _) W.isoSpec (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp [hφ])
      (by simp)
  have h₃ : f ≫ W.isoSpec.hom = (h₂.isoIsPullback _ _ h₁).hom ≫ _ :=
    (h₂.isoIsPullback_hom_fst _ _ h₁).symm
  refine (Function.Bijective.of_comp_iff _
    (bijective_adicFunctionsComp_of_isIso ℓ W.isoSpec.hom)).1 ?_
  have h₄ := (bijective_adicFunctionsComp_of_isIso ℓ (h₂.isoIsPullback _ _ h₁).hom).comp
    (bijective_adicFunctionsComp_includeRight ℓ (K := K) (A := A) Γ(W, ⊤))
  refine (congrArg Function.Bijective (funext fun s ↦ ?_)).mpr h₄
  exact congrArg (fun g ↦ adicFunctionsComp ℓ g.base.hom s) h₃

set_option backward.isDefEq.respectTransparency false in
/-- Products in the pro-étale site are fibre products. -/
theorem isPullback_prod {X : Scheme.{u}} (U V : X.ProEt) :
    IsPullback (prod.fst : U ⨯ V ⟶ U).left (prod.snd : U ⨯ V ⟶ V).left U.hom V.hom := by
  have h := mapIsLimitOfPreservesOfIsLimit (Scheme.ProEt.forget X) _ _ (prodIsProd U V)
  exact Over.isPullback_of_binaryFan_isLimit _ h

section

variable [WeaklyEtale (Spec.map (CommRingCat.ofHom (algebraMap A K)))]

/-- The adic functions on a weakly étale scheme over a normal ring are those on its generic
fibre. -/
theorem bijective_restrictHom_unit_fst (U : (Spec (.of A)).ProEt) :
    Function.Bijective (restrictHom (SheafOfModules.unit (coefficientSheaf ℓ (Spec (.of A))))
      (prod.fst : U ⨯ .mk (Spec.map (CommRingCat.ofHom (algebraMap A K))) ⟶ U)) := by
  let Y : (Spec (.of A)).ProEt := .mk (Spec.map (CommRingCat.ofHom (algebraMap A K)))
  refine bijective_restrictHom_fst_of_forall (P := fun W ↦ IsAffine W.left) (fun U S hS ↦ ?_)
    (fun W hW ↦ ?_) U
  · refine mem_topology_of_opens (fun W : U.left.affineOpens ↦ W.1) (fun v ↦ ?_) S
      fun W ↦ hS _ _ W.2
    obtain ⟨W, hW, h, -⟩ := exists_isAffineOpen_mem_and_subset (x := v) (U := ⊤) trivial
    exact ⟨⟨W, hW⟩, h⟩
  · have h : IsPullback (prod.fst : W ⨯ Y ⟶ W).left (prod.snd : W ⨯ Y ⟶ Y).left W.hom
        (Spec.map (CommRingCat.ofHom (algebraMap A K))) := isPullback_prod W Y
    exact bijective_adicFunctionsComp_of_isPullback ℓ h

end

end ComparisonTheorems.GeometricCanonicalBasis

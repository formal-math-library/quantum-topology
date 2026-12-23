import Canon.InfinityCat.GoodMonoidal
import Canon.Lemmas.InfinityCat.MonoidalTensorIso

/-!
# Good monoidal infinity-categories along an isomorphism over the base

A map to the nerve `N(Δᵒᵖ)` that is isomorphic, over it, to a good monoidal infinity-category
is a good monoidal infinity-category: the isomorphism identifies the underlying
infinity-categories and carries tensor products to tensor products.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C D : SSet.{u + 1}} {p : C ⟶ NDelta.{u + 1} 1} {q : D ⟶ NDelta.{u + 1} 1}

/-- A map to `N(Δᵒᵖ)` that is isomorphic, over it, to a good monoidal infinity-category is a
good monoidal infinity-category. -/
theorem IsGoodMonoidal.of_iso_over (e : C ≅ D) (h : e.hom ≫ q = p) (hp : IsGoodMonoidal p) :
    IsGoodMonoidal q := by
  have h' : e.symm.hom ≫ p = q := by rw [Iso.symm_hom, ← h, e.inv_hom_id_assoc]
  let φ := fibreIsoOfIsoOver e.symm h' (NDelta.corolla 1)
  refine ⟨IsDeltaMonoidal.of_iso_over e h hp.1, fun K hK hs => ⟨((hp.2 K hK hs).1).of_iso φ,
    fun T hT c x hc => ?_⟩⟩
  have hpres := (hp.2 K hK hs).2 _ (hT.of_iso_over e.symm h')
  have h₁ := hc.comp_iso (φ.symm ⊗ᵢ φ.symm)
  have h₂ := (hpres _ _ h₁).comp_iso φ
  have hφ : (φ.inv ⊗ₘ φ.inv) ≫ (φ.hom ⊗ₘ φ.hom) = 𝟙 _ := by
    rw [tensorHom_comp_tensorHom, Iso.inv_hom_id, id_tensorHom_id]
  have eT : (φ.symm ⊗ᵢ φ.symm).hom ≫ ((φ.hom ⊗ₘ φ.hom) ≫ T ≫ φ.inv) ≫ φ.hom = T := by
    rw [tensorIso_hom, Iso.symm_hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [reassoc_of% hφ]
  have e₁ : ((c ≫ (φ.symm ⊗ᵢ φ.symm).hom) ≫ (φ.hom ⊗ₘ φ.hom) ≫ T ≫ φ.inv) ≫ φ.hom = c ≫ T := by
    rw [Category.assoc, Category.assoc, eT]
  have e₂ : φ.hom.app _ (((φ.hom ⊗ₘ φ.hom) ≫ T ≫ φ.inv).app _
      ((φ.symm ⊗ᵢ φ.symm).hom.app _ x)) = T.app _ x :=
    congrArg (fun m => m.app (op ⦋0⦌) x) eT
  rw [e₁, e₂] at h₂
  exact h₂

end InfinityCat

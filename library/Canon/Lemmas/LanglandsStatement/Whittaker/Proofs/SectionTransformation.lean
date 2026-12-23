import Canon.Lemmas.InfinityCat.CoCartesianSectionsComparison
import Canon.Lemmas.InfinityCat.Operators.TensorIso
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.LineLocality

/-!
# Isomorphic coCartesian sections have homotopic values

An isomorphism of coCartesian sections at one position, in their homotopy category, is an invertible
homotopy between their values. The values of a restricted section are those of the section.

## Main results

* `InfinityCat.homVertexEquiv_underlyingMap_restrictTo`
* `InfinityCat.exists_transformation_of_iso`
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

namespace InfinityCat

variable {X S K K' : SSet.{u}} {q : X ⟶ S} {g : K ⊗ NFin.{u} ⟶ S} {g₁ : K' ⊗ NFin.{u} ⟶ S}

/-- The values of a restricted section. -/
theorem homVertexEquiv_underlyingMap_restrictTo (a : K' ⟶ K) (h : a ▷ NFin.{u} ≫ g = g₁)
    (x : (underlying (coCartesianSectionsProj q g) : SSet.{u}) _⦋0⦌) :
    (homVertexEquiv K' X).symm ((InfinityCat.underlyingMap (coCartesianSectionsRestrictTo q a h)
      (coCartesianSectionsRestrictTo_proj a h)).app _ x).1.1.1 =
      a ≫ (homVertexEquiv K X).symm x.1.1.1 := by
  refine (congrArg (homVertexEquiv K' X).symm ?_).trans
    (HigherCat.homVertexEquiv_symm_pre_app a X x.1.1.1)
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (underlyingMap_ι
    (coCartesianSectionsRestrictTo q a h) (coCartesianSectionsRestrictTo_proj a h)) (op ⦋0⦌)) x
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app
    (coCartesianSectionsRestrictTo_ι (q := q) a h) (op ⦋0⦌)) x.1
  exact congrArg Prod.fst ((congrArg Subtype.val h₁).trans h₂)

/-- **Isomorphic coCartesian sections have homotopic values**, invertibly and over the base. -/
theorem exists_transformation_of_iso
    [Quasicategory (underlying (coCartesianSectionsProj q g) : SSet.{u})]
    {a b : (underlying (coCartesianSectionsProj q g) : SSet.{u}) _⦋0⦌} (θ : hoObj a ≅ hoObj b) :
    ∃ h : K ⊗ Δ[1] ⟶ X,
      ι₀ ≫ h = (homVertexEquiv K X).symm a.1.1.1 ∧ ι₁ ≫ h = (homVertexEquiv K X).symm b.1.1.1 ∧
        h ≫ q = fst _ _ ≫ lift (𝟙 K) (SSet.const (NFin.pt.{u} 1)) ≫ g ∧
        IsInvertibleTransformation h := by
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq θ.hom
  have he' : IsInvertibleEdge e := (isInvertibleEdge_iff_isIso_class e).2 (he ▸ θ.isIso_hom)
  let j := e.map (underlying (coCartesianSectionsProj q g)).ι
  have hj : IsInvertibleEdge j := IsInvertibleEdge.map he' _
  refine ⟨MonoidalClosed.uncurry
    (SSet.yonedaEquiv.symm j.edge ≫ (coCartesianSections q g).ι ≫ fst _ _),
    ?_, ?_, ?_, fun v => ?_⟩
  · change lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ _ = _
    rw [← homVertexEquiv_symm_app_eq_lift_comp_uncurry,
      NatTrans.comp_app_apply, yonedaEquiv_symm_app_zero, j.src_eq]
    rfl
  · change lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ _ = _
    rw [← homVertexEquiv_symm_app_eq_lift_comp_uncurry,
      NatTrans.comp_app_apply, yonedaEquiv_symm_app_one, j.tgt_eq]
    rfl
  · have hc : SSet.yonedaEquiv.symm j.edge ≫ (coCartesianSections q g).ι ≫ snd _ _ =
        SSet.const (NFin.pt.{u} 1) := by
      have h : SSet.yonedaEquiv.symm j.edge =
          SSet.yonedaEquiv.symm e.edge ≫ (underlying (coCartesianSectionsProj q g)).ι := by
        refine SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans ?_)
        exact ((SSet.yonedaEquiv_comp _ _).trans (congrArg
          ((underlying (coCartesianSectionsProj q g)).ι.app _) (Equiv.apply_symm_apply _ _))).symm
      rw [h, Category.assoc]
      exact (congrArg (SSet.yonedaEquiv.symm e.edge ≫ ·) (fibre_ι_comp _ _)).trans
        (SSet.comp_const _ _)
    rw [uncurry_coCartesianFamilies_comp, hc]
    simp only [← Category.assoc]
    congr 1
  · refine isInvertibleEdge_of_edge_eq ?_ (IsInvertibleEdge.map hj
      (coCartesianSectionsEval q g v))
    change _ = SSet.yonedaEquiv _
    rw [MonoidalClosed.uncurry_natural_left, ← comp_lift_const_assoc, ← coCartesianSectionsEval,
      SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl

end InfinityCat

end

import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ChernTensor
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.PulledActions
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SourceMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.TwistedFamilies

/-!
# Products with Chern classes and restrictions to charts

Let `φ : T ⟶ S` be a smooth map of quotient stacks. The products with the Chern classes of the
characters of the group of `T` on the inverse image of a complex are compatible with the restriction
of the complex to a chart of `S`, extended by zero.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_map_pulledAction`
-/

open CategoryTheory StatementNotions.EtaleCohomology WebsterWilliamson

namespace FurtherNotions.WebsterWilliamson

open QuotientStack Charts

variable {k F : Type} [Field k] [Fintype k] [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]
  {S T : QuotientStack k} {φ : Map T S} (hφ : φ.IsSmooth) {ℓ : ℕ} [Fact ℓ.Prime]

/-- The twists by a unit are compatible with the inverse image of a restriction to a chart. -/
theorem map_unitTwistPullIso_comp (u : ℤ_[ℓ]ˣ) (X : Chart S F) (M : WeilSheaf S F ℤ_[ℓ]) :
    ((pulledRestriction (etaleTopology T F) ℤ_[ℓ] (chartMap hφ)).obj X).map
        ((unitTwistPullIso F ℓ hφ u).hom.app M) ≫
      (tensorTwistIso ((chartMap hφ).op ⋙ yoneda.obj X ⋙ ModuleCat.free ℤ_[ℓ]) u).hom.app
        ((inverseImage hφ ℤ_[ℓ]).obj M) ≫
          (unitTwist T F u).map ((imageRestrictionIso F ℤ_[ℓ] hφ X).hom.app M) =
      (imageRestrictionIso F ℤ_[ℓ] hφ X).hom.app ((unitTwist S F u).obj M) ≫
        (inverseImage hφ ℤ_[ℓ]).map
            ((tensorTwistIso (yoneda.obj X ⋙ ModuleCat.free ℤ_[ℓ]) u).hom.app M) ≫
          (unitTwistPullIso F ℓ hφ u).hom.app
            (((extendedRestriction (etaleTopology S F) ℤ_[ℓ]).obj X).obj M) := by
  let s := chartMap (F := F) hφ
  let P := yoneda.obj X ⋙ ModuleCat.free ℤ_[ℓ]
  let N := (inverseImage (F := F) hφ ℤ_[ℓ]).obj M
  refine sheafTensor_hom_ext (P := s.op ⋙ P)
    (N := (inverseImage hφ ℤ_[ℓ]).obj ((unitTwist S F u).obj M)) fun Y q n ↦ ?_
  have h₁ := sheafTensor_obj_map_tensorSection (P := s.op ⋙ P)
    ((unitTwistPullIso F ℓ hφ u).hom.app M) q n
  have h₂ := tensorTwistMap_tensorSection (N := N) (P := s.op ⋙ P) u q n
  have h₃ := pulledTensorIso_tensorSection (J := etaleTopology T F) s (P := P) (M := M) q n
  have h₄ := pulledTensorIso_tensorSection (J := etaleTopology T F) s (P := P)
    (M := (unitTwist S F u).obj M) q n
  have h₅ := tensorTwistMap_tensorSection (N := M) (P := P) u q n
  let b := (tensorTwistIso (s.op ⋙ P) u).hom.app N
  let c := (unitTwist T F u).map ((imageRestrictionIso F ℤ_[ℓ] hφ X).hom.app M)
  let d := (inverseImage (F := F) hφ ℤ_[ℓ]).map ((tensorTwistIso P u).hom.app M)
  exact ((congrArg (fun x ↦ c.hom.app Y (b.hom.app Y x)) h₁).trans
    ((congrArg (c.hom.app Y) h₂).trans h₃)).trans ((congrArg (d.hom.app Y) h₄).trans h₅).symm

variable [NeZero (ℓ : k)] [IsAlgClosed F] (J : UnitsResolution.{0, 0} k) {K K' : WeilComplex S F ℓ}
  (hK : IsLevelTorsion ℓ K) (τ : (tateShift F S ℓ).obj K ≅ K')

/-- The products are compatible with the restriction to a chart, extended by zero. -/
theorem exists_map_pulledAction (X : Chart S F)
    (hX : IsLevelTorsion ℓ (((derivedRestriction _ ℤ_[ℓ]).obj X).obj K)) :
    ∃ σ : (tateShift F S ℓ).obj (((derivedRestriction _ ℤ_[ℓ]).obj X).obj K) ≅
        ((derivedRestriction _ ℤ_[ℓ]).obj X).obj K',
      ∀ χ : Character T, ((derivedFamily (pulledRestriction (etaleTopology T F) ℤ_[ℓ]
          (chartMap hφ))).obj X).map (pulledAction hφ J hK τ χ) ≫
            ((derivedImageIso F ℤ_[ℓ] hφ).hom.app K').app X =
        ((derivedImageIso F ℤ_[ℓ] hφ).hom.app K).app X ≫ pulledAction hφ J hX σ χ := by
  let Q := (chartMap (F := F) hφ).op ⋙ yoneda.obj X ⋙ ModuleCat.free ℤ_[ℓ]
  have (Y : (Chart T F)ᵒᵖ) : Module.Flat ℤ_[ℓ] (Q.obj Y) :=
    inferInstanceAs (Module.Flat ℤ_[ℓ] (_ →₀ ℤ_[ℓ]))
  obtain ⟨σ, hσ⟩ := exists_map_twistedClass_family
    (E := extendedRestriction (etaleTopology S F) ℤ_[ℓ])
    (E' := pulledRestriction (etaleTopology T F) ℤ_[ℓ] (chartMap hφ)) (X := X)
    (imageRestrictionIso_naturality ℤ_[ℓ] hφ) (map_unitTwistPullIso_comp hφ (twistUnit k ℓ 1) X)
    (T := tateShiftTensorIso ℓ Q) rfl τ
  exact ⟨σ, fun χ ↦ hσ _ _ _ (sheafTensor_chernAction (Q := Q) J (hK.inverseImage hφ))
    (χ.chernAction_naturality ℓ J _ _ _)⟩

end FurtherNotions.WebsterWilliamson

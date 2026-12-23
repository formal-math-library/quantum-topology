import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SiteSystems

/-!
# Charts of the source and the target of a smooth map

A smooth map of quotient stacks takes the charts of its source to charts of its target. The direct
image from a chart of the target is that from the chart of the source of the inverse image.

## Main definitions

* `FurtherNotions.WebsterWilliamson.chartImageMapIso`: the direct images from the charts.
-/

open CategoryTheory Functor WebsterWilliamson Weil QuotientStack LisseEtale

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] {S T : QuotientStack k} {φ : Map S T} (hφ : φ.IsSmooth)
  (F : Type) [Field F] [Algebra k F] {B : Type} [CommRing B] [Algebra k B] {I : Ideal B}
  {x : S.Points (B ⧸ I)} (hx : IsSmooth x)

section

variable [Algebra.IsSeparable k F]

/-- The inverse image of the conjugate of a sheaf is given by the identities. -/
theorem isGivenBy_inverseImageConj (R : Type) [CommRing R] (σ : F ≃ₐ[k] F) :
    IsGivenBy (inverseImageConj F hφ R σ) fun q ↦ 𝟙 ((conj σ).obj ((lisseMap F hφ).obj q)) :=
  fun K q ↦ (K.obj.map_id (.op ((conj σ).obj ((lisseMap F hφ).obj q)))).symm

/-- The direct image from a chart of the conjugate of a sheaf is given by the identities. -/
theorem isGivenBy_chartImageConj (R : Type) [CommRing R] (σ : F ≃ₐ[k] F) :
    IsGivenBy (chartImageConj F hx R σ) fun q ↦ 𝟙 ((conj σ).obj ((chartFibre F hx).obj q)) :=
  fun K q ↦ (K.obj.map_id (.op ((conj σ).obj ((chartFibre F hx).obj q)))).symm

/-- The part over a chart of the source is that over the same chart of the target. -/
def imageFibreHom (q : LisseEtale (affineStack k B) F) :
    (lisseMap F hφ).obj ((chartFibre F hx).obj q) ⟶ (chartFibre F (hφ hx)).obj q :=
  .mk (AlgHom.id k (q.ring ⧸ q.ideal I)) (AlgHom.id_comp _) 1
    ((one_smul ..).trans ((φ.onPoints_mapPoint ..).trans (mapPoint_id _).symm))

instance (q : LisseEtale (affineStack k B) F) : IsIso (imageFibreHom hφ F hx q) :=
  isIso_of_bijective _ Function.bijective_id

/-- The isomorphisms of the parts over a chart are natural. -/
theorem imageFibreHom_naturality {p q : LisseEtale (affineStack k B) F} (f : p ⟶ q) :
    (lisseMap F hφ).map ((chartFibre F hx).map f) ≫ imageFibreHom hφ F hx q =
      imageFibreHom hφ F hx p ≫ (chartFibre F (hφ hx)).map f :=
  Hom.ext rfl (congrArg₂ (fun a b : T.Group (p.ring ⧸ p.ideal I) ↦ a * b)
    ((map_one (mapGroup _)).trans (map_one (mapGroup _)).symm) (map_one (φ.onGroup _)))

/-- The parts over a chart of the source are those over the same chart of the target. -/
def imageFibreIso : chartFibre F (hφ hx) ≅ chartFibre F hx ⋙ lisseMap F hφ :=
  (NatIso.ofComponents (fun q ↦ asIso (imageFibreHom hφ F hx q)) fun f ↦
    imageFibreHom_naturality hφ F hx f).symm

/-- The isomorphism is compatible with the conjugates of schemes. -/
theorem imageFibreIso_app_conj (σ : F ≃ₐ[k] F) (q : LisseEtale (affineStack k B) F) :
    (imageFibreIso hφ F hx).inv.app ((conj σ).obj q) =
      (conj σ).map ((imageFibreIso hφ F hx).inv.app q) := by
  dsimp only [imageFibreIso]
  exact Hom.ext (Eq.trans (b := AlgHom.id k (q.ring ⧸ q.ideal I)) rfl rfl)
    (Eq.trans (b := (1 : T.Group (q.ring ⧸ q.ideal I))) rfl rfl)

end

/-- The direct images from the charts of the inverse image of a Weil sheaf. -/
def chartImageMapIso [Fintype k] [Algebra.IsAlgebraic k F] (R : Type) [CommRing R] :
    chartImage F (hφ hx) R ≅ Weil.inverseImage F hφ R ⋙ chartImage F hx R :=
  siteSystemIso (imageFibreIso hφ F hx) (isGivenBy_inverseImageConj hφ F R _)
    (isGivenBy_chartImageConj F hx R _) (isGivenBy_chartImageConj F (hφ hx) R _) fun q ↦ by
      let σ := (FiniteField.frobeniusAlgEquivOfAlgebraic k F).symm
      let f := (imageFibreIso hφ F hx).inv.app ((conj σ).obj q)
      let i := (lisseMap F hφ).map (𝟙 ((conj σ).obj ((chartFibre F hx).obj q)))
      have h : 𝟙 ((conj σ).obj ((lisseMap F hφ).obj ((chartFibre F hx).obj q))) ≫ i ≫ f = f :=
        (Category.id_comp (i ≫ f)).trans ((congrArg (· ≫ f) ((lisseMap F hφ).map_id _)).trans
          (Category.id_comp f))
      exact h.trans ((imageFibreIso_app_conj hφ F hx σ q).trans (Category.comp_id _).symm)

end FurtherNotions.WebsterWilliamson

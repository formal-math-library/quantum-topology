/-
Vanishing cycles computed by other resolutions.
-/
import Canon.Lemmas.Algebra.Homology.MappingConeSpan
import Canon.Lemmas.FurtherTheory.LagrangianFloer.DirectImage

/-!
# Vanishing cycles computed by other resolutions

Let `L → S` be a quasi-isomorphism of complexes of sheaves on `U`, and let `T` be a complex of
sheaves on `U` which is quasi-isomorphic to the direct image of a flasque resolution of the inverse
image of `L` on the cover by logarithms.  Then the vanishing cycles of `L` are isomorphic, in the
derived category, to the cone of a map `S → T`.

## Main definitions

* `FurtherTheory.LagrangianFloer.CycleResolution`: the data.
* `FurtherTheory.LagrangianFloer.CycleResolution.iso`: the isomorphism.
-/

open CategoryTheory Limits TopologicalSpace

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

section Cone

variable {k : Type} [CommRing k] {U P : TopCat.{0}} (i : P ⟶ U)

/-- The map of cones of inverse images of a commutative square of complexes of sheaves. -/
def imageConeMap {A B A₁ B₁ : SheafComplex k U} {a : A ⟶ B} {a₁ : A₁ ⟶ B₁} (x : A ⟶ A₁) (y : B ⟶ B₁)
    (w : a ≫ y = x ≫ a₁) : CochainComplex.mappingCone ((inverseImageFunctor k i).map a) ⟶
      CochainComplex.mappingCone ((inverseImageFunctor k i).map a₁) :=
  CochainComplex.mappingCone.map _ _ ((inverseImageFunctor k i).map x)
    ((inverseImageFunctor k i).map y) (by rw [← Functor.map_comp, w, Functor.map_comp])

/-- Quasi-isomorphisms induce quasi-isomorphisms of cones of inverse images. -/
theorem quasiIso_imageConeMap {A B A₁ B₁ : SheafComplex k U} {a : A ⟶ B} {a₁ : A₁ ⟶ B₁} {x : A ⟶ A₁}
    {y : B ⟶ B₁} (w : a ≫ y = x ≫ a₁) (hx : QuasiIso x) (hy : QuasiIso y) :
    QuasiIso (imageConeMap i x y w) :=
  CochainComplex.mappingCone.quasiIso_map _ _ _

end Cone

variable (k : Type) [CommRing k] {U : TopCat.{0}} (f : U → ℂ)

/-- Complexes of sheaves that compute the vanishing cycles of a complex `L`. -/
structure CycleResolution (L : SheafComplex k U) where
  /-- The complex in place of `L`. -/
  S : SheafComplex k U
  /-- The complex in place of the nearby cycles. -/
  T : SheafComplex k U
  /-- The resolution on the cover by logarithms. -/
  F : SheafComplex k (expCover f)
  /-- The resolution. -/
  ε : L ⟶ S
  /-- The comparison with the nearby cycles. -/
  β : S ⟶ T
  /-- The map to the direct image. -/
  γ : T ⟶ (directImageFunctor k (expProjection f)).obj F
  quasiIso_ε : QuasiIso ε
  quasiIso_cover : QuasiIso (((imageAdjunction k (expProjection f)).homEquiv _ _).symm (ε ≫ β ≫ γ))
  quasiIso_γ : QuasiIso
    (γ ≫ (directImageFunctor k (expProjection f)).map ((toResolution k _).app F))

namespace CycleResolution

variable {k f} {L : SheafComplex k U} (R : CycleResolution k f L)

/-- The resolution of the inverse image of `L` on the cover. -/
def cover : (inverseImageFunctor k (expProjection f)).obj L ⟶ R.F :=
  ((imageAdjunction k (expProjection f)).homEquiv _ _).symm (R.ε ≫ R.β ≫ R.γ)

theorem unit_comp_cover : (imageAdjunction k (expProjection f)).unit.app L ≫
    (directImageFunctor k (expProjection f)).map R.cover = R.ε ≫ R.β ≫ R.γ :=
  ((imageAdjunction k (expProjection f)).homEquiv_unit _ _ _).symm.trans
    (((imageAdjunction k (expProjection f)).homEquiv _ _).apply_symm_apply _)

theorem toResolution_comp_map :
    (toResolution k _).app ((inverseImageFunctor k (expProjection f)).obj L) ≫
      (resolution k _).map R.cover = R.cover ≫ (toResolution k _).app R.F :=
  ((toResolution k _).naturality R.cover).symm

/-- The map to the direct image of the K-injective resolution. -/
def toDirect : R.T ⟶ (directImageFunctor k (expProjection f)).obj ((resolution k _).obj R.F) :=
  R.γ ≫ (directImageFunctor k (expProjection f)).map ((toResolution k _).app R.F)

theorem toCoverDirectImage_comp : (toCoverDirectImage k f).app L ≫
    (directImageFunctor k (expProjection f)).map ((resolution k _).map R.cover) =
      R.ε ≫ R.β ≫ R.toDirect := by
  have e := congrArg (fun a => (imageAdjunction k (expProjection f)).unit.app L ≫
    (directImageFunctor k (expProjection f)).map a) R.toResolution_comp_map
  simp only [Functor.map_comp] at e
  refine (Category.assoc _ _ _).trans (e.trans ?_)
  rw [← Category.assoc, unit_comp_cover, Category.assoc, Category.assoc]
  rfl

variable {P : TopCat.{0}} (i : P ⟶ U)

/-- The cone of the comparison of the resolutions. -/
abbrev cone : SheafComplex k P :=
  CochainComplex.mappingCone ((inverseImageFunctor k i).map R.β)

/-- The cone with the direct image of a K-injective resolution. -/
abbrev middle : SheafComplex k P :=
  CochainComplex.mappingCone ((inverseImageFunctor k i).map (R.β ≫ R.toDirect))

/-- The map from the vanishing cycles. -/
def fromCycles : (vanishingCycleFunctor k f i).obj L ⟶ R.middle i :=
  imageConeMap i R.ε ((directImageFunctor k (expProjection f)).map ((resolution k _).map R.cover))
    R.toCoverDirectImage_comp

/-- The map from the cone of the resolutions. -/
def fromCone : R.cone i ⟶ R.middle i :=
  imageConeMap i (𝟙 _) R.toDirect (Category.id_comp _).symm

instance quasiIso_fromCycles : QuasiIso (R.fromCycles i) := by
  have : QuasiIso R.cover := R.quasiIso_cover
  obtain ⟨-, _, _, -⟩ := resolution_spec k ((inverseImageFunctor k (expProjection f)).obj L)
  obtain ⟨-, _, _, -⟩ := resolution_spec k R.F
  have : QuasiIso ((resolution k _).map R.cover) := by
    have : QuasiIso ((toResolution k _).app ((inverseImageFunctor k (expProjection f)).obj L) ≫
        (resolution k _).map R.cover) := by
      rw [toResolution_comp_map]
      infer_instance
    exact quasiIso_of_comp_left ((toResolution k _).app _) _
  exact quasiIso_imageConeMap i _ R.quasiIso_ε
    (quasiIso_directImage_map (expProjection f) ((resolution k _).map R.cover))

instance quasiIso_fromCone : QuasiIso (R.fromCone i) :=
  quasiIso_imageConeMap i _ inferInstance R.quasiIso_γ

/-- **Vanishing cycles are computed by resolutions.** -/
def iso : DerivedCategory.Q.obj ((vanishingCycleFunctor k f i).obj L) ≅
    DerivedCategory.Q.obj (R.cone i) :=
  asIso (DerivedCategory.Q.map (R.fromCycles i)) ≪≫
    (asIso (DerivedCategory.Q.map (R.fromCone i))).symm

end CycleResolution

end FurtherTheory.LagrangianFloer

end

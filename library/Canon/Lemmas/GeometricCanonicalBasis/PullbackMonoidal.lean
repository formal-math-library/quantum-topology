import Canon.Lemmas.GeometricCanonicalBasis.PullbackTensor
import Canon.FurtherNotions.GeometricCanonicalBasis.DerivedTensor
import Mathlib.CategoryTheory.Localization.Monoidal.Functor

/-!
# Inverse images and tensor products of sheaves of modules

The inverse image of sheaves of modules over sheaves of commutative rings is a monoidal functor if
the functor between the sites preserves finite products. In particular the inverse image of sheaves
of `ℚ̄_ℓ`-modules along a morphism of schemes is one.

## Main definitions

* `moduleSheafificationMonoidal`: the sheafification of presheaves of modules is monoidal.
* `sheafPullbackMonoidal`: the inverse image of sheaves of modules is monoidal.
* `AdicSheaf.pullbackMonoidal`: the inverse image of sheaves of `ℚ̄_ℓ`-modules is monoidal.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

noncomputable section

attribute [local instance] isMonoidal_inverseImage_W_toPresheaf
  monoidalPreadditive_presheafOfModules sheafOfModulesMonoidalCategory isRightAdjoint_pushforward

section

variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
  {R : Cᵒᵖ ⥤ CommRingCat.{u + 1}} (hR : Presheaf.IsSheaf J (R ⋙ forget₂ CommRingCat RingCat))
  [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}] [HasSheafify J AddCommGrpCat.{u + 1}]

/-- The functor that takes a presheaf of modules to the associated sheaf is monoidal. -/
@[instance_reducible]
def moduleSheafificationMonoidal : (moduleSheafification hR).Monoidal :=
  inferInstanceAs (Localization.Monoidal.toMonoidalCategory (moduleSheafification hR)
    (J.W.inverseImage (PresheafOfModules.toPresheaf.{u + 1} (R ⋙ forget₂ CommRingCat RingCat)))
    (moduleSheafificationUnitIso hR)).Monoidal

attribute [local instance] moduleSheafificationMonoidal

variable {D : Type (u + 1)} [Category.{u} D] {K : GrothendieckTopology D}
  {S : Dᵒᵖ ⥤ CommRingCat.{u + 1}} (hS : Presheaf.IsSheaf K (S ⋙ forget₂ CommRingCat RingCat))
  [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}] [HasSheafify K AddCommGrpCat.{u + 1}]
  {F : C ⥤ D} [F.IsContinuous J K] [HasTerminal C] [HasBinaryProducts C]
  [PreservesLimit (Functor.empty.{0} C) F] [PreservesLimitsOfShape (Discrete WalkingPair) F]
  (φ : (⟨_, hR⟩ : Sheaf J RingCat.{u + 1}) ⟶
    (F.sheafPushforwardContinuous RingCat.{u + 1} J K).obj ⟨_, hS⟩)

/-- The inverse image of sheaves of modules over sheaves of commutative rings is a monoidal
functor. -/
@[instance_reducible]
def sheafPullbackMonoidal : (SheafOfModules.pullback.{u + 1} φ).Monoidal :=
  let ψ : R ⋙ forget₂ CommRingCat RingCat ⟶ F.op ⋙ S ⋙ forget₂ CommRingCat RingCat := φ.hom
  have : (PresheafOfModules.pushforward.{u + 1} φ.hom).IsRightAdjoint :=
    isRightAdjoint_pushforward ψ
  let G := PresheafOfModules.pullback.{u + 1} ψ ⋙ moduleSheafification hS
  let W := J.W.inverseImage
    (PresheafOfModules.toPresheaf.{u + 1} (R ⋙ forget₂ CommRingCat RingCat))
  have : (PresheafOfModules.pullback.{u + 1} ψ).Monoidal := pullbackMonoidal ψ
  have : Localization.Lifting (moduleSheafification hR) W G (SheafOfModules.pullback.{u + 1} φ) :=
    ⟨SheafOfModules.sheafificationCompPullback φ⟩
  Localization.Monoidal.functorMonoidalOfComp (moduleSheafification hR) W _ G

end

attribute [local instance] AdicSheaf.monoidalCategory

variable (ℓ : ℕ) [Fact ℓ.Prime] {X Y : Scheme.{u}} (f : Y ⟶ X)

/-- The inverse image of sheaves of `ℚ̄_ℓ`-modules is a monoidal functor. -/
@[instance_reducible]
def AdicSheaf.pullbackMonoidal : (AdicSheaf.pullback ℓ f).Monoidal :=
  sheafPullbackMonoidal (coefficientSheaf ℓ X).property (coefficientSheaf ℓ Y).property
    (coefficientMap ℓ f)

end

end ComparisonTheorems.GeometricCanonicalBasis

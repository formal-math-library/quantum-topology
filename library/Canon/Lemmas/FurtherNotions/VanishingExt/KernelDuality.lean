/-
Duality for the projection of a product with a vector space.
-/
import Canon.Lemmas.MicrolocalSheaf.Transform.UnitComposite
import Canon.Lemmas.FurtherNotions.VanishingExt.LocalVanishing

/-!
# Duality for a projection

For a projection whose fibre is a vector space of dimension `n`, the morphisms from an object with
bounded support in the fibres to the inverse image of an object, shifted by `n`, are those from its
direct image to the object.  Similarly for a fibre that has a tube in a vector space.

## Main results

* `FurtherNotions.VanishingExt.nonempty_ballAdjunction`: the adjunction, for the unit ball.
* `FurtherNotions.VanishingExt.kills_directImage_iff`: duality for any finite-dimensional fibre.
* `FurtherNotions.VanishingExt.kills_directImage_iff_of_tube`: duality for a fibre with a tube.
-/

universe w w' u

open CategoryTheory Limits TopologicalSpace Topology TopCat.Sheaf.Microlocal
open MicrolocalSheaf.Transform

noncomputable section

namespace FurtherNotions.VanishingExt

/-! ### The transforms of the unit profile

The two transforms of the unit profile, the integrals over open and over closed unit balls, commute
with each other. So their composite in either order is the shift by minus the dimension, and they
are equivalences of categories. -/

section Transforms

variable (R : Type u) [Ring R]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} R)]
  (E : Type u) [NormedAddCommGroup E] (P : Type u) [TopologicalSpace P]

/-- The exchange of two displacements. -/
def swapDisplacements : total E (E × P) ≅ total E (E × P) :=
  TopCat.isoOfHomeo
    { toFun := fun v ↦ (v.2.1, v.1, v.2.2)
      invFun := fun v ↦ (v.2.1, v.1, v.2.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

/-- The exchange does not move the base point. -/
theorem swapDisplacements_proj :
    (swapDisplacements E P).hom ≫ proj E (E × P) ≫ proj E P = proj E (E × P) ≫ proj E P := rfl

/-- The two ways to move a point by two displacements. -/
theorem swapDisplacements_source :
    fibreMap E (forwardShiftMap E P) ≫ backwardShiftMap E P =
      (swapDisplacements E P).hom ≫ fibreMap E (backwardShiftMap E P) ≫ forwardShiftMap E P := by
  refine ConcreteCategory.hom_ext _ _ fun v ↦ ?_
  change ((v.2.2.1 + v.2.1 - v.1, v.2.2.2) : E × P) = (v.2.2.1 - v.1 + v.2.1, v.2.2.2)
  rw [add_sub_right_comm]

/-- The sources of the two composites of the unit transforms, with both displacements. -/
def swapSourceIso :
    ((inverseImagePlus R (backwardShiftMap E P) ⋙
        cutOpenPlus R (openRegion (0 : C(P × E × E, ℝ)))) ⋙
      inverseImagePlus R (fibreMap E (forwardShiftMap E P))) ⋙
      cutClosedPlus R ((closedRegion (0 : C(P × E × E, ℝ))).preimage
        (fibreProj E (total E P)).hom.continuous) ≅
    (((inverseImagePlus R (forwardShiftMap E P) ⋙
        cutClosedPlus R (closedRegion (0 : C(P × E × E, ℝ)))) ⋙
      inverseImagePlus R (fibreMap E (backwardShiftMap E P))) ⋙
      cutOpenPlus R ((Opens.map (fibreProj E (total E P))).obj
        (openRegion (0 : C(P × E × E, ℝ))))) ⋙
      inverseImagePlus R (swapDisplacements E P).hom :=
  let σ := (swapDisplacements E P).hom
  let O := openRegion (0 : C(P × E × E, ℝ))
  let C := closedRegion (0 : C(P × E × E, ℝ))
  let f := fibreMap E (forwardShiftMap E P)
  let b := fibreMap E (backwardShiftMap E P)
  let q := fibreProj E (total E P)
  Functor.isoWhiskerLeft (inverseImagePlus R (backwardShiftMap E P))
      (Functor.isoWhiskerRight (cutOpenPlusPullbackIso f O)
          (cutClosedPlus R (C.preimage q.hom.continuous)) ≪≫
        Functor.isoWhiskerLeft (inverseImagePlus R f) (cutOpenClosedPlusIso _ _)) ≪≫
    Functor.isoWhiskerRight
      (inverseImagePlusCompIso f (backwardShiftMap E P) ≪≫
        inverseImagePlusCongr (swapDisplacements_source E P) ≪≫
        (inverseImagePlusCompIso σ (b ≫ forwardShiftMap E P)).symm ≪≫
        Functor.isoWhiskerRight (inverseImagePlusCompIso b (forwardShiftMap E P)).symm _)
      (cutClosedPlus R (C.preimage q.hom.continuous) ⋙ cutOpenPlus R ((Opens.map f).obj O)) ≪≫
    Functor.isoWhiskerLeft (inverseImagePlus R (forwardShiftMap E P) ⋙ inverseImagePlus R b)
      ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (cutClosedPlusPullbackIso σ (C.preimage b.hom.continuous)).symm
          (cutOpenPlus R ((Opens.map σ).obj ((Opens.map q).obj O))) ≪≫
        Functor.isoWhiskerLeft (cutClosedPlus R (C.preimage b.hom.continuous))
          (cutOpenPlusPullbackIso σ ((Opens.map q).obj O)).symm) ≪≫
    Functor.isoWhiskerLeft (inverseImagePlus R (forwardShiftMap E P))
      (Functor.isoWhiskerRight (cutClosedPlusPullbackIso b C).symm
        (cutOpenPlus R ((Opens.map q).obj O) ⋙ inverseImagePlus R σ))

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [T2Space P]

/-- The two unit transforms commute. -/
def unitTransformsCommIso :
    forwardTransform R (0 : C(P × E × E, ℝ)) ⋙ backwardTransform R (0 : C(P × E × E, ℝ)) ≅
      backwardTransform R (0 : C(P × E × E, ℝ)) ⋙ forwardTransform R (0 : C(P × E × E, ℝ)) :=
  let q := fibreProj E (total E P)
  let F₀ := inverseImagePlus R (backwardShiftMap E P) ⋙
    cutOpenPlus R (openRegion (0 : C(P × E × E, ℝ)))
  let G₀ := inverseImagePlus R (forwardShiftMap E P) ⋙
    cutClosedPlus R (closedRegion (0 : C(P × E × E, ℝ)))
  have hF : ∀ c, HasFibreSupport (Y := base E P) (Metric.closedBall (0 : E) 2) (F₀.obj c) :=
    fun _ ↦ hasFibreSupport_cutOpenRegion (fun _ ↦ zero_le_one) _
  have hG : ∀ c, HasFibreSupport (Y := base E P) (Metric.closedBall (0 : E) 2) (G₀.obj c) :=
    fun _ ↦ hasFibreSupport_cutClosedRegion (fun _ ↦ zero_le_one) _
  Functor.isoWhiskerRight
      (fibreBaseChangeIso (Y := base E P) (Y' := total E P) (isCompact_closedBall (0 : E) 2)
        (forwardShiftMap E P) F₀ hF)
      (cutClosedPlus R (closedRegion (0 : C(P × E × E, ℝ))) ⋙ directImagePlus R (proj E P)) ≪≫
    Functor.isoWhiskerRight
      (fibreCutClosedIso (Y := total E P) (isCompact_closedBall (0 : E) 2)
        (closedRegion (0 : C(P × E × E, ℝ)))
        (F₀ ⋙ inverseImagePlus R (fibreMap E (forwardShiftMap E P)))
        fun c ↦ (hF c).inverseImage (forwardShiftMap E P))
      (directImagePlus R (proj E P)) ≪≫
    Functor.isoWhiskerRight (swapSourceIso R E P)
      (directImagePlus R q ⋙ directImagePlus R (proj E P)) ≪≫
    Functor.isoWhiskerLeft
      ((G₀ ⋙ inverseImagePlus R (fibreMap E (backwardShiftMap E P))) ⋙
        cutOpenPlus R ((Opens.map q).obj (openRegion (0 : C(P × E × E, ℝ)))))
      (Functor.isoWhiskerLeft (inverseImagePlus R (swapDisplacements E P).hom)
          ((directImageCompIso R q (proj E P)).symm ≪≫
            directImagePlusCongr (swapDisplacements_proj E P).symm ≪≫
            directImageCompIso R _ _ ≪≫
            Functor.isoWhiskerLeft _ (directImageCompIso R _ _)) ≪≫
        Functor.isoWhiskerRight (homeomorphImageIso (swapDisplacements E P))
          (directImagePlus R q ⋙ directImagePlus R (proj E P))) ≪≫
    Functor.isoWhiskerRight
      (fibreCutOpenIso (Y := total E P) (isCompact_closedBall (0 : E) 2)
        (openRegion (0 : C(P × E × E, ℝ)))
        (G₀ ⋙ inverseImagePlus R (fibreMap E (backwardShiftMap E P)))
        fun c ↦ (hG c).inverseImage (backwardShiftMap E P)).symm
      (directImagePlus R (proj E P)) ≪≫
    Functor.isoWhiskerRight
      (fibreBaseChangeIso (Y := base E P) (Y' := total E P) (isCompact_closedBall (0 : E) 2)
        (backwardShiftMap E P) G₀ hG).symm
      (cutOpenPlus R (openRegion (0 : C(P × E × E, ℝ))) ⋙ directImagePlus R (proj E P))

/-- The composites of the two unit transforms in both orders are shifts by minus the dimension. -/
theorem nonempty_unitTransformsIso :
    Nonempty (backwardTransform R (0 : C(P × E × E, ℝ)) ⋙
        forwardTransform R (0 : C(P × E × E, ℝ)) ≅
      shiftFunctor (DPlus R (base E P)) (-(Module.finrank ℝ E : ℤ))) :=
  (nonempty_unitCompositeIso R E P).map fun e ↦ (unitTransformsCommIso R E P).symm ≪≫ e

end Transforms

/-! ### Vector spaces as fibres

For a Euclidean space `E` of dimension `n`, the transform with closed unit balls is left adjoint to
the shift by `n` of the transform with open unit balls.  Applied to an object over the zero section
this is duality for the projection `p : E × Y ⟶ Y`: morphisms `K ⟶ p^* G [n]` correspond to
morphisms `Rp_* K ⟶ G` if `K` has bounded support in the fibres. -/

section Projection

attribute [local instance] directImagePlusCommShift

variable {R : Type u} [Ring R]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]

/-- The cut to the range of a closed embedding is inverse image followed by direct image. -/
def cutRangeIso {A X : TopCat.{u}} {j : A ⟶ X} (hj : IsClosedEmbedding j) {C : Closeds X}
    (hC : (C : Set X) = Set.range j) :
    cutClosedPlus R C ≅ inverseImagePlus R j ⋙ directImagePlus R j :=
  let χ : TopCat.of (C : Set X) ≅ A := TopCat.isoOfHomeo
    ((Homeomorph.setCongr hC).trans hj.isEmbedding.toHomeomorph.symm)
  have h : closedIncl C = χ.hom ≫ j := ConcreteCategory.hom_ext _ _ fun v ↦
    (congrArg Subtype.val (hj.isEmbedding.toHomeomorph.apply_symm_apply
      (Homeomorph.setCongr hC v))).symm
  cutClosedPlusIso R C ≪≫
    Functor.isoWhiskerRight (inverseImagePlusCongr h ≪≫ (inverseImagePlusCompIso _ _).symm) _ ≪≫
    Functor.isoWhiskerLeft _ (directImagePlusCongr h ≪≫ directImageCompIso R _ _) ≪≫
    Functor.isoWhiskerLeft (inverseImagePlus R j)
      (Functor.isoWhiskerRight (homeomorphImageIso χ) (directImagePlus R j))

variable (E : Type u) [NormedAddCommGroup E] (Y : TopCat.{u})

/-- The zero section of a projection. -/
def fibreZero : Y ⟶ TopCat.of (E × Y) :=
  TopCat.ofHom ⟨fun y ↦ ((0 : E), y), by fun_prop⟩

/-- The zero section is a section of the projection. -/
theorem fibreZero_fibreProj : fibreZero E Y ≫ fibreProj E Y = 𝟙 Y := rfl

/-- The zero section is a closed embedding. -/
theorem isClosedEmbedding_fibreZero [T2Space Y] : IsClosedEmbedding (fibreZero E Y) :=
  Function.LeftInverse.isClosedEmbedding (f := fibreProj E Y) (fun _ ↦ rfl)
    (fibreProj E Y).hom.continuous (fibreZero E Y).hom.continuous

/-- The displacement equal to the point. -/
def displacementDiagonal : base E Y ⟶ total E Y :=
  TopCat.ofHom ⟨fun z ↦ (z.1, z.1, z.2), by fun_prop⟩

/-- The map to the displacement equal to the point is a section of the projection. -/
theorem displacementDiagonal_proj : displacementDiagonal E Y ≫ proj E Y = 𝟙 _ := rfl

/-- The map to the displacement equal to the point is a closed embedding. -/
theorem isClosedEmbedding_displacementDiagonal [T2Space Y] :
    IsClosedEmbedding (displacementDiagonal E Y) :=
  Function.LeftInverse.isClosedEmbedding (f := proj E Y) (fun _ ↦ rfl)
    (proj E Y).hom.continuous (displacementDiagonal E Y).hom.continuous

/-- The zero section as a closed subset. -/
def fibreZeroRegion : Closeds (base E Y) :=
  ⟨{z | z.1 = 0}, isClosed_eq (by fun_prop) (by fun_prop)⟩

variable [T2Space Y]

variable (R) in
/-- The direct image along the zero section is the cut of the inverse image to the zero section. -/
def fibreZeroDirectImageIso : directImagePlus R (fibreZero E Y) ≅
    inverseImagePlus R (fibreProj E Y) ⋙ cutClosedPlus R (fibreZeroRegion E Y) :=
  (Functor.isoWhiskerLeft (inverseImagePlus R (fibreProj E Y))
      (cutRangeIso (isClosedEmbedding_fibreZero E Y) (C := fibreZeroRegion E Y)
        (Set.ext fun z ↦ ⟨fun h ↦ ⟨z.2, Prod.ext (Eq.symm h) rfl⟩, by rintro ⟨y, rfl⟩; rfl⟩)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (inverseImagePlusSectionIso (fibreZero_fibreProj E Y)) _ ≪≫
    Functor.leftUnitor _).symm

variable (R) in
/-- The transform with open balls of a direct image along the zero section is the cut of the inverse
image to the open ball. -/
def forwardZeroIso :
    directImagePlus R (fibreZero E Y) ⋙ forwardTransform R (0 : C(Y × E × E, ℝ)) ≅
      inverseImagePlus R (fibreProj E Y) ⋙
        cutOpenPlus R ((Opens.map (displacementDiagonal E Y)).obj
          (openRegion (0 : C(Y × E × E, ℝ)))) :=
  let p := fibreProj E Y
  let b := backwardShiftMap E Y
  let δ := displacementDiagonal E Y
  let O := openRegion (0 : C(Y × E × E, ℝ))
  have hb : b ≫ p = proj E Y ≫ p := rfl
  have hΔ : (((fibreZeroRegion E Y).preimage b.hom.continuous : Closeds (total E Y)) :
      Set (total E Y)) = Set.range δ := Set.ext fun v ↦
    ⟨fun h ↦ ⟨v.2, Prod.ext (sub_eq_zero.1 (show v.2.1 - v.1 = 0 from h)) rfl⟩, by
      rintro ⟨z, rfl⟩
      exact sub_self z.1⟩
  Functor.isoWhiskerRight (fibreZeroDirectImageIso R E Y) _ ≪≫
    Functor.isoWhiskerLeft (inverseImagePlus R p)
      (Functor.isoWhiskerRight (cutClosedPlusPullbackIso b (fibreZeroRegion E Y))
        (cutOpenPlus R O ⋙ directImagePlus R (proj E Y))) ≪≫
    Functor.isoWhiskerRight (inverseImagePlusSquareIso hb)
      (cutClosedPlus R _ ⋙ cutOpenPlus R O ⋙ directImagePlus R (proj E Y)) ≪≫
    Functor.isoWhiskerLeft (inverseImagePlus R p ⋙ inverseImagePlus R (proj E Y))
      (Functor.isoWhiskerRight ((cutOpenClosedPlusIso O _).symm ≪≫
          Functor.isoWhiskerLeft _ (cutRangeIso (isClosedEmbedding_displacementDiagonal E Y) hΔ) ≪≫
          Functor.isoWhiskerRight (cutOpenPlusPullbackIso δ O) (directImagePlus R δ))
        (directImagePlus R (proj E Y))) ≪≫
    Functor.isoWhiskerLeft (inverseImagePlus R p)
      (Functor.isoWhiskerRight (inverseImagePlusSectionIso (displacementDiagonal_proj E Y))
        (cutOpenPlus R ((Opens.map δ).obj O) ⋙ directImagePlus R δ ⋙
          directImagePlus R (proj E Y))) ≪≫
    Functor.isoWhiskerLeft (inverseImagePlus R p ⋙ cutOpenPlus R ((Opens.map δ).obj O))
      (directImagePlusSectionIso (displacementDiagonal_proj E Y))

variable [HasDerivedCategory.{w'} (ModuleCat.{u} R)] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [T2Space Y] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A displacement from the zero section leads to the displacement itself. -/
theorem fibreMap_fibreZero_forwardShiftMap :
    fibreMap E (fibreZero E Y) ≫ forwardShiftMap E Y = 𝟙 (base E Y) :=
  ConcreteCategory.hom_ext _ _ fun v ↦ by
    change ((0 + v.1, v.2) : E × Y) = v
    rw [zero_add]

variable (R) in
/-- Over the zero section, the transform with closed balls is the integral over the closed ball. -/
def backwardZeroIso :
    backwardTransform R (0 : C(Y × E × E, ℝ)) ⋙ inverseImagePlus R (fibreZero E Y) ≅
      cutClosedPlus R ((closedRegion (0 : C(Y × E × E, ℝ))).preimage
        (fibreMap E (fibreZero E Y)).hom.continuous) ⋙ directImagePlus R (fibreProj E Y) :=
  let C := closedRegion (0 : C(Y × E × E, ℝ))
  let i := fibreMap E (fibreZero E Y)
  fibreBaseChangeIso (Y := base E Y) (Y' := Y) (isCompact_closedBall (0 : E) 2) (fibreZero E Y)
      (inverseImagePlus R (forwardShiftMap E Y) ⋙ cutClosedPlus R C)
      (fun _ ↦ hasFibreSupport_cutClosedRegion (fun _ ↦ zero_le_one) _) ≪≫
    Functor.isoWhiskerLeft (inverseImagePlus R (forwardShiftMap E Y))
      (Functor.isoWhiskerRight (cutClosedPlusPullbackIso i C)
        (directImagePlus R (fibreProj E Y))) ≪≫
    Functor.isoWhiskerRight (inverseImagePlusSectionIso (fibreMap_fibreZero_forwardShiftMap E Y))
      (cutClosedPlus R (C.preimage i.hom.continuous) ⋙ directImagePlus R (fibreProj E Y)) ≪≫
    Functor.leftUnitor _

variable (R) in
/-- The transform with closed balls is left adjoint to the one with open balls, shifted. -/
theorem nonempty_unitTransformsAdjunction :
    Nonempty (backwardTransform R (0 : C(Y × E × E, ℝ)) ⊣
      forwardTransform R (0 : C(Y × E × E, ℝ)) ⋙
        shiftFunctor (DPlus R (base E Y)) (Module.finrank ℝ E : ℤ)) := by
  obtain ⟨e₁⟩ := nonempty_unitCompositeIso R E Y
  obtain ⟨e₂⟩ := nonempty_unitTransformsIso R E Y
  let n : ℤ := Module.finrank ℝ E
  let e := shiftFunctorCompIsoId (DPlus R (base E Y)) (-n) n (neg_add_cancel n)
  exact ⟨(CategoryTheory.Equivalence.mk (backwardTransform R (0 : C(Y × E × E, ℝ)))
    (forwardTransform R (0 : C(Y × E × E, ℝ)) ⋙ shiftFunctor (DPlus R (base E Y)) n)
    (e.symm ≪≫ Functor.isoWhiskerRight e₂.symm (shiftFunctor _ n))
    (Functor.isoWhiskerLeft (forwardTransform R (0 : C(Y × E × E, ℝ)))
        ((backwardTransform R (0 : C(Y × E × E, ℝ))).commShiftIso n) ≪≫
      Functor.isoWhiskerRight e₁ (shiftFunctor _ n) ≪≫ e)).toAdjunction⟩

variable (R) in
/-- **Duality for a projection, in the unit ball.** The integral over the closed ball is left
adjoint to the inverse image, shifted and cut to the open ball. -/
theorem nonempty_ballAdjunction :
    Nonempty (cutClosedPlus R ((closedRegion (0 : C(Y × E × E, ℝ))).preimage
        (fibreMap E (fibreZero E Y)).hom.continuous) ⋙ directImagePlus R (fibreProj E Y) ⊣
      inverseImagePlus R (fibreProj E Y) ⋙
        shiftFunctor (DPlus R (base E Y)) (Module.finrank ℝ E : ℤ) ⋙
        cutOpenPlus R ((Opens.map (displacementDiagonal E Y)).obj
          (openRegion (0 : C(Y × E × E, ℝ))))) := by
  obtain ⟨adj⟩ := nonempty_unitTransformsAdjunction R E Y
  exact ⟨((adj.comp (directImageAdjunction R (fibreZero E Y))).ofNatIsoLeft
    (backwardZeroIso R E Y)).ofNatIsoRight
      (Functor.isoWhiskerRight (forwardZeroIso R E Y) (shiftFunctor _ _) ≪≫
        Functor.isoWhiskerLeft (inverseImagePlus R (fibreProj E Y))
          ((cutOpenPlus R _).commShiftIso (Module.finrank ℝ E : ℤ)).symm)⟩

variable {E Y}

/-- Duality for a projection, for objects with stalks in the unit ball. -/
theorem kills_directImage_iff_of_norm_lt_one {K K' : DPlus R (base E Y)}
    (hK : HasStalksInPlus ({z | ‖z.1‖ < 1} : Set (E × Y)) K)
    (hK' : HasStalksInPlus ({z | ‖z.1‖ < 1} : Set (E × Y)) K')
    (f : K' ⟶ K) (G : DPlus R Y) :
    Kills ((directImagePlus R (fibreProj E Y)).map f) G ↔
      Kills f (((inverseImagePlus R (fibreProj E Y)).obj G)⟦(Module.finrank ℝ E : ℤ)⟧) := by
  obtain ⟨adj⟩ := nonempty_ballAdjunction R E Y
  let C := (closedRegion (0 : C(Y × E × E, ℝ))).preimage (fibreMap E (fibreZero E Y)).hom.continuous
  let U := (Opens.map (displacementDiagonal E Y)).obj (openRegion (0 : C(Y × E × E, ℝ)))
  have hU : ∀ z : E × Y, ‖z.1‖ < 1 → z ∈ U := fun z hz ↦ by
    change ‖z.1‖ ^ 2 < 1 + 0
    nlinarith [norm_nonneg z.1]
  have hC : ∀ z : E × Y, ‖z.1‖ < 1 → z ∈ C := fun z hz ↦ by
    change ‖z.1‖ ^ 2 ≤ 1 + 0
    nlinarith [norm_nonneg z.1]
  have := isIso_cutClosedPlusMap C (hK.mono hC)
  have := isIso_cutClosedPlusMap C (hK'.mono hC)
  refine (kills_iff_of_square
      ((directImagePlus R (fibreProj E Y)).mapIso (asIso ((cutClosedPlusMap R C).app K')))
      ((directImagePlus R (fibreProj E Y)).mapIso (asIso ((cutClosedPlusMap R C).app K)))
      (f := (cutClosedPlus R C ⋙ directImagePlus R (fibreProj E Y)).map f)
      (((directImagePlus R (fibreProj E Y)).map_comp _ _).symm.trans
        ((congrArg _ ((cutClosedPlusMap R C).naturality f)).trans
          ((directImagePlus R (fibreProj E Y)).map_comp _ _)))).trans ?_
  exact (kills_adjunction_iff adj f G).trans (kills_iff_of_stalk (hK.mono hU) (hK'.mono hU) f
    ((cutOpenPlusMap R U).app _) fun x hx ↦ isIso_stalk_cutOpenPlusMap U hx _)

omit [HasDerivedCategory.{w'} (ModuleCat.{u} R)] in
variable (R) in
/-- The inverse image along a homeomorphism is an equivalence. -/
theorem isEquivalence_inverseImagePlus {X Z : TopCat.{u}} (e : X ≅ Z) :
    (inverseImagePlus R e.hom).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (inverseImagePlus R e.hom) (inverseImagePlus R e.inv)
    (inverseImagePlusSectionIso e.inv_hom_id).symm
    (inverseImagePlusSectionIso e.hom_inv_id)).isEquivalence_functor

/-- A compact subset of a finite-dimensional normed space lies in the unit ball of a Euclidean
space. -/
theorem exists_homeomorph_norm_lt_one {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {B : Set V} (hB : IsCompact B) :
    ∃ φ : V ≃ₜ EuclideanSpace ℝ (ULift.{u} (Fin (Module.finrank ℝ V))), ∀ b ∈ B, ‖φ b‖ < 1 := by
  let A : V ≃L[ℝ] EuclideanSpace ℝ (ULift.{u} (Fin (Module.finrank ℝ V))) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨c, hc⟩ := (hB.image A.continuous).isBounded.exists_norm_le
  have hc0 : 0 < |c| + 1 := by positivity
  refine ⟨A.toHomeomorph.trans (Homeomorph.smulOfNeZero (|c| + 1)⁻¹ (inv_ne_zero hc0.ne')),
    fun b hb ↦ ?_⟩
  change ‖(|c| + 1)⁻¹ • A b‖ < 1
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hc0.le, inv_mul_lt_one₀ hc0]
  exact (hc _ ⟨b, hb, rfl⟩).trans_lt ((le_abs_self c).trans_lt (lt_add_one _))

/-- Duality for a projection, in other coordinates on the fibre. -/
theorem kills_directImage_iff_of_homeomorph {V : Type u} [TopologicalSpace V] {B : Set V}
    (φ : V ≃ₜ E) (hφ : ∀ b ∈ B, ‖φ b‖ < 1) {K K' : DPlus R (TopCat.of (V × Y))}
    (hK : HasFibreSupport B K) (hK' : HasFibreSupport B K') (f : K' ⟶ K) (G : DPlus R Y) :
    Kills ((directImagePlus R (fibreProj V Y)).map f) G ↔
      Kills f (((inverseImagePlus R (fibreProj V Y)).obj G)⟦(Module.finrank ℝ E : ℤ)⟧) := by
  let ψ : base E Y ≅ TopCat.of (V × Y) :=
    TopCat.isoOfHomeo (φ.symm.prodCongr (Homeomorph.refl Y))
  have := isEquivalence_inverseImagePlus R ψ
  have hS {L : DPlus R (TopCat.of (V × Y))} (hL : HasFibreSupport B L) :
      HasStalksInPlus ({z | ‖z.1‖ < 1} : Set (E × Y)) ((inverseImagePlus R ψ.hom).obj L) :=
    (HasStalksInPlus.inverseImage hL ψ.hom).mono fun z hz ↦ by
      have := hφ _ (show φ.symm z.1 ∈ B from hz)
      rwa [φ.apply_symm_apply] at this
  let e₁ : directImagePlus R (fibreProj V Y) ≅
      inverseImagePlus R ψ.hom ⋙ directImagePlus R (fibreProj E Y) :=
    (Functor.leftUnitor _).symm ≪≫
      Functor.isoWhiskerRight (homeomorphImageIso ψ).symm (directImagePlus R (fibreProj V Y)) ≪≫
      Functor.isoWhiskerLeft (inverseImagePlus R ψ.hom)
        (directImageCompIso R ψ.hom (fibreProj V Y)).symm
  let e₂ : ((inverseImagePlus R (fibreProj E Y)).obj G)⟦(Module.finrank ℝ E : ℤ)⟧ ≅
      (inverseImagePlus R ψ.hom).obj
        (((inverseImagePlus R (fibreProj V Y)).obj G)⟦(Module.finrank ℝ E : ℤ)⟧) :=
    (shiftFunctor _ _).mapIso ((inverseImagePlusCompIso ψ.hom (fibreProj V Y)).symm.app G) ≪≫
      ((inverseImagePlus R ψ.hom).commShiftIso (Module.finrank ℝ E : ℤ)).symm.app _
  exact (kills_natIso_iff e₁ f G).trans ((kills_directImage_iff_of_norm_lt_one (hS hK) (hS hK')
    ((inverseImagePlus R ψ.hom).map f) G).trans
      ((kills_congr e₂).trans (kills_map_iff (inverseImagePlus R ψ.hom))))

/-- **Duality for a projection.** For objects with bounded support in the fibres, a map kills the
morphisms to the shifted inverse image of `G` exactly when its direct image kills those to `G`. -/
theorem kills_directImage_iff {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {B : Set V} (hB : IsCompact B) {K K' : DPlus R (TopCat.of (V × Y))}
    (hK : HasFibreSupport B K) (hK' : HasFibreSupport B K') (f : K' ⟶ K) (G : DPlus R Y) :
    Kills ((directImagePlus R (fibreProj V Y)).map f) G ↔
      Kills f (((inverseImagePlus R (fibreProj V Y)).obj G)⟦(Module.finrank ℝ V : ℤ)⟧) := by
  obtain ⟨φ, hφ⟩ := exists_homeomorph_norm_lt_one hB
  have h := kills_directImage_iff_of_homeomorph φ hφ hK hK' f G
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (ULift.{u} (Fin (Module.finrank ℝ V)))) =
    Module.finrank ℝ V := by simp
  rwa [hn] at h

end Projection

/-! ### Fibres that have a tube

Let the product of `F` with a vector space `W` be an open subspace of a vector space `V`.  Then
duality for the projection with fibre `V` gives duality for the projection with fibre `F`, with the
difference of the dimensions as shift. -/

variable {R : Type u} [Ring R]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} R)]
  {W : Type u} [NormedAddCommGroup W] {Z : TopCat.{u}} [T2Space Z]

/-- The direct image of an object over the zero section is its restriction. -/
theorem kills_directImage_iff_fibreZero {K K' : DPlus R (TopCat.of (W × Z))}
    (hK : HasFibreSupport {0} K) (hK' : HasFibreSupport {0} K') (f : K' ⟶ K) (G : DPlus R Z) :
    Kills ((directImagePlus R (fibreProj W Z)).map f) G ↔
      Kills ((inverseImagePlus R (fibreZero W Z)).map f) G := by
  let C := fibreZeroRegion W Z
  have := isIso_cutClosedPlusMap C (HasStalksIn.mono hK fun z hz ↦ hz)
  have := isIso_cutClosedPlusMap C (HasStalksIn.mono hK' fun z hz ↦ hz)
  refine (kills_iff_of_square
      ((directImagePlus R (fibreProj W Z)).mapIso (asIso ((cutClosedPlusMap R C).app K')))
      ((directImagePlus R (fibreProj W Z)).mapIso (asIso ((cutClosedPlusMap R C).app K)))
      (f := (cutClosedPlus R C ⋙ directImagePlus R (fibreProj W Z)).map f)
      (((directImagePlus R (fibreProj W Z)).map_comp _ _).symm.trans
        ((congrArg _ ((cutClosedPlusMap R C).naturality f)).trans
          ((directImagePlus R (fibreProj W Z)).map_comp _ _)))).trans
    (kills_natIso_iff ?_ f G)
  exact Functor.isoWhiskerRight (cutRangeIso (isClosedEmbedding_fibreZero W Z) (C := C)
      (Set.ext fun z ↦ ⟨fun h ↦ ⟨z.2, Prod.ext (Eq.symm h) rfl⟩, by rintro ⟨y, rfl⟩; rfl⟩)) _ ≪≫
    Functor.isoWhiskerLeft (inverseImagePlus R (fibreZero W Z))
      (directImagePlusSectionIso (fibreZero_fibreProj W Z)) ≪≫ Functor.rightUnitor _

variable {V : Type u} [NormedAddCommGroup V] {F : Type u} [TopologicalSpace F] {e : W × F → V}
  (he : IsOpenEmbedding e) (Y : TopCat.{u})

/-- The subspace `F` of `V`, over every point of `Y`. -/
def tubeCore : TopCat.of (F × Y) ⟶ TopCat.of (V × Y) :=
  TopCat.ofHom ⟨fun z ↦ (e (0, z.1), z.2),
    (he.continuous.comp (by fun_prop)).prodMk continuous_snd⟩

/-- The tube around `F`, over every point of `Y`. -/
def tubeMap : TopCat.of (W × (F × Y)) ⟶ TopCat.of (V × Y) :=
  TopCat.ofHom ⟨fun z ↦ (e (z.1, z.2.1), z.2.2),
    (he.continuous.comp (by fun_prop)).prodMk (by fun_prop)⟩

/-- The tube over every point of `Y` is an open subset. -/
theorem isOpenEmbedding_tubeMap : IsOpenEmbedding (tubeMap he Y) :=
  (he.prodMap IsOpenEmbedding.id).comp (Homeomorph.prodAssoc W F Y).symm.isOpenEmbedding

/-- The map of the tube commutes with the projections to `Y`. -/
theorem tubeMap_fibreProj :
    tubeMap he Y ≫ fibreProj V Y = fibreProj W (TopCat.of (F × Y)) ≫ fibreProj F Y := rfl

variable {Y} [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [T2Space F] [T2Space Y]

/-- **Duality for a projection whose fibre has a tube.** -/
theorem kills_directImage_iff_of_tube {B : Set V} (hB : IsCompact B)
    {K K' : DPlus R (TopCat.of (V × Y))} (hK : HasFibreSupport B K) (hK' : HasFibreSupport B K')
    (hF : HasStalksInPlus (Set.range (tubeCore he Y)) K)
    (hF' : HasStalksInPlus (Set.range (tubeCore he Y)) K') (f : K' ⟶ K) (G : DPlus R Y) :
    Kills ((directImagePlus R (fibreProj V Y)).map f) G ↔
      Kills ((inverseImagePlus R (tubeCore he Y)).map f)
        (((inverseImagePlus R (fibreProj F Y)).obj G)⟦
          (Module.finrank ℝ V - Module.finrank ℝ W : ℤ)⟧) := by
  let j := tubeMap he Y
  let q := fibreProj W (TopCat.of (F × Y))
  have hj := isOpenEmbedding_tubeMap he Y
  have hr : Set.range (tubeCore he Y) ⊆ Set.range j := by
    rintro _ ⟨z, rfl⟩
    exact ⟨((0 : W), z), rfl⟩
  have h0 {L : DPlus R (TopCat.of (V × Y))} (hL : HasStalksInPlus (Set.range (tubeCore he Y)) L) :
      HasFibreSupport (Y := TopCat.of (F × Y)) ({0} : Set W) ((inverseImagePlus R j).obj L) :=
    HasStalksIn.mono (HasStalksInPlus.inverseImage hL j) fun z ⟨a, ha⟩ ↦
      (congrArg Prod.fst (hj.injective (a₁ := ((0 : W), a)) ha)).symm
  let nV : ℤ := Module.finrank ℝ V
  let nW : ℤ := Module.finrank ℝ W
  let A := (inverseImagePlus R (fibreProj F Y)).obj G
  let e₁ : (inverseImagePlus R j).obj (((inverseImagePlus R (fibreProj V Y)).obj G)⟦nV⟧) ≅
      ((inverseImagePlus R q).obj (A⟦nV - nW⟧))⟦nW⟧ :=
    ((inverseImagePlus R j).commShiftIso nV).app _ ≪≫
      (shiftFunctor _ nV).mapIso ((inverseImagePlusSquareIso (tubeMap_fibreProj he Y)).app G) ≪≫
      (shiftFunctorAdd' _ (nV - nW) nW nV (by ring)).app _ ≪≫
      (shiftFunctor _ nW).mapIso (((inverseImagePlus R q).commShiftIso (nV - nW)).symm.app A)
  let e₂ : inverseImagePlus R j ⋙ inverseImagePlus R (fibreZero W (TopCat.of (F × Y))) ≅
      inverseImagePlus R (tubeCore he Y) := inverseImagePlusCompIso _ _
  rw [kills_directImage_iff hB hK hK', ← kills_inverseImage_iff hj (hF.mono hr) (hF'.mono hr)]
  exact (kills_congr e₁).trans ((kills_directImage_iff isCompact_singleton (h0 hF) (h0 hF')
    ((inverseImagePlus R j).map f) (A⟦nV - nW⟧)).symm.trans
      ((kills_directImage_iff_fibreZero (h0 hF) (h0 hF') ((inverseImagePlus R j).map f) _).trans
        (kills_natIso_iff e₂ f _)))

end FurtherNotions.VanishingExt

end

import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.DeRhamEquivalence
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.ChartPullback
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.FamilySections

/-!
# The fibre product of a chart of a classical stack with itself

Let a prestack in groupoids map to a prestack over animated algebras by weak equivalences of the
fibres over ordinary algebras.  The points under one of its points then map to the affine of its
image, and a universal pair of maps out of the point with a smooth first map makes the fibre
product of that affine with itself the affine of a smooth algebra over it, once it is Postnikov
local with connected deformations.

## Main results

* `LanglandsSpectral.exists_underSliceMap`: the points under a point map to its affine.
* `LanglandsSpectral.exists_isStronglyInitial_chartSquare`: the fibre product.
* `LanglandsSpectral.isWeakEquivalence_fibre_of_fibreFamily`,
  `LanglandsSpectral.isWeakEquivalence_fibreFamily_of_fibre`: classifying maps.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] {P : ClassicalPrestack k}
  {W : DerivedGeometry.Prestack k} (f : P.animatedPoints ⟶ W.obj)

attribute [local instance] DivisionRing.toRatAlgebra

omit [CharZero k] in
/-- The nerve of the category of points over an algebra maps to the fibre over it by the
isomorphism with the fibre of the points. -/
theorem fibreFamily_eq (R : CommAlgCat.{u} k)
    (hx : nerveMap ((Functor.Fiber.fiberInclusion (p := P.p) (S := R)) ⋙ P.p) ≫
        animatedAlgebras.ofAlgebraFunctor k =
      SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R))) :
    DeRhamLine.LinePoint.fibreFamily R P.p Functor.Fiber.fiberInclusion f hx =
      (P.isPullback_fibre R).isoPullback.hom ≫
        pullback.map P.pointsProjection (SSet.const (X := Δ[0]) (nerveEquiv.symm R)) W.obj.hom
          (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)))
          f.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w f).symm
          ((SSet.const_comp _ _).trans (Category.id_comp _).symm) := by
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine (pullback.lift_fst _ _ _).trans ?_
  exact ((Category.assoc _ _ _).trans
    (((congrArg ((P.isPullback_fibre R).isoPullback.hom ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f.left)
        (P.isPullback_fibre R).isoPullback_hom_fst))))).symm

omit [CharZero k] in
/-- A map from the points of a prestack in groupoids is a weak equivalence on the fibre over an
algebra when it is one from the nerve of the category of points over it. -/
theorem isWeakEquivalence_fibre_of_fibreFamily (R : CommAlgCat.{u} k)
    {hx : nerveMap ((Functor.Fiber.fiberInclusion (p := P.p) (S := R)) ⋙ P.p) ≫
        animatedAlgebras.ofAlgebraFunctor k =
      SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R))}
    (h : HigherCat.IsWeakEquivalence
      (DeRhamLine.LinePoint.fibreFamily R P.p Functor.Fiber.fiberInclusion f hx)) :
    HigherCat.IsWeakEquivalence
      (pullback.map P.pointsProjection (SSet.const (X := Δ[0]) (nerveEquiv.symm R)) W.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)))
        f.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w f).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)) :=
  HigherCat.IsWeakEquivalence.of_comp_left
    (HigherCat.isWeakEquivalence_of_isIso (P.isPullback_fibre R).isoPullback.hom)
    ((congrArg HigherCat.IsWeakEquivalence (fibreFamily_eq f R hx)).mp h)

omit [CharZero k] in
/-- A weak equivalence on the fibre over an algebra is one from the nerve of the category of
points over it. -/
theorem isWeakEquivalence_fibreFamily_of_fibre (R : CommAlgCat.{u} k)
    (hx : nerveMap ((Functor.Fiber.fiberInclusion (p := P.p) (S := R)) ⋙ P.p) ≫
        animatedAlgebras.ofAlgebraFunctor k =
      SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)))
    (h : HigherCat.IsWeakEquivalence
      (pullback.map P.pointsProjection (SSet.const (X := Δ[0]) (nerveEquiv.symm R)) W.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)))
        f.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w f).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm))) :
    HigherCat.IsWeakEquivalence
      (DeRhamLine.LinePoint.fibreFamily R P.p Functor.Fiber.fiberInclusion f hx) :=
  (congrArg HigherCat.IsWeakEquivalence (fibreFamily_eq f R hx)).mpr
    ((HigherCat.isWeakEquivalence_of_isIso (P.isPullback_fibre R).isoPullback.hom).comp h)

variable (a : P.obj)

/-- The prestack of points under a point. -/
abbrev pointsUnder : ClassicalPrestack k :=
  ClassicalPrestack.elementsPrestack P (coyoneda.obj (op a) : P.obj ⥤ Type u)

/-- **The points under a point map to the affine of its image**, by weak equivalences of the
fibres over ordinary algebras. -/
theorem exists_underSliceMap :
    ∃ θ : (pointsUnder a).animatedPoints ⟶
        Over.mk (chartMap W (classicalPoint f a).pt ≫ W.proj),
      θ.left ≫ chartMap W (classicalPoint f a).pt =
          ClassicalPrestack.pointsMap (ClassicalPrestack.elementsProj P _) ≫ f.left ∧
      ∀ R : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
        (pullback.map (pointsUnder a).pointsProjection
          (SSet.const (X := Δ[0]) (nerveEquiv.symm R))
          (chartMap W (classicalPoint f a).pt ≫ W.proj)
          (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)))
          θ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w θ).symm
          ((SSet.const_comp _ _).trans (Category.id_comp _).symm)) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory W.points := quasicategory_of_leftFibrations W.property
  let x := classicalPoint f a
  let F₀ : P.obj ⥤ Type u := coyoneda.obj (op a)
  let a₀ : (pointsUnder a).obj := (F₀.elementsMk a (𝟙 a) : F₀.Elements)
  have ha₀ : IsInitial a₀ := IsInitial.ofUniqueHom
    (fun t => CategoryOfElements.homMk _ t t.2 (Category.id_comp _))
    fun _ m => CategoryOfElements.ext _ _ _ ((Category.id_comp _).symm.trans m.2)
  have hσ : leftFibrations (chartMap W x.pt) := altSlice.leftFibrations_forget _
  have : Quasicategory (pointsUnder a).points :=
    inferInstanceAs (Quasicategory (nerve (pointsUnder a).obj))
  have hi : IsStronglyInitial (X := ((pointsUnder a).points : SSet.{u + 1}))
      (ComposableArrows.mk₀ a₀) :=
    isStronglyInitial_of_isHomInitial ((isHomInitial_nerve_iff_isInitial _).2 ⟨ha₀⟩)
  obtain ⟨s, hs, hs₀⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial hσ
    (ClassicalPrestack.pointsMap (ClassicalPrestack.elementsProj P F₀) ≫ f.left) hi
    (identityPoint x.pt) ((SSet.yonedaEquiv_const x.pt).trans
      (congrArg (f.left.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)))
  refine ⟨Over.homMk s ?_, hs, fun R => ?_⟩
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ W.proj) hs).trans ?_)
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Over.w f))
  · exact (pointsUnder a).isWeakEquivalence_fibre_of_isInitial
      (Y := Over.mk (chartMap W x.pt ≫ W.proj))
      (MorphismProperty.comp_mem SSet.leftHornInclusions.{u + 1}.rlp _ _ hσ W.property)
      _ ha₀ (hs₀ ▸ HomInitial.isStronglyInitial_identity x.pt) R

/-- **The self-intersection of a chart is the affine of a smooth algebra over it**: the input of
`LanglandsSpectral.isArtinStack_of_chart` from a universal pair of maps out of the chart. -/
theorem exists_isStronglyInitial_chartSquare
    (hf : ∀ R : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map P.pointsProjection (SSet.const (X := Δ[0]) (nerveEquiv.symm R)) W.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)))
        f.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w f).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    [Algebra.Smooth k (P.p.obj a)] {c : P.obj} (u₀ u₁ : a ⟶ c)
    (hu : ∀ b (φ₀ φ₁ : a ⟶ b), ∃! m : c ⟶ b, u₀ ≫ m = φ₀ ∧ u₁ ≫ m = φ₁)
    (hs : (P.p.map u₀).hom.toRingHom.Smooth)
    (hl : IsPostnikovLocal (Over.mk (pullback.fst (chartMap W (classicalPoint f a).pt)
      (chartMap W (classicalPoint f a).pt) ≫ chartMap W (classicalPoint f a).pt ≫ W.proj)))
    (hi : ∀ n : ℕ, InjectiveOnShift (Over.mk (pullback.fst (chartMap W (classicalPoint f a).pt)
      (chartMap W (classicalPoint f a).pt) ≫ chartMap W (classicalPoint f a).pt ≫ W.proj))
        (n + 1 : ℕ)) :
    ∃ q : DiscretePoint (pullback.fst (chartMap W (classicalPoint f a).pt)
        (chartMap W (classicalPoint f a).pt) ≫ chartMap W (classicalPoint f a).pt ≫ W.proj),
      IsStronglyInitial q.pt ∧
      ∃ e : SSet.Edge (DiscretePoint.identity (classicalPoint f a)).pt
          ((pullback.fst (chartMap W (classicalPoint f a).pt)
            (chartMap W (classicalPoint f a).pt)).app _ q.pt),
        (DiscretePoint.hom (x := DiscretePoint.identity (classicalPoint f a))
          (y := q.map (pullback.fst (chartMap W (classicalPoint f a).pt)
            (chartMap W (classicalPoint f a).pt)) rfl) e).hom.toRingHom.Smooth := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory W.points := quasicategory_of_leftFibrations W.property
  obtain ⟨θ, hθ, hθw⟩ := exists_underSliceMap f a
  let x := classicalPoint f a
  have hσ : leftFibrations (chartMap W x.pt) := altSlice.leftFibrations_forget _
  refine exists_isStronglyInitial_pullback_chartMap
    (ClassicalPrestack.elementsProj P (coyoneda.obj (op a))) f θ
    (Over.homMk (chartMap W x.pt) : Over.mk (chartMap W x.pt ≫ W.proj) ⟶ W.obj)
    (MorphismProperty.comp_mem SSet.leftHornInclusions.{u + 1}.rlp _ _ hσ W.property) hσ
    hf hθw hθ a ((coyoneda.obj (op a)).elementsMk c u₁) u₀ (fun t φ₀ => ?_) hs hl hi
  obtain ⟨m, hm, huniq⟩ := hu t.1 φ₀ t.2
  exact ⟨CategoryOfElements.homMk _ t m hm.2, hm.1,
    fun β hβ => CategoryOfElements.ext _ _ _ (huniq β.1 ⟨hβ, β.2⟩)⟩

end LanglandsSpectral

end

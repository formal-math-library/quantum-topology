import Canon.Lemmas.InfinityCat.PathReplacementFibration
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.BaseChangeGluing
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.ChartPullback
import Canon.Lemmas.HigherCat.CoherentExhaust

/-!
# Charts of base changes from dictionaries up to homotopy

Let the points over ordinary algebras of `X` and `V` be those of prestacks in groupoids and let
`f : V ⟶ X` be, up to a homotopy over animated algebras, a map `Φ` of these.  The homotopy is a map
to the path replacement of `f`, strictly over `Φ`.  So a universal map `a ⟶ Φ b` with smooth algebra
map gives a chart of the base change of `f` to the chart of `a`.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* II.1, 7.3.

## Main results

* `LanglandsSpectral.exists_isStronglyInitial_chartBaseChange`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat
open MonoidalCategory CartesianMonoidalCategory
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] DivisionRing.toRatAlgebra

/-- **The chart of a base change from dictionaries up to homotopy.** -/
theorem exists_isStronglyInitial_chartBaseChange {V X : DerivedGeometry.Prestack k} (f : V ⟶ X)
    {𝒳 𝒱 : ClassicalPrestack k} (Φ : 𝒱.toBasedCategory ⥤ᵇ 𝒳.toBasedCategory)
    (fX : 𝒳.animatedPoints ⟶ X.obj) (fV : 𝒱.animatedPoints ⟶ V.obj)
    (hfX : ∀ R : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map 𝒳.pointsProjection (SSet.const (X := Δ[0]) (nerveEquiv.symm R)) X.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)))
        fX.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w fX).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    (hfV : ∀ R : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map 𝒱.pointsProjection (SSet.const (X := Δ[0]) (nerveEquiv.symm R)) V.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)))
        fV.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w fV).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    (H : (𝒱.animatedPoints.left : SSet.{u + 1}) ⊗ Δ[1] ⟶ X.points)
    (hH : H ≫ X.proj = fst _ _ ≫ 𝒱.animatedPoints.hom)
    (hH₀ : ι₀ ≫ H = ClassicalPrestack.pointsMap Φ ≫ fX.left)
    (hH₁ : ι₁ ≫ H = fV.left ≫ f.hom.left)
    (hX : IsPostnikovLocal X.obj) (hV : IsPostnikovLocal V.obj)
    (a : 𝒳.obj) [Algebra.Smooth k (𝒳.p.obj a)] (b : 𝒱.obj) (α : a ⟶ Φ.obj b)
    (huniv : ∀ (b' : 𝒱.obj) (α' : a ⟶ Φ.obj b'), ∃! β : b ⟶ b', α ≫ Φ.map β = α')
    (hsm : (𝒳.p.map α).hom.toRingHom.Smooth)
    (hinj : ∀ n : ℕ, InjectiveOnShift (chartBaseChange (classicalPoint fX a) f) (n + 1 : ℕ)) :
    ∃ q : DiscretePoint (chartBaseChange (classicalPoint fX a) f).hom, IsStronglyInitial q.pt ∧
      ∃ e : SSet.Edge (DiscretePoint.identity (classicalPoint fX a)).pt
          ((pullback.fst (chartMap X (classicalPoint fX a).pt)
            (Hom.points (pathReplacement.proj f))).app _ q.pt),
        (DiscretePoint.hom (x := DiscretePoint.identity (classicalPoint fX a))
          (y := q.map (pullback.fst (chartMap X (classicalPoint fX a).pt)
            (Hom.points (pathReplacement.proj f))) rfl) e).hom.toRingHom.Smooth := by
  have := animatedAlgebras.quasicategory k
  let π : (pathReplacement f).obj ⟶ X.obj := (pathReplacement.proj f).hom
  let x₁ : 𝒱.animatedPoints ⟶ X.obj := Over.homMk (ClassicalPrestack.pointsMap Φ ≫ fX.left) (by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w fX)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ animatedAlgebras.ofAlgebraFunctor k) (congrArg nerveMap Φ.w)))
  let fZ : 𝒱.animatedPoints ⟶ (pathReplacement f).obj :=
    pathFibreProduct.ofPath x₁ fV H hH
      (hH₀.trans (Category.comp_id _).symm) hH₁
  have sq : fZ.left ≫ π.left = ClassicalPrestack.pointsMap Φ ≫ fX.left :=
    congrArg CommaMorphism.left (pathFibreProduct.ofPath_fst (f := 𝟙 X.obj) (g := f.hom) x₁ fV H
      hH (hH₀.trans (Category.comp_id _).symm) hH₁)
  let t : (pathReplacement f).obj ⟶ V.obj := pathFibreProduct.snd (𝟙 X.obj) f.hom
  have ht : trivialFibrations t.left :=
    InfinityCat.pathFibreProduct.trivialFibrations_snd_id f.hom X.property
  have hZt : fZ ≫ t = fV := pathFibreProduct.ofPath_snd ..
  refine exists_isStronglyInitial_pullback_chartMap Φ fX fZ π (pathReplacement f).property
    (pathReplacement.leftFibrations_points f) hfX (fun R => ?_) sq a b α huniv hsm
    (isPostnikovLocal_pullback_chartMap (classicalPoint fX a) f hX hV) hinj
  let s := (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm R)
  have hts : HigherCat.IsWeakEquivalence (overFibreMap t s) := by
    refine HigherCat.isWeakEquivalence_of_rlp_monomorphisms (MorphismProperty.of_isPullback
      (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp)
      (IsPullback.flip ?_ : IsPullback
        (pullback.fst (pathReplacement f).obj.hom (SSet.const (X := Δ[0]) s))
        (overFibreMap t s) t.left (pullback.fst V.obj.hom (SSet.const (X := Δ[0]) s))) ht)
    refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback V.obj.hom _).flip
    rw [show overFibreMap t s ≫ pullback.snd _ _ = pullback.snd _ _ from
      (pullback.lift_snd _ _ _).trans (Category.comp_id _), Over.w t]
    exact (IsPullback.of_hasPullback (pathReplacement f).obj.hom _).flip
  refine HigherCat.IsWeakEquivalence.of_comp_right hts ?_
  refine (congrArg HigherCat.IsWeakEquivalence ?_).mp (hfV R)
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine (pullback.lift_fst _ _ _).trans ?_
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).symm
  refine Eq.trans ?_ (congrArg (· ≫ t.left) (pullback.lift_fst _ _ _)).symm
  exact (congrArg (_ ≫ ·) (congrArg CommaMorphism.left hZt).symm).trans (Category.assoc _ _ _).symm

end LanglandsSpectral

end

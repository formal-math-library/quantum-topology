import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.TrivialLocalSystem
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareMultiplicative

/-!
# A Poincaré bundle on the trivial local systems

The trivial local systems form a family over the target `Z` on which evaluation is the projection,
so at the image of a point of the curve a Poincaré bundle restricts to the line bundle `L` itself.
With multiplicativity this gives the weights of a Poincaré bundle under the automorphisms of the
trivial local systems.

## Main results

* `LanglandsStatement.exists_constantFamily`: the family.
* `LanglandsStatement.HasPoincareLaws.nonempty_iso_familyValue_constantFamily`: the values.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet AlgebraicGeometry DerivedGeometry InfinityCat

namespace LanglandsStatement

open ClassicalLanglands

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) (Z : Prestack k)

/-- A family of trivial local systems over `Z`: evaluation on it is the projection to `Z`. -/
theorem exists_constantFamily :
    ∃ c : Z ⟶ localSystems X Z, ∀ {W : Prestack k} (g : W ⟶ Z) (x : W ⟶ schemeDeRham X),
      Prestack.prod.lift (g ≫ c) x ≫ (ObjectProperty.homMk (universalLocalSystem X Z) :
        Prestack.prod (localSystems X Z) (schemeDeRham X) ⟶ Z) = g := by
  obtain ⟨τ, hτ⟩ := mappingFibration.exists_uncurry_eq_fst (schemeDeRham X).obj Z.obj Z.property
  refine ⟨ObjectProperty.homMk τ, fun g x => ?_⟩
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  have hb : Prestack.Hom.points g ≫ Z.proj = Prestack.Hom.points x ≫ (schemeDeRham X).proj :=
    (Prestack.Hom.points_proj g).trans (Prestack.Hom.points_proj x).symm
  refine Eq.trans ?_ ((congrArg (pullback.lift (Prestack.Hom.points g) (Prestack.Hom.points x) hb
    ≫ ·) hτ).trans (pullback.lift_fst _ _ _))
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ (universalLocalSystem X Z).left) (pullback.hom_ext ?_ ?_)
  · exact (pullback.lift_fst _ _ _).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (pullback.lift_fst _ _ _)).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ τ.left)
        (pullback.lift_fst _ _ _))))).symm
  · exact (pullback.lift_snd _ _ _).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (pullback.lift_snd _ _ _)).trans (pullback.lift_snd _ _ _))).symm

variable {X Z}

/-- **A Poincaré bundle on trivial local systems at a point of the curve is `L`.** -/
theorem HasPoincareLaws.nonempty_iso_familyValue_constantFamily [Algebra ℚ k]
    {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
    {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    {P : (Prestack.QCoh (Prestack.prod (localSystems X Z) (picardPrestack X).deRham) :
      SSet.{u + 1}) _⦋0⦌} (hP : HasPoincareLaws L a m P)
    {c : Z ⟶ localSystems X Z}
    (hc : ∀ {W : Prestack k} (g : W ⟶ Z) (x : W ⟶ schemeDeRham X),
      Prestack.prod.lift (g ≫ c) x ≫ (ObjectProperty.homMk (universalLocalSystem X Z) :
        Prestack.prod (localSystems X Z) (schemeDeRham X) ⟶ Z) = g)
    {W : Prestack k} (g : W ⟶ Z) (x : W ⟶ schemeDeRham X) :
    Nonempty (hoObj (familyValue (g ≫ c) P (x ≫ ClassicalPrestack.deRhamMap a)) ≅
      hoObj ((Prestack.underlyingPullback g).app (op ⦋0⦌) L)) := by
  obtain ⟨e⟩ := hP.nonempty_iso_familyValue_abelJacobi (g ≫ c) x
  exact ⟨e ≪≫ eqToIso (congrArg hoObj (congrArg
    (fun t => (Prestack.underlyingPullback t).app (op ⦋0⦌) L) (hc g x)))⟩

end LanglandsStatement

import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ClassicalPointsPullback
import Canon.Lemmas.InfinityCat.NerveTrivialFibration
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ChangeOfBase
import Canon.Lemmas.LanglandsStatement.Whittaker.AtlasLocal
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.AffineSpaceCrystalsPoints

/-!
# The points with a map from a point are those of its affine scheme

For a point `a` of a prestack in groupoids over an algebra with spectrum `Y`, a map out of `a` is
determined up to unique isomorphism by the point of `Y` under it.  So the dg points with a map
from `a` map by a trivial fibration to the dg points of `Y_dR`, over the algebras, strictly
naturally in `a`, and crystals on `Y` are the sections over the former.

## Main definitions and results

* `DerivedGeometry.ClassicalPrestack.sliceScheme`, with `sliceScheme_algebra`;
* `DerivedGeometry.ClassicalPrestack.trivialFibrations_sliceScheme`,
  `DerivedGeometry.ClassicalPrestack.sliceMap_sliceScheme`.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  AlgebraicGeometry
open InfinityCat
open LanglandsStatement (schemeDeRham)
open DerivedGeometry.ReductionPoint (schemePointsPrestack schemePointOfDgPoint
  isPullback_schemePointOfDgPoint schemeDeRhamPrestackMap)

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [Field k] (X : ClassicalPrestack k) {Y : Over (Spec (CommRingCat.of k))}

variable {a : X.obj} (e : (algSpec (CommRingCat.of k)).obj (op (X.p.obj a)) ⟶ Y)

/-- A map out of a point goes to the point of the scheme under it. -/
def sliceToScheme : (X.mapsFrom a).Elements ⥤ ((Scheme.schemePoints (CommRingCat.of k)).obj Y).Elements where
  obj z := ⟨X.p.obj z.1, (algSpec (CommRingCat.of k)).map (X.p.map (Y := z.1) z.2.down).op ≫ e⟩
  map {z w} χ := ⟨X.p.map χ.1, by
    have h : z.2.down ≫ χ.1 = w.2.down := congrArg ULift.down χ.2
    change (algSpec _).map (X.p.map χ.1).op ≫
      ((algSpec _).map (X.p.map (Y := z.1) z.2.down).op ≫ e) = _
    rw [← Category.assoc, ← Functor.map_comp, ← op_comp, ← X.p.map_comp, h]⟩
  map_id z := CategoryOfElements.ext _ _ _ (X.p.map_id _)
  map_comp f g := CategoryOfElements.ext _ _ _ (X.p.map_comp _ _)

variable [IsIso e]

/-- A map out of a point is determined by its map of algebras up to unique isomorphism. -/
theorem full_faithful_surjective_sliceToScheme :
    (sliceToScheme X e).Full ∧ (sliceToScheme X e).Faithful ∧
      Function.Surjective (sliceToScheme X e).obj := by
  have hinj : ∀ {S : CommAlgCat.{u} k} (f g : X.p.obj a ⟶ S),
      (algSpec (CommRingCat.of k)).map f.op ≫ e = (algSpec (CommRingCat.of k)).map g.op ≫ e →
        f = g := fun f g h => congrArg Quiver.Hom.unop
    ((algSpec.fullyFaithful (R := CommRingCat.of k)).map_injective ((cancel_mono e).1 h))
  have hcomp : ∀ {S T : CommAlgCat.{u} k} (f : X.p.obj a ⟶ S) (g : S ⟶ T),
      (algSpec (CommRingCat.of k)).map (f ≫ g).op ≫ e =
        (algSpec (CommRingCat.of k)).map g.op ≫ ((algSpec (CommRingCat.of k)).map f.op ≫ e) :=
    fun f g => by rw [op_comp, Functor.map_comp, Category.assoc]
  refine ⟨⟨fun {z w} g => ?_⟩, ⟨fun {z w} χ χ' h => CategoryOfElements.ext _ _ _ ?_⟩, fun ⟨S, φ⟩ => ?_⟩
  · have hg : (algSpec (CommRingCat.of k)).map
        ((X.p.map (Y := z.1) z.2.down ≫ g.1) : X.p.obj a ⟶ X.p.obj w.1).op ≫ e =
        (algSpec _).map (X.p.map (Y := w.1) w.2.down).op ≫ e := (hcomp _ _).trans g.2
    obtain ⟨χ, ⟨hχ, hc⟩, -⟩ := existsUnique_factor X (b := z.1) z.2.down (c := w.1) w.2.down
      g.1 (hinj _ _ hg)
    exact ⟨⟨χ, ULift.ext _ _ hc⟩, CategoryOfElements.ext _ _ _ hχ⟩
  · have hp : X.p.map χ.1 = X.p.map χ'.1 := congrArg Subtype.val h
    obtain ⟨t, -, ht⟩ := existsUnique_factor X (b := z.1) z.2.down (c := w.1) w.2.down
      (X.p.map χ.1) ((X.p.map_comp _ _).symm.trans (congrArg X.p.map (congrArg ULift.down χ.2)))
    exact (ht _ ⟨rfl, congrArg ULift.down χ.2⟩).trans
      (ht _ ⟨hp.symm, congrArg ULift.down χ'.2⟩).symm
  · obtain ⟨ψ, hψ⟩ := ((algSpec.fullyFaithful (R := CommRingCat.of k)).map_bijective
      (op S) (op (X.p.obj a))).2 ((show (algSpec _).obj (op S) ⟶ Y from φ) ≫ inv e)
    obtain ⟨b, m, hm⟩ := X.exists_lift a ψ.unop
    obtain rfl : X.p.obj b = S := IsHomLift.codomain_eq X.p ψ.unop m
    refine ⟨⟨b, ULift.up m⟩, Sigma.ext rfl (heq_of_eq ?_)⟩
    change (algSpec _).map (X.p.map m).op ≫ e = φ
    rw [(IsHomLift.eq_of_isHomLift X.p ψ.unop m).symm, Quiver.Hom.op_unop, hψ, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id]

omit [IsIso e] in
/-- The elements lie over their algebras. -/
theorem sliceToScheme_pointsProjection :
    nerveMap (sliceToScheme X e) ≫ (schemePointsPrestack Y).pointsProjection =
      nerveMap (CategoryOfElements.π (X.mapsFrom a)) ≫ X.pointsProjection :=
  rfl

omit [IsIso e] in
/-- The dg points with a map from a point lie over the points of its scheme. -/
theorem sliceScheme_condition :
    (pullback.snd (classicalPoints X) (nerveMap (CategoryOfElements.π (X.mapsFrom a))) ≫
        nerveMap (sliceToScheme X e)) ≫ (schemePointsPrestack Y).pointsProjection =
      ((nerveElements (classicalPoints X) (X.mapsFrom a)).hom ≫
          Prestack.dgPoints.algebra X.deRham) ≫ ClosedSupport.dgReducedPiZero k := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (sliceToScheme_pointsProjection X e)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) pullback.condition.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (isPullback_classicalPoints X).w).trans
        (Category.assoc _ _ _).symm)))))

/-- The dg points with a map from a point, as dg points of its scheme. -/
def sliceScheme : (nerveElements (classicalPoints X) (X.mapsFrom a)).left ⟶
    (Prestack.dgPoints (schemeDeRham Y) : SSet.{u + 1}) :=
  (isPullback_schemePointOfDgPoint Y).lift
    (pullback.snd (classicalPoints X) (nerveMap (CategoryOfElements.π (X.mapsFrom a))) ≫
      nerveMap (sliceToScheme X e))
    ((nerveElements (classicalPoints X) (X.mapsFrom a)).hom ≫
      Prestack.dgPoints.algebra X.deRham)
    (sliceScheme_condition X e)

omit [IsIso e] in
/-- It lies over the algebras. -/
theorem sliceScheme_algebra :
    sliceScheme X e ≫ Prestack.dgPoints.algebra (schemeDeRham Y) =
      (nerveElements (classicalPoints X) (X.mapsFrom a)).hom ≫
        Prestack.dgPoints.algebra X.deRham :=
  (isPullback_schemePointOfDgPoint Y).lift_snd _ _ _

omit [IsIso e] in
/-- Its points of the scheme. -/
theorem sliceScheme_point :
    sliceScheme X e ≫ schemePointOfDgPoint Y =
      pullback.snd (classicalPoints X) (nerveMap (CategoryOfElements.π (X.mapsFrom a))) ≫
        nerveMap (sliceToScheme X e) :=
  (isPullback_schemePointOfDgPoint Y).lift_fst _ _ _

/-- **The dg points with a map from a point are those of its scheme.** -/
theorem trivialFibrations_sliceScheme : SSet.trivialFibrations (sliceScheme X e) := by
  obtain ⟨hfull, hfaith, hsurj⟩ := full_faithful_surjective_sliceToScheme X e
  have h₁ : IsPullback (pullback.snd (classicalPoints X)
        (nerveMap (CategoryOfElements.π (X.mapsFrom a))))
      (sliceScheme X e ≫ Prestack.dgPoints.algebra (schemeDeRham Y))
      (nerveMap (sliceToScheme X e) ≫ (schemePointsPrestack Y).pointsProjection)
      (ClosedSupport.dgReducedPiZero k) := by
    rw [sliceScheme_algebra, sliceToScheme_pointsProjection]
    exact (IsPullback.of_hasPullback _ _).flip.paste_vert (isPullback_classicalPoints X)
  exact MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp)
    (IsPullback.of_bot h₁ (sliceScheme_point X e).symm
      (isPullback_schemePointOfDgPoint Y))
    (trivialFibrations_nerveMap (sliceToScheme X e) hsurj)

/-- The nerves of a commutative square of functors. -/
private theorem nerveMap_comp_eq_of_square {A B B' C : Type (u + 1)} [Category.{u} A]
    [Category.{u} B] [Category.{u} B'] [Category.{u} C] {F : A ⥤ B} {G : B ⥤ C} {F' : A ⥤ B'}
    {G' : B' ⥤ C} (h : F ⋙ G = F' ⋙ G') :
    nerveMap F ≫ nerveMap G = nerveMap F' ≫ nerveMap G' :=
  congrArg nerveMap h

omit [IsIso e] in
/-- **Naturality in the point**: over a map of schemes compatible with a map of points. -/
theorem sliceMap_sliceScheme {b : X.obj} (m : a ⟶ b) {Y' : Over (Spec (CommRingCat.of k))}
    (e' : (algSpec (CommRingCat.of k)).obj (op (X.p.obj b)) ⟶ Y') (f : Y' ⟶ Y)
    (hf : e' ≫ f = (algSpec (CommRingCat.of k)).map (X.p.map m).op ≫ e) :
    (sliceMap X m).left ≫ sliceScheme X e =
      sliceScheme X e' ≫ Prestack.dgPointsMap (schemeDeRhamPrestackMap f) := by
  refine (isPullback_schemePointOfDgPoint Y).hom_ext ?_ ?_
  · have h : Prestack.dgPointsMap (schemeDeRhamPrestackMap f) ≫ schemePointOfDgPoint Y =
        schemePointOfDgPoint Y' ≫ ClassicalPrestack.pointsMap
          (ClassicalPrestack.ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map f)) := by
      ext d x
      rfl
    rw [Category.assoc, Category.assoc, h, sliceScheme_point,
      reassoc_of% (sliceScheme_point X e')]
    refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (elementsOverMap_snd _ _)).trans
      (Category.assoc _ _ _))).trans ((congrArg (pullback.snd _ _ ≫ ·) ?_).trans
        (Category.assoc _ _ _).symm)
    refine nerveMap_comp_eq_of_square (F := NatTrans.mapElements _) (G := sliceToScheme X e)
      (F' := sliceToScheme X e') (G' := CategoryOfElements.map _) ?_
    refine CategoryTheory.Functor.ext (fun z => Sigma.ext rfl (heq_of_eq ?_)) fun z w χ => ?_
    · change (algSpec _).map (X.p.map (m ≫ z.2.down)).op ≫ e =
        ((algSpec _).map (X.p.map (Y := z.1) z.2.down).op ≫ e') ≫ f
      rw [X.p.map_comp, op_comp, Functor.map_comp, Category.assoc, Category.assoc, hf]
    · refine CategoryOfElements.ext _ _ _ ?_
      have hv : ∀ {p q : ((Scheme.schemePoints (CommRingCat.of k)).obj Y).Elements} (h : p = q),
          (eqToHom h : p ⟶ q).val = eqToHom (congrArg Sigma.fst h) := by
        rintro p q rfl
        rfl
      refine Eq.trans ?_ (CategoryOfElements.comp_val.trans (congrArg₂ (· ≫ ·) (hv _)
        (CategoryOfElements.comp_val.trans (congrArg₂ (· ≫ ·) rfl (hv _))))).symm
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  · rw [Category.assoc, sliceScheme_algebra, Category.assoc, Prestack.dgPointsMap_algebra,
      sliceScheme_algebra, ← Category.assoc, Over.w]

end DerivedGeometry.ClassicalPrestack

end

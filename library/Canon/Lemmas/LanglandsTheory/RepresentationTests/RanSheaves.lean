import Canon.DerivedGeometry.PointsFamily
import Canon.Lemmas.DerivedGeometry.BaseChange.Dictionary
import Canon.Lemmas.DerivedGeometry.UniversalPointColimit
import Canon.Lemmas.LanglandsSpectral.SL.Ran.RanSpread
import Canon.Lemmas.LanglandsSpectral.SL.Ran.TupleSubsets
import Canon.Lemmas.LanglandsStatement.RestrictionSquares

/-!
# Sheaves over the Ran space as a limit over the powers of the curve

A cocone of prestacks with universal points is a colimit
(`DerivedGeometry.Prestack.nonempty_isColimit_of_universal_point`).  Then the quasi-coherent sheaves
on its end are the limit of those on the diagram: sheaves on the terms that agree along the maps of
the diagram come from exactly one sheaf on the end.

For a prestack `W` the finite subsets of a curve with a map to `W` from the de Rham stack of their
formal neighbourhood form a prestack over the Ran space, which is such a colimit of its restrictions
`W_{X^I}` to the powers of the curve.  So its sheaves are the limit of those on the `W_{X^I}`.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*,
4.1.2 and 4.2.

## Main definitions and results

* `DerivedGeometry.Prestack.existsUnique_sheaves`: sheaves on a colimit.
* `LanglandsTheory.nonempty_isLimit_restrictedSheaves`: sheaves over the Ran space are a limit.
-/

universe v₁ v₂ u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry LanglandsStatement LanglandsSpectral

noncomputable section

namespace DerivedGeometry.Prestack

section Sheaves

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The modules of pulled back sheaves are those of the sheaves at the images of the points. -/
theorem whiskerLeft_comp_underlyingPullback {X X' : Prestack k} (f : X ⟶ X') {L : SSet.{u + 1}}
    (a : L ⟶ (QCoh X' : SSet.{u + 1})) :
    (dgPoints X : SSet.{u + 1}) ◁ (a ≫ underlyingPullback f) ≫ qcohFamily X =
      dgPointsMap f ▷ L ≫ (dgPoints X' : SSet.{u + 1}) ◁ a ≫ qcohFamily X' := by
  rw [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_underlyingPullback,
    whisker_exchange_assoc]

/-- The modules of a sheaf lie over the dg algebras of the points. -/
theorem qcohFamily_proj (Y : Prestack k) : qcohFamily Y ≫ moduleFamilyProj k =
    fst _ _ ≫ lift (dgPoints.algebra Y) (SSet.const (NFin.pt 1)) := by
  refine MarkedPair.sectionFamily_comp.trans ?_
  rw [MarkedPair.baseAt, lift_whiskerRight, Category.id_comp]
  rfl

end Sheaves

variable {k : Type u} [CommRing k] {J : Type v₁} [Category.{v₂} J] {F : J ⥤ Prestack k}
  {Y : Prestack k} {p : ∀ j, F.obj j ⟶ Y} (hp : ∀ {i j : J} (f : i ⟶ j), F.map f ≫ p j = p i)
  (hd : ∀ j, IsDiscreteLeftFibration (Hom.points (p j)))
  (hu : ∀ z : Y.points _⦋0⦌, ∃ (j : J) (s : (F.obj j).points _⦋0⦌), (Hom.points (p j)).app _ s = z ∧
    ∀ (i : J) (t : (F.obj i).points _⦋0⦌), (Hom.points (p i)).app _ t = z →
      ∃ f : j ⟶ i, (Hom.points (F.map f)).app _ s = t)

include hp hd hu

omit hp hd in
/-- Universal points lift to a cocone that is pulled back from the given one. -/
theorem exists_universal_of_isPullback {F' : J ⥤ Prestack k} {Y' : Prestack k}
    {p' : ∀ j, F'.obj j ⟶ Y'} (hp' : ∀ {i j : J} (f : i ⟶ j), F'.map f ≫ p' j = p' i)
    {q : ∀ j, F'.obj j ⟶ F.obj j} (hq : ∀ {i j : J} (f : i ⟶ j), F'.map f ≫ q j = q i ≫ F.map f)
    {b : Y' ⟶ Y} (sq : ∀ j, IsPullback (Hom.points (p' j)) (Hom.points (q j)) (Hom.points b)
      (Hom.points (p j))) (z : Y'.points _⦋0⦌) :
    ∃ (j : J) (s : (F'.obj j).points _⦋0⦌), (Hom.points (p' j)).app _ s = z ∧
      ∀ (i : J) (t : (F'.obj i).points _⦋0⦌), (Hom.points (p' i)).app _ t = z →
        ∃ f : j ⟶ i, (Hom.points (F'.map f)).app _ s = t := by
  have h0 (j : J) := (sq j).map ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌))
  obtain ⟨j, s, hs, h⟩ := hu ((Hom.points b).app _ z)
  obtain ⟨y, hy, hys⟩ := Types.exists_of_isPullback (h0 j) z s hs.symm
  refine ⟨j, y, hy, fun i t ht => ?_⟩
  obtain ⟨f, hf⟩ := h i ((Hom.points (q i)).app _ t)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (sq i).w _) t).symm.trans
      (congrArg ((Hom.points b).app _) ht))
  refine ⟨f, Types.ext_of_isPullback (h0 i) ?_ ?_⟩
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg Hom.points (hp' f)) _)
      y).trans (hy.trans ht.symm)
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg Hom.points (hq f)) _)
      y).trans ((congrArg ((Hom.points (F.map f)).app _) hys).trans hf)

/-- If the points of the end of a cocone are images of universal ones, so are its simplices with dg
algebras. -/
theorem exists_universal_simplex (n : SimplexCategoryᵒᵖ) (y : (dgPoints Y : SSet.{u + 1}).obj n) :
    ∃ (j : J) (s : (dgPoints (F.obj j) : SSet.{u + 1}).obj n), (dgPointsMap (p j)).app n s = y ∧
      ∀ (i : J) (t : (dgPoints (F.obj i) : SSet.{u + 1}).obj n), (dgPointsMap (p i)).app n t = y →
        ∃ f : j ⟶ i, (dgPointsMap (F.map f)).app n s = t := by
  induction n with | op n => ?_
  induction n using SimplexCategory.rec with | _ n => ?_
  obtain ⟨⟨y, A⟩, hy⟩ := y
  obtain ⟨j, s₀, hs₀, h⟩ := hu (vertexOf y 0)
  obtain ⟨s, ⟨rfl, hs⟩, -⟩ := hd j n y s₀ hs₀
  refine ⟨j, ⟨(s, A), Eq.trans ?_ hy⟩, rfl, ?_⟩
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj (p j)) _) s).symm
  · rintro i ⟨⟨t, A'⟩, h'⟩ e
    have e' := congrArg Subtype.val e
    have ht : (Hom.points (p i)).app _ t = (Hom.points (p j)).app _ s := congrArg Prod.fst e'
    obtain ⟨f, hf⟩ := h i (vertexOf t 0)
      ((vertexOf_app _ _ 0).symm.trans (congrArg (vertexOf · 0) ht))
    refine ⟨f, Subtype.ext (Prod.ext ((hd i).eq_of_app_eq ?_
      ((vertexOf_app _ _ 0).trans ((congrArg _ hs).trans hf))) (congrArg Prod.snd e').symm)⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg Hom.points (hp f)) _)
      s).trans ht.symm

/-- Compatible maps out of the products of a simplicial set with the points with dg algebras of the
diagram come from exactly one map out of the product with those of the end. -/
theorem existsUnique_dgPoints_desc {L M : SSet.{u + 1}}
    (a : ∀ j, (dgPoints (F.obj j) : SSet.{u + 1}) ⊗ L ⟶ M)
    (ha : ∀ {i j : J} (f : i ⟶ j), dgPointsMap (F.map f) ▷ L ≫ a j = a i) :
    ∃! b : (dgPoints Y : SSet.{u + 1}) ⊗ L ⟶ M, ∀ j, dgPointsMap (p j) ▷ L ≫ b = a j := by
  let c : Cocone F :=
    ⟨Y, { app := p, naturality := fun _ _ f => (hp f).trans (Category.comp_id _).symm }⟩
  have hL : Nonempty (IsColimit ((dgPointsFunctor k ⋙ tensorRight L).mapCocone c)) := by
    refine ⟨evaluationJointlyReflectsColimits _ fun n =>
      (nonempty_isColimit_of_universal_element _ ?_).some⟩
    rintro ⟨y, l⟩
    obtain ⟨j, s, hs, h⟩ := exists_universal_simplex hp hd hu n y
    refine ⟨j, (s, l), Prod.ext hs rfl, ?_⟩
    rintro i ⟨t, l'⟩ e
    obtain ⟨f, hf⟩ := h i t (congrArg Prod.fst e)
    exact ⟨f, Prod.ext hf (congrArg Prod.snd e).symm⟩
  let r : Cocone (F ⋙ dgPointsFunctor k ⋙ tensorRight L) :=
    ⟨M, { app := a, naturality := fun _ _ f => (ha f).trans (Category.comp_id _).symm }⟩
  exact ⟨hL.some.desc r, hL.some.fac r, hL.some.uniq r⟩

/-- **Sheaves on a colimit**: sheaves on the terms of a diagram of prestacks that agree along its
maps come from exactly one sheaf on the colimit. -/
theorem existsUnique_sheaves [Algebra ℚ k] {L : SSet.{u + 1}}
    (a : ∀ j, L ⟶ (QCoh (F.obj j) : SSet.{u + 1}))
    (ha : ∀ {i j : J} (f : i ⟶ j), a j ≫ underlyingPullback (F.map f) = a i) :
    ∃! b : L ⟶ (QCoh Y : SSet.{u + 1}), ∀ j, b ≫ underlyingPullback (p j) = a j := by
  have hA {i j : J} (f : i ⟶ j) : dgPointsMap (F.map f) ▷ L ≫
      (dgPoints (F.obj j) : SSet.{u + 1}) ◁ a j ≫ qcohFamily (F.obj j) =
        (dgPoints (F.obj i) : SSet.{u + 1}) ◁ a i ≫ qcohFamily (F.obj i) := by
    rw [← ha f, whiskerLeft_comp_underlyingPullback]
  obtain ⟨B, hB, hB'⟩ := existsUnique_dgPoints_desc hp hd hu _ hA
  have hq : B ≫ moduleFamilyProj k =
      fst _ _ ≫ lift (dgPoints.algebra Y) (SSet.const (NFin.pt 1)) := by
    refine (existsUnique_dgPoints_desc hp hd hu
      (fun j => dgPointsMap (p j) ▷ L ≫ B ≫ moduleFamilyProj k) fun {i j} f => ?_).unique
        (fun j => rfl) fun j => ?_
    · rw [reassoc_of% hB, reassoc_of% hB, reassoc_of% hA]
    · rw [reassoc_of% hB, qcohFamily_proj, whiskerRight_fst_assoc, whiskerLeft_fst_assoc,
        comp_lift, comp_lift, comp_lift, dgPointsMap_algebra, SSet.comp_const]
  obtain ⟨b, hb⟩ : ∃ b : L ⟶ (QCoh Y : SSet.{u + 1}),
      (dgPoints Y : SSet.{u + 1}) ◁ b ≫ qcohFamily Y = B := by
    refine MarkedPair.exists_hom_sectionsAt B
      (by rw [hq, MarkedPair.baseAt, lift_whiskerRight, Category.id_comp]) fun e l => ?_
    obtain ⟨j, s, rfl, -⟩ := exists_universal_simplex hp hd hu _ e
    have h := MarkedPair.isCoCartesianEdge_sectionFamily (q := moduleFamilyProj k)
      (g := dgPoints.algebra (F.obj j) ▷ NFin.{u + 1}) (t := NFin.pt.{u + 1} 1) s ((a j).app _ l)
    have h' : B.app (op ⦋1⦌) ((dgPointsMap (p j)).app _ s, L.σ 0 l) =
        (qcohFamily (F.obj j)).app (op ⦋1⦌) (s, (a j).app _ (L.σ 0 l)) :=
      congrArg (fun f : _ ⟶ moduleFamily k => f.app (op ⦋1⦌) (s, L.σ 0 l)) (hB j)
    exact (h'.trans (congrArg (fun z => (qcohFamily (F.obj j)).app (op ⦋1⦌) (s, z))
      (SSet.σ_naturality_apply (a j) 0 l))) ▸ h
  refine ⟨b, fun j => qcoh_hom_ext ?_, fun b' h' => qcoh_hom_ext ?_⟩
  · rw [whiskerLeft_comp_underlyingPullback, hb, hB]
  · rw [hb]
    refine hB' _ fun j => ?_
    rw [← whiskerLeft_comp_underlyingPullback, h']

end DerivedGeometry.Prestack

namespace LanglandsTheory

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X : Over (Spec (CommRingCat.of k))}
  {W Y : Prestack k} {b : Y ⟶ Prestack.ranSpace X}
  {c : ∀ I : SurjectionIndex.{u}, spreadPrestack X W (ULift.down I).carrier ⟶ Y}

/-- The restrictions of the sheaves on a prestack to the powers of the curve, for compatible maps
from the prestacks `W_{X^I}`. -/
def restrictedSheaves (hc : ∀ {I J : SurjectionIndex.{u}} (f : I ⟶ J),
    spreadDiagonal X W (ULift.down f).toFun ≫ c I = c J) : Cone (spreadSheaves X W) where
  pt := (Prestack.QCoh Y : SSet.{u + 1})
  π :=
    { app I := Prestack.underlyingPullback (c I)
      naturality _ _ f := (Category.id_comp _).trans ((congrArg Prestack.underlyingPullback
        (hc f)).symm.trans (underlyingPullback_comp _ _)) }

/-- **Sheaves over the Ran space are the limit of those over the powers of the curve**: for a
prestack `Y` over the Ran space with the restrictions `W_{X^I}` to the powers. -/
theorem nonempty_isLimit_restrictedSheaves
    (hc : ∀ {I J : SurjectionIndex.{u}} (f : I ⟶ J),
      spreadDiagonal X W (ULift.down f).toFun ≫ c I = c J)
    (sq : ∀ I, IsPullback (Prestack.Hom.points (c I)) (Prestack.Hom.points (spreadProj X W _))
      (Prestack.Hom.points b) (Prestack.Hom.points (tupleRange X _))) :
    Nonempty (IsLimit (restrictedSheaves hc)) := by
  let T : SurjectionIndex.{u}ᵒᵖ ⥤ Prestack k :=
    { obj I := tuplesDeRham X (ULift.down I.unop).carrier
      map f := tuplesDiagonal X (ULift.down f.unop).toFun
      map_id _ := tuplesDiagonal_id X
      map_comp f g := tuplesDiagonal_comp X (ULift.down g.unop).toFun (ULift.down f.unop).toFun }
  let S : SurjectionIndex.{u}ᵒᵖ ⥤ Prestack k :=
    { obj I := spreadPrestack X W (ULift.down I.unop).carrier
      map f := spreadDiagonal X W (ULift.down f.unop).toFun
      map_id _ := spreadDiagonal_id X W
      map_comp f g := spreadDiagonal_comp X W (ULift.down g.unop).toFun (ULift.down f.unop).toFun }
  have hS {I J : SurjectionIndex.{u}ᵒᵖ} (f : I ⟶ J) : S.map f ≫ c J.unop = c I.unop := hc f.unop
  have hu := Prestack.exists_universal_of_isPullback (F := T) (F' := S) (Y := Prestack.ranSpace X)
    (p := fun I => tupleRange X (ULift.down I.unop).carrier) (fun z => by
      obtain ⟨I, s, hs, hu⟩ := exists_universal_tuple X z
      exact ⟨op I, s, hs, fun J t ht => (hu J.unop t ht).exists.imp' Quiver.Hom.op fun f hf => hf⟩)
    hS (q := fun I => spreadProj X W (ULift.down I.unop).carrier)
    (fun f => ObjectProperty.hom_ext _ (Over.OverMorphism.ext
      (isPullback_spreadDiagonal X W (ULift.down f.unop).surjective).w)) fun I => sq I.unop
  have hd (I : SurjectionIndex.{u}ᵒᵖ) := (isDiscreteLeftFibration_tupleRange X
    (ULift.down I.unop).carrier).of_isPullback (sq I.unop).flip
  refine ⟨IsLimit.ofExistsUnique fun s => ?_⟩
  have h := Prestack.existsUnique_sheaves hS hd hu (fun I => s.π.app I.unop) fun f => s.w f.unop
  exact h.imp fun b hb => ⟨fun I => hb.1 (op I), fun b' h' => hb.2 b' fun I => h' I.unop⟩

end LanglandsTheory

end

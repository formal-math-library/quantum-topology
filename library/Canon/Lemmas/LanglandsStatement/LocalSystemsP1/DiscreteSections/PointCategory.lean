/-
Points of finite type of the de Rham prestack of a curve with a coordinate, as a category.
-/
import Canon.Lemmas.DerivedGeometry.DeRhamLine.ConnectionSections
import Canon.RingTheory.ReducedQuotient

/-!
# The category of points of a chart

For a functor of points `F` with a coordinate that is injective on reduced algebras, the points of
finite type of its de Rham prestack are the elements of `B ↦ F (B_red)`: they form the category of
points of the line whose reduced coordinate comes from `F`.

## Main definitions

* `DerivedGeometry.DeRhamLine.LinePoint.IsReducedCoordinate`
* `DerivedGeometry.DeRhamLine.LinePoint.toReducedElements`, an equivalence
-/

noncomputable section

open CategoryTheory

universe u

namespace DerivedGeometry.DeRhamLine.LinePoint

variable {k : Type u} [CommRing k]

/-- The algebras of finite type. -/
abbrev finiteTypeProp : ObjectProperty (CommAlgCat.{u} k) := fun B ↦ Algebra.FiniteType k B

/-- The algebra of a point. -/
def forgetAlg : LinePoint k ⥤ CommAlgCat.{u} k where
  obj z := z.alg
  map f := CommAlgCat.ofHom f.toAlgHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The reduction of the coordinate of a point. -/
abbrev reducedPt (z : LinePoint k) : (CommAlgCat.nilradicalReduction k).obj z.alg :=
  Ideal.Quotient.mk (nilradical z.alg) z.pt

/-- A map of algebras moves the coordinate by a nilpotent exactly when it keeps its reduction. -/
theorem isNilpotent_sub_iff {z w : LinePoint k} (f : z.alg →ₐ[k] w.alg) :
    IsNilpotent (f z.pt - w.pt) ↔
      ((CommAlgCat.nilradicalReduction k).map (CommAlgCat.ofHom f)).hom (reducedPt z) =
        reducedPt w := by
  rw [← mem_nilradical]
  exact (Ideal.Quotient.eq (I := nilradical w.alg)).symm

/-- A coordinate on a functor of points whose points of finite type over reduced quotients are
those of `E`. -/
structure IsReducedCoordinate (E : ObjectProperty (LinePoint k)) (F : CommAlgCat.{u} k ⥤ Type u)
    (c : ∀ R : CommAlgCat.{u} k, F.obj R → R) : Prop where
  /-- The coordinate is natural. -/
  map : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) (p : F.obj R), c S (F.map f p) = f.hom (c R p)
  /-- It determines the point. -/
  injective : ∀ R, Function.Injective (c R)
  /-- The points of `E` are of finite type. -/
  finiteType : ∀ {z}, E z → Algebra.FiniteType k z.alg
  /-- They are those whose reduced coordinate comes from `F`. -/
  mem_iff : ∀ z : LinePoint k, Algebra.FiniteType k z.alg →
    (E z ↔ ∃ p, c ((CommAlgCat.nilradicalReduction k).obj z.alg) p = reducedPt z)

variable {E : ObjectProperty (LinePoint k)} {F : CommAlgCat.{u} k ⥤ Type u}
  {c : ∀ R : CommAlgCat.{u} k, F.obj R → R} (hc : IsReducedCoordinate E F c)

/-- The elements of `B ↦ F (B_red)` over algebras of finite type. -/
abbrev ReducedElements (F : CommAlgCat.{u} k ⥤ Type u) : Type (u + 1) :=
  (finiteTypeProp.ι ⋙ CommAlgCat.nilradicalReduction k ⋙ F).Elements

/-- The point of `F` of a point of `E`. -/
def reducedPoint (z : E.FullSubcategory) :
    F.obj ((CommAlgCat.nilradicalReduction k).obj z.obj.alg) :=
  ((hc.mem_iff z.obj (hc.finiteType z.property)).1 z.property).choose

/-- Its coordinate. -/
theorem reducedPoint_spec (z : E.FullSubcategory) :
    c _ (reducedPoint hc z) = reducedPt z.obj :=
  ((hc.mem_iff z.obj (hc.finiteType z.property)).1 z.property).choose_spec

/-- The points of `E` as elements. -/
def toReducedElements : E.FullSubcategory ⥤ ReducedElements F where
  obj z := ⟨⟨z.obj.alg, hc.finiteType z.property⟩, reducedPoint hc z⟩
  map {z w} f := CategoryOfElements.homMk ⟨_, _⟩ ⟨_, _⟩
    (ObjectProperty.homMk (CommAlgCat.ofHom f.hom.toAlgHom)) (hc.injective _
      ((hc.map _ _).trans ((congrArg ((CommAlgCat.nilradicalReduction k).map
        (CommAlgCat.ofHom f.hom.toAlgHom)).hom (reducedPoint_spec hc z)).trans
        (((isNilpotent_sub_iff f.hom.toAlgHom).1 (by
          have h := f.hom.isNilpotent
          rwa [coord_alg, coord_alg] at h)).trans (reducedPoint_spec hc w).symm))))
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

instance faithful_toReducedElements : (toReducedElements hc).Faithful where
  map_injective {z w} _ _ h := ObjectProperty.hom_ext _ (LinePoint.hom_ext
    (congrArg (fun g : (toReducedElements hc).obj z ⟶ (toReducedElements hc).obj w ↦
      g.1.hom.hom) h))

instance full_toReducedElements : (toReducedElements hc).Full where
  map_surjective {z w} g := ⟨ObjectProperty.homMk ⟨g.1.hom.hom, by
      rw [coord_alg, coord_alg]
      refine (isNilpotent_sub_iff (z := z.obj) (w := w.obj) g.1.hom.hom).2 ?_
      exact ((congrArg ((CommAlgCat.nilradicalReduction k).map g.1.hom).hom
        (reducedPoint_spec hc z)).symm.trans ((hc.map _ _).symm.trans
          (congrArg (c _) g.2))).trans (reducedPoint_spec hc w)⟩, Subtype.ext rfl⟩

instance essSurj_toReducedElements : (toReducedElements hc).EssSurj where
  mem_essImage a := by
    obtain ⟨⟨B, hB⟩, p⟩ := a
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective
      (c ((CommAlgCat.nilradicalReduction k).obj B) p)
    let z : E.FullSubcategory := ⟨⟨B, b⟩, (hc.mem_iff ⟨B, b⟩ hB).2 ⟨p, hb.symm⟩⟩
    exact ⟨z, ⟨eqToIso (congrArg (Sigma.mk _)
      (hc.injective _ ((reducedPoint_spec hc z).trans hb)))⟩⟩

instance isEquivalence_toReducedElements : (toReducedElements hc).IsEquivalence where

end DerivedGeometry.DeRhamLine.LinePoint

end

import Canon.Lemmas.DerivedGeometry.DeRhamLine.TowerAnodyne
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# The thickenings among the points under a source and a point

Let `J` be a diagram of sets, the sheets, on a class `Q` of points of the de Rham line closed
under thickenings, and `t` a point with a sheet that maps to the thickenings sending the
coordinate to the coordinate, maps out of it being determined by the image of the coordinate, as
is the ring of an affine curve with an étale coordinate. For a point `z` with a sheet the
thickenings of `z` are coreflective among the points with sheets under both `t` and `z`, so their
nerve is left anodyne there.

## Main definitions

* `LanglandsStatement.FormalLine.PointsOf`: the points with a property.
* `LanglandsStatement.FormalLine.SheetsOf`, `LanglandsStatement.FormalLine.IsChartSheet`
* `LanglandsStatement.FormalLine.jointTower`

## Main results

* `LanglandsStatement.FormalLine.leftAnodyne_jointTower`
-/

noncomputable section

open CategoryTheory Opposite

namespace LanglandsStatement.FormalLine

open DerivedGeometry.DeRhamLine

universe u

variable {k : Type u} [CommRing k] (Q : ObjectProperty (LinePoint k))

/-- The points with a property, in the universe of their type. -/
abbrev PointsOf : Type (u + 1) := AsSmall.{u + 1} Q.FullSubcategory

/-- The point underlying a point with a property. -/
abbrev pointsIncl : PointsOf Q ⥤ LinePoint k := AsSmall.down ⋙ Q.ι

variable {Q}

/-- A map between points with a property. -/
def pointHom {x y : PointsOf Q} (f : (pointsIncl Q).obj x ⟶ (pointsIncl Q).obj y) : x ⟶ y :=
  AsSmall.up.map (ObjectProperty.homMk f)

/-- Maps between points with a property agree if the maps of points do. -/
theorem points_hom_ext {x y : PointsOf Q} {f g : x ⟶ y}
    (h : (pointsIncl Q).map f = (pointsIncl Q).map g) : f = g :=
  ULift.ext _ _ (ObjectProperty.hom_ext _ h)

variable (J : Q.FullSubcategory ⥤ Type u)

/-- The points with a sheet, in the universe of their type. -/
abbrev SheetsOf : Type (u + 1) := AsSmall.{u + 1} J.Elements

/-- The point underlying a point with a sheet. -/
abbrev sheetsIncl : SheetsOf J ⥤ LinePoint k :=
  AsSmall.down ⋙ CategoryOfElements.π J ⋙ Q.ι

variable {J}

/-- A map between points with sheets: a map of points carrying the sheet to the sheet. -/
def sheetHom {x y : SheetsOf J} (f : (sheetsIncl J).obj x ⟶ (sheetsIncl J).obj y)
    (hf : J.map (ObjectProperty.homMk (X := (AsSmall.down.obj x).1)
      (Y := (AsSmall.down.obj y).1) f) (AsSmall.down.obj x).2 = (AsSmall.down.obj y).2) : x ⟶ y :=
  AsSmall.up.map (CategoryOfElements.homMk _ _ (ObjectProperty.homMk f) hf)

/-- Maps between points with sheets agree if the maps of points do. -/
theorem sheets_hom_ext {x y : SheetsOf J} {f g : x ⟶ y}
    (h : (sheetsIncl J).map f = (sheetsIncl J).map g) : f = g :=
  ULift.ext _ _ (CategoryOfElements.ext _ _ _ (ObjectProperty.hom_ext _ h))

variable (t : SheetsOf J) (hQ : ∀ z, Q z → ∀ m, Q (z.thickening m))

/-- The thickenings of a point with a sheet. -/
abbrev thickPoint (z : SheetsOf J) (m : ℕ) : SheetsOf J :=
  AsSmall.up.obj ⟨⟨((sheetsIncl J).obj z).thickening m,
      hQ _ (AsSmall.down.obj z).1.property m⟩,
    J.map (ObjectProperty.homMk (((sheetsIncl J).obj z).toThickening m))
      (AsSmall.down.obj z).2⟩

/-- A point with a sheet maps to its thickenings. -/
abbrev toThickPoint (z : SheetsOf J) (m : ℕ) : z ⟶ thickPoint hQ z m :=
  sheetHom (((sheetsIncl J).obj z).toThickening m) rfl

/-- The projection between thickenings of a point with a sheet. -/
abbrev thickPointMap (z : SheetsOf J) {m n : ℕ} (h : n ≤ m) :
    thickPoint hQ z m ⟶ thickPoint hQ z n :=
  sheetHom (((sheetsIncl J).obj z).thickeningMap h)
    ((Functor.map_comp_apply J _ _ _).symm.trans
      (congrArg (fun f => J.map f (AsSmall.down.obj z).2)
        (ObjectProperty.hom_ext _ (LinePoint.toThickening_comp _ h))))

/-- A point with a sheet from which the maps are given by the image of the coordinate and that
maps to every thickening by the coordinate, as does a chart with an étale coordinate. -/
structure IsChartSheet : Prop where
  /-- A map out of it is determined by the image of the coordinate. -/
  hom_ext : ∀ {w : SheetsOf J} (f g : t ⟶ w),
    ((sheetsIncl J).map f).toAlgHom (coord k ((sheetsIncl J).obj t).alg) =
      ((sheetsIncl J).map g).toAlgHom (coord k ((sheetsIncl J).obj t).alg) → f = g
  /-- It maps to the thickenings, sending the coordinate to the coordinate. -/
  exists_hom : ∀ (z : SheetsOf J) (m : ℕ), ∃ p : t ⟶ thickPoint hQ z m,
    ((sheetsIncl J).map p).toAlgHom (coord k ((sheetsIncl J).obj t).alg) =
      coord k (((sheetsIncl J).obj z).thickening m).alg

variable {p : ∀ (z : SheetsOf J) (m : ℕ), t ⟶ thickPoint hQ z m}
  (hp : ∀ z m, ((sheetsIncl J).map (p z m)).toAlgHom (coord k ((sheetsIncl J).obj t).alg) =
    coord k (((sheetsIncl J).obj z).thickening m).alg)
  (hext : ∀ {w : SheetsOf J} (f g : t ⟶ w),
    ((sheetsIncl J).map f).toAlgHom (coord k ((sheetsIncl J).obj t).alg) =
      ((sheetsIncl J).map g).toAlgHom (coord k ((sheetsIncl J).obj t).alg) → f = g)
  (z : SheetsOf J)

/-- The points with sheets under both the source and a point. -/
abbrev JointIndex : Type (u + 1) := (Under.forget t ⋙ coyoneda.obj (op z)).Elements

variable (p) in
/-- A thickening as a point under both. -/
def jointObj (m : ℕ) : JointIndex t z :=
  Functor.elementsMk _ (Under.mk (p z m)) (toThickPoint hQ z m)

include hp in
/-- Two maps out of a thickening under both agree. -/
theorem jointObj_hom_ext {m : ℕ} {W : JointIndex t z} (a b : jointObj t hQ p z m ⟶ W) : a = b := by
  refine CategoryOfElements.ext _ _ _ (Under.UnderMorphism.ext (sheets_hom_ext ?_))
  refine LinePoint.hom_ext (Thickening.algHom_ext (fun x => ?_) ?_)
  · exact AlgHom.congr_fun (congrArg (fun f => ((sheetsIncl J).map f).toAlgHom)
      (a.2.trans b.2.symm)) x
  · have h := AlgHom.congr_fun (congrArg (fun f => ((sheetsIncl J).map f).toAlgHom)
      ((Under.w a.1).trans (Under.w b.1).symm)) (coord k ((sheetsIncl J).obj t).alg)
    exact ((congrArg ((sheetsIncl J).map a.1.right).toAlgHom (hp z m)).symm.trans h).trans
      (congrArg ((sheetsIncl J).map b.1.right).toAlgHom (hp z m))

/-- The tower of thickenings among the points under both. -/
def jointTower : AsSmall.{u + 1, 0, 0} ℕᵒᵖ ⥤ JointIndex t z where
  obj m := jointObj t hQ p z (AsSmall.down.obj m).unop
  map {m n} f :=
    have h : (AsSmall.down.obj n).unop ≤ (AsSmall.down.obj m).unop := (AsSmall.down.map f).unop.le
    CategoryOfElements.homMk _ _
      (Under.homMk (thickPointMap hQ z h)
        (hext _ _
          ((congrArg (((sheetsIncl J).obj z).thickeningMap h).toAlgHom (hp z _)).trans
            ((LinePoint.thickeningMap_coord _ h).trans (hp z _).symm))))
      (sheets_hom_ext (LinePoint.toThickening_comp _ h))
  map_id _ := jointObj_hom_ext t hQ hp z _ _
  map_comp _ _ := jointObj_hom_ext t hQ hp z _ _

/-- The map from the point to a point under both. -/
abbrev jointArrow (W : JointIndex t z) : z ⟶ W.1.right := W.2

/-- The displacement between the two images of the coordinate. -/
def jointDisplacement (W : JointIndex t z) : ((sheetsIncl J).obj W.1.right).alg :=
  ((sheetsIncl J).map W.1.hom).toAlgHom (coord k ((sheetsIncl J).obj t).alg) -
    ((sheetsIncl J).map (jointArrow t z W)).toAlgHom (coord k ((sheetsIncl J).obj z).alg)

/-- The displacement is nilpotent. -/
theorem isNilpotent_jointDisplacement (W : JointIndex t z) :
    IsNilpotent (jointDisplacement t z W) := by
  rw [jointDisplacement,
    ← sub_sub_sub_cancel_right _ _ (coord k ((sheetsIncl J).obj W.1.right).alg)]
  exact (Commute.all _ _).isNilpotent_sub ((sheetsIncl J).map W.1.hom).isNilpotent
    ((sheetsIncl J).map (jointArrow t z W)).isNilpotent

/-- Maps of points under both carry displacements to displacements. -/
theorem map_jointDisplacement {W W' : JointIndex t z} (g : W ⟶ W') :
    ((sheetsIncl J).map g.1.right).toAlgHom (jointDisplacement t z W) =
      jointDisplacement t z W' := by
  refine (map_sub _ _ _).trans (congrArg₂ (· - ·) ?_ ?_)
  · exact AlgHom.congr_fun (congrArg (fun f => ((sheetsIncl J).map f).toAlgHom) (Under.w g.1)) _
  · exact AlgHom.congr_fun (congrArg (fun f => ((sheetsIncl J).map f).toAlgHom) g.2) _

/-- The index of the least thickening mapping to a point under both. -/
def jointClass : JointIndex t z ⥤ AsSmall.{u + 1, 0, 0} ℕᵒᵖ where
  obj W := AsSmall.up.obj (op (nilpotencyClass (jointDisplacement t z W)))
  map {W W'} g := AsSmall.up.map (homOfLE (Nat.sInf_le
    (show jointDisplacement t z W' ^ nilpotencyClass (jointDisplacement t z W) = 0 by
      rw [← map_jointDisplacement t z g]
      exact (map_pow _ _ _).symm.trans ((congrArg _
        (pow_nilpotencyClass (isNilpotent_jointDisplacement t z W))).trans (map_zero _))))).op
  map_id _ := ULift.ext _ _ (Subsingleton.elim _ _)
  map_comp _ _ := ULift.ext _ _ (Subsingleton.elim _ _)

include hp in
/-- The displacement of a thickening is the generator. -/
theorem jointDisplacement_jointObj (m : ℕ) :
    jointDisplacement t z (jointObj t hQ p z m) =
      (Thickening.eps k ((sheetsIncl J).obj z).alg m :
        (((sheetsIncl J).obj z).thickening m).alg) := by
  refine (congrArg (· - (((sheetsIncl J).obj z).toThickening m).toAlgHom
    (coord k ((sheetsIncl J).obj z).alg)) (hp z m)).trans ?_
  change coord k (Thickening k ((sheetsIncl J).obj z).alg m) -
    algebraMap ((sheetsIncl J).obj z).alg _ (coord k ((sheetsIncl J).obj z).alg) = _
  rw [Thickening.coord_eq, add_sub_cancel_left]

/-- The tower retracts onto its indices. -/
theorem jointTower_comp_jointClass [Nontrivial ((sheetsIncl J).obj z).alg] :
    jointTower t hQ hp hext z ⋙ jointClass t z = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun n => ?_)
    fun _ _ _ => ULift.ext _ _ (Subsingleton.elim _ _)
  refine congrArg (AsSmall.up.{0, 0, u + 1} (C := ℕᵒᵖ)).obj (congrArg op ?_)
  change nilpotencyClass (jointDisplacement t z (jointObj t hQ p z (AsSmall.down.obj n).unop)) = _
  rw [jointDisplacement_jointObj t hQ hp z]
  refine le_antisymm (Nat.sInf_le Thickening.eps_pow) (le_csInf ⟨_, Thickening.eps_pow⟩ ?_)
  intro m hm
  by_contra hlt
  have h := congrArg
    (Thickening.coeff k ((sheetsIncl J).obj z).alg (AsSmall.down.obj n).unop m) hm
  exact one_ne_zero (((Thickening.coeff_eps_pow (not_le.1 hlt) m).trans (if_pos rfl)).symm.trans
    (h.trans (LinearMap.map_zero _)))

include hp hext in
/-- A point under both receives a map from the thickening of the class of its displacement. -/
theorem exists_fromJointTower (W : JointIndex t z) :
    Nonempty (jointObj t hQ p z (nilpotencyClass (jointDisplacement t z W)) ⟶ W) := by
  obtain ⟨g₀, ⟨h₀, h₁⟩, -⟩ := Thickening.existsUnique_lift
    ((sheetsIncl J).map (jointArrow t z W)).toAlgHom
    (((sheetsIncl J).map W.1.hom).toAlgHom (coord k ((sheetsIncl J).obj t).alg))
    (pow_nilpotencyClass (isNilpotent_jointDisplacement t z W))
  let g : ((sheetsIncl J).obj z).thickening (nilpotencyClass (jointDisplacement t z W)) ⟶
      (sheetsIncl J).obj W.1.right :=
    ⟨g₀, h₁.symm ▸ ((sheetsIncl J).map W.1.hom).isNilpotent⟩
  have hg : J.map (ObjectProperty.homMk
        (((sheetsIncl J).obj z).toThickening (nilpotencyClass (jointDisplacement t z W)) ≫ g))
      (AsSmall.down.obj z).2 = (AsSmall.down.obj W.1.right).2 :=
    (congrArg (fun f => J.map f (AsSmall.down.obj z).2)
      (ObjectProperty.hom_ext _ (LinePoint.hom_ext h₀))).trans
      (AsSmall.down.map (jointArrow t z W)).2
  exact ⟨CategoryOfElements.homMk _ _
    (Under.homMk (sheetHom g ((Functor.map_comp_apply J _ _ _).symm.trans hg))
      (hext _ _ ((congrArg g₀ (hp z _)).trans h₁)))
    (sheets_hom_ext (LinePoint.hom_ext h₀))⟩

/-- The map from the thickening of the class. -/
def jointCounit : jointClass t z ⋙ jointTower t hQ hp hext z ⟶ 𝟭 _ where
  app W := (exists_fromJointTower t hQ hp hext z W).some
  naturality _ _ _ := jointObj_hom_ext t hQ hp z _ _

/-- **The thickenings of a point are left anodyne among the points under it and the source.** -/
theorem leftAnodyne_jointTower [Nontrivial ((sheetsIncl J).obj z).alg] :
    SSet.leftAnodyne (nerveMap (jointTower t hQ hp hext z)) :=
  InfinityCat.leftAnodyne_nerveMap_of_coreflection (jointTower_comp_jointClass t hQ hp hext z)
    (jointCounit t hQ hp hext z) fun _ => jointObj_hom_ext t hQ hp z _ _

end LanglandsStatement.FormalLine

end

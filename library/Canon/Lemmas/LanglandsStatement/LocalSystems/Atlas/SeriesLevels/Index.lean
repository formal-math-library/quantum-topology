import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.LinearSectionsSeries

/-!
# The index of levels of the series resolution

A level is a point with a sheet and an order `m`.  A map of levels from `(z, m)` to `(w, q)` is a
map `f` of points with sheets with `q ≤ m` and `shift f ^ (m - q + 1) = 0`: exactly what is needed
for series modulo `eps ^ (m + i)` at `z` to go to series modulo `eps ^ (q + i)` at `w` for every
offset `i`, by `f` and the change of centre `eps ↦ eps + shift f`.  So the levels map to the
points, and by the thickenings of a fixed offset to the points under a chart sheet.

## Main definitions

* `LanglandsStatement.FormalLine.SeriesLevel`, `LanglandsStatement.FormalLine.levelPoint`.
* `LanglandsStatement.FormalLine.levelThickening`: the thickenings of order `m + i`.
* `LanglandsStatement.FormalLine.levelToThick`: the points map to their thickenings.
-/

noncomputable section

open CategoryTheory Opposite

namespace LanglandsStatement.FormalLine

open DerivedGeometry.DeRhamLine

universe u

variable {k : Type u} [CommRing k] {Q : ObjectProperty (LinePoint k)}
  {J : Q.FullSubcategory ⥤ Type u}

variable (J) in
/-- A level: a point with a sheet and an order. -/
@[ext]
structure SeriesLevel : Type (u + 1) where
  /-- The point with its sheet. -/
  point : SheetsOf J
  /-- The order. -/
  order : ℕ

namespace SeriesLevel

/-- A map of levels lowers the order far enough for its displacement. -/
@[ext]
structure Hom (a b : SeriesLevel J) : Type (u + 1) where
  /-- The map of points. -/
  hom : a.point ⟶ b.point
  /-- The order drops. -/
  le : b.order ≤ a.order
  /-- The displacement dies below the drop. -/
  pow_eq_zero : shift ((sheetsIncl J).map hom) ^ (a.order - b.order + 1) = 0

instance : Category.{u + 1} (SeriesLevel J) where
  Hom := Hom
  id a := ⟨𝟙 a.point, le_rfl, by rw [(sheetsIncl J).map_id, shift_id, zero_pow (by omega)]⟩
  comp {a b c} f g := ⟨f.hom ≫ g.hom, g.le.trans f.le, by
    rw [(sheetsIncl J).map_comp, shift_comp]
    refine (Commute.all _ _).add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero
      ((map_pow _ _ _).symm.trans
        ((congrArg _ f.pow_eq_zero).trans (map_zero _))) g.pow_eq_zero ?_
    have := f.le; have := g.le; omega⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

/-- Maps of levels agree if their maps of points do. -/
theorem hom_ext {a b : SeriesLevel J} {f g : a ⟶ b} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

end SeriesLevel

variable (J) in
/-- The point of a level. -/
def levelPoint : SeriesLevel J ⥤ SheetsOf J where
  obj a := a.point
  map f := f.hom

variable (t : SheetsOf J) (hQ : ∀ z, Q z → ∀ m, Q (z.thickening m))
  {p : ∀ (z : SheetsOf J) (m : ℕ), t ⟶ thickPoint hQ z m}
  (hp : ∀ z m, ((sheetsIncl J).map (p z m)).toAlgHom (coord k ((sheetsIncl J).obj t).alg) =
    coord k (((sheetsIncl J).obj z).thickening m).alg)
  (hext : ∀ {w : SheetsOf J} (f g : t ⟶ w),
    ((sheetsIncl J).map f).toAlgHom (coord k ((sheetsIncl J).obj t).alg) =
      ((sheetsIncl J).map g).toAlgHom (coord k ((sheetsIncl J).obj t).alg) → f = g)

include hp in
/-- Maps out of a thickening agree if they agree on the point and on the chart. -/
theorem thickPoint_hom_ext {z W : SheetsOf J} {m : ℕ} {a b : thickPoint hQ z m ⟶ W}
    (h : toThickPoint hQ z m ≫ a = toThickPoint hQ z m ≫ b) (h' : p z m ≫ a = p z m ≫ b) :
    a = b := by
  refine sheets_hom_ext (LinePoint.hom_ext (Thickening.algHom_ext (fun x => ?_) ?_))
  · exact AlgHom.congr_fun (congrArg (fun f => ((sheetsIncl J).map f).toAlgHom) h) x
  · exact ((congrArg ((sheetsIncl J).map a).toAlgHom (hp z m)).symm.trans
      (AlgHom.congr_fun (congrArg (fun f => ((sheetsIncl J).map f).toAlgHom) h') _)).trans
        (congrArg ((sheetsIncl J).map b).toAlgHom (hp z m))

include hp hext in
/-- A map `f` from a point and a map from the chart extend to its thickening of order `m` as soon
as the `m`-th power of their displacement is zero. -/
theorem exists_thickPoint_hom {z W : SheetsOf J} {m : ℕ} (f : z ⟶ W) (g : t ⟶ W)
    (h : (sheetAlgHom g (coord k (sheetAlg t)) - sheetAlgHom f (coord k (sheetAlg z))) ^ m = 0) :
    ∃ e : thickPoint hQ z m ⟶ W, toThickPoint hQ z m ≫ e = f ∧ p z m ≫ e = g := by
  obtain ⟨e₀, ⟨h₀, h₁⟩, -⟩ := Thickening.existsUnique_lift (sheetAlgHom f)
    (sheetAlgHom g (coord k (sheetAlg t))) h
  let e : ((sheetsIncl J).obj z).thickening m ⟶ (sheetsIncl J).obj W :=
    ⟨e₀, h₁.symm ▸ ((sheetsIncl J).map g).isNilpotent⟩
  have he : J.map (ObjectProperty.homMk (((sheetsIncl J).obj z).toThickening m ≫ e))
      (AsSmall.down.obj z).2 = (AsSmall.down.obj W).2 :=
    (congrArg (fun f => J.map f (AsSmall.down.obj z).2)
      (ObjectProperty.hom_ext _ (LinePoint.hom_ext h₀))).trans (AsSmall.down.map f).2
  exact ⟨sheetHom e ((Functor.map_comp_apply J _ _ _).symm.trans he),
    sheets_hom_ext (LinePoint.hom_ext h₀), hext _ _ ((congrArg e₀ (hp z m)).trans h₁)⟩

include hp hext in
/-- A map of levels extends to the thickenings of each offset. -/
theorem exists_levelThickMap (i : ℕ) {a b : SeriesLevel J} (f : a ⟶ b) :
    ∃ e : thickPoint hQ a.point (a.order + i) ⟶ thickPoint hQ b.point (b.order + i),
      toThickPoint hQ a.point (a.order + i) ≫ e =
          f.hom ≫ toThickPoint hQ b.point (b.order + i) ∧
        p a.point (a.order + i) ≫ e = p b.point (b.order + i) := by
  refine exists_thickPoint_hom t hQ hp hext _ _ ?_
  have h := shift_comp ((sheetsIncl J).map f.hom)
    (((sheetsIncl J).obj b.point).toThickening (b.order + i))
  rw [shift_toThickening] at h
  rw [show sheetAlgHom (p b.point (b.order + i)) (coord k (sheetAlg t)) -
      sheetAlgHom (f.hom ≫ toThickPoint hQ b.point (b.order + i)) (coord k (sheetAlg a.point)) =
    shift ((sheetsIncl J).map f.hom ≫
      ((sheetsIncl J).obj b.point).toThickening (b.order + i)) from
      congrArg (· - _) (hp b.point (b.order + i)), h]
  refine (Commute.all _ _).add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero
    ((map_pow _ _ _).symm.trans ((congrArg _ f.pow_eq_zero).trans (map_zero _)))
    Thickening.eps_pow ?_
  have := SeriesLevel.Hom.le f; omega

/-- The thickenings of order `m + i` of the levels, as points under the chart. -/
def levelThickening (i : ℕ) : SeriesLevel J ⥤ Under t where
  obj a := Under.mk (p a.point (a.order + i))
  map f := Under.homMk (exists_levelThickMap t hQ hp hext i f).choose
    (exists_levelThickMap t hQ hp hext i f).choose_spec.2
  map_id a := Under.UnderMorphism.ext (thickPoint_hom_ext t hQ hp
    ((exists_levelThickMap t hQ hp hext i (𝟙 a)).choose_spec.1.trans
      ((Category.id_comp _).trans (Category.comp_id _).symm))
    ((exists_levelThickMap t hQ hp hext i (𝟙 a)).choose_spec.2.trans (Category.comp_id _).symm))
  map_comp {a b c} f g := by
    refine Under.UnderMorphism.ext (thickPoint_hom_ext t hQ hp ?_ ?_)
    · exact (exists_levelThickMap t hQ hp hext i (f ≫ g)).choose_spec.1.trans
        (((Category.assoc _ _ _).trans (congrArg (f.hom ≫ ·)
            (exists_levelThickMap t hQ hp hext i g).choose_spec.1.symm)).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
            (exists_levelThickMap t hQ hp hext i f).choose_spec.1.symm).trans
              (Category.assoc _ _ _))))
    · exact (exists_levelThickMap t hQ hp hext i (f ≫ g)).choose_spec.2.trans
        ((exists_levelThickMap t hQ hp hext i g).choose_spec.2.symm.trans ((congrArg (· ≫ _)
          (exists_levelThickMap t hQ hp hext i f).choose_spec.2.symm).trans
            (Category.assoc _ _ _)))

/-- The points map to their thickenings, naturally in the level. -/
def levelToThick (i : ℕ) :
    levelPoint J ⟶ levelThickening t hQ hp hext i ⋙ Under.forget t where
  app a := toThickPoint hQ a.point (a.order + i)
  naturality _ _ f := (exists_levelThickMap t hQ hp hext i f).choose_spec.1.symm

end LanglandsStatement.FormalLine

end

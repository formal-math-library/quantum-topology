/-
The thickenings of a point of the punctured line are initial in the homotopical sense.
-/
import Canon.Lemmas.DerivedGeometry.DeRhamLine.TowerAnodyne
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Points of the de Rham prestack of the punctured line

A point `z` of the line with invertible coordinate is a point of the punctured line; every point
that it maps to has invertible coordinate too. A map from the tautological point `k[X]` to such a
point extends uniquely to `k[T, T⁻¹]`, so the points under `z` and `k[X]` are the points under `z`
and `k[T, T⁻¹]`, and the thickenings of `z` are left anodyne among them. Thus a section over all
points of the punctured line has as value at `z` times the tautological point the formal series at
`z`, the resolution of `Canon.Lemmas.LanglandsStatement.LocalSystemsP1.FormalPoincare`.

## Main definitions

* `DerivedGeometry.DeRhamLine.LinePoint.puncturedTaut`
* `DerivedGeometry.DeRhamLine.LinePoint.puncturedTower`

## Main results

* `DerivedGeometry.DeRhamLine.LinePoint.leftAnodyne_puncturedTower`
-/

noncomputable section

open CategoryTheory Polynomial Opposite
open scoped LaurentPolynomial

namespace DerivedGeometry.DeRhamLine.LinePoint

universe u

variable (k : Type u) [CommRing k]

/-- The tautological point of the punctured line. -/
def puncturedTaut : LinePoint k := ⟨CommAlgCat.of k k[T;T⁻¹], (LaurentPolynomial.T 1 : k[T;T⁻¹])⟩

/-- The map from the tautological point of the line to that of the punctured line. -/
def tautToPunctured : taut k ⟶ puncturedTaut k :=
  ofTaut _ (coord k (puncturedTaut k).alg) (by rw [sub_self]; exact .zero)

variable {k}

/-- A map of points carries invertible coordinates to invertible coordinates. -/
theorem isUnit_pt_of_hom {z w : LinePoint k} (f : z ⟶ w) (hz : IsUnit z.pt) : IsUnit w.pt := by
  have h := f.isNilpotent
  rw [coord_alg, coord_alg] at h
  have h2 := h.neg.isUnit_add_left_of_commute (hz.map f.toAlgHom) (Commute.all _ _)
  simpa using h2

/-- The image of the coordinate under a map from the tautological point is invertible. -/
theorem isUnit_taut_image {w : LinePoint k} (p : taut k ⟶ w) (hw : IsUnit w.pt) :
    IsUnit (p.toAlgHom (X : k[X])) := by
  have h := p.isNilpotent
  erw [coord_alg (taut k), coord_alg w] at h
  have h2 := h.isUnit_add_left_of_commute hw (Commute.all _ _)
  rwa [add_sub_cancel] at h2

/-- The extension of a map from the tautological point to the punctured one. -/
def extendPunctured {w : LinePoint k} (p : taut k ⟶ w) (hw : IsUnit w.pt) : puncturedTaut k ⟶ w :=
  ⟨{ LaurentPolynomial.eval₂ (algebraMap k w.alg) (isUnit_taut_image p hw).unit with
      commutes' := fun r => LaurentPolynomial.eval₂_C (algebraMap k w.alg) _ r }, by
    rw [coord_alg (puncturedTaut k)]
    change IsNilpotent (LaurentPolynomial.eval₂ (algebraMap k w.alg) _
      (LaurentPolynomial.T 1) - coord k w.alg)
    rw [LaurentPolynomial.eval₂_T, zpow_one, IsUnit.unit_spec]
    have h := p.isNilpotent
    erw [coord_alg (taut k)] at h
    exact h⟩

/-- Maps from the punctured tautological point agree if their restrictions to `k[X]` agree. -/
theorem punctured_hom_ext {w : LinePoint k} {f g : puncturedTaut k ⟶ w}
    (h : tautToPunctured k ≫ f = tautToPunctured k ≫ g) : f = g := by
  refine hom_ext (AlgHom.coe_ringHom_injective ?_)
  refine IsLocalization.ringHom_ext (S := k[T;T⁻¹]) (Submonoid.powers (X : k[X]))
    (Polynomial.ringHom_ext (fun r => ?_) ?_)
  · change f.toAlgHom (toLaurent (Polynomial.C r)) = g.toAlgHom (toLaurent (Polynomial.C r))
    rw [Polynomial.toLaurent_C]
    exact (f.toAlgHom.commutes r).trans (g.toAlgHom.commutes r).symm
  · have hX : (tautToPunctured k).toAlgHom (X : k[X]) = toLaurent (X : k[X]) := by
      rw [tautToPunctured, ofTaut_X, coord_alg, Polynomial.toLaurent_X]
      rfl
    exact (congrArg f.toAlgHom hX).symm.trans
      ((AlgHom.congr_fun (congrArg Hom.toAlgHom h) (X : k[X])).trans (congrArg g.toAlgHom hX))

/-- The extension restricts to the map. -/
theorem tautToPunctured_extend {w : LinePoint k} (p : taut k ⟶ w) (hw : IsUnit w.pt) :
    tautToPunctured k ≫ extendPunctured p hw = p := by
  refine taut_hom_ext ?_
  change LaurentPolynomial.eval₂ (algebraMap k w.alg) _
    ((tautToPunctured k).toAlgHom (X : k[X])) = _
  rw [tautToPunctured, ofTaut_X, coord_alg]
  exact (LaurentPolynomial.eval₂_T _ _ 1).trans (by rw [zpow_one, IsUnit.unit_spec])

variable (z : LinePoint k)

/-- Restriction along `k[X] → k[T, T⁻¹]` of points under both. -/
def toLineUnder : StructuredArrow z (Under.forget (puncturedTaut k)) ⥤
    StructuredArrow z (Under.forget (taut k)) where
  obj W := StructuredArrow.mk (Y := Under.mk (tautToPunctured k ≫ W.right.hom)) W.hom
  map g := StructuredArrow.homMk
    (Under.homMk g.right.right
      ((Category.assoc _ _ _).trans (congrArg (tautToPunctured k ≫ ·) (Under.w g.right))))
    (StructuredArrow.w g)
  map_id _ := rfl
  map_comp _ _ := rfl

variable (hz : IsUnit z.pt)

/-- Extension to `k[T, T⁻¹]` of points under `z` and `k[X]`. -/
def toPuncturedUnder : StructuredArrow z (Under.forget (taut k)) ⥤
    StructuredArrow z (Under.forget (puncturedTaut k)) where
  obj W := StructuredArrow.mk
    (Y := Under.mk (extendPunctured W.right.hom (isUnit_pt_of_hom W.hom hz))) W.hom
  map {W W'} g := StructuredArrow.homMk
    (Under.homMk g.right.right (punctured_hom_ext
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g.right.right)
        (tautToPunctured_extend W.right.hom (isUnit_pt_of_hom W.hom hz)))).trans
          ((Under.w g.right).trans
            (tautToPunctured_extend W'.right.hom (isUnit_pt_of_hom W'.hom hz)).symm))))
    (StructuredArrow.w g)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Restricting an extension gives back the map. -/
theorem tautToPunctured_toPuncturedUnder_hom (W : StructuredArrow z (Under.forget (taut k))) :
    tautToPunctured k ≫ ((toPuncturedUnder z hz).obj W).right.hom = W.right.hom :=
  tautToPunctured_extend W.right.hom (isUnit_pt_of_hom W.hom hz)

/-- The tower of thickenings under the punctured tautological point. -/
def puncturedTower : AsSmall.{u + 1, 0, 0} ℕᵒᵖ ⥤
    AsSmall.{u + 1} (StructuredArrow z (Under.forget (puncturedTaut k))) :=
  AsSmall.down ⋙ thickeningTower z ⋙ toPuncturedUnder z hz ⋙ AsSmall.up

/-- The coreflection onto the tower. -/
def puncturedIndex : AsSmall.{u + 1} (StructuredArrow z (Under.forget (puncturedTaut k))) ⥤
    AsSmall.{u + 1, 0, 0} ℕᵒᵖ :=
  AsSmall.down ⋙
    { obj := fun W => op (order z ((toLineUnder z).obj W))
      map := fun g => (homOfLE (order_le z ((toLineUnder z).map g))).op } ⋙ AsSmall.up

/-- The punctured tower retracts onto its indices. -/
theorem puncturedTower_comp_puncturedIndex [Nontrivial z.alg] :
    puncturedTower z hz ⋙ puncturedIndex z = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun n => ?_)
    fun _ _ _ => ULift.ext _ _ (Subsingleton.elim _ _)
  refine congrArg (AsSmall.up.{0, 0, u + 1} (C := ℕᵒᵖ)).obj (congrArg op ?_)
  refine Eq.trans ?_ (order_tower z (AsSmall.down.obj n))
  exact congrArg
    (fun p => nilpotencyClass (displacementOf z p ((thickeningTower z).obj (AsSmall.down.obj n)).hom))
    (tautToPunctured_toPuncturedUnder_hom z hz ((thickeningTower z).obj (AsSmall.down.obj n)))

/-- Two maps out of a member of the punctured tower agree. -/
theorem puncturedTower_hom_ext {n : ℕᵒᵖ}
    {W : StructuredArrow z (Under.forget (puncturedTaut k))}
    (p q : (toPuncturedUnder z hz).obj ((thickeningTower z).obj n) ⟶ W) : p = q := by
  refine StructuredArrow.ext _ _ (Under.UnderMorphism.ext (thickening_hom_ext
    ((StructuredArrow.w p).trans (StructuredArrow.w q).symm) ?_))
  have h := congrArg (tautToPunctured k ≫ ·) ((Under.w p.right).trans (Under.w q.right).symm)
  simp only [← Category.assoc] at h
  rw [show tautToPunctured k ≫ ((toPuncturedUnder z hz).obj ((thickeningTower z).obj n)).right.hom =
    tautToThickening z n.unop from
      tautToPunctured_toPuncturedUnder_hom z hz ((thickeningTower z).obj n)] at h
  exact h

/-- A point under both receives a map from the thickening of the order of its displacement. -/
theorem exists_fromPuncturedTower (W : StructuredArrow z (Under.forget (puncturedTaut k))) :
    Nonempty ((toPuncturedUnder z hz).obj
      ((thickeningTower z).obj (op (order z ((toLineUnder z).obj W)))) ⟶ W) := by
  obtain ⟨g⟩ := exists_fromTower z ((toLineUnder z).obj W)
  refine ⟨StructuredArrow.homMk (Under.homMk g.right.right (punctured_hom_ext ?_))
    (StructuredArrow.w g)⟩
  exact ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ g.right.right) (tautToPunctured_toPuncturedUnder_hom z hz _))).trans
      (Under.w g.right)

/-- The map from the thickening of the order. -/
def puncturedCounit : puncturedIndex z ⋙ puncturedTower z hz ⟶ 𝟭 _ where
  app W := AsSmall.up.map (exists_fromPuncturedTower z hz (AsSmall.down.obj W)).some
  naturality _ _ _ := ULift.ext _ _ (puncturedTower_hom_ext z hz _ _)

/-- **Initiality.** The tower of thickenings of a point of the punctured line is left anodyne among
the points under it and under the tautological one. -/
theorem leftAnodyne_puncturedTower [Nontrivial z.alg] :
    SSet.leftAnodyne (nerveMap (puncturedTower z hz)) :=
  InfinityCat.leftAnodyne_nerveMap_of_coreflection (puncturedTower_comp_puncturedIndex z hz)
    (puncturedCounit z hz) fun _ => ULift.ext _ _ (puncturedTower_hom_ext z hz _ _)

end DerivedGeometry.DeRhamLine.LinePoint

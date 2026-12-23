import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.HomBridge
import Canon.Lemmas.HigherCat.HoCatSegalSpace

/-!
# The functor of homotopy categories of a map of Segal spaces in two versions

`HigherCat.hoCat X` is the homotopy category of an n-uple simplicial space, given by generators and
relations, and `HigherCat.HoPoint hZ` the category of points and path components of arrows of a
Segal space `Z`. A simplicial space `Z` is a simplicial space `ofSimplicial.obj Z` with one
direction. For a Segal space `Z` the two categories are isomorphic, and under this isomorphism the
functors `HigherCat.hoCat.map` and `HigherCat.HoPoint.map` of a map of Segal spaces agree.

## Main results

* `Published2.Links.HigherCat.toHoPoint`: the isomorphism of the two categories.
* `Published2.Links.HigherCat.toHoPoint_isEquivalence`: it is bijective on objects, full and
  faithful.
* `Published2.Links.HigherCat.hoCatMap_comp_toHoPoint`: it exchanges the two functors of a map.
-/

universe u

open CategoryTheory Simplicial Opposite
open _root_.HigherCat _root_.HigherCat.NUpleSimplicialSpace

noncomputable section

namespace Published2.Links.HigherCat

variable {Z Z' : SimplicialObject SSet.{u}}

/-- The functor from the homotopy category by generators and relations of a Segal space to the
category of its points and classes of arrows: it keeps the points, and it sends the class of an
arrow to its path component. -/
def toHoPoint (hZ : IsSegalSpace Z) : hoCat (ofSimplicial.obj Z) ⥤ HoPoint hZ :=
  hoCat.lift (fun x => ⟨(ofSimplicial.obj Z).objZero x⟩)
    (fun _ _ => Quot.lift (fun a => SSet.π₀.mk a) fun _ _ h => h)
    (fun x => congrArg SSet.π₀.mk ((ofSimplicial.obj Z).idHom_eq_idPoint x))
    (fun _ _ _ t => HoPoint.composite_eq hZ ⟨t, rfl, rfl, rfl⟩)

/-- The path component of an arrow, as the image of its class. -/
theorem toHoPoint_map_homMk (hZ : IsSegalSpace Z) {x y : (ofSimplicial.obj Z).Obj}
    (a : ((ofSimplicial.obj Z).homSpace x y).Obj) :
    (toHoPoint hZ).map (hoCat.homMk a) = SSet.π₀.mk a :=
  hoCat.lift_map_homMk _ _ _ _ a

/-- **The homotopy categories agree.** For every Segal space `Z` the functor `toHoPoint` is a
bijection on objects, full and faithful. -/
theorem toHoPoint_isEquivalence (hZ : IsSegalSpace Z) :
    (toHoPoint hZ).IsEquivalence ∧ Function.Bijective (toHoPoint hZ).obj := by
  have hb : Function.Bijective (toHoPoint hZ).obj := by
    refine ⟨fun p q h => ?_, fun p => ⟨hoCat.mk p.point, ?_⟩⟩
    · obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
      obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
      exact congrArg hoCat.mk ((ofSimplicial_objZero Z x).symm.trans
        ((congrArg HoPoint.point h).trans (ofSimplicial_objZero Z y)))
    · exact congrArg HoPoint.mk (ofSimplicial_objZero Z p.point)
  refine ⟨{ faithful := ⟨fun {p q} f g h => ?_⟩, full := ⟨fun {p q} f => ?_⟩,
            essSurj := ⟨fun p => ?_⟩ }, hb⟩
  · obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq (X := ofSimplicial.obj Z) hZ f
    obtain ⟨b, rfl⟩ := hoCat.exists_homMk_eq (X := ofSimplicial.obj Z) hZ g
    rw [toHoPoint_map_homMk, toHoPoint_map_homMk] at h
    exact hoCat.homMk_eq_of_isEquivalentObj h
  · obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective f
    exact ⟨hoCat.homMk a, toHoPoint_map_homMk hZ a⟩
  · obtain ⟨q, rfl⟩ := hb.2 p
    exact ⟨q, ⟨Iso.refl _⟩⟩

/-- **The functors of a map agree.** For every map `φ` of Segal spaces the isomorphisms `toHoPoint`
exchange the functor `HigherCat.hoCat.map` of `φ`, taken as a map of simplicial spaces with one
direction, and the functor `HigherCat.HoPoint.map φ`. -/
theorem hoCatMap_comp_toHoPoint (hZ : IsSegalSpace Z) (hZ' : IsSegalSpace Z') (φ : Z ⟶ Z') :
    hoCat.map (ofSimplicial.map φ) ⋙ toHoPoint hZ' = toHoPoint hZ ⋙ HoPoint.map φ := by
  refine HoPoint.functor_ext (fun p => ?_) fun {p q} f => ?_
  · obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    exact congrArg HoPoint.mk (objZero_objMap (ofSimplicial.map φ) x)
  · obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq (X := ofSimplicial.obj Z) hZ f
    have h₁ : HoPoint.arrow ((toHoPoint hZ').map
        ((hoCat.map (ofSimplicial.map φ)).map (hoCat.homMk a))) =
        FusionFieldTheory.Dualizable.zeroArrow (objMap (homSpaceMap (ofSimplicial.map φ) x y) a) :=
      congrArg HoPoint.arrow ((congrArg (toHoPoint hZ').map
        (hoCat.map_map_homMk (ofSimplicial.map φ) a)).trans (toHoPoint_map_homMk hZ' _))
    have h₂ : HoPoint.arrow ((toHoPoint hZ).map (hoCat.homMk a)) =
        FusionFieldTheory.Dualizable.zeroArrow a :=
      congrArg HoPoint.arrow (toHoPoint_map_homMk hZ a)
    exact h₁.trans ((FusionFieldTheory.Dualizable.zeroArrow_objMap (ofSimplicial.map φ) a).trans
      (congrArg (HoArrow.map φ) h₂.symm))

end Published2.Links.HigherCat

end

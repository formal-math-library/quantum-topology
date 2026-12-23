import Canon.HigherCat.ComponentCategory
import Canon.Lemmas.HigherCat.EdgeNaturality

/-!
# Images of paths in the homotopy category

The functor of a map of simplicial spaces sends the class of an arrow with a path from its source
and a path from its target to the class of the image arrow with the image paths, and so the class of
a path of objects to that of its image.

## Main results

* `HigherCat.hoCat.exists_map_spanClass_eq`: the image of the class of an arrow with paths.
* `HigherCat.hoCat.exists_map_pathClass_eq`: the image of the class of a path of objects.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

open NUpleSimplicialSpace

/-- A map of simplicial spaces carries the point of an arrow with paths to that of the image arrow
with the image paths, for any names of the images of the ends. -/
theorem mapSpace.pathPoint_comp_map {S T : SimplicialObject SSet.{u}} (φ : S ⟶ T)
    {x y : (S _⦋0⦌) _⦋0⦌} {x' y' : (T _⦋0⦌) _⦋0⦌} (hx : (φ.app (op ⦋0⦌)).app (op ⦋0⦌) x = x')
    (hy : (φ.app (op ⦋0⦌)).app (op ⦋0⦌) y = y') (a : (S _⦋1⦌) _⦋0⦌) (p q : Δ[1] ⟶ S _⦋0⦌)
    (hp₀ hp₁ hq₀ hq₁) : ∃ gp₀ gp₁ gq₀ gq₁, ∀ hf hg,
    mapSpace.pathPoint S (x := x) (y := y) a p q hp₀ hp₁ hq₀ hq₁ ≫
        hoPullback.map (f' := lift (T.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
            (T.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
          (g' := lift (SSet.const x') (SSet.const y'))
          (φ.app (op ⦋1⦌)) (𝟙 Δ[0]) (φ.app (op ⦋0⦌) ⊗ₘ φ.app (op ⦋0⦌)) hf hg =
      mapSpace.pathPoint T (x := x') (y := y') ((φ.app (op ⦋1⦌)).app (op ⦋0⦌) a)
        (p ≫ φ.app (op ⦋0⦌)) (q ≫ φ.app (op ⦋0⦌)) gp₀ gp₁ gq₀ gq₁ := by
  have image : ∀ {i : Fin 2} {r : Δ[1] ⟶ S _⦋0⦌} {z : (S _⦋0⦌) _⦋0⦌} {w : (T _⦋0⦌) _⦋0⦌},
      intervalVertex i ≫ r = SSet.const z → (φ.app (op ⦋0⦌)).app (op ⦋0⦌) z = w →
      intervalVertex i ≫ r ≫ φ.app (op ⦋0⦌) = SSet.const w := fun h h' => by
    rw [← Category.assoc, h, SSet.const_comp, h']
  refine ⟨image hp₀ (edgeSource_map φ a).symm, image hp₁ hx, image hq₀ (edgeTarget_map φ a).symm,
    image hq₁ hy, fun hf hg => ?_⟩
  refine (hoPullback.mk_map _ _ _ _ _ _ _ _ _ _).trans
    (hoPullback.mk_congr _ _ (SSet.const_comp _ _) (Category.comp_id _) ?_)
  rw [pathSpace.ofHom_map, lift_map]

/-- Source and target are natural. -/
theorem lift_map_const_naturality {S T : SimplicialObject SSet.{u}} (φ : S ⟶ T) :
    lift (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) ≫
        (φ.app (op ⦋0⦌) ⊗ₘ φ.app (op ⦋0⦌)) =
      φ.app (op ⦋1⦌) ≫ lift (T.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (T.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) := by
  ext : 1 <;> simp

variable {X Y : NUpleSimplicialSpace.{u} 1} (f : X ⟶ Y)

/-- The functor of a map sends the class of an arrow with paths to that of its image. -/
theorem hoCat.exists_map_spanClass_eq {x y : X.Obj} (a : (X.zeroSlice _⦋1⦌) _⦋0⦌)
    (p q : Δ[1] ⟶ X.zeroSlice _⦋0⦌) (hp₀ hp₁ hq₀ hq₁) : ∃ gp₀ gp₁ gq₀ gq₁,
    (hoCat.map f).map (hoCat.spanClass (x := x) (y := y) a p q hp₀ hp₁ hq₀ hq₁) =
      hoCat.spanClass (x := objMap f x) (y := objMap f y)
        (((zeroSliceHom f).app (op ⦋1⦌)).app (op ⦋0⦌) a) (p ≫ (zeroSliceHom f).app (op ⦋0⦌))
        (q ≫ (zeroSliceHom f).app (op ⦋0⦌)) gp₀ gp₁ gq₀ gq₁ := by
  have e := zeroSliceHom_objZero f
  obtain ⟨gp₀, gp₁, gq₀, gq₁, h⟩ :=
    mapSpace.pathPoint_comp_map (zeroSliceHom f) (e x) (e y) a p q hp₀ hp₁ hq₀ hq₁
  refine ⟨gp₀, gp₁, gq₀, gq₁, (hoCat.map_map_homMk f _).trans (congrArg hoCat.homMk
    ((SSet.yonedaEquiv_comp _ ((homSpaceMap f x y).app (op (zeroIndex 0)))).symm.trans
      (congrArg SSet.yonedaEquiv (h (lift_map_const_naturality _)
        (by rw [lift_map, SSet.const_comp, SSet.const_comp, e, e, Category.id_comp])))))⟩

/-- The class of an arrow with paths depends on the arrow and the paths alone. -/
theorem hoCat.spanClass_congr {x y : Y.Obj} {a a' : (Y.zeroSlice _⦋1⦌) _⦋0⦌}
    {p q p' q' : Δ[1] ⟶ Y.zeroSlice _⦋0⦌} (ha : a = a') (hp : p = p') (hq : q = q')
    (hp₀ hp₁ hq₀ hq₁ hp₀' hp₁' hq₀' hq₁') :
    hoCat.spanClass (x := x) (y := y) a p q hp₀ hp₁ hq₀ hq₁ =
      hoCat.spanClass a' p' q' hp₀' hp₁' hq₀' hq₁' := by
  subst ha hp hq
  rfl

/-- The functor of a map sends the class of a path of objects to that of its image. -/
theorem hoCat.exists_map_pathClass_eq {x y : X.Obj} (γ : Δ[1] ⟶ X.zeroSlice _⦋0⦌) (h₀ h₁) :
    ∃ g₀ g₁, (hoCat.map f).map (hoCat.pathClass (x := x) (y := y) γ h₀ h₁) =
      hoCat.pathClass (x := objMap f x) (y := objMap f y)
        (γ ≫ (zeroSliceHom f).app (op ⦋0⦌)) g₀ g₁ := by
  have e := zeroSliceHom_objZero f x
  obtain ⟨gp₀, gp₁, gq₀, gq₁, h⟩ := hoCat.exists_map_spanClass_eq f
    ((X.zeroSlice.σ 0).app (op ⦋0⦌) (X.objZero x)) (SSet.const (X.objZero x)) γ
    (by rw [SSet.comp_const, mapSpace.edgeSource_σ]) (SSet.comp_const _ _)
    (by rw [h₀, mapSpace.edgeTarget_σ]) h₁
  refine ⟨by rw [← Category.assoc, h₀, SSet.const_comp, e], gq₁, h.trans
    (hoCat.spanClass_congr ?_ (by rw [SSet.const_comp, e]) rfl _ _ _ _ _ _ _ _)⟩
  rw [← e]
  exact (congrArg (fun t => t.app (op ⦋0⦌) (X.objZero x))
    ((zeroSliceHom f).naturality (SimplexCategory.σ 0).op))

/-- Equal arrows between equal objects have classes that differ by the equalities. -/
theorem hoCat.homOfEdge_comp_eqToIso {W : NUpleSimplicialSpace.{u} 1} {x y x' y' : W.Obj}
    (hx : x = x') (hy : y = y') {e e' : (W.zeroSlice _⦋1⦌) _⦋0⦌} (he : e = e') (hs ht hs' ht') :
    hoCat.homOfEdge (x := x) (y := y) e hs ht ≫ (eqToIso (congrArg hoCat.mk hy)).hom =
      (eqToIso (congrArg hoCat.mk hx)).hom ≫ hoCat.homOfEdge (x := x') (y := y') e' hs' ht' := by
  subst hx hy he
  simp

/-- The class of a path depends on the path alone. -/
theorem hoCat.pathClass_congr {W : NUpleSimplicialSpace.{u} 1} {x y : W.Obj}
    {p p' : Δ[1] ⟶ W.zeroSlice _⦋0⦌} (hp : p = p') (h₀ h₁ h₀' h₁') :
    hoCat.pathClass (x := x) (y := y) p h₀ h₁ = hoCat.pathClass p' h₀' h₁' := by
  subst hp
  rfl

end HigherCat

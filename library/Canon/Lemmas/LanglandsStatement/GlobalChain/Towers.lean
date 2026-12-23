import Canon.LanglandsStatement.Hecke.Stack
import Canon.LanglandsStatement.SatakeFunctor.PuncturedDiscRing

/-!
# Iterated modifications of bundles on the curve

A tower has bundles `P 0, …, P m` on the curve over an algebra and, for each `i < m`, a modification
of `P i` to `P (i + 1)` at some of finitely many points, which is a point of the Hecke stack.

## Main definitions

* `LanglandsStatement.BundleTower`: the category of towers.
* `LanglandsStatement.BundleTower.stepFunctor`: the modifications as points of the Hecke stack.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace LanglandsStatement

variable {k : Type u} [CommRing k] (X G : Over (Spec (CommRingCat.of k))) [GrpObj G]
  [IsSeparated X.hom] {s m : ℕ} {ι : Fin m → Type u} [∀ i, Fintype (ι i)] (l : ∀ i, ι i → Fin s)

/-- Bundles on the curve, each of which is a modification of the one before at some of the
points. -/
structure BundleTower : Type (u + 1) where
  /-- The algebra. -/
  algebra : CommAlgCat.{u} k
  /-- The points of the curve. -/
  points : Fin s → (testScheme algebra ⟶ X)
  /-- The bundles. -/
  bundle : Fin (m + 1) → SchemeTorsor G (X ⊗ testScheme algebra)
  /-- The modifications, off the graphs of their points. -/
  modification (i : Fin m) :
    (bundle i.castSucc).pullback (graphsComplementι fun t => points (l i t)) ≅
      (bundle i.succ).pullback (graphsComplementι fun t => points (l i t))

namespace BundleTower

variable {X G l} {T T' T'' : BundleTower X G l}

/-- A modification of a tower, as a point of the Hecke stack. -/
abbrev step (T : BundleTower X G l) (i : Fin m) : HeckePoint (k := CommRingCat.of k) X G (ι i) :=
  ⟨T.algebra, fun t => T.points (l i t), T.bundle i.castSucc, T.bundle i.succ, T.modification i⟩

/-- A morphism of towers: maps of the bundles over a map of algebras that are morphisms of the
modifications. -/
structure Hom (T T' : BundleTower X G l) where
  /-- The map of algebras. -/
  map : T.algebra ⟶ T'.algebra
  points_eq (j : Fin s) : T'.points j = testHom map ≫ T.points j
  /-- The maps of bundles. -/
  bundle (i : Fin (m + 1)) : MapOver (X ◁ testHom map) (T'.bundle i) (T.bundle i)
  exists_step (i : Fin m) : ∃ f : HeckePoint.Hom (T.step i) (T'.step i), f.map = map ∧
    f.source.hom = (bundle i.castSucc).hom ∧ f.target.hom = (bundle i.succ).hom

theorem Hom.ext' {f g : Hom T T'} (h : f.map = g.map)
    (hb : ∀ i, (f.bundle i).hom = (g.bundle i).hom) : f = g := by
  obtain ⟨φ, hp, b, hs⟩ := f
  obtain ⟨φ', hp', b', hs'⟩ := g
  dsimp only at h
  subst h
  obtain rfl : b = b' := funext fun i => MapOver.ext (hb i)
  rfl

instance category : Category.{u} (BundleTower X G l) where
  Hom := Hom
  id T :=
    { map := 𝟙 T.algebra
      points_eq j := by simp [testHom]
      bundle i := MapOver.idMap (T.bundle i) (by simp [testHom])
      exists_step i := ⟨HeckePoint.Hom.id (T.step i), rfl, rfl, rfl⟩ }
  comp f g :=
    { map := f.map ≫ g.map
      points_eq j := by
        rw [g.points_eq, f.points_eq, PuncturedDiscData.testHom_comp, Category.assoc]
      bundle i := (g.bundle i).compOver (f.bundle i) (by
        rw [PuncturedDiscData.testHom_comp, MonoidalCategory.whiskerLeft_comp])
      exists_step i := by
        obtain ⟨p, hp, hp', hp''⟩ := f.exists_step i
        obtain ⟨q, hq, hq', hq''⟩ := g.exists_step i
        exact ⟨HeckePoint.Hom.comp p q, congrArg₂ (· ≫ ·) hp hq, congrArg₂ (· ≫ ·) hq' hp',
          congrArg₂ (· ≫ ·) hq'' hp''⟩ }
  id_comp _ := Hom.ext' (Category.id_comp _) fun _ => Category.comp_id _
  comp_id _ := Hom.ext' (Category.comp_id _) fun _ => Category.id_comp _
  assoc _ _ _ := Hom.ext' (Category.assoc _ _ _) fun _ => (Category.assoc _ _ _).symm

variable (X G l)

/-- The algebra under a tower. -/
def toAlgebra : BundleTower X G l ⥤ CommAlgCat.{u} k where
  obj T := T.algebra
  map f := Hom.map f

variable {X G l}

/-- The morphism of a modification. -/
def stepMap (f : T ⟶ T') (i : Fin m) : T.step i ⟶ T'.step i :=
  (Hom.exists_step f i).choose

theorem stepMap_map (f : T ⟶ T') (i : Fin m) : HeckePoint.Hom.map (stepMap f i) = Hom.map f :=
  (Hom.exists_step f i).choose_spec.1

theorem stepMap_source (f : T ⟶ T') (i : Fin m) :
    (HeckePoint.Hom.source (stepMap f i)).hom = (Hom.bundle f i.castSucc).hom :=
  (Hom.exists_step f i).choose_spec.2.1

theorem stepMap_target (f : T ⟶ T') (i : Fin m) :
    (HeckePoint.Hom.target (stepMap f i)).hom = (Hom.bundle f i.succ).hom :=
  (Hom.exists_step f i).choose_spec.2.2

variable (X G l)

/-- A modification of the towers. -/
def stepFunctor (i : Fin m) :
    BundleTower X G l ⥤ HeckePoint (k := CommRingCat.of k) X G (ι i) where
  obj T := T.step i
  map f := stepMap f i
  map_id _ := HeckePoint.Hom.ext (stepMap_map _ i) (stepMap_source _ i) (stepMap_target _ i)
  map_comp f g := HeckePoint.Hom.ext
    ((stepMap_map _ i).trans (congrArg₂ (· ≫ ·) (stepMap_map f i) (stepMap_map g i)).symm)
    ((stepMap_source _ i).trans (congrArg₂ (· ≫ ·) (stepMap_source g i) (stepMap_source f i)).symm)
    ((stepMap_target _ i).trans (congrArg₂ (· ≫ ·) (stepMap_target g i) (stepMap_target f i)).symm)

end BundleTower

end LanglandsStatement

end

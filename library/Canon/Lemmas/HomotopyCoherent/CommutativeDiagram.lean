/-
Commutative diagrams of pointed spaces as homotopy coherent diagrams, and their maps.
-/
import Canon.Lemmas.HomotopyCoherent.HocolimMap
import Mathlib.Topology.Category.TopCat.Basic

/-!
# Commutative diagrams as homotopy coherent diagrams

A commutative diagram of pointed spaces is a homotopy coherent diagram: the map of a sequence of
morphisms is the map of its composite, for all parameters. The strict maps between two homotopy
coherent diagrams of this kind are the natural transformations that preserve the base points.

## Main definitions

* `HomotopyCoherentDiagram.ofCommutative F pt hpt`: the commutative diagram `F` as a homotopy
  coherent diagram.

## Main results

* `HomotopyCoherentDiagram.exists_strictMap_iff`: a family of pointed maps is a strict map between
  two commutative diagrams if and only if it is natural.
* `HomotopyCoherentDiagram.exists_natTrans_iff`: the strict maps between two commutative diagrams
  come from the natural transformations that preserve the base points.
-/

universe v u w w'

open CategoryTheory

namespace HomotopyCoherentDiagram

variable {C : Type u} [Category.{v} C]

/-- A commutative diagram of pointed spaces, viewed as a homotopy coherent diagram: the map of a
sequence of morphisms is the map of its composite, for all values of the parameters. -/
def ofCommutative (F : C ⥤ TopCat.{w}) (pt : ∀ c, F.obj c)
    (hpt : ∀ {x y : C} (f : x ⟶ y), F.map f (pt x) = pt y) :
    HomotopyCoherentDiagram (fun c => F.obj c) pt where
  map p := ⟨fun q => F.map (composePath p) q.2, by fun_prop⟩
  map_base p _ := hpt (composePath p)
  map_nil x _ a := by
    change F.map (composePath Quiver.Path.nil) a = a
    simp
  map_zero p q _ a _ := by
    change F.map (composePath (p.comp q)) a = F.map (composePath q) (F.map (composePath p) a)
    simp [composePath_comp]
  map_one p f g q _ a _ := by
    change F.map (composePath ((p.cons f).comp (g.toPath.comp q))) a =
      F.map (composePath ((p.cons (f ≫ g)).comp q)) a
    simp [composePath_comp]
  map_id_first q _ a := by
    change F.map (composePath ((𝟙 _ : _ ⟶ _).toPath.comp q)) a = F.map (composePath q) a
    simp [composePath_comp]
  map_id_middle p q _ a _ _ := by
    change F.map (composePath (p.comp ((𝟙 _ : _ ⟶ _).toPath.comp q))) a =
      F.map (composePath (p.comp q)) a
    simp [composePath_comp]
  map_id_last p _ a := by
    change F.map (composePath (p.cons (𝟙 _))) a = F.map (composePath p) a
    simp

variable {F : C ⥤ TopCat.{w}} {pt : ∀ c, F.obj c}
  {hpt : ∀ {x y : C} (f : x ⟶ y), F.map f (pt x) = pt y}
  {G : C ⥤ TopCat.{w'}} {pt' : ∀ c, G.obj c}
  {hpt' : ∀ {x y : C} (f : x ⟶ y), G.map f (pt' x) = pt' y}

/-- A family of pointed maps is a strict map between two commutative diagrams if and only if it
commutes with the maps of the diagrams, that is if it is natural. -/
theorem exists_strictMap_iff (φ : ∀ c, C(F.obj c, G.obj c)) (hφ : ∀ c, φ c (pt c) = pt' c) :
    (∃ ψ : StrictMap (ofCommutative F pt hpt) (ofCommutative G pt' hpt'), ψ.toFun = φ) ↔
      ∀ {x y : C} (f : x ⟶ y) (a : F.obj x), G.map f (φ x a) = φ y (F.map f a) := by
  constructor
  · rintro ⟨ψ, rfl⟩ x y f a
    have h := ψ.map_map f.toPath (fun _ => 0) a
    change G.map (composePath f.toPath) _ = ψ.toFun y (F.map (composePath f.toPath) a) at h
    rwa [composePath_toPath] at h
  · exact fun h => ⟨⟨φ, hφ, fun p _ a => h (composePath p) a⟩, rfl⟩

/-- The strict maps between two commutative diagrams of pointed spaces are the natural
transformations that preserve the base points. -/
theorem exists_natTrans_iff {G : C ⥤ TopCat.{w}} {pt' : ∀ c, G.obj c}
    {hpt' : ∀ {x y : C} (f : x ⟶ y), G.map f (pt' x) = pt' y} (φ : ∀ c, C(F.obj c, G.obj c)) :
    (∃ ψ : StrictMap (ofCommutative F pt hpt) (ofCommutative G pt' hpt'), ψ.toFun = φ) ↔
      (∀ c, φ c (pt c) = pt' c) ∧ ∃ η : F ⟶ G, ∀ c, η.app c = TopCat.ofHom (φ c) := by
  constructor
  · intro h
    have hφ : ∀ c, φ c (pt c) = pt' c := by
      obtain ⟨ψ, rfl⟩ := h
      exact ψ.map_pt
    refine ⟨hφ, ⟨fun c => TopCat.ofHom (φ c), fun x y f => ?_⟩, fun _ => rfl⟩
    ext a
    exact ((exists_strictMap_iff φ hφ).1 h f a).symm
  · rintro ⟨hφ, η, hη⟩
    refine (exists_strictMap_iff φ hφ).2 fun {x y} f a => ?_
    have h := ConcreteCategory.congr_hom (η.naturality f) a
    rw [hη, hη] at h
    exact h.symm

end HomotopyCoherentDiagram

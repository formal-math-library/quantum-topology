import Canon.CategoryTheory.InfinityTwo.Basic
import Canon.InfinityCat.PrLAlgebra
import Canon.Lemmas.InfinityCat.CatTransfer.Uniqueness
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.InfinityTwo.HoVertex

/-!
# Objects up to equivalence along functors

The objects of an infinity-category up to equivalence are a set, and naturally equivalent functors
give one map of these sets.  An edge of the infinity-category of infinity-categories, or of the
operad of presentable ones, so gives a map of sets, and triangles compose.

## Main definitions and results

* `FurtherTheory.Cls X`: the objects of `X` up to equivalence.
* `FurtherTheory.opMap e`: the map of an edge of the operad of presentable infinity-categories,
  with `FurtherTheory.opMap_comp` and `FurtherTheory.opMap_id`.
-/

universe w u

open CategoryTheory SSet Simplicial Opposite InfinityCat

noncomputable section

namespace FurtherTheory

/-- Being equivalent objects is an equivalence relation. -/
theorem equivalence_vertexIso (X : SSet.{u}) : Equivalence (SSet.VertexIso X) :=
  ⟨fun _ => ⟨Iso.refl _⟩, fun ⟨i⟩ => ⟨i.symm⟩, fun ⟨i⟩ ⟨j⟩ => ⟨i ≪≫ j⟩⟩

/-- The objects of a simplicial set up to equivalence. -/
def Cls (X : SSet.{u}) : Type u := Quot (SSet.VertexIso X)

/-- The class of an object. -/
def cls {X : SSet.{u}} (x : X _⦋0⦌) : Cls X := Quot.mk _ x

/-- Two objects have one class exactly when they are equivalent. -/
theorem cls_eq_iff {X : SSet.{u}} {x y : X _⦋0⦌} : cls x = cls y ↔ SSet.VertexIso X x y :=
  ⟨fun h => (equivalence_vertexIso X).eqvGen_iff.1 (Quot.eqvGen_exact h), Quot.sound⟩

/-- Every class is that of an object. -/
theorem cls_surjective {X : SSet.{u}} : Function.Surjective (cls (X := X)) :=
  Quot.mk_surjective

/-- The map of classes of a map of simplicial sets. -/
def Cls.map {X Y : SSet.{u}} (f : X ⟶ Y) : Cls X → Cls Y :=
  Quot.lift (fun x => cls (f.app _ x)) fun _ _ h => cls_eq_iff.2 (SSet.nonempty_hoIso_map f h)

/-- The value at a class. -/
theorem Cls.map_cls {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) :
    Cls.map f (cls x) = cls (f.app _ x) := rfl

/-- The map of an identity. -/
theorem Cls.map_id (X : SSet.{u}) (a : Cls X) : Cls.map (𝟙 X) a = a := by
  obtain ⟨x, rfl⟩ := cls_surjective a
  rfl

/-- The map of a composite. -/
theorem Cls.map_comp {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (a : Cls X) :
    Cls.map (f ≫ g) a = Cls.map g (Cls.map f a) := by
  obtain ⟨x, rfl⟩ := cls_surjective a
  rfl

/-- Naturally equivalent functors have one map of classes. -/
theorem Cls.map_congr {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y] {f g : X ⟶ Y}
    (h : AreNaturallyEquivalent f g) : Cls.map f = Cls.map g :=
  funext fun a => by
    obtain ⟨x, rfl⟩ := cls_surjective a
    exact cls_eq_iff.2 (vertexIso_app_of_areNaturallyEquivalent h x)

/-- An equivalence gives a bijection of classes. -/
theorem Cls.bijective_map {X Y : SSet.{u}} {f : X ⟶ Y} (hf : IsEquivalence f) :
    Function.Bijective (Cls.map f) := by
  obtain ⟨hX, hY, g, h, h'⟩ := hf
  refine Function.bijective_iff_has_inverse.2 ⟨Cls.map g, fun a => ?_, fun b => ?_⟩
  · rw [← Cls.map_comp, ← Cls.map_congr h, Cls.map_id]
  · rw [← Cls.map_comp, Cls.map_congr h', Cls.map_id]

/-- Families of equivalent objects are equivalent in a product. -/
theorem vertexIso_piSSet {ι : Type} {X : ι → SSet.{u}} [∀ i, Quasicategory (X i)]
    [Quasicategory (piSSet X)] {x y : (piSSet X) _⦋0⦌}
    (h : ∀ i, SSet.VertexIso (X i) (x i) (y i)) : SSet.VertexIso (piSSet X) x y := by
  have hinv : ∀ i, ∃ f : Edge (x i) (y i), IsInvertibleEdge f := fun i => by
    obtain ⟨j⟩ := h i
    obtain ⟨f, hf⟩ := TwoCells.exists_homMk_eq j.hom
    exact ⟨f, (isInvertibleEdge_iff_edge f).2 ((isInvertibleEdge_iff_isIso_homMk f).2
      (by rw [hf]; exact ⟨j.inv, j.hom_inv_id, j.inv_hom_id⟩))⟩
  choose f hf using hinv
  choose g l hs ht using hf
  let mk : ∀ {a b : (piSSet X) _⦋0⦌}, (∀ i, Edge (a i) (b i)) → Edge a b := fun {a b} e =>
    Edge.mk (fun i => (e i).edge) (funext fun i => (e i).src_eq) (funext fun i => (e i).tgt_eq)
  have hid : ∀ a : (piSSet X) _⦋0⦌, mk (fun i => Edge.id (a i)) = Edge.id a :=
    fun a => Edge.ext rfl
  have hcs : ∀ {a b c : (piSSet X) _⦋0⦌} {p : ∀ i, Edge (a i) (b i)} {q : ∀ i, Edge (b i) (c i)}
      {r : ∀ i, Edge (a i) (c i)}, (∀ i, Edge.CompStruct (p i) (q i) (r i)) →
      Edge.CompStruct (mk p) (mk q) (mk r) := fun c =>
    Edge.CompStruct.mk (fun i => (c i).simplex) (funext fun i => (c i).d₂)
      (funext fun i => (c i).d₀) (funext fun i => (c i).d₁)
  have hF : IsInvertibleEdge (mk f) :=
    ⟨mk g, mk l, ⟨hid x ▸ hcs fun i => (hs i).some⟩, ⟨hid y ▸ hcs fun i => (ht i).some⟩⟩
  have := (SSet.isInvertibleEdge_iff_isIso_homMk (mk f)).1 ((isInvertibleEdge_iff_edge _).1 hF)
  exact ⟨@asIso _ _ _ _ _ this⟩

/-- A family of classes is that of one object of the product. -/
theorem bijective_cls_proj {ι : Type} {X : ι → SSet.{u}} [∀ i, Quasicategory (X i)]
    [Quasicategory (piSSet X)] :
    Function.Bijective fun (a : Cls (piSSet X)) (i : ι) => Cls.map (piSSetProj i) a := by
  refine ⟨fun a b hab => ?_, fun c => ?_⟩
  · obtain ⟨x, rfl⟩ := cls_surjective a
    obtain ⟨y, rfl⟩ := cls_surjective b
    exact cls_eq_iff.2 (vertexIso_piSSet fun i => cls_eq_iff.1 (congrFun hab i))
  · choose x hx using fun i => cls_surjective (c i)
    exact ⟨cls (X := piSSet X) x, funext hx⟩

/-! ### Edges -/

/-- The classes of the infinity-category at a vertex of the infinity-category of
infinity-categories. -/
abbrev CatCls (v : CatInfty.{u} _⦋0⦌) : Type u := Cls (CatInfty.obj v).obj

/-- The map of classes of an edge. -/
abbrev catMap {v v' : CatInfty.{u} _⦋0⦌} (e : Edge v v') : CatCls v → CatCls v' :=
  Cls.map (CatInfty.functor e).hom

/-- The product of the members of a vertex of the operad of presentable infinity-categories. -/
abbrev opValue : PrLTensor.{w, u} ⟶ CatInfty.{u} :=
  PrLTensor.inclusion ≫ CatInftyTimes.product

/-- The classes at a vertex of the operad. -/
abbrev OpCls (x : PrLTensor.{w, u} _⦋0⦌) : Type u := CatCls (opValue.app _ x)

/-- The map of classes of an edge of the operad. -/
abbrev opMap {x y : PrLTensor.{w, u} _⦋0⦌} (e : Edge x y) : OpCls x → OpCls y :=
  catMap (e.map opValue)

/-- The map of an edge with the simplex of a degeneracy. -/
theorem opMap_id {x : PrLTensor.{w, u} _⦋0⦌} (e : Edge x x) (he : e.edge = PrLTensor.{w, u}.σ 0 x)
    (a : OpCls x) : opMap e a = a := by
  have h : e.map opValue = Edge.id _ :=
    Edge.ext ((congrArg (opValue.app _) he).trans (σ_naturality_apply opValue.{w, u} 0 x))
  change Cls.map (CatInfty.functor (e.map opValue)).hom a = a
  rw [h, CatTransfer.functor_edgeId, Cls.map_id]

/-- Triangles compose. -/
theorem opMap_comp {x y z : PrLTensor.{w, u} _⦋0⦌} {a : Edge x y} {b : Edge y z} {c : Edge x z}
    (s : Edge.CompStruct a b c) (v : OpCls x) : opMap c v = opMap b (opMap a v) := by
  have : Quasicategory (CatInfty.obj (opValue.app _ x)).obj := (CatInfty.obj _).property
  have : Quasicategory (CatInfty.obj (opValue.app _ z)).obj := (CatInfty.obj _).property
  refine (congrFun (Cls.map_congr
    (CatTransfer.areNaturallyEquivalent_functor_compStruct (s.map opValue))) v).trans ?_
  exact Cls.map_comp _ _ v

/-- An invertible edge of infinity-categories gives a bijection. -/
theorem bijective_catMap {v v' : CatInfty.{u} _⦋0⦌} {e : Edge v v'} (he : IsInvertibleEdge e) :
    Function.Bijective (catMap e) :=
  Cls.bijective_map (CatTransfer.isEquivalence_functor he)

/-- Equal vertices have the same classes. -/
abbrev opCast {x y : PrLTensor.{w, u} _⦋0⦌} (h : x = y) : OpCls x ≃ OpCls y :=
  Equiv.cast (congrArg OpCls h)

/-- Edges with one simplex have one map, up to the equalities of their ends. -/
theorem opMap_cast {x y x' y' : PrLTensor.{w, u} _⦋0⦌} (e : Edge x y) (e' : Edge x' y')
    (h : e.edge = e'.edge) (hx : x = x') (hy : y = y') (a : OpCls x) :
    opMap e' (opCast hx a) = opCast hy (opMap e a) := by
  subst hx hy
  rw [show e' = e from Edge.ext h.symm]
  rfl

/-- The map of an edge with the simplex of a degeneracy and arbitrary ends. -/
theorem opMap_eq_cast {x y : PrLTensor.{w, u} _⦋0⦌} (e : Edge x y) (hxy : x = y)
    (he : e.edge = PrLTensor.{w, u}.σ 0 x) (a : OpCls x) : opMap e a = opCast hxy a := by
  subst hxy
  exact opMap_id e he a

/-- A functor between classes along equal ends. -/
theorem map_eqToHom {v v' : CatInfty.{u} _⦋0⦌} (h : v = v') (a : CatCls v) :
    Cls.map (eqToHom (congrArg (fun z => (CatInfty.obj z).obj) h)) a =
      cast (congrArg CatCls h) a := by
  subst h
  exact Cls.map_id _ a

end FurtherTheory

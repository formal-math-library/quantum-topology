/-
The cube as the only colour of the little cubes.
-/
import Canon.FactorizationHomology.SurfaceOperad
import Canon.Lemmas.InfinityCat.LittleCubesOperad
import Canon.Lemmas.InfinityCat.OperadicNerveCells
import Canon.Lemmas.FurtherNotions.CoherentEdges

/-!
# The cube as the only colour of the little cubes

The rectilinear embeddings of the open cube `(-1, 1)^n` in itself are the morphisms of a topological
category with one object.  Its finite families, with embeddings that have disjoint images in every
member, are the topological category of little cubes.

## Main definitions and results

* `FurtherNotions.SingleCube n`: the topological category with the cube as its only object.
* `FurtherNotions.SingleCube.toLittle`, `FurtherNotions.SingleCube.ofLittle`: the finite families of copies
  of the cube are the objects `⟨m⟩` of the category of little cubes, with the same spaces of
  morphisms.
* `FurtherNotions.SingleCube.comp_ofLittle_edge`: a morphism of little cubes keeps its components.

See more: Lurie, *Higher algebra*, 5.1.0.1 to 5.1.0.3.
-/

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace FurtherNotions

variable {n : ℕ}

/-- The open cube `(-1, 1)^n` as the only object of a topological category: a morphism is a
rectilinear embedding of the cube in itself. -/
def SingleCube (_n : ℕ) : Type 1 :=
  PUnit.{2}

namespace SingleCube

instance instCategory : Category.{0} (SingleCube n) where
  Hom _ _ := RectEmb n
  id _ := RectEmb.id n
  comp c c' := c'.comp c
  id_comp c := RectEmb.comp_id c
  comp_id c := RectEmb.id_comp c
  assoc c c' c'' := (RectEmb.comp_assoc c'' c' c).symm

instance instTopologicalSpaceHom (a b : SingleCube n) : TopologicalSpace (a ⟶ b) :=
  RectEmb.instTopologicalSpace

/-- Composition of rectilinear embeddings is continuous. -/
theorem continuous_comp (a b c : SingleCube n) :
    Continuous fun p : (a ⟶ b) × (b ⟶ c) => p.1 ≫ p.2 :=
  RectEmb.continuous_comp.comp continuous_swap

/-- The points of the cube, which a rectilinear embedding moves. -/
def points (n : ℕ) : SingleCube n ⥤ Type where
  obj _ := openCube n
  map c := ↾fun x => ⟨c.toFun x, c.toFun_mem x.2⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (RectEmb.toFun_id x.1)
  map_comp c c' := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (RectEmb.toFun_comp c' c x.1)

/-- The category of finite families of copies of the cube. -/
abbrev Families (n : ℕ) : Type 1 :=
  OperadicNerve.Fam (points n) (continuous_comp (n := n))

/-- The family of `m` copies of the cube. -/
abbrev copies (n m : ℕ) : Families n :=
  OperadicNerve.Fam.copies _ _ m PUnit.unit

/-- Two rectilinear embeddings have disjoint images in the cube exactly if they have disjoint
images in `ℝ^n`. -/
theorem disjoint_range_iff {a a' b : SingleCube n} (c : a ⟶ b) (c' : a' ⟶ b) :
    Disjoint (Set.range ((points n).map c)) (Set.range ((points n).map c')) ↔
      Disjoint (RectEmb.image c) (RectEmb.image c') := by
  have h : ∀ {e : SingleCube n} (f : e ⟶ b),
      Subtype.val '' Set.range ((points n).map f) = RectEmb.image f := fun f => by
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x.1, x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
  rw [← h c, ← h c']
  exact (Set.disjoint_image_iff Subtype.val_injective).symm

/-- Components make a morphism of families of copies of the cube exactly if they make a morphism
of little cubes. -/
theorem isHom_iff {X Y : Families n} (F : ∀ i : Fin X.1, OperadicNerve.Fam.Component X Y i) :
    OperadicNerve.Fam.IsHom F ↔ CubeFam.Slot.IsDisjoint (k := n) (n := Y.1) F :=
  ⟨fun h i i' j c c' hne hi hi' => (disjoint_range_iff c c').1 (h.2 i i' j c c' hne hi hi'),
    fun h => ⟨fun _ _ c _ _ _ hx =>
        Subtype.ext (RectEmb.toFun_injective c (congrArg Subtype.val hx)),
      fun i i' j c c' hne hi hi' => (disjoint_range_iff c c').2 (h i i' j c c' hne hi hi')⟩⟩

/-- The morphisms between two families of copies of the cube are the morphisms of little cubes,
as spaces. -/
def homIso (X Y : Families n) : TopCat.of (X ⟶ Y) ≅ TopCat.of (CubeFam.Hom n X.1 Y.1) :=
  TopCat.isoOfHomeo ((Homeomorph.refl _).subtype isHom_iff)

/-- The families of copies of the cube as objects `⟨m⟩` of the category of little cubes. -/
def toLittle (n : ℕ) : EnrichedFunctor SSet.{0} (Families n) (CubeFam n) where
  obj X := X.1
  map X Y := TopCat.toSSet.map (homIso X Y).hom
  map_id X := by
    refine (Category.assoc _ _ _).trans ?_
    rw [← Functor.map_comp]
    rfl
  map_comp X Y Z := by
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    rw [Functor.LaxMonoidal.μ_natural]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl

/-- The objects `⟨m⟩` of the category of little cubes as families of copies of the cube. -/
def ofLittle (n : ℕ) : EnrichedFunctor SSet.{0} (CubeFam n) (Families n) where
  obj m := copies n m
  map m l := TopCat.toSSet.map (homIso (copies n m) (copies n l)).inv
  map_id m := by
    refine (Category.assoc _ _ _).trans ?_
    rw [← Functor.map_comp]
    rfl
  map_comp m l p := by
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    rw [Functor.LaxMonoidal.μ_natural]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl

/-- The morphism of families of copies of the cube of a morphism of little cubes. -/
abbrev ofHom {m l : ℕ} (f : CubeFam.Hom n m l) : copies n m ⟶ copies n l :=
  (homIso (copies n m) (copies n l)).inv f

/-- The edge of a morphism of little cubes as an edge of the operadic nerve of the cube. -/
theorem comp_ofLittle_edge {m l : ℕ} (f : CubeFam.Hom n m l) :
    EnrichedFunctor.comp SSet (LittleCubesOperad.edge f) (ofLittle n) =
      OperadicNerve.edge (ofHom f) := by
  refine (comp_edge (ofLittle n) (X := (m : CubeFam n)) (Y := (l : CubeFam n)) f).trans ?_
  refine congrArg (fun g => (CoherentNerve.ofNerve (Families n)).app (op ⦋1⦌)
    (ComposableArrows.mk₁ g)) ?_
  refine (CoherentNerve.underlying_map (ofLittle n) (x := (m : CubeFam n))
    (y := (l : CubeFam n)) f).trans ?_
  refine (OperadicNerve.Fam.homEquiv'_symm_eq _).trans ?_
  exact congrArg (fun s => TopCat.toSSetObj₀Equiv (((ofLittle n).map m l).app (op ⦋0⦌) s))
    (CubeFam.homEquiv'_eq f)

end SingleCube

end FurtherNotions

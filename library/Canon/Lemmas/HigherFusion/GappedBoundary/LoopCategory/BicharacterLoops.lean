import Canon.Lemmas.CobordismProgram.HalfDualizable.ClassificationHoCat
import Canon.Lemmas.HigherCat.BicharacterBraiding
import Canon.Lemmas.HigherCat.ConstantPathsFibre
import Canon.Lemmas.HigherFusion.GappedBoundary.LoopCategory.LabelledLoops

/-!
# The double delooping of a bicharacter with one object and one arrow

The groupoids of configurations of a bicharacter `c`, cut down to the configurations that are
trivial at every single vertex, are trivial on shapes with an index `0`. Their classification
diagrams form a 3-uple simplicial space with exactly one object and one arrow, whose
endomorphisms of the identity of the object are read off the groupoid of one by one
configurations: its objects are the elements of the first group and the automorphisms of each are
the elements of the second. The cells of a grid are compared through the cocycle of a
configuration, so composition in the two directions differs by the bicharacter.

## Main definitions

* `HigherFusion.BicharacterLoops.Grid c a b`: the groupoid of configurations on `a` by `b` steps.
* `HigherFusion.BicharacterLoops.space c`: the 3-uple simplicial space.
* `HigherFusion.BicharacterLoops.toLabelled c b`: the one by one configurations as labelled
  objects.
* `HigherFusion.isoNerveHoInv C`: the homotopy category of a classification diagram read in `C`.
* `HigherFusion.isIso_hoPullbackFunctor_fst`: homotopy fibres over a point are the total space.
-/

universe u v

open CategoryTheory Limits Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open CobordismProgram.HalfDualizableTarget (classHoFunctor classHoFunctor_comp_map)

noncomputable section

namespace HigherFusion

/-! ### Homotopy fibres over a point -/

/-- Over a terminal simplicial set the homotopy fibre of a map is its source. -/
theorem isIso_hoPullback_fst {X Z : SSet.{u}} (hZ : IsTerminal Z) (f : X ⟶ Z) (z : Δ[0] ⟶ Z) :
    IsIso (hoPullback.fst f z) := by
  have hp : ∀ {K : SSet.{u}} (p q : K ⟶ pathSpace Z), p = q := fun p q =>
    MonoidalClosed.uncurry_injective (hZ.hom_ext _ _)
  refine ⟨hoPullback.mk (𝟙 X) (SSet.stdSimplex.isTerminalObj₀.from X) (f ≫ pathSpace.const Z)
    (hZ.hom_ext _ _) (hZ.hom_ext _ _), ?_, hoPullback.mk_fst _ _ _ _ _⟩
  refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (hp _ _)
  rw [Category.assoc, hoPullback.mk_fst, Category.comp_id, Category.id_comp]

/-- Over a levelwise terminal diagram the levelwise homotopy fibre of a map is its source. -/
theorem isIso_hoPullbackFunctor_fst {J : Type*} [Category J] {F H : J ⥤ SSet.{u}}
    (hH : ∀ j, IsTerminal (H.obj j)) (f : F ⟶ H)
    (g : (Functor.const J).obj (Δ[0] : SSet.{u}) ⟶ H) :
    IsIso (hoPullbackFunctor.fst f g) := by
  have : ∀ j, IsIso ((hoPullbackFunctor.fst f g).app j) := fun j =>
    isIso_hoPullback_fst (hH j) (f.app j) (g.app j)
  exact NatIso.isIso_of_isIso_app _

/-- A map of levelwise homotopy fibres commutes with the projections to the total spaces. -/
theorem hoPullbackFunctor_map_fst {J : Type*} [Category J] {F G H F' G' H' : J ⥤ SSet.{u}}
    {f : F ⟶ H} {g : G ⟶ H} {f' : F' ⟶ H'} {g' : G' ⟶ H'} (a : F ⟶ F') (b : G ⟶ G')
    (c : H ⟶ H') (h₁ : f ≫ c = a ≫ f') (h₂ : g ≫ c = b ≫ g') :
    hoPullbackFunctor.map a b c h₁ h₂ ≫ hoPullbackFunctor.fst f' g' =
      hoPullbackFunctor.fst f g ≫ a :=
  NatTrans.ext (funext fun _ => hoPullback.map_fst _ _ _
    (by rw [← NatTrans.comp_app, h₁, NatTrans.comp_app])
    (by rw [← NatTrans.comp_app, h₂, NatTrans.comp_app]))

/-- The projection from a space of arrows to the level at first index `1`. -/
def homSpaceFst {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1)) (x y : X.Obj) :
    X.homSpace x y ⟶ X.curry.obj (op ⦋1⦌) :=
  hoPullbackFunctor.fst _ _

/-- Over terminal levels at first index `0` the projection from a space of arrows is an
isomorphism. -/
theorem isIso_homSpaceFst {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1)) (x y : X.Obj)
    (h : ∀ j, IsTerminal ((X.curry.obj (op ⦋0⦌)).obj j)) : IsIso (homSpaceFst X x y) :=
  isIso_hoPullbackFunctor_fst (fun j => IsTerminal.ofUniqueHom
    (fun _ => CartesianMonoidalCategory.lift ((h j).from _) ((h j).from _))
    fun _ _ => CartesianMonoidalCategory.hom_ext _ _ ((h j).hom_ext _ _) ((h j).hom_ext _ _)) _ _

/-- A diagram with terminal levels is terminal. -/
def isTerminalOfLevels {J : Type*} [Category J] {F : J ⥤ SSet.{u}}
    (h : ∀ j, IsTerminal (F.obj j)) : IsTerminal F :=
  IsTerminal.ofUniqueHom
    (fun _ => { app := fun j => (h j).from _, naturality := fun _ _ _ => (h _).hom_ext _ _ })
    fun _ _ => NatTrans.ext (funext fun j => (h j).hom_ext _ _)

/-- A product of terminal objects is terminal. -/
def isTerminalPi {C : Type*} [Category C] {ι : Type*} (F : ι → C) [HasProduct F]
    (h : ∀ i, IsTerminal (F i)) : IsTerminal (∏ᶜ F) :=
  IsTerminal.ofUniqueHom (fun _ => Pi.lift fun i => (h i).from _)
    fun _ _ => Pi.hom_ext _ _ fun i => (h i).hom_ext _ _

/-- An isomorphism stays one at a first index. -/
theorem isIso_curryMap_app {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y) [IsIso f]
    (a : SimplexCategory) : IsIso ((curryMap f).app (op a)) :=
  ⟨(curryMap (inv f)).app (op a),
    by rw [← NatTrans.comp_app, ← curryMap_comp, IsIso.hom_inv_id]; rfl,
    by rw [← NatTrans.comp_app, ← curryMap_comp, IsIso.inv_hom_id]; rfl⟩

/-- An isomorphism induces an equivalence of homotopy categories. -/
theorem isEquivalence_hoCat_map_of_isIso {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 1)}
    (f : X ⟶ Y) [IsIso f] : (hoCat.map f).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (hoCat.map f) (hoCat.map (inv f))
    (eqToIso (by rw [← hoCat.map_comp, IsIso.hom_inv_id, hoCat.map_id]))
    (eqToIso (by rw [← hoCat.map_comp, IsIso.inv_hom_id, hoCat.map_id]))).isEquivalence_functor

/-! ### The homotopy category of a classification diagram, read in the category -/

section IsoNerveHoInv

variable (C : Type u) [Category.{u} C]

/-- The object under an object of the homotopy category of a classification diagram. -/
def isoNerveHoObj (p : hoCat (ofSimplicial.obj (isoNerve C))) : C :=
  isoNerveObj (C := C) p.as

theorem classHoFunctor_obj_isoNerveHoObj (p : hoCat (ofSimplicial.obj (isoNerve C))) :
    (classHoFunctor C).obj (isoNerveHoObj C p) = p :=
  congrArg (fun y => hoCat.mk (X := ofSimplicial.obj (isoNerve C)) y)
    (isoNervePoint_isoNerveObj (C := C) p.as)

/-- The functor reading the homotopy category of a classification diagram in the category: the
inverse of `classHoFunctor C`. -/
def isoNerveHoInv : hoCat (ofSimplicial.obj (isoNerve C)) ⥤ C where
  obj p := isoNerveHoObj C p
  map {p q} f := (classHoFunctor C).preimage
    (eqToHom (classHoFunctor_obj_isoNerveHoObj C p) ≫ f ≫
      eqToHom (classHoFunctor_obj_isoNerveHoObj C q).symm)
  map_id p := (classHoFunctor C).map_injective (by simp)
  map_comp f g := (classHoFunctor C).map_injective (by simp)

theorem isoNerveHoInv_comp_classHoFunctor : isoNerveHoInv C ⋙ classHoFunctor C = 𝟭 _ :=
  CategoryTheory.Functor.ext (classHoFunctor_obj_isoNerveHoObj C) fun p q f => by
    simp [isoNerveHoInv]

instance : (isoNerveHoInv C).IsEquivalence where
  faithful := ⟨fun {p q} f g h => by
    have := congrArg (classHoFunctor C).map h
    simpa [isoNerveHoInv, cancel_epi, cancel_mono] using this⟩
  full := ⟨fun {p q} f => ⟨eqToHom (classHoFunctor_obj_isoNerveHoObj C p).symm ≫
    (classHoFunctor C).map f ≫ eqToHom (classHoFunctor_obj_isoNerveHoObj C q),
    (classHoFunctor C).map_injective (by simp [isoNerveHoInv])⟩⟩
  essSurj := ⟨fun a => ⟨hoCat.mk (isoNervePoint a), ⟨Iso.refl _⟩⟩⟩

variable {C} {D : Type u} [Category.{u} D]

/-- Reading the homotopy categories in the categories turns the map induced by a functor into the
functor. -/
theorem hoCat_map_comp_isoNerveHoInv (F : C ⥤ D) :
    hoCat.map (ofSimplicial.map (isoNerveMap F)) ⋙ isoNerveHoInv D = isoNerveHoInv C ⋙ F := by
  have key : (hoCat.map (ofSimplicial.map (isoNerveMap F)) ⋙ isoNerveHoInv D) ⋙ classHoFunctor D =
      (isoNerveHoInv C ⋙ F) ⋙ classHoFunctor D := by
    rw [Functor.assoc, isoNerveHoInv_comp_classHoFunctor, Functor.comp_id, Functor.assoc,
      ← classHoFunctor_comp_map, ← Functor.assoc, isoNerveHoInv_comp_classHoFunctor,
      Functor.id_comp]
  have hobj : ∀ p, (hoCat.map (ofSimplicial.map (isoNerveMap F)) ⋙ isoNerveHoInv D).obj p =
      (isoNerveHoInv C ⋙ F).obj p := fun p => rfl
  refine CategoryTheory.Functor.ext hobj fun p q f => (classHoFunctor D).map_injective ?_
  have := Functor.congr_hom key f
  simpa [eqToHom_map] using this

end IsoNerveHoInv

namespace BicharacterLoops

open HigherCat.Bicharacter

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B] (c : A →+ A →+ B)

/-! ### Configurations trivial at every vertex -/

/-- The configurations whose values at every single vertex are trivial. -/
def isNormal (P Q : Type) : ObjectProperty (Config c P Q) :=
  fun s => ∀ p q i, (s.g p q).φ i i i = 0

/-- The groupoid of configurations on `a` by `b` steps that are trivial at every vertex. -/
abbrev Grid (a b : SimplexCategory) : Type u :=
  (isNormal c (Fin (a.len + 1)) (Fin (b.len + 1))).FullSubcategory

variable {c}

/-- Restriction of configurations along maps of simplices. -/
def gridRestrict {a a' b b' : SimplexCategory} (φ : a' ⟶ a) (ψ : b' ⟶ b) :
    Grid c a b ⥤ Grid c a' b' :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙
    Config.restrict φ.toOrderHom ψ.toOrderHom) fun s _ _ _ => s.property _ _ _

variable (c)

/-- The 3-uple simplicial space of the classification diagrams of the groupoids of
configurations. -/
def space : NUpleSimplicialSpace.{u} 3 where
  obj m := (isoNerve (Grid c (m.unop 0) (m.unop 1))).obj (op (m.unop 2))
  map {m m'} θ :=
    (isoNerveMap (gridRestrict (c := c) (θ.unop 0) (θ.unop 1))).app (op (m.unop 2)) ≫
      (isoNerve (Grid c (m'.unop 0) (m'.unop 1))).map (θ.unop 2).op
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The level of the space at two first indices is the classification diagram of the groupoid of
configurations. -/
def levelIso (a b : SimplexCategory) :
    ((space c).curry.obj (op a)).curry.obj (op b) ≅ ofSimplicial.obj (isoNerve (Grid c a b)) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl

/-- The level isomorphisms turn restriction into the map of classification diagrams. -/
theorem levelIso_naturality {a a' b b' : SimplexCategory} (φ : a' ⟶ a) (ψ : b' ⟶ b) :
    (curryMap ((space c).curry.map φ.op)).app (op b) ≫
        ((space c).curry.obj (op a')).curry.map ψ.op ≫ (levelIso c a' b').hom =
      (levelIso c a b).hom ≫ ofSimplicial.map (isoNerveMap (gridRestrict φ ψ)) :=
  rfl

variable {c}

/-- On a shape with an index `0` there is one configuration and one arrow. -/
theorem subsingleton_grid {a b : SimplexCategory} (h : a.len = 0 ∨ b.len = 0) :
    Subsingleton (Grid c a b) ∧ ∀ s t : Grid c a b, Subsingleton (s ⟶ t) := by
  have hs : Subsingleton (Fin (a.len + 1)) ∨ Subsingleton (Fin (b.len + 1)) := by
    rcases h with h | h
    · left; rw [h]; exact inferInstanceAs (Subsingleton (Fin 1))
    · right; rw [h]; exact inferInstanceAs (Subsingleton (Fin 1))
  refine ⟨⟨fun s t => ObjectProperty.FullSubcategory.ext (Config.ext
    (funext fun p => funext fun q => ?_))⟩, fun s t => ⟨fun f g => ?_⟩⟩
  · rcases hs with hP | hQ
    · rw [Subsingleton.elim q p, IsPairFun.apply_self s.obj.isPairFun,
        IsPairFun.apply_self t.obj.isPairFun]
    · refine Twisted.ext (funext fun i => funext fun j => ?_)
        (funext fun i => funext fun j => funext fun k => ?_)
      · rw [Subsingleton.elim j i, Twisted.x_self, Twisted.x_self]
      · rw [Subsingleton.elim j i, Subsingleton.elim k i, s.property, t.property]
  · apply ObjectProperty.hom_ext
    have := (Config.exists_unique_hom (c := c) hs s.obj t.obj).some
    exact Subsingleton.elim _ _

/-- The configuration that is trivial everywhere. -/
def trivialGrid (a b : SimplexCategory) : Grid c a b :=
  ⟨⟨fun _ _ => 1, fun _ _ _ => mul_one 1, fun _ _ _ => rfl⟩, fun _ _ _ => rfl⟩

variable (c)

/-- The levels of the space with first index `0` or second index `0` are points. -/
def isTerminalLevel (m : (Fin 3 → SimplexCategory)ᵒᵖ)
    (h : (m.unop 0).len = 0 ∨ (m.unop 1).len = 0) : IsTerminal ((space c).obj m) :=
  have hG := subsingleton_grid (c := c) h
  IsTerminal.ofUniqueHom
    (fun _ => SSet.const ((ComposableArrows.mk₀ (Core.mk
      ((Functor.const (Fin ((m.unop 2).len + 1))).obj (trivialGrid (c := c) _ _))) :) :
        ((space c).obj m) _⦋0⦌))
    fun K f => by
      have := hG.1
      have := hG.2
      ext j x
      exact CategoryTheory.Functor.ext
        (fun i => congrArg Core.mk (CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _)
          fun _ _ _ => Subsingleton.elim _ _))
        fun _ _ _ => Core.hom_ext (NatTrans.ext (funext fun _ => Subsingleton.elim _ _))

/-- The object of the space. -/
def point : (space c).Obj :=
  ((ComposableArrows.mk₀ (Core.mk ((Functor.const (Fin 1)).obj (trivialGrid (c := c) ⦋0⦌ ⦋0⦌))) :) :
    ((space c).obj (op (zeroIndex 3))) _⦋0⦌)

/-- The arrows of the object. -/
abbrev loops : NUpleSimplicialSpace.{u} 2 :=
  homSpace (space c) (point c) (point c)

/-- The identity of the object, as an object of its space of arrows. -/
abbrev loop : (loops c).Obj :=
  idHom (space c) (point c)

/-- The levels of the diagram at a first index `0` are points. -/
def isTerminalFirst (j : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsTerminal (((space c).curry.obj (op ⦋0⦌)).obj j) :=
  isTerminalLevel c (op ((consFunctor 2).obj (⦋0⦌, j.unop))) (Or.inl rfl)

/-- The map from the arrows of the object to the cells with first index `1`. -/
def arrowFst : loops c ⟶ (space c).curry.obj (op ⦋1⦌) :=
  homSpaceFst (space c) (point c) (point c)

theorem isIso_arrowFst : IsIso (arrowFst c) :=
  isIso_homSpaceFst (space c) (point c) (point c) (isTerminalFirst c)

/-- The chains of `b` cells in one column, read in the configurations. -/
def rowFst (b : SimplexCategory) : (loops c).curry.obj (op b) ⟶
    ofSimplicial.obj (isoNerve (Grid c ⦋1⦌ b)) :=
  (curryMap (arrowFst c)).app (op b) ≫ (levelIso c ⦋1⦌ b).hom

theorem isIso_rowFst (b : SimplexCategory) : IsIso (rowFst c b) := by
  have := isIso_arrowFst c
  have := isIso_curryMap_app (arrowFst c) b
  exact IsIso.comp_isIso

/-- Restriction along a column. -/
theorem map_comp_rowFst {b b' : SimplexCategory} (ψ : b' ⟶ b) :
    (loops c).curry.map ψ.op ≫ rowFst c b' =
      rowFst c b ≫ ofSimplicial.map (isoNerveMap (gridRestrict (𝟙 ⦋1⦌) ψ)) := by
  have h := (curryMap (arrowFst c)).naturality ψ.op
  rw [rowFst, ← Category.assoc, h, rowFst, Category.assoc, Category.assoc,
    ← levelIso_naturality c (𝟙 ⦋1⦌) ψ]
  simp only [op_id, CategoryTheory.Functor.map_id, curryMap_id, NatTrans.id_app, Category.id_comp]

/-- The levels with second index `0` of the space of arrows of the object are points. -/
def isTerminalColumn (j : (Fin 1 → SimplexCategory)ᵒᵖ) :
    IsTerminal (((loops c).curry.obj (op ⦋0⦌)).obj j) :=
  IsTerminal.ofIso (isTerminalLevel c (op ![⦋1⦌, ⦋0⦌, j.unop 0]) (Or.inr rfl))
    (@asIso _ _ _ _ ((rowFst c ⦋0⦌).app j)
      (have := isIso_rowFst c ⦋0⦌; inferInstance)).symm

/-- The classification diagrams of the configurations with second index `0` are points. -/
def isTerminalGridLevel (a : SimplexCategory) (j : (Fin 1 → SimplexCategory)ᵒᵖ) :
    IsTerminal ((ofSimplicial.obj (isoNerve (Grid c a ⦋0⦌))).obj j) :=
  isTerminalLevel c (op ![a, ⦋0⦌, j.unop 0]) (Or.inr rfl)

/-- The endomorphisms of the identity of the object, read in the configurations. -/
def cellFst : homSpace (loops c) (loop c) (loop c) ⟶
    ofSimplicial.obj (isoNerve (Grid c ⦋1⦌ ⦋1⦌)) :=
  homSpaceFst (loops c) (loop c) (loop c) ≫ rowFst c ⦋1⦌

theorem isIso_cellFst : IsIso (cellFst c) :=
  @IsIso.comp_isIso _ _ _ _ _ _ _
    (isIso_homSpaceFst (loops c) (loop c) (loop c) (isTerminalColumn c))
    (isIso_rowFst c ⦋1⦌)

/-! ### One by one configurations -/

variable {c}

/-- The element of `A` of a configuration at the first cell. -/
abbrev degree (s : Grid c ⦋1⦌ ⦋1⦌) : A := (s.obj.g 0 1).x 0 1

theorem degree_eq {s t : Grid c ⦋1⦌ ⦋1⦌} (f : s ⟶ t) : degree s = degree t := by
  have h := congrArg (fun z => Twisted.x z 0 1) (f.hom.2.2 0 1)
  simpa [degree] using h.symm

variable (c) in
/-- One by one configurations as objects of the braided category of a bicharacter `b`: the
element is the value at the cell, and so is the element of an arrow. -/
def toLabelled (b : A →+ A →+ B) : Grid c ⦋1⦌ ⦋1⦌ ⥤ Labelled b where
  obj s := ⟨degree s⟩
  map f := (⟨f.hom.1 0 1 0 1, degree_eq f⟩ : {_k : B // _})
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The coboundary condition of an arrow at two steps of the first index and three vertices. -/
theorem cocycle_hom {a b : SimplexCategory} {s t : Grid c a b} (f : s ⟶ t)
    (p q : Fin (a.len + 1)) (i j k : Fin (b.len + 1)) :
    (t.obj.g p q).φ i j k = (s.obj.g p q).φ i j k +
      (f.hom.1 p q i j + f.hom.1 p q j k - f.hom.1 p q i k) := by
  have h := congrArg (fun z => Twisted.φ z i j k) (f.hom.2.2 p q)
  simpa using h

/-- The first component of a configuration is fixed by arrows. -/
theorem x_hom {a b : SimplexCategory} {s t : Grid c a b} (f : s ⟶ t)
    (p q : Fin (a.len + 1)) (i j : Fin (b.len + 1)) :
    (t.obj.g p q).x i j = (s.obj.g p q).x i j := by
  have h := congrArg (fun z => Twisted.x z i j) (f.hom.2.2 p q)
  simpa using h

/-- An arrow is trivial at every vertex. -/
theorem hom_vertex {a b : SimplexCategory} {s t : Grid c a b} (f : s ⟶ t)
    (p q : Fin (a.len + 1)) (i : Fin (b.len + 1)) : f.hom.1 p q i i = 0 := by
  have h := cocycle_hom f p q i i i
  rw [s.property, t.property] at h
  simpa using h.symm

/-- A normal cocycle vanishes on triples with a repeated first vertex. -/
theorem cocycle_left {a b : SimplexCategory} (s : Grid c a b) (p q : Fin (a.len + 1))
    (i j : Fin (b.len + 1)) : (s.obj.g p q).φ i i j = 0 := by
  have h := (s.obj.g p q).cocycle i i i j
  rw [s.property, zero_add] at h
  simpa using h

/-- A normal cocycle vanishes on triples with a repeated last vertex. -/
theorem cocycle_right {a b : SimplexCategory} (s : Grid c a b) (p q : Fin (a.len + 1))
    (i j : Fin (b.len + 1)) : (s.obj.g p q).φ i j j = 0 := by
  have h := (s.obj.g p q).cocycle i j j j
  rw [s.property, zero_add] at h
  simpa using h

instance (b : A →+ A →+ B) : (toLabelled c b).IsEquivalence where
  faithful := ⟨fun {s t} f g h => by
    apply ObjectProperty.hom_ext
    refine Subtype.ext (IsAddPairFun.ext_of_root f.hom.2.1 g.hom.2.1 (0 : Fin 2) fun p => ?_)
    have h' : f.hom.1 0 1 0 1 = g.hom.1 0 1 0 1 := congrArg Labelled.label h
    have hf := cocycle_hom f 0 1 0 1 0
    have hg := cocycle_hom g 0 1 0 1 0
    rw [hom_vertex f] at hf
    rw [hom_vertex g, hf, h'] at hg
    funext i j
    fin_cases p
    · show f.hom.1 0 0 i j = g.hom.1 0 0 i j
      rw [f.hom.2.1.apply_self, g.hom.2.1.apply_self]
    · fin_cases i <;> fin_cases j
      · exact (hom_vertex f 0 1 0).trans (hom_vertex g 0 1 0).symm
      · exact h'
      · exact (by simpa using hg : f.hom.1 0 1 1 0 = g.hom.1 0 1 1 0)
      · exact (hom_vertex f 0 1 1).trans (hom_vertex g 0 1 1).symm⟩
  full := ⟨fun {s t} ⟨k, hk⟩ => by
    let H : Fin 2 → Fin 2 → Fin 2 → B := fun p => if p = 0 then 0 else
      ![![0, k], ![(t.obj.g 0 1).φ 0 1 0 - (s.obj.g 0 1).φ 0 1 0 - k, 0]]
    have e : ∀ p, t.obj.g 0 p = s.obj.g 0 p * Twisted.coboundary (H p) := by
      intro p
      fin_cases p
      · show t.obj.g 0 0 = s.obj.g 0 0 * Twisted.coboundary (0 : _)
        rw [IsPairFun.apply_self t.obj.isPairFun, IsPairFun.apply_self s.obj.isPairFun,
          Twisted.coboundary_zero, one_mul]
      · have hk' : (s.obj.g 0 1).x 0 1 = (t.obj.g 0 1).x 0 1 := hk
        have hx : (t.obj.g 0 1).x = (s.obj.g 0 1).x :=
          (t.obj.g 0 1).x_add.ext_of_root (s.obj.g 0 1).x_add (0 : Fin 2) fun j => by
            fin_cases j
            · exact (Twisted.x_self _ _).trans (Twisted.x_self _ _).symm
            · exact hk'.symm
        refine Twisted.ext (hx.trans (add_zero _).symm) 
          (funext fun i => funext fun j => funext fun l => ?_)
        have hs := (s.obj.g 0 1).cocycle 0 1 0 1
        have ht := (t.obj.g 0 1).cocycle 0 1 0 1
        rw [cocycle_left s, cocycle_right s] at hs
        rw [cocycle_left t, cocycle_right t] at ht
        fin_cases i <;> fin_cases j <;> fin_cases l <;>
          simp [H, cocycle_left, cocycle_right, Twisted.x_self] at hs ht ⊢ <;>
          (try simp only [← hs, ← ht]) <;> abel
    refine ⟨ObjectProperty.homMk (Config.homOfRoot (0 : Fin 2) H e), Subtype.ext ?_⟩
    show (-H 0 + H 1) 0 1 = k
    simp [H]⟩
  essSurj := ⟨fun X => ⟨⟨Config.ofPotential ![1, Twisted.ofPotential ![0, X.deg]] fun p i => by
    fin_cases p <;> simp, Config.φ_self _⟩,
    ⟨Labelled.isoMk 0 (by show -(0 : A) + _ = X.deg; simp)⟩⟩⟩

/-- The endomorphisms of the identity of the object, read in the braided category of a
bicharacter `b`: the element of a cell is the value of its configuration. -/
def realizeLoops (b : A →+ A →+ B) :
    hoCat (homSpace (loops c) (loop c)
      (loop c)) ⥤ Labelled b :=
  hoCat.map (cellFst c) ⋙ isoNerveHoInv (Grid c ⦋1⦌ ⦋1⦌) ⋙ toLabelled c b

theorem isEquivalence_realizeLoops (b : A →+ A →+ B) : (realizeLoops b (c := c)).IsEquivalence := by
  have := isIso_cellFst c
  have := isEquivalence_hoCat_map_of_isIso (cellFst c)
  unfold realizeLoops
  infer_instance

end BicharacterLoops

end HigherFusion

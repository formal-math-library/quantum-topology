import Canon.Lemmas.CategoryTheory.DoubleBraiding
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.GridGaps

/-!
# Morphisms of grids to grids with the double braiding

A braided functor changes the values of a diagram of grids.  For the identity functor with the
double braiding the values on the unit squares stay, and only the products of the grid change.  So
the identity on the unit squares is a morphism to the diagram with the double braiding.  On larger
rectangles it is the double braiding of their parts.

## Main definition

* `HigherFusion.gridDiagram.toDouble z`: this morphism.

## Main results

* `HigherFusion.gridDiagram.exists_hom_value`: morphisms from their values on all rectangles.
* `HigherFusion.gridDiagram.exists_hom_twist`: a twist is another morphism to the same diagram.
* `HigherFusion.gridDiagram.exists_hom_doubleBraiding_map`: braided functors keep the double
  braiding.
-/

universe v u

open CategoryTheory MonoidalCategory Simplicial Opposite

noncomputable section

namespace HigherFusion

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]

/-- Split monomorphisms on the unit squares are those of a split monomorphism of grids. -/
theorem Grid.exists_splitMono {a b : SimplexCategory} {X Y : Grid E a b}
    (i : ∀ r s, (gap r s).obj X ⟶ (gap r s).obj Y) [∀ r s, IsSplitMono (i r s)] :
    ∃ g : X ⟶ Y, IsSplitMono g := by
  obtain ⟨g, hg⟩ := exists_hom_gap i
  obtain ⟨p, hp⟩ := exists_hom_gap fun r s => retraction (i r s)
  exact ⟨g, IsSplitMono.mk' ⟨p, hom_ext_gap fun r s => ((gap r s).map_comp g p).trans
    ((congrArg₂ (fun u v => u ≫ v) (hg r s) (hp r s)).trans
      ((IsSplitMono.id (i r s)).trans ((gap r s).map_id X).symm))⟩⟩

namespace gridDiagram

variable {k : (Fin 3 → SimplexCategory)ᵒᵖ} {x y : ((gridDiagram E).obj k : Cat)}

/-- Isomorphisms on all rectangles that commute with the units and products of both directions and
with the steps are the values of a morphism. -/
theorem exists_hom_value
    (a : ∀ t {i j : Fin ((k.unop 0).len + 1)} (h : i ≤ j) {i' j' : Fin ((k.unop 1).len + 1)}
      (h' : i' ≤ j'), (value t h h').obj x ≅ (value t h h').obj y)
    (row_unit : ∀ t i {i' j' : Fin ((k.unop 1).len + 1)} (h' : i' ≤ j'),
      (((Grid.row h').obj (x.of.obj t)).unit i).hom ≫ (a t (le_refl i) h').hom =
        (((Grid.row h').obj (y.of.obj t)).unit i).hom)
    (row_mul : ∀ t {i j l : Fin ((k.unop 0).len + 1)} (h : i ≤ j) (g : j ≤ l)
      {i' j' : Fin ((k.unop 1).len + 1)} (h' : i' ≤ j'),
      (((Grid.row h').obj (x.of.obj t)).mul h g).hom ≫ (a t (h.trans g) h').hom =
        ((a t h h').hom ⊗ₘ (a t g h').hom) ≫ (((Grid.row h').obj (y.of.obj t)).mul h g).hom)
    (stack_unit : ∀ t {i j : Fin ((k.unop 0).len + 1)} (h : i ≤ j) i',
      (Grid.stackUnit (x.of.obj t) i' h).hom ≫ (a t h (le_refl i')).hom =
        (Grid.stackUnit (y.of.obj t) i' h).hom)
    (stack_mul : ∀ t {i j : Fin ((k.unop 0).len + 1)} (h : i ≤ j)
      {i' j' l' : Fin ((k.unop 1).len + 1)} (h' : i' ≤ j') (g' : j' ≤ l'),
      (Grid.stack (x.of.obj t) h' g' h).hom ≫ (a t h (h'.trans g')).hom =
        ((a t h h').hom ⊗ₘ (a t h g').hom) ≫ (Grid.stack (y.of.obj t) h' g' h).hom)
    (steps : ∀ {t t'} (l : t ⟶ t') {i j : Fin ((k.unop 0).len + 1)} (h : i ≤ j)
      {i' j' : Fin ((k.unop 1).len + 1)} (h' : i' ≤ j'),
      (Grid.value h h').map (x.of.map l) ≫ (a t' h h').hom =
        (a t h h').hom ≫ (Grid.value h h').map (y.of.map l)) :
    ∃ f : x ⟶ y, ∀ t {i j : Fin ((k.unop 0).len + 1)} (h : i ≤ j)
      {i' j' : Fin ((k.unop 1).len + 1)} (h' : i' ≤ j'), (value t h h').map f = (a t h h').hom := by
  let := rowMonoidal E (k.unop 0)
  let r : ∀ t {i' j' : Fin ((k.unop 1).len + 1)} (h' : i' ≤ j'),
      (Grid.row h').obj (x.of.obj t) ≅ (Grid.row h').obj (y.of.obj t) := fun t {_ _} h' =>
    Chain.isoMk (fun h => a t h h') (fun i => row_unit t i h') fun h g => row_mul t h g h'
  let g : ∀ t, x.of.obj t ≅ y.of.obj t := fun t =>
    Chain.isoMk (fun h' => r t h') (fun i' => Chain.hom_ext fun h => stack_unit t h i')
      fun h' g' => Chain.hom_ext fun h => stack_mul t h h' g'
  exact ⟨⟨NatIso.ofComponents g fun l => Chain.hom_ext fun h' => Chain.hom_ext fun h =>
    steps l h h'⟩, fun t _ _ h _ _ h' => rfl⟩

/-- Exactly one morphism to the diagram with the double braiding is the identity on the unit
squares. -/
theorem existsUnique_toDouble (z : ((gridDiagram E).obj k : Cat)) :
    ∃! f : z ⟶ ((gridDiagramMap (TensorCat.doubleBraiding E)).app k).toFunctor.obj z,
      ∀ r s t, (gap r s t).map f = 𝟙 ((gap r s t).obj z) :=
  existsUnique_hom_gap (x := z)
    (y := ((gridDiagramMap (TensorCat.doubleBraiding E)).app k).toFunctor.obj z)
    (fun r s t => Iso.refl ((gap r s t).obj z))
    fun _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm

/-- The morphism to the diagram with the double braiding that is the identity on unit squares. -/
def toDouble (z : ((gridDiagram E).obj k : Cat)) :
    z ⟶ ((gridDiagramMap (TensorCat.doubleBraiding E)).app k).toFunctor.obj z :=
  (existsUnique_toDouble z).exists.choose

/-- Its values on the unit squares. -/
theorem map_gap_toDouble (z : ((gridDiagram E).obj k : Cat)) (r : Fin (k.unop 0).len)
    (s : Fin (k.unop 1).len) (t : Fin ((k.unop 2).len + 1)) :
    (gap r s t).map (toDouble z) = 𝟙 ((gap r s t).obj z) :=
  (existsUnique_toDouble z).exists.choose_spec r s t

/-- It is natural. -/
theorem toDouble_naturality (f : x ⟶ y) :
    f ≫ toDouble y = toDouble x ≫
      ((gridDiagramMap (TensorCat.doubleBraiding E)).app k).toFunctor.map f :=
  hom_ext_gap fun r s t => by
    rw [Functor.map_comp, Functor.map_comp, map_gap_toDouble, map_gap_toDouble]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- It is the identity on every rectangle that is a unit square. -/
theorem map_value_toDouble (x : ((gridDiagram E).obj k : Cat)) (r : Fin (k.unop 0).len)
    (s : Fin (k.unop 1).len) (t : Fin ((k.unop 2).len + 1)) {i j : Fin ((k.unop 0).len + 1)}
    (h : i ≤ j) (hi : i = r.castSucc) (hj : j = r.succ) {i' j' : Fin ((k.unop 1).len + 1)}
    (h' : i' ≤ j') (hi' : i' = s.castSucc) (hj' : j' = s.succ) :
    (value t h h').map (toDouble x) = 𝟙 ((value t h h').obj x) := by
  subst hi hj hi' hj'
  exact map_gap_toDouble x r s t

/-- Operators that carry unit squares to unit squares keep it. -/
theorem map_toDouble {k' : (Fin 3 → SimplexCategory)ᵒᵖ} (f : k ⟶ k')
    (h0 : ∀ r : Fin (k'.unop 0).len, ∃ r' : Fin (k.unop 0).len,
      (f.unop 0).toOrderHom r.castSucc = r'.castSucc ∧ (f.unop 0).toOrderHom r.succ = r'.succ)
    (h1 : ∀ s : Fin (k'.unop 1).len, ∃ s' : Fin (k.unop 1).len,
      (f.unop 1).toOrderHom s.castSucc = s'.castSucc ∧ (f.unop 1).toOrderHom s.succ = s'.succ)
    (x : ((gridDiagram E).obj k : Cat)) :
    ((gridDiagram E).map f).toFunctor.map (toDouble x) =
      toDouble (((gridDiagram E).map f).toFunctor.obj x) :=
  hom_ext_gap fun r s t => by
    obtain ⟨r', hr, hr'⟩ := h0 r
    obtain ⟨s', hs, hs'⟩ := h1 s
    refine Eq.trans ?_ (map_gap_toDouble _ r s t).symm
    exact map_value_toDouble x r' s' _
      ((f.unop 0).toOrderHom.monotone (Fin.castSucc_le_succ r)) hr hr'
      ((f.unop 1).toOrderHom.monotone (Fin.castSucc_le_succ s)) hs hs'

/-- A twist is a morphism from every diagram of grids to the one with the double braiding. -/
theorem exists_hom_twist {θ : 𝟭 E ≅ 𝟭 E} (hθ : TensorCat.IsTwist θ)
    (z : ((gridDiagram E).obj k : Cat)) :
    ∃ f : z ⟶ ((gridDiagramMap (TensorCat.doubleBraiding E)).app k).toFunctor.obj z,
      ∀ t {i j : Fin ((k.unop 0).len + 1)} (h : i ≤ j) {i' j' : Fin ((k.unop 1).len + 1)}
        (h' : i' ≤ j'), (value t h h').map f = θ.hom.app ((value t h h').obj z) := by
  have hm := (TensorCat.isMonoidal_doubleBraiding_iff θ).2 hθ
  have unit : ∀ {R : E} (m : 𝟙_ E ⟶ R), m ≫ θ.hom.app R =
      Functor.LaxMonoidal.ε (TensorCat.doubleBraiding E) ≫ m := fun m =>
    (θ.hom.naturality m).trans (congrArg (· ≫ m) ((Category.id_comp _).symm.trans hm.unit))
  have mul : ∀ {A B R : E} (m : A ⊗ B ⟶ R), m ≫ θ.hom.app R = (θ.hom.app A ⊗ₘ θ.hom.app B) ≫
      Functor.LaxMonoidal.μ (TensorCat.doubleBraiding E) A B ≫ m := fun {A B R} m =>
    (θ.hom.naturality m).trans ((congrArg (· ≫ m) ((Category.id_comp _).symm.trans
      (hm.tensor A B))).trans (Category.assoc _ _ _))
  exact exists_hom_value (y := ((gridDiagramMap (TensorCat.doubleBraiding E)).app k).toFunctor.obj
    z) (fun t _ _ h _ _ h' => θ.app ((value t h h').obj z)) (fun _ _ _ _ _ => unit _)
      (fun _ _ _ _ _ _ _ _ _ => mul _) (fun _ _ _ _ _ => unit _)
        (fun _ _ _ _ _ _ _ _ _ => mul _) fun _ _ _ _ _ _ _ => θ.hom.naturality _

/-- Morphisms with the values of a natural isomorphism on all rectangles commute with the morphisms
between restrictions. -/
theorem comp_eq_map_comp (θ : 𝟭 E ≅ 𝟭 E) {k' : (Fin 3 → SimplexCategory)ᵒᵖ} (f : k ⟶ k')
    {x : ((gridDiagram E).obj k : Cat)} {y : ((gridDiagram E).obj k' : Cat)}
    {m : x ⟶ ((gridDiagramMap (TensorCat.doubleBraiding E)).app k).toFunctor.obj x}
    {m' : y ⟶ ((gridDiagramMap (TensorCat.doubleBraiding E)).app k').toFunctor.obj y}
    (hm : ∀ t {i j : Fin ((k.unop 0).len + 1)} (h : i ≤ j) {i' j' : Fin ((k.unop 1).len + 1)}
      (h' : i' ≤ j'), (value t h h').map m = θ.hom.app ((value t h h').obj x))
    (hm' : ∀ t {i j : Fin ((k'.unop 0).len + 1)} (h : i ≤ j) {i' j' : Fin ((k'.unop 1).len + 1)}
      (h' : i' ≤ j'), (value t h h').map m' = θ.hom.app ((value t h h').obj y))
    (g : ((gridDiagram E).map f).toFunctor.obj x ⟶ y) :
    g ≫ m' = ((gridDiagram E).map f).toFunctor.map m ≫
      ((gridDiagramMap (TensorCat.doubleBraiding E)).app k').toFunctor.map g :=
  hom_ext_gap fun r s t => by
    refine ((gap r s t).map_comp g m').trans (Eq.trans ?_ ((gap r s t).map_comp _ _).symm)
    rw [hm']
    refine (θ.hom.naturality ((gap r s t).map g)).trans ?_
    exact congrArg (fun u => u ≫ (gap r s t).map g) (hm ((f.unop 2).toOrderHom t)
      ((f.unop 0).toOrderHom.monotone (Fin.castSucc_le_succ r))
        ((f.unop 1).toOrderHom.monotone (Fin.castSucc_le_succ s))).symm

/-- A braided functor keeps the double braiding on diagrams of grids. -/
theorem exists_hom_doubleBraiding_map {E' : Type u} [Category.{v} E'] [MonoidalCategory E']
    [BraidedCategory E'] (F : E ⥤ E') [F.Braided] (z : ((gridDiagram E).obj k : Cat)) :
    ∃ f : ((gridDiagramMap F).app k).toFunctor.obj
          (((gridDiagramMap (TensorCat.doubleBraiding E)).app k).toFunctor.obj z) ⟶
        ((gridDiagramMap (TensorCat.doubleBraiding E')).app k).toFunctor.obj
          (((gridDiagramMap F).app k).toFunctor.obj z),
      ∀ t {i j : Fin ((k.unop 0).len + 1)} (h : i ≤ j) {i' j' : Fin ((k.unop 1).len + 1)}
        (h' : i' ≤ j'), (value t h h').map f = 𝟙 (F.obj ((value t h h').obj z)) := by
  have unit : ∀ {R : E} (m : 𝟙_ E ⟶ R), (Functor.LaxMonoidal.ε F ≫
      F.map (Functor.LaxMonoidal.ε (TensorCat.doubleBraiding E) ≫ m)) ≫ 𝟙 (F.obj R) =
        Functor.LaxMonoidal.ε (TensorCat.doubleBraiding E') ≫ Functor.LaxMonoidal.ε F ≫ F.map m :=
    fun {R} m => by
      refine Eq.trans ?_ (Category.id_comp _).symm
      change (_ ≫ F.map (𝟙 (𝟙_ E) ≫ m)) ≫ 𝟙 _ = _
      simp
      rfl
  have mul : ∀ {A B R : E} (m : A ⊗ B ⟶ R), (Functor.LaxMonoidal.μ F A B ≫
      F.map (Functor.LaxMonoidal.μ (TensorCat.doubleBraiding E) A B ≫ m)) ≫ 𝟙 (F.obj R) =
        (𝟙 (F.obj A) ⊗ₘ 𝟙 (F.obj B)) ≫ Functor.LaxMonoidal.μ (TensorCat.doubleBraiding E')
          (F.obj A) (F.obj B) ≫ Functor.LaxMonoidal.μ F A B ≫ F.map m := fun {A B R} m => by
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)
    change (_ ≫ F.map (((β_ A B).hom ≫ (β_ B A).hom) ≫ m)) ≫ 𝟙 _ = _
    simp
    rfl
  exact exists_hom_value (x := ((gridDiagramMap F).app k).toFunctor.obj
      (((gridDiagramMap (TensorCat.doubleBraiding E)).app k).toFunctor.obj z))
    (y := ((gridDiagramMap (TensorCat.doubleBraiding E')).app k).toFunctor.obj
      (((gridDiagramMap F).app k).toFunctor.obj z))
    (fun t _ _ h _ _ h' => Iso.refl (F.obj ((value t h h').obj z))) (fun _ _ _ _ _ => unit _)
      (fun _ _ _ _ _ _ _ _ _ => mul _) (fun _ _ _ _ _ => unit _)
        (fun _ _ _ _ _ _ _ _ _ => mul _) fun _ _ _ _ _ _ _ =>
          (Category.comp_id _).trans (Category.id_comp _).symm

/-- The comparisons of the double braidings commute with the morphisms between restrictions. -/
theorem map_comp_eq_map_comp {E' : Type u} [Category.{v} E'] [MonoidalCategory E']
    [BraidedCategory E'] (F : E ⥤ E') [F.Braided] {k' : (Fin 3 → SimplexCategory)ᵒᵖ} (f : k ⟶ k')
    {x : ((gridDiagram E).obj k : Cat)} {y : ((gridDiagram E).obj k' : Cat)}
    {m : ((gridDiagramMap F).app k).toFunctor.obj
          (((gridDiagramMap (TensorCat.doubleBraiding E)).app k).toFunctor.obj x) ⟶
        ((gridDiagramMap (TensorCat.doubleBraiding E')).app k).toFunctor.obj
          (((gridDiagramMap F).app k).toFunctor.obj x)}
    {m' : ((gridDiagramMap F).app k').toFunctor.obj
          (((gridDiagramMap (TensorCat.doubleBraiding E)).app k').toFunctor.obj y) ⟶
        ((gridDiagramMap (TensorCat.doubleBraiding E')).app k').toFunctor.obj
          (((gridDiagramMap F).app k').toFunctor.obj y)}
    (hm : ∀ t {i j : Fin ((k.unop 0).len + 1)} (h : i ≤ j) {i' j' : Fin ((k.unop 1).len + 1)}
      (h' : i' ≤ j'), (value t h h').map m = 𝟙 (F.obj ((value t h h').obj x)))
    (hm' : ∀ t {i j : Fin ((k'.unop 0).len + 1)} (h : i ≤ j) {i' j' : Fin ((k'.unop 1).len + 1)}
      (h' : i' ≤ j'), (value t h h').map m' = 𝟙 (F.obj ((value t h h').obj y)))
    (g : ((gridDiagram E).map f).toFunctor.obj x ⟶ y) :
    ((gridDiagramMap F).app k').toFunctor.map
        (((gridDiagramMap (TensorCat.doubleBraiding E)).app k').toFunctor.map g) ≫ m' =
      ((gridDiagram E').map f).toFunctor.map m ≫
        ((gridDiagramMap (TensorCat.doubleBraiding E')).app k').toFunctor.map
          (((gridDiagramMap F).app k').toFunctor.map g) :=
  hom_ext_gap fun r s t => by
    refine ((gap r s t).map_comp _ m').trans (Eq.trans ?_ ((gap r s t).map_comp _ _).symm)
    rw [hm']
    refine (Category.comp_id (F.map ((gap r s t).map g))).trans
      ((Category.id_comp (F.map ((gap r s t).map g))).symm.trans ?_)
    exact congrArg (fun u => u ≫ F.map ((gap r s t).map g)) (hm ((f.unop 2).toOrderHom t)
      ((f.unop 0).toOrderHom.monotone (Fin.castSucc_le_succ r))
        ((f.unop 1).toOrderHom.monotone (Fin.castSucc_le_succ s))).symm

end gridDiagram

end HigherFusion

end

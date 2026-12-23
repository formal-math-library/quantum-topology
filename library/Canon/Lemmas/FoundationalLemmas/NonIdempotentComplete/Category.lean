import Canon.InfinityCat.CoherentNerve
import Canon.Lemmas.FoundationalLemmas.NonIdempotentComplete.Cochains
import Canon.Lemmas.InfinityCat.CoherentStrictPushout

/-!
# The simplicial category of even differential modules over two elements

An `n`-simplex of maps `X → Y` is a cocycle on `Fin (n + 1)` with values in linear maps, so a
vertex is a chain map and an edge a chain homotopy between its ends.  Composition is the product
of cochains.

## Main definitions

* `FoundationalLemmas.DifferentialModules.mapping`: the mapping objects.
* the instances of a category and of a simplicial category on `EvenModule`.
* `FoundationalLemmas.DifferentialModules.ofChainMap`, `linearMap`: chain maps as morphisms.
-/

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite SSet

noncomputable section

namespace FoundationalLemmas.DifferentialModules

attribute [local instance] EvenModule.addCommGroup EvenModule.module
  EvenModule.finiteDimensional

variable {W X Y Z : EvenModule}

/-- The simplices of the mapping object in dimension `n`: the cocycles on its vertices. -/
@[ext]
structure Cycle (X Y : EvenModule) (n : SimplexCategory) where
  /-- The cochain. -/
  val : Cochain (Fin (n.len + 1)) X Y
  /-- It vanishes on the empty set. -/
  val_empty : val ∅ = 0
  /-- Its differential vanishes. -/
  total_val : ∀ S, total val S = 0

namespace Cycle

/-- A cycle restricted along a map of simplices. -/
def restrict {n m : SimplexCategory} (θ : m ⟶ n) (a : Cycle X Y n) : Cycle X Y m where
  val := pull θ.toOrderHom a.val
  val_empty := pull_empty _ a.val_empty
  total_val S := by
    rw [total_pull]
    simp [pull, a.total_val]

/-- The product of two cycles. -/
def comp {n : SimplexCategory} (a : Cycle X Y n) (b : Cycle Y Z n) : Cycle X Z n where
  val := cut b.val a.val
  val_empty := cut_empty _ _
  total_val S := by
    rw [total_cut _ _ b.val_empty a.val_empty, funext b.total_val, funext a.total_val]
    simp [cut]

/-- A chain map as a cycle in every dimension. -/
def ofMap (f : X.carrier →ₗ[ZMod 2] Y.carrier) (hf : Y.d ∘ₗ f = f ∘ₗ X.d)
    (n : SimplexCategory) : Cycle X Y n where
  val := atPoints f
  val_empty := by simp [atPoints]
  total_val := total_atPoints hf

/-- The identity of a module as a cycle. -/
def one (X : EvenModule) (n : SimplexCategory) : Cycle X X n := ofMap LinearMap.id rfl n

/-- The identity is neutral. -/
theorem one_comp {n : SimplexCategory} (a : Cycle X Y n) : (one X n).comp a = a :=
  Cycle.ext ((cut_atPoints a.val LinearMap.id a.val_empty).trans (funext fun _ => rfl))

/-- The identity is neutral. -/
theorem comp_one {n : SimplexCategory} (a : Cycle X Y n) : a.comp (one Y n) = a :=
  Cycle.ext ((atPoints_cut LinearMap.id a.val a.val_empty).trans (funext fun _ => rfl))

/-- The product is associative. -/
theorem assoc {n : SimplexCategory} (a : Cycle W X n) (b : Cycle X Y n) (c : Cycle Y Z n) :
    (a.comp b).comp c = a.comp (b.comp c) :=
  Cycle.ext (cut_assoc c.val b.val a.val).symm

end Cycle

/-- The mapping object between two even differential modules. -/
def mapping (X Y : EvenModule) : SSet.{0} where
  obj d := Cycle X Y d.unop
  map θ := ↾Cycle.restrict θ.unop
  map_id d := by
    refine ConcreteCategory.hom_ext _ _ fun a => Cycle.ext ?_
    exact pull_id a.val
  map_comp θ φ := by
    refine ConcreteCategory.hom_ext _ _ fun a => Cycle.ext ?_
    exact (pull_pull φ.unop.toOrderHom θ.unop.toOrderHom a.val).symm

/-- Differential modules are enriched in simplicial sets. -/
instance : EnrichedCategory SSet.{0} EvenModule where
  Hom := mapping
  id X :=
    { app := fun d => ↾fun _ => Cycle.one X d.unop
      naturality := fun d d' θ => by
        refine ConcreteCategory.hom_ext _ _ fun x => Cycle.ext ?_
        exact (pull_atPoints _ _).symm }
  comp X Y Z :=
    { app := fun d => ↾fun p => Cycle.comp p.1 p.2
      naturality := fun d d' θ => by
        refine ConcreteCategory.hom_ext _ _ fun p => Cycle.ext ?_
        exact (pull_cut θ.unop.toOrderHom.monotone p.2.val p.1.val).symm }
  id_comp X Y := by
    ext d p : 4
    exact Cycle.one_comp p
  comp_id X Y := by
    ext d p : 4
    exact Cycle.comp_one p
  assoc W X Y Z := by
    ext d p : 4
    exact Cycle.assoc p.1 p.2.1 p.2.2

/-- The category of differential modules. -/
instance : Category.{0} EvenModule where
  Hom X Y := Cycle X Y ⦋0⦌
  id X := Cycle.one X _
  comp p q := Cycle.comp p q
  id_comp := Cycle.one_comp
  comp_id := Cycle.comp_one
  assoc := Cycle.assoc

/-- The simplicial category of differential modules. -/
instance : SimplicialCategory EvenModule where
  toEnrichedCategory := inferInstance
  homEquiv {X Y} := (SSet.unitHomEquiv (mapping X Y)).symm
  homEquiv_id _ := (SSet.unitHomEquiv _).symm_apply_eq.2 rfl
  homEquiv_comp f g := (SSet.unitHomEquiv _).symm_apply_eq.2
    (congrArg₂ (fun a b => Cycle.comp a b)
      ((SSet.unitHomEquiv (mapping _ _)).apply_symm_apply f).symm
      ((SSet.unitHomEquiv (mapping _ _)).apply_symm_apply g).symm)

/-- The linear map of a morphism. -/
def linearMap (f : X ⟶ Y) : X.carrier →ₗ[ZMod 2] Y.carrier := f.val {0}

/-- A chain map as a morphism. -/
def ofChainMap (f : X.carrier →ₗ[ZMod 2] Y.carrier) (hf : Y.d ∘ₗ f = f ∘ₗ X.d) : X ⟶ Y :=
  Cycle.ofMap f hf _

/-- The linear map of a chain map. -/
@[simp]
theorem linearMap_ofChainMap (f : X.carrier →ₗ[ZMod 2] Y.carrier) (hf) :
    linearMap (ofChainMap f hf) = f := by
  simp [linearMap, ofChainMap, Cycle.ofMap, atPoints]

/-- The cochain of a morphism is its linear map on the point. -/
theorem val_eq_atPoints (f : X ⟶ Y) : f.val = atPoints (linearMap f) := by
  funext S
  have h : S = ∅ ∨ S = {0} := by
    revert S
    decide
  rcases h with rfl | rfl
  · exact f.val_empty.trans (if_neg (by simp)).symm
  · exact (if_pos (Finset.card_singleton _)).symm

/-- Morphisms with one linear map are equal. -/
theorem hom_ext {f g : X ⟶ Y} (h : linearMap f = linearMap g) : f = g :=
  Cycle.ext (by rw [val_eq_atPoints f, val_eq_atPoints g, h])

/-- The linear map of a morphism commutes with the differentials. -/
theorem d_comp_linearMap (f : X ⟶ Y) : Y.d ∘ₗ linearMap f = linearMap f ∘ₗ X.d := by
  have h := f.total_val {0}
  simp only [total, Finset.sum_singleton, Finset.erase_singleton, f.val_empty, add_zero] at h
  exact (eq_neg_of_add_eq_zero_left h).trans
    (neg_eq_of_add_eq_zero_left (ZModModule.add_self _))

/-- The linear map of a composite. -/
@[simp]
theorem linearMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    linearMap (f ≫ g) = linearMap g ∘ₗ linearMap f := by
  change cut g.val f.val {0} = _
  simp [cut, linearMap, Finset.filter_singleton]

/-- The linear map of an identity. -/
@[simp]
theorem linearMap_id (X : EvenModule) : linearMap (𝟙 X) = LinearMap.id :=
  linearMap_ofChainMap LinearMap.id rfl

/-- A morphism read as a vertex of the mapping object. -/
theorem homEquiv'_eq (f : X ⟶ Y) : homEquiv' X Y f = f :=
  (SSet.unitHomEquiv (mapping X Y)).apply_symm_apply f

/-- The constant simplex at a morphism is the linear map on the points. -/
theorem val_constSimplex (f : X ⟶ Y) (d : SimplexCategoryᵒᵖ) :
    Cycle.val (CoherentNerve.constSimplex f d) = atPoints (linearMap f) := by
  have h : CoherentNerve.constSimplex f d =
      Cycle.restrict (SimplexCategory.const d.unop ⦋0⦌ 0) f := by
    unfold CoherentNerve.constSimplex
    rw [homEquiv'_eq]
    rfl
  rw [h]
  exact (congrArg (pull _) (val_eq_atPoints f)).trans (pull_atPoints _ _)

/-- Composition with a morphism on the left. -/
theorem val_sComp_constSimplex_left (f : X ⟶ Y) {d : SimplexCategoryᵒᵖ}
    (a : (sHom Y Z).obj d) :
    Cycle.val (CoherentNerve.sComp (CoherentNerve.constSimplex f d) a) =
      fun S => Cycle.val a S ∘ₗ linearMap f := by
  refine Eq.trans ?_ (cut_atPoints a.val (linearMap f) a.val_empty)
  exact congrArg (cut a.val) (val_constSimplex f d)

end FoundationalLemmas.DifferentialModules

end

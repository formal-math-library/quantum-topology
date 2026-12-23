/-
The simplicial coloured operad of a topological category of embeddings.
-/
import Canon.AlgebraicTopology.Operad.Colored.Tensor
import Canon.FactorizationHomology.SurfaceOperad

/-!
# The operad of morphisms with disjoint images

Let `C` be a topological category with underlying sets and maps `U`.  The families of morphisms of
`C` with a common target, injective underlying maps and pairwise disjoint images form spaces.  The
singular simplices of these spaces are the operations of a simplicial coloured operad, whose colours
are the objects of `C`.

## Main definitions

* `Published2.OperadicNerve.Embeddings U X Y`: the space of families of morphisms from the members
  of `X` to `Y`.
* `Published2.OperadicNerve.operad U hC`: the simplicial coloured operad.
-/

universe u

open CategoryTheory

noncomputable section

namespace Published2.OperadicNerve

variable {C : Type (u + 1)} [Category.{u} C]

/-- The morphisms `f i` from the members of a family to one target have injective underlying maps
and pairwise disjoint images. -/
def IsDisjoint (U : C ⥤ Type u) {I : Type} {X : I → C} {Y : C} (f : ∀ i, X i ⟶ Y) : Prop :=
  (∀ i, Function.Injective (U.map (f i))) ∧
    Pairwise fun i i' => Disjoint (Set.range (U.map (f i))) (Set.range (U.map (f i')))

/-- The families of morphisms from the members of `X` to `Y` with injective underlying maps and
pairwise disjoint images. -/
def Embeddings (U : C ⥤ Type u) {I : Type} (X : I → C) (Y : C) : Type u :=
  {f : ∀ i, X i ⟶ Y // IsDisjoint U f}

/-- The composites of families of morphisms with disjoint images have disjoint images. -/
theorem IsDisjoint.comp {U : C ⥤ Type u} {J : Type} {I : J → Type} {X : ∀ j, I j → C} {Y : J → C}
    {Z : C} {f : ∀ j i, X j i ⟶ Y j} (hf : ∀ j, IsDisjoint U (f j)) {g : ∀ j, Y j ⟶ Z}
    (hg : IsDisjoint U g) : IsDisjoint U fun q : Σ j, I j => f q.1 q.2 ≫ g q.1 := by
  refine ⟨fun q x y h => ?_, ?_⟩
  · rw [U.map_comp_apply, U.map_comp_apply] at h
    exact (hf q.1).1 q.2 (hg.1 q.1 h)
  · rintro ⟨j, i⟩ ⟨j', i'⟩ h
    change Disjoint (Set.range (U.map (f j i ≫ g j))) (Set.range (U.map (f j' i' ≫ g j')))
    rw [InfinityCat.OperadicNerve.Fam.range_map_comp, InfinityCat.OperadicNerve.Fam.range_map_comp]
    by_cases hj : j = j'
    · subst hj
      exact Set.disjoint_image_of_injective (hg.1 j)
        ((hf j).2 fun hi => h (Sigma.ext rfl (heq_of_eq hi)))
    · exact (hg.2 hj).mono (Set.image_subset_range _ _) (Set.image_subset_range _ _)

namespace Embeddings

variable {U : C ⥤ Type u}

/-- The family with one member, the identity. -/
def id (U : C ⥤ Type u) (X : C) : Embeddings U (fun _ : PUnit => X) X :=
  ⟨fun _ => 𝟙 X, fun _ x y h => by simpa using h, fun i j h => (h (Subsingleton.elim i j)).elim⟩

variable [∀ X Y : C, TopologicalSpace (X ⟶ Y)]

/-- The families of morphisms form a subspace of the product of the spaces of morphisms. -/
instance instTopologicalSpace {I : Type} (X : I → C) (Y : C) :
    TopologicalSpace (Embeddings U X Y) :=
  instTopologicalSpaceSubtype

/-- The members of a family of morphisms depend continuously on it. -/
theorem continuous_member {I : Type} {X : I → C} {Y : C} (i : I) :
    Continuous fun f : Embeddings U X Y => f.1 i :=
  (continuous_apply i).comp continuous_subtype_val

/-- The renaming of the members of a family along a bijection. -/
def relabel {I I' : Type} {X : I' → C} {Y : C} (e : I ≃ I') :
    C(Embeddings U X Y, Embeddings U (X ∘ e) Y) where
  toFun f := ⟨fun i => f.1 (e i), fun i => f.2.1 (e i), fun _ _ h => f.2.2 (e.injective.ne h)⟩
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun i => continuous_member (e i)) _

/-- The composites of a family of morphisms with families of morphisms into their sources. -/
def comp (hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2) {J : Type}
    {I : J → Type} {X : ∀ j, I j → C} {Y : J → C} {Z : C} :
    C((∀ j, Embeddings U (X j) (Y j)) × Embeddings U Y Z,
      Embeddings U (fun q : Σ j, I j => X q.1 q.2) Z) where
  toFun p := ⟨fun q => (p.1 q.1).1 q.2 ≫ p.2.1 q.1, .comp (fun j => (p.1 j).2) p.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun q => ?_) _
    exact (hC (X q.1 q.2) (Y q.1) Z).comp (((continuous_member q.2).comp
      ((continuous_apply q.1).comp continuous_fst)).prodMk
        ((continuous_member q.1).comp continuous_snd))

end Embeddings

variable [∀ X Y : C, TopologicalSpace (X ⟶ Y)]

/-- The simplicial coloured operad of a topological category `C` with underlying sets and maps `U`:
the colours are the objects of `C`, and the operations are the singular simplices of the spaces of
families of morphisms with injective underlying maps and pairwise disjoint images. -/
def operad (U : C ⥤ Type u)
    (hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2) :
    SimplicialColoredOperad.{u + 1, u} where
  Color := C
  Mul I _ X Y := TopCat.toSSet.obj (TopCat.of (Embeddings U X Y))
  level n :=
    { relabel e x := (TopCat.toSSetObjEquiv _ n).symm
        ((Embeddings.relabel e).comp (TopCat.toSSetObjEquiv _ n x))
      id X := (TopCat.toSSetObjEquiv _ n).symm (ContinuousMap.const _ (Embeddings.id U X))
      comp φ ω := (TopCat.toSSetObjEquiv _ n).symm ((Embeddings.comp hC).comp
        ⟨fun s => (fun j => TopCat.toSSetObjEquiv _ n (φ j) s, TopCat.toSSetObjEquiv _ n ω s),
          (continuous_pi fun j => (TopCat.toSSetObjEquiv _ n (φ j)).continuous).prodMk
            (TopCat.toSSetObjEquiv _ n ω).continuous⟩)
      relabel_refl _ := rfl
      relabel_trans e f φ := congrArg _ (ContinuousMap.ext fun s => by
        simp only [ContinuousMap.comp_apply, Equiv.apply_symm_apply]
        rfl)
      id_comp ω := congrArg _ (ContinuousMap.ext fun s => Subtype.ext (funext fun q => by
        simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, Equiv.apply_symm_apply,
          ContinuousMap.const_apply]
        exact Category.id_comp _))
      comp_id φ := congrArg _ (ContinuousMap.ext fun s => Subtype.ext (funext fun q => by
        simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, Equiv.apply_symm_apply,
          ContinuousMap.const_apply]
        exact Category.comp_id _))
      comp_assoc φ χ ω := congrArg _ (ContinuousMap.ext fun s => Subtype.ext (funext fun q => by
        simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, Equiv.apply_symm_apply]
        exact Category.assoc _ _ _))
      comp_relabel_outer e φ ω := congrArg _ (ContinuousMap.ext fun s => by
        simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, Equiv.apply_symm_apply]
        rfl)
      comp_relabel_inner e φ ω := congrArg _ (ContinuousMap.ext fun s => by
        simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, Equiv.apply_symm_apply]
        rfl) }
  map_relabel _ _ _ := rfl
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

end Published2.OperadicNerve

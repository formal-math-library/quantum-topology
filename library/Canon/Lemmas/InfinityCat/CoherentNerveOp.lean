import Canon.Lemmas.InfinityCat.CoherentApexNerve
import Canon.Lemmas.InfinityCat.CoherentHorn
import Canon.Lemmas.InfinityCat.CoherentRetract
import Mathlib.AlgebraicTopology.SimplicialSet.Op
import Mathlib.CategoryTheory.Enriched.Opposite

/-!
# Coherent nerves of opposite simplicial categories

Counting the vertices of a simplex from the other end carries the chains of paths between two
vertices to those between the reversed ones, without reversing the chains.  So the coherent nerve
of the opposite of a simplicial category is the opposite of its coherent nerve.

## Main definitions

* `CoherentNerve.opNerveIso`: the isomorphism.

See more: Lurie, *Higher topos theory*, Section 1.2.1.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite SSet

noncomputable section

namespace CoherentNerve

variable {n : ℕ}

/-- A vertex counted from the other end. -/
def revIdx (a : ULift.{v} (Fin n)) : ULift.{v} (Fin n) := ⟨a.down.rev⟩

theorem revIdx_revIdx (a : ULift.{v} (Fin n)) : revIdx (revIdx a) = a :=
  ULift.ext _ _ (Fin.rev_rev _)

theorem revIdx_le_revIdx {a b : ULift.{v} (Fin n)} (h : a ≤ b) : revIdx b ≤ revIdx a :=
  ULift.up_le.2 (Fin.rev_le_rev.2 h)

/-- The paths between two vertices, read between the reversed ones. -/
def revPath (a b : ULift.{v} (Fin n)) :
    (SimplicialThickening.mk a ⟶ SimplicialThickening.mk b) ⥤
      (SimplicialThickening.mk (revIdx b) ⟶ SimplicialThickening.mk (revIdx a)) where
  obj p :=
    { I := revIdx '' p.I
      left := Set.mem_image_of_mem _ p.right
      right := Set.mem_image_of_mem _ p.left
      left_le := by
        rintro _ ⟨t, ht, rfl⟩
        exact revIdx_le_revIdx (p.le_right t ht)
      le_right := by
        rintro _ ⟨t, ht, rfl⟩
        exact revIdx_le_revIdx (p.left_le t ht) }
  map f := ⟨⟨⟨Set.image_mono f.1.1.1⟩⟩⟩

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- A simplicial functor on the thickening of `{0, …, n - 1}` with the vertices counted from the
other end, into the opposite category. -/
def reverseFunctor
    (σ : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin n))) C) :
    EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin n))) Cᵒᵖ where
  obj x := op (σ.obj ⟨revIdx x.as⟩)
  map x y := nerveMap (revPath x.as y.as) ≫ σ.map ⟨revIdx y.as⟩ ⟨revIdx x.as⟩
  map_id x := by
    ext d z
    refine Eq.trans (congrArg ((σ.map ⟨revIdx x.as⟩ ⟨revIdx x.as⟩).app d) ?_)
      (map_app_id σ (revIdx x.as) d)
    exact Chains.ext fun i => Set.image_singleton
  map_comp x y z := by
    ext d p
    refine Eq.trans (congrArg ((σ.map ⟨revIdx z.as⟩ ⟨revIdx x.as⟩).app d) ?_)
      (map_app_comp σ ((nerveMap (revPath y.as z.as)).app d p.2)
        ((nerveMap (revPath x.as y.as)).app d p.1))
    exact Chains.ext fun i => (Set.image_union _ _ _).trans (Set.union_comm _ _)

/-- A simplicial functor into the opposite category with the vertices counted from the other
end. -/
def unreverseFunctor
    (σ : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin n))) Cᵒᵖ) :
    EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin n))) C where
  obj x := (σ.obj ⟨revIdx x.as⟩).unop
  map x y := nerveMap (revPath x.as y.as) ≫ σ.map ⟨revIdx y.as⟩ ⟨revIdx x.as⟩
  map_id x := by
    ext d z
    refine Eq.trans (congrArg ((σ.map ⟨revIdx x.as⟩ ⟨revIdx x.as⟩).app d) ?_)
      (map_app_id σ (revIdx x.as) d)
    exact Chains.ext fun i => Set.image_singleton
  map_comp x y z := by
    ext d p
    refine Eq.trans (congrArg ((σ.map ⟨revIdx z.as⟩ ⟨revIdx x.as⟩).app d) ?_)
      (map_app_comp σ ((nerveMap (revPath y.as z.as)).app d p.2)
        ((nerveMap (revPath x.as y.as)).app d p.1))
    exact Chains.ext fun i => (Set.image_union _ _ _).trans (Set.union_comm _ _)

theorem image_revIdx_image (s : Set (ULift.{v} (Fin n))) : revIdx '' (revIdx '' s) = s := by
  simp [Set.image_image, revIdx_revIdx]

theorem unreverse_reverse
    (σ : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin n))) C) :
    unreverseFunctor (reverseFunctor σ) = σ :=
  enrichedFunctor_ext_of_sigma fun ⟨a⟩ ⟨b⟩ d s => map_app_sigma_congr σ s
    ((nerveMap (revPath (revIdx b) (revIdx a))).app d ((nerveMap (revPath a b)).app d s))
    (revIdx_revIdx a) (revIdx_revIdx b) fun _ => image_revIdx_image _

theorem reverse_unreverse
    (σ : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin n))) Cᵒᵖ) :
    reverseFunctor (unreverseFunctor σ) = σ :=
  enrichedFunctor_ext_of_sigma fun ⟨a⟩ ⟨b⟩ d s => map_app_sigma_congr σ s
    ((nerveMap (revPath (revIdx b) (revIdx a))).app d ((nerveMap (revPath a b)).app d s))
    (revIdx_revIdx a) (revIdx_revIdx b) fun _ => image_revIdx_image _

/-- Counting from the other end commutes with reindexing along the reversed maps. -/
theorem unreverse_map {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m')
    (σ : (SimplicialNerve Cᵒᵖ).obj m) :
    unreverseFunctor ((SimplicialNerve Cᵒᵖ).map g σ) =
      (SimplicialNerve C).map (SimplexCategory.rev.map g.unop).op (unreverseFunctor σ) := by
  let r := (SimplexCategory.rev.map g.unop).toOrderHom.uliftMap
  have hv : ∀ a : ULift.{v} (Fin (m'.unop.len + 1)),
      g.unop.toOrderHom.uliftMap (revIdx a) = revIdx (r a) :=
    fun a => ULift.ext _ _ (Fin.rev_rev _).symm
  refine enrichedFunctor_ext_of_sigma fun ⟨a⟩ ⟨b⟩ d s => ?_
  exact congrArg
    (fun w : Σ X Y : Cᵒᵖ, (sHom X Y).obj d =>
      (⟨w.2.1.unop, w.1.unop, w.2.2⟩ : Σ X Y : C, (sHom X Y).obj d))
    (map_app_sigma_congr σ ((nerveMap (revPath (r a) (r b))).app d (Chains.push r s))
      (Chains.push g.unop.toOrderHom.uliftMap ((nerveMap (revPath a b)).app d s))
      (hv b) (hv a) fun i => by
        change g.unop.toOrderHom.uliftMap '' (revIdx '' (s.obj i).I) = revIdx '' (r '' (s.obj i).I)
        rw [Set.image_image, Set.image_image]
        exact Set.image_congr fun t _ => hv t)

variable (C) in
/-- The coherent nerve of the opposite category is the opposite simplicial set. -/
def opNerveIso : SimplicialNerve Cᵒᵖ ≅ (SimplicialNerve C).op :=
  NatIso.ofComponents
    (fun m => Equiv.toIso
      { toFun σ := opObjEquiv.symm (unreverseFunctor σ)
        invFun σ := reverseFunctor (opObjEquiv σ)
        left_inv σ := reverse_unreverse σ
        right_inv σ := unreverse_reverse _ })
    fun g => ConcreteCategory.hom_ext _ _ fun σ => unreverse_map g σ

end CoherentNerve

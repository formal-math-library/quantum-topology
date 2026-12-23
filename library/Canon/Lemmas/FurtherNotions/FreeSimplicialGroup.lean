import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Lemmas.InfinityCat.SpacesComponents
import Canon.Lemmas.SSet.KanOfAddCommGroup
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.FreeAbelianGroup.Finsupp
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The free simplicial abelian group

The formal sums of the simplices of a simplicial set form a simplicial abelian group, so a Kan
complex, whose homotopy groups are the homology groups. Formal sums preserve weak equivalences.

## Main definitions and results

* `FurtherNotions.freeKan`: the formal sums of simplices, as a functor to Kan complexes.
* `FurtherNotions.FreeKan.isWeakEquivalence_map`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat InfinityCat

noncomputable section

namespace FurtherNotions

/-- Formal sums of the elements of a set. -/
def formalSums : Type u ⥤ Type u where
  obj S := S →₀ ℤ
  map f := ↾Finsupp.mapDomain f
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ => Finsupp.mapDomain_id
  map_comp f g := ConcreteCategory.hom_ext _ _ fun _ =>
    Finsupp.mapDomain_comp (f := f.hom) (g := g.hom)

/-- The formal sums of the elements of a set are the free abelian group on the set. -/
def formalSumsIso : formalSums.{u} ≅ AddCommGrpCat.free ⋙ forget AddCommGrpCat :=
  NatIso.ofComponents (fun S => (FreeAbelianGroup.equivFinsupp S).symm.toEquiv.toIso)
    fun {S T} f => ConcreteCategory.hom_ext _ _ fun (x : S →₀ ℤ) => by
      change (FreeAbelianGroup.equivFinsupp T).symm (x.mapDomain f) =
        FreeAbelianGroup.map f ((FreeAbelianGroup.equivFinsupp S).symm x)
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy => rw [Finsupp.mapDomain_add, map_add, map_add, map_add, hx, hy]
      | single a n => simp [FreeAbelianGroup.equivFinsupp, Finsupp.toFreeAbelianGroup]

/-- The formal sums of simplices, as a Kan complex. -/
def freeKan : SSet.{u} ⥤ Kan.{u} :=
  ObjectProperty.lift _ ((SimplicialObject.whiskering _ _).obj formalSums) fun K =>
    letI (d : SimplexCategoryᵒᵖ) : AddCommGroup ((K ⋙ formalSums).obj d) :=
      (inferInstance : AddCommGroup (K.obj d →₀ ℤ))
    SSet.kanComplex_of_addCommGroup (K ⋙ formalSums) fun _ _ _ => Finsupp.mapDomain_add

namespace FreeKan

variable {K K' L L' : SSet.{u}}

/-- The additive extension of a map to formal sums. -/
def extend (g : K ⟶ (freeKan.obj L).obj) : (freeKan.obj K).obj ⟶ (freeKan.obj L).obj where
  app d := ↾fun x : K.obj d →₀ ℤ =>
    Finsupp.linearCombination (M := L.obj d →₀ ℤ) ℤ (fun k => g.app d k) x
  naturality d d' θ := ConcreteCategory.hom_ext _ _ fun (x : K.obj d →₀ ℤ) => by
    refine (Finsupp.linearCombination_mapDomain (M' := L.obj d' →₀ ℤ) ℤ _ x).trans (Eq.trans ?_
      (Finsupp.apply_linearCombination ℤ (Finsupp.lmapDomain ℤ ℤ (L.map θ)) _ x).symm)
    exact congrArg (fun v => Finsupp.linearCombination (M := L.obj d' →₀ ℤ) ℤ v x)
      (funext fun k => NatTrans.naturality_apply g θ k)

/-- A simplex as a formal sum. -/
def toFree : K ⟶ (freeKan.obj K).obj where
  app d := ↾fun k => (Finsupp.single k 1 : K.obj d →₀ ℤ)
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => Finsupp.mapDomain_single.symm

/-- A map followed by the additive extension of another is the extension of the composite. -/
theorem map_extend (f : K' ⟶ K) (g : K ⟶ (freeKan.obj L).obj) :
    (freeKan.map f).hom ≫ extend g = extend (f ≫ g) :=
  SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun (x : K'.obj d →₀ ℤ) =>
    Finsupp.linearCombination_mapDomain (M' := L.obj d →₀ ℤ) ℤ _ x

/-- The additive extension followed by the map of formal sums of `f` is the extension of the
composite. -/
theorem extend_map (g : K ⟶ (freeKan.obj L).obj) (f : L ⟶ L') :
    extend g ≫ (freeKan.map f).hom = extend (g ≫ (freeKan.map f).hom) :=
  SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun (x : K.obj d →₀ ℤ) =>
    Finsupp.apply_linearCombination ℤ (Finsupp.lmapDomain ℤ ℤ (f.app d)) _ x

/-- The additive extension of the inclusion of the simplices is the identity. -/
theorem extend_toFree : extend (toFree (K := K)) = 𝟙 _ :=
  SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun (x : K.obj d →₀ ℤ) =>
    (Finsupp.linearCombination_apply ℤ x).trans ((Finsupp.sum_congr fun k _ =>
      (Finsupp.smul_single_one k (x k))).trans x.sum_single)

/-- The inclusion of the simplices in the formal sums is natural. -/
theorem toFree_map (f : K ⟶ L) : toFree ≫ (freeKan.map f).hom = f ≫ toFree :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => Finsupp.mapDomain_single

/-- A formal sum with one simplex of a second simplicial set. -/
def pairFree (T : SSet.{u}) : (freeKan.obj K).obj ⊗ T ⟶ (freeKan.obj (K ⊗ T)).obj where
  app d := ↾fun z => Finsupp.mapDomain (fun k => (k, z.2)) (z.1 : K.obj d →₀ ℤ)
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ =>
    (Finsupp.mapDomain_comp (v := x) (f := K.map θ) (g := fun k => (k, T.map θ t))).symm.trans
      (Finsupp.mapDomain_comp (v := x) (f := fun k => (k, t)) (g := (K ⊗ T).map θ))

/-- Additive extension preserves homotopy classes. -/
theorem mk_extend_congr {g g' : K ⟶ (freeKan.obj L).obj}
    (h : HomotopyClass.mk g = HomotopyClass.mk g') :
    HomotopyClass.mk (extend g) = HomotopyClass.mk (extend g') := by
  have := (freeKan.obj L).property
  obtain ⟨H⟩ := nonempty_homotopy_of_mk_eq h
  refine HomotopyClass.mk_eq_of_homotopy
    { h := pairFree Δ[1] ≫ extend H.h
      h₀ := (map_extend SSet.ι₀ H.h).trans (congrArg extend H.h₀)
      h₁ := (map_extend SSet.ι₁ H.h).trans (congrArg extend H.h₁)
      rel := ?_ }
  ext _ ⟨⟨_, hx⟩, _⟩
  simp at hx

/-- **Formal sums preserve weak equivalences.** -/
theorem isWeakEquivalence_map {f : K ⟶ L} (hf : IsWeakEquivalence f) :
    IsWeakEquivalence (freeKan.map f).hom := by
  have := (freeKan.obj K).property
  have := (freeKan.obj L).property
  obtain ⟨r, hr⟩ := (hf (freeKan.obj K).obj).2 (HomotopyClass.mk toFree)
  obtain ⟨r, rfl⟩ := HomotopyClass.mk_surjective r
  refine isWeakEquivalence_of_homotopyInverse _ (extend r) ?_ ?_
  · rw [map_extend, ← extend_toFree]
    exact mk_extend_congr hr
  · rw [extend_map, ← extend_toFree]
    refine mk_extend_congr ((hf (freeKan.obj L).obj).1 ?_)
    rw [HomotopyClass.precomp_mk, HomotopyClass.precomp_mk, ← toFree_map, ← Category.assoc]
    exact HomotopyClass.mk_comp_congr_left hr _

end FreeKan

end FurtherNotions

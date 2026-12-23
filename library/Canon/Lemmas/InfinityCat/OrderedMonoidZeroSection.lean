import Canon.Lemmas.InfinityCat.OrderedElementsPullback
import Canon.Lemmas.InfinityCat.OrderedMonoidModule

/-!
# The zero element of the truth values as a module over themselves

Over the truth values with conjunction, a family with a marked element can be replaced by the
family with marked element zero.  This gives a section of the map from the module to the fibre
product of the algebra with the sets with a marked point; it carries the coCartesian edges of
the algebra to coCartesian edges.

## Main results

* `InfinityCat.TruthZero.map`, with `InfinityCat.TruthZero.map_toBase`,
  `InfinityCat.TruthZero.map_toAlgebra` and `InfinityCat.TruthZero.isCoCartesianEdge_map`.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.TruthZero

open OrderedMonoidModule

/-- The truth values with conjunction as product. -/
abbrev Truth : Type := WithZero PUnit.{1}

local instance : MulLeftMono PUnit.{1} := ⟨fun _ _ _ _ => le_rfl⟩

/-- The map of the algebra of the truth values. -/
noncomputable abbrev algProj : nerve (OrderedElements (monoidFunctor Truth)) ⟶ NFin.{0} :=
  OrderedMonoidModule.proj Truth

/-- The map of the module to the sets with a marked point. -/
noncomputable abbrev base :
    nerve (OrderedElements (actionFunctor Truth)) ⟶ NMarked.{0} Unit :=
  OrderedMonoidModule.toBase Truth

/-- The map of the module to the algebra. -/
noncomputable abbrev alg : nerve (OrderedElements (actionFunctor Truth)) ⟶
    nerve (OrderedElements (monoidFunctor Truth)) :=
  OrderedMonoidModule.toAlgebra Truth

/-- The truth values with conjunction are a module over themselves in presentable
infinity-categories. -/
theorem isPresentable : IsPresentableCommutativeModule.{w} algProj base alg :=
  OrderedMonoidModule.isPresentableCommutativeModule_truthValues

/-- The image of a family with marked element zero is the image of the family with marked
element zero. -/
theorem map_snoc_zero {m n : MarkedFin.{0} Unit} (f : m ⟶ n) (v : Fin m.card → Truth) :
    (actionFunctor Truth).map f (Fin.snoc v 0 : Fin (m.card + 1) → Truth) =
      (Fin.snoc ((monoidFunctor Truth).map (MarkedFin.collapse.map f) v) 0 :
        Fin (n.card + 1) → Truth) := by
  refine funext fun (j : Fin (n.card + 1)) => ?_
  change (∏ i with MarkedPos.keepMap f i = some j,
    (Fin.snoc v 0 : Fin (m.card + 1) → Truth) i) = _
  induction j using Fin.lastCases with
  | last =>
    refine Eq.trans ?_ (Fin.snoc_last (α := fun _ => Truth) _ _).symm
    exact Finset.prod_eq_zero (i := Fin.last m.card)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.lastCases_last⟩) (Fin.snoc_last _ _)
  | cast j =>
    refine Eq.trans ?_ (Fin.snoc_castSucc (α := fun _ => Truth) _ _ j).symm
    change _ = ∏ i with (f i).elem? = some j, v i
    rw [Finset.prod_filter, Finset.prod_filter, Fin.prod_univ_castSucc]
    have hlast : MarkedPos.keepMap f (Fin.last m.card) ≠ some j.castSucc := by
      simp [MarkedPos.keepMap, (Fin.castSucc_lt_last j).ne']
    rw [if_neg hlast, mul_one]
    refine Finset.prod_congr rfl fun i _ => if_congr ?_ (Fin.snoc_castSucc _ _ i) rfl
    rcases h : f i with _ | a | k <;>
      simp [MarkedPos.keepMap, MarkedPos.keep, MarkedPos.elem?, h,
        (Fin.castSucc_lt_last j).ne']

/-- A family with a marked element made zero. -/
def zeroFunctor : OrderedElements (MarkedFin.collapse.{0} (ι := Unit) ⋙ monoidFunctor Truth) ⥤
    OrderedElements (actionFunctor Truth) :=
  OrderedElements.lift (actionFunctor Truth) (OrderedElements.π _)
    (fun x => (Fin.snoc x.val 0 : Fin (x.base.card + 1) → Truth))
    fun {x y} f => by
      refine le_trans (le_of_eq (map_snoc_zero f.1 x.val)) ?_
      intro (i : Fin (y.base.card + 1))
      induction i using Fin.lastCases with
      | last => exact ((Fin.snoc_last _ _).trans (Fin.snoc_last _ _).symm).le
      | cast i =>
        exact ((Fin.snoc_castSucc _ _ i).le.trans (f.2 i)).trans
          (Fin.snoc_castSucc (α := fun _ => Truth) _ _ i).ge

/-- The fibre product of the algebra with the sets with a marked point is the nerve of the
families over these sets. -/
noncomputable def familiesIso :
    nerve (OrderedElements (MarkedFin.collapse.{0} (ι := Unit) ⋙ monoidFunctor Truth)) ≅
      pullback algProj (NMarked.collapse.{0} (ι := Unit)) :=
  (OrderedElements.isPullback_nerveMap_precomp _ _).isoPullback

/-- The section given by the marked element zero. -/
noncomputable def map : pullback algProj (NMarked.collapse.{0} (ι := Unit)) ⟶
    nerve (OrderedElements (actionFunctor Truth)) :=
  familiesIso.inv ≫ nerveMap zeroFunctor

/-- The section keeps the set. -/
theorem map_toBase : map ≫ base = pullback.snd _ _ := by
  rw [map, Category.assoc]
  exact (congrArg (familiesIso.inv ≫ ·)
    (rfl : nerveMap zeroFunctor ≫ base = nerveMap (OrderedElements.π _))).trans
      ((OrderedElements.isPullback_nerveMap_precomp _ _).isoPullback_inv_snd)

/-- The section keeps the family. -/
theorem map_toAlgebra : map ≫ alg = pullback.fst _ _ := by
  rw [map, Category.assoc]
  have h : zeroFunctor ⋙ OrderedElementsModule.toOrdered (forgetMap Truth) =
      OrderedElements.precomp MarkedFin.collapse (monoidFunctor Truth) :=
    OrderedElements.functor_ext _ rfl fun x => congrArg (OrderedElements.mk _)
      (funext fun j => (map_forgetMarked Truth x.base.card
        (Fin.snoc x.val 0 : Fin (x.base.card + 1) → Truth) j).trans
          (Fin.snoc_castSucc (α := fun _ => Truth) _ _ j))
  refine (congrArg (familiesIso.inv ≫ ·) ((nerveMap_comp' zeroFunctor _).symm.trans
    (congrArg nerveMap h))).trans ?_
  exact (OrderedElements.isPullback_nerveMap_precomp _ _).isoPullback_inv_fst

/-- Where the algebra component of an edge is coCartesian, so is its image under the section. -/
theorem isCoCartesianEdge_map
    (e : (pullback algProj (NMarked.collapse.{0} (ι := Unit))) _⦋1⦌)
    (he : IsCoCartesianEdge algProj ((pullback.fst algProj NMarked.collapse).app _ e)) :
    IsCoCartesianEdge base (map.app _ e) := by
  obtain ⟨s, hs⟩ : ∃ s, familiesIso.hom.app (op ⦋1⦌) s = e :=
    ⟨_, familiesIso.inv_hom_id_app_apply (op ⦋1⦌) e⟩
  obtain ⟨x, y, g, rfl⟩ := ComposableArrows.mk₁_surjective s
  have hm : map.app (op ⦋1⦌) e = ComposableArrows.mk₁ (zeroFunctor.map g) := by
    rw [← hs]
    exact (congrArg (fun φ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ g))
      (familiesIso.hom_inv_id_assoc (nerveMap zeroFunctor))).trans (nerveMap_app_mk₁ _ _)
  rw [hm]
  refine (OrderedElements.isCoCartesianEdge_iff _ _).2 ((map_snoc_zero g.1 x.val).trans ?_)
  have hf : (pullback.fst algProj NMarked.collapse).app (op ⦋1⦌) e =
      ComposableArrows.mk₁ ((OrderedElements.precomp MarkedFin.collapse
        (monoidFunctor Truth)).map g) := by
    rw [← hs]
    exact (congrArg (fun φ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ g))
      ((OrderedElements.isPullback_nerveMap_precomp _ _).isoPullback_hom_fst)).trans
        (nerveMap_app_mk₁ _ _)
  rw [hf] at he
  replace he := (OrderedElements.isCoCartesianEdge_iff _ _).1 he
  exact congrArg (fun v => (Fin.snoc v 0 : Fin (y.base.card + 1) → Truth)) he

end InfinityCat.TruthZero

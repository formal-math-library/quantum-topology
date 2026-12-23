import Canon.TensorCat.TC.Presentation
import Canon.Lemmas.HigherCat.HoArrow

/-!
# Arrows between their own ends

Every vertex of the space of all 1-morphisms of an (n+1)-uple simplicial space underlies a
1-morphism between two objects, its source and its target, with constant paths.

## Main results

* `HigherFusion.exists_homSpaceArrow_eq_of_ends`: with the ends read along given morphisms.
* `HigherFusion.exists_homSpaceArrow_eq`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open MonoidalCategory CartesianMonoidalCategory
open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace HigherFusion

universe w

/-- A 1-morphism is a 1-morphism between its source and target, read along any morphisms of
indices that pick the two ends of the first direction. -/
theorem exists_homSpaceArrow_eq_of_ends {n : ℕ} (X : NUpleSimplicialSpace.{w} (n + 1))
    (a : (X.curry _⦋1⦌).Obj) (s t : zeroIndex (n + 1) ⟶ (consFunctor n).obj (⦋1⦌, zeroIndex n))
    (hs : s 0 = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (ht : t 0 = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) :
    ∃ f : (X.homSpace ((X.map s.op).app (op ⦋0⦌) a) ((X.map t.op).app (op ⦋0⦌) a)).Obj,
      objMap (homSpaceArrow X _ _) f = a := by
  have hz : ∀ (i : Fin 2) (e : zeroIndex (n + 1) ⟶ (consFunctor n).obj (⦋1⦌, zeroIndex n)),
      e 0 = SimplexCategory.const ⦋0⦌ ⦋1⦌ i →
      (X.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op).app (op ⦋0⦌)
          ((X.map e.op).app (op ⦋0⦌) a) =
        ((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op (zeroIndex n))).app (op ⦋0⦌)
          a := fun i e he => by
    have h : toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n)) ≫ e =
        (consFunctor n).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ i, 𝟙 _) :
          ((⦋0⦌, zeroIndex n) : SimplexCategory × (Fin n → SimplexCategory)) ⟶
            (⦋1⦌, zeroIndex n)) := by
      funext j
      induction j using Fin.cases with
      | zero =>
        refine Eq.trans ?_ he
        exact (congrArg (· ≫ e 0)
          (Subsingleton.elim (α := ((⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌)) _ (𝟙 _))).trans
            (Category.id_comp _)
      | succ j => exact Subsingleton.elim (α := ((⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌)) _ _
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      ((X.map_comp e.op (toZero _).op).symm.trans (congrArg (fun u => X.map u.op) h)) (op ⦋0⦌)) a
  refine ⟨SSet.yonedaEquiv (hoPullback.lift (a := SSet.const a) (b := 𝟙 Δ[0]) ?_), ?_⟩
  · refine Eq.trans ?_ (Category.id_comp _).symm
    apply CartesianMonoidalCategory.hom_ext
    · show SSet.const a ≫
          (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op (zeroIndex n)) =
        (X.objPoint _).app (op (zeroIndex n))
      exact (SSet.const_comp _ _).trans (congrArg SSet.const (hz 0 s hs).symm)
    · show SSet.const a ≫
          (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op (zeroIndex n)) =
        (X.objPoint _).app (op (zeroIndex n))
      exact (SSet.const_comp _ _).trans (congrArg SSet.const (hz 1 t ht).symm)
  · refine (SSet.yonedaEquiv_comp _ (hoPullback.fst _ _)).symm.trans ?_
    rw [hoPullback.lift_fst, ← SSet.yonedaEquiv_symm_zero]
    exact SSet.yonedaEquiv.apply_symm_apply a

/-- Every 1-morphism is a 1-morphism between its own source and target. -/
theorem exists_homSpaceArrow_eq {n : ℕ} (X : NUpleSimplicialSpace.{w} (n + 1))
    (a : (X.curry _⦋1⦌).Obj) :
    ∃ (x y : X.Obj) (f : (X.homSpace x y).Obj), objMap (homSpaceArrow X x y) f = a :=
  ⟨_, _, exists_homSpaceArrow_eq_of_ends X a (fun _ => SimplexCategory.const _ _ 0)
    (Fin.cases (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) fun _ => SimplexCategory.const _ _ 0) rfl rfl⟩

end HigherFusion

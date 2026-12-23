import Canon.Lemmas.InfinityCat.MappingBaseChange
import Canon.Lemmas.InfinityCat.MappingFibrationEmpty
import Canon.LanglandsStatement.CentralTwist

/-!
# Moves at a point and maps of bases

Moving the value of a map at each point of its domain commutes with restriction of mapping objects
along a map of bases and with pushing them along a map of bases with unique lifts, and does
nothing to maps with empty domain.

## Main results

* `LanglandsTheory.postcompAt_comap`
* `LanglandsTheory.postcompAt_pushBase`
* `LanglandsTheory.ofNoSupport_unique`
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial InfinityCat InfinityCat.mappingFibration

namespace LanglandsTheory

variable {S S' : SSet.{u}} {s : S' ⟶ S} {N W W' : Over S}

section Comap

variable {N₁ : Over S'}

/-- The point of `W` and the point of `N` under a pair over the new base. -/
def pairAlong (g : (Over.map s).obj N₁ ⟶ N) :
    pullback ((Over.pullback s).obj W).hom N₁.hom ⟶ pullback W.hom N.hom :=
  pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _ ≫ g.left) (by
    rw [Category.assoc, Category.assoc, pullback.condition]
    erw [Over.w g]
    exact pullback.condition_assoc _)

/-- A move at the points of `N` as one at the points of `N₁` over the new base. -/
def moveAlong (g : (Over.map s).obj N₁ ⟶ N)
    (a : Over.mk (pullback.fst W.hom N.hom ≫ W.hom) ⟶ W') :
    Over.mk (pullback.fst ((Over.pullback s).obj W).hom N₁.hom ≫ ((Over.pullback s).obj W).hom) ⟶
      (Over.pullback s).obj W' :=
  Over.homMk
    (pullback.lift (pairAlong g ≫ a.left) (pullback.fst _ _ ≫ ((Over.pullback s).obj W).hom) (by
      refine (Category.assoc _ _ _).trans ((congrArg (pairAlong g ≫ ·) (Over.w a)).trans ?_)
      refine (pullback.lift_fst_assoc _ _ _ _).trans ?_
      exact (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) pullback.condition).trans (Category.assoc _ _ _).symm)))
    (pullback.lift_snd _ _ _)

/-- Moving commutes with restriction along a map of bases. -/
theorem postcompAt_comap (g : (Over.map s).obj N₁ ⟶ N)
    (a : Over.mk (pullback.fst W.hom N.hom ≫ W.hom) ⟶ W') :
    (Over.pullback s).map (postcompAt a) ≫ comap s g W' =
      comap s g W ≫ postcompAt (moveAlong g a) := by
  refine Over.OverMorphism.ext (NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _
    fun p => ?_))
  have h₁ : ((Over.pullback s).map (postcompAt a)).left ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ (postcompAt a).left := pullback.lift_fst _ _ _
  have h₂ : ((Over.pullback s).map (postcompAt a)).left ≫ pullback.snd _ _ =
      pullback.snd _ _ := pullback.lift_snd _ _ _
  let x : MappingSimplex N W n := (pullback.fst (mappingFibration N W).hom s).app n p
  let σ := SSet.yonedaEquiv.symm ((pullback.snd (mappingFibration N W).hom s).app n p)
  refine (comapSimplex_congr s g (σ' := σ) (y := (postcompAt a).left.app n x) (h' := ?_) ?_ ?_).trans
    ?_
  · exact congrArg SSet.yonedaEquiv.symm (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ n) p)
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ n) p
  · exact pairBase_comp s p
  refine congrArg (MappingSimplex.mk _) (Over.OverMorphism.ext (pullback.hom_ext ?_ ?_))
  · refine (pullback.lift_fst _ _ _).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).symm
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine congrArg (· ≫ a.left) (pullback.hom_ext ?_ ?_)
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).symm
      exact ((pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst _ _ _)).symm
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))).symm
      exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd_assoc _ _ _ _).symm
  · refine (pullback.lift_snd _ _ _).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))).symm
    refine Eq.trans ?_ (pullback.lift_fst_assoc _ _ _ _).symm
    exact (pullback.lift_snd _ _ _).symm

end Comap

section PushBase

variable {N' V V' : Over S'}

/-- Moving commutes with pushing along a map of bases with unique lifts, when the two moves
agree at every point of the old base over the new one. -/
theorem postcompAt_pushBase (hs : IsDiscreteLeftFibration s) (g : (Over.pullback s).obj N ⟶ N')
    (w : (Over.map s).obj V ⟶ W) (w' : (Over.map s).obj V' ⟶ W')
    (a : Over.mk (pullback.fst W.hom N.hom ≫ W.hom) ⟶ W')
    (a' : Over.mk (pullback.fst V.hom N'.hom ≫ V.hom) ⟶ V')
    (h : ∀ {T : SSet.{u}} (v : T ⟶ V.left) (z : T ⟶ pullback N.hom s)
      (hv : v ≫ V.hom = (z ≫ g.left) ≫ N'.hom)
      (hv' : (v ≫ w.left) ≫ W.hom = (z ≫ pullback.fst _ _) ≫ N.hom),
      pullback.lift v (z ≫ g.left) hv ≫ a'.left ≫ w'.left =
        pullback.lift (v ≫ w.left) (z ≫ pullback.fst _ _) hv' ≫ a.left) :
    (Over.map s).map (postcompAt a') ≫ pushBase hs g w' = pushBase hs g w ≫ postcompAt a := by
  refine Over.OverMorphism.ext (NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _
    fun (x : MappingSimplex N' V n) => congrArg (MappingSimplex.mk _) (Over.OverMorphism.ext ?_)))
  let L := triplesLift hs g x.base _ rfl
  let z : pullback (pullback.snd (x.base ≫ s) (arrowSource S) ≫ arrowTarget S) N.hom ⟶
      pullback N.hom s :=
    pullback.lift (pullback.snd _ _) (liftedArrow hs N x.base _ rfl ≫ arrowTarget S')
      (liftedArrow_target hs N x.base _ rfl).symm
  have hL : L ≫ pullback.snd _ _ = z ≫ g.left := pullback.lift_snd _ _ _
  have hz : z ≫ pullback.fst _ _ = pullback.snd _ _ := pullback.lift_fst _ _ _
  have hv : (L ≫ x.map.left) ≫ V.hom = (z ≫ g.left) ≫ N'.hom := by
    rw [← hL, Category.assoc, Category.assoc]
    exact congrArg (L ≫ ·) (Over.w x.map)
  have hv' : ((L ≫ x.map.left) ≫ w.left) ≫ W.hom = (z ≫ pullback.fst _ _) ≫ N.hom := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w w)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s) hv).trans ?_)
    refine (congrArg (· ≫ s) ((Category.assoc _ _ _).trans
      (congrArg (z ≫ ·) (Over.w g)))).trans ?_
    exact ((Category.assoc _ _ _).trans ((congrArg (z ≫ ·) pullback.condition.symm).trans
      (Category.assoc _ _ _).symm))
  refine Eq.trans ?_ ((h (L ≫ x.map.left) z hv hv').trans ?_)
  · refine (congrArg (L ≫ ·) (Category.assoc _ _ _)).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ a'.left ≫ w'.left) (pullback.hom_ext ?_ ?_)))
    · exact ((Category.assoc _ _ _).trans (congrArg (L ≫ ·) (pullback.lift_fst _ _ _))).trans
        (pullback.lift_fst _ _ _).symm
    · exact ((Category.assoc _ _ _).trans (congrArg (L ≫ ·) (pullback.lift_snd _ _ _))).trans
        (hL.trans (pullback.lift_snd _ _ _).symm)
  · refine congrArg (· ≫ a.left) (pullback.hom_ext ?_ ?_)
    · exact (pullback.lift_fst _ _ _).trans
        ((Category.assoc _ _ _).trans (pullback.lift_fst _ _ _).symm)
    · exact (pullback.lift_snd _ _ _).trans (hz.trans (pullback.lift_snd _ _ _).symm)

end PushBase

/-- A lift to maps with empty domain is the only one. -/
theorem ofNoSupport_unique {T : SSet.{u}} (b : T ⟶ S)
    (h : ∀ (e : S _⦋1⦌) (t : T _⦋0⦌) (z : N.left _⦋0⦌),
      vertexOf e (0 : Fin 2) = b.app _ t →
      vertexOf e (1 : Fin 2) = N.hom.app _ z → False)
    (f : Over.mk b ⟶ mappingFibration N W) : f = ofNoSupport b h W := by
  refine Over.OverMorphism.ext (NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _
    fun t => ?_))
  have hb : MappingSimplex.base (f.left.app n t) = SSet.yonedaEquiv.symm (b.app n t) :=
    SSet.yonedaEquiv.injective (Eq.trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w f) n) t)
      (Equiv.apply_symm_apply _ _).symm)
  refine MappingSimplex.eq_of_map_eq hb (Over.OverMorphism.ext (NatTrans.ext (funext fun m =>
    ConcreteCategory.hom_ext _ _ fun w => ?_)))
  have he := isEmpty_arrowsOut b h t m
  rw [← hb] at he
  exact (he.false w).elim

end LanglandsTheory

end

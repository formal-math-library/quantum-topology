import Canon.CobordismProgram.FreeBoundary
import Canon.Lemmas.HigherCat.HomotopyClassComponents
import Canon.Lemmas.HigherCat.HoPullbackEnds
import Canon.Lemmas.HigherFusion.Ribbon.EvalArrow
import Canon.TensorCat.TC.Presentation

/-!
# The ends of the value of a theory with free boundary at the half-interval

The value of a coherent functor at the image of a bordism is, up to a path, the image of its value.
So the value at the half-interval runs from a unit object to the value at the end of the
half-interval.

## Main results

* `FreeBoundary.π₀_ends_homSpaceArrow`: the ends of a 1-morphism, up to paths.
* `FreeBoundary.π₀_mk_map_evalAt`: values at images under the simplicial maps.
* `FreeBoundary.π₀_mk_evalAt_congr`: values at vertices of one component.
* `FreeBoundary.exists_π₀_mk_source_evalAt_halfInterval`: the source of the value at the
  half-interval.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord CobordismProgram
open HigherCat.NUpleSimplicialSpace MonoidalCategory

noncomputable section

namespace FurtherTheory.FreeBoundary

variable {n : ℕ}

/-- The source of a 1-morphism from `x` to `y` lies in the component of `x` and its target in that
of `y`. -/
theorem π₀_ends_homSpaceArrow (X : NUpleSimplicialSpace.{0} (n + 1)) {x y : X.Obj}
    (f : (X.homSpace x y).Obj) (t : zeroIndex (n + 1) ⟶ arrowIndex n)
    (ht : t 0 = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) :
    SSet.π₀.mk (X := X.core) ((sourceMap X).app (op ⦋0⦌)
        (objMap (TensorCat.TCPresentation.homSpaceArrow X x y) f)) = SSet.π₀.mk x ∧
      SSet.π₀.mk (X := X.core) ((X.map t.op).app (op ⦋0⦌)
        (objMap (TensorCat.TCPresentation.homSpaceArrow X x y) f)) = SSet.π₀.mk y := by
  obtain ⟨a, p, q, hp₀, hp₁, hq₀, hq₁, h⟩ :=
    mapSpace.exists_eq_pathPoint X.zeroSlice (SSet.yonedaEquiv.symm f)
  have ha : objMap (TensorCat.TCPresentation.homSpaceArrow X x y) f = a := by
    have h1 := congrArg (fun φ => SSet.yonedaEquiv (φ ≫ hoPullback.fst _ _)) h
    have h2 := (SSet.yonedaEquiv_comp (SSet.yonedaEquiv.symm f) (hoPullback.fst
      ((CartesianMonoidalCategory.lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op (zeroIndex n)))
    ((CartesianMonoidalCategory.lift (X.objPoint x) (X.objPoint y)).app (op (zeroIndex n))))).symm
    rw [Equiv.apply_symm_apply] at h2
    refine h2.trans (Eq.trans ?_ (SSet.yonedaEquiv_const a))
    exact h1.trans (congrArg SSet.yonedaEquiv (hoPullback.mk_fst _ _ _ _ _))
  let u : zeroIndex (n + 1) ⟶ (consFunctor n).obj (⦋0⦌, zeroIndex n) :=
    fun _ => SimplexCategory.const ⦋0⦌ _ 0
  have key : ∀ (i : Fin 2) (s : zeroIndex (n + 1) ⟶ arrowIndex n) (z : X.Obj)
      (hs : s 0 = SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
      (e : SSet.π₀.mk ((X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌) a) =
        SSet.π₀.mk (X := X.zeroSlice _⦋0⦌)
          ((X.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op).app (op ⦋0⦌) z)),
      SSet.π₀.mk (X := X.core) ((X.map s.op).app (op ⦋0⦌) a) = SSet.π₀.mk z := by
    intro i s z hs e
    have e' := congrArg (SSet.mapπ₀ (X.map u.op)) e
    refine Eq.trans ?_ (((SSet.mapπ₀_mk _ _).symm.trans e').trans ((SSet.mapπ₀_mk _ _).trans ?_))
    · have hu : s = u ≫ (consFunctor n).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ i, 𝟙 _) :
          ((⦋0⦌, zeroIndex n) : SimplexCategory × (Fin n → SimplexCategory)) ⟶
            (⦋1⦌, zeroIndex n)) := by
        funext j
        induction j using Fin.cases with
        | zero => exact hs
        | succ j => exact Subsingleton.elim (α := ((⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌)) _ _
      exact congrArg SSet.π₀.mk (ConcreteCategory.congr_hom (NatTrans.congr_app
        ((congrArg (fun v => X.map v.op) hu).trans (X.map_comp _ u.op)) (op ⦋0⦌)) a)
    · have hu : u ≫ toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n)) = 𝟙 _ := by
        funext j
        exact Subsingleton.elim (α := ((⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌)) _ _
      exact congrArg SSet.π₀.mk (ConcreteCategory.congr_hom (NatTrans.congr_app
        ((X.map_comp (toZero _).op u.op).symm.trans
          ((congrArg (fun v => X.map v.op) hu).trans (X.map_id _))) (op ⦋0⦌)) z)
  rw [ha]
  refine ⟨key 0 _ x rfl ?_, key 1 t y ht ?_⟩
  · exact (congrArg SSet.π₀.mk (SSet.yonedaEquiv_const _)).symm.trans
      ((SSet.π₀.sound (edgeOfEndpoints p hp₀ hp₁)).trans
        (congrArg SSet.π₀.mk (SSet.yonedaEquiv_const _)))
  · exact (congrArg SSet.π₀.mk (SSet.yonedaEquiv_const _)).symm.trans
      ((SSet.π₀.sound (edgeOfEndpoints q hq₀ hq₁)).trans
        (congrArg SSet.π₀.mk (SSet.yonedaEquiv_const _)))

variable {A C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}
  {K L : Fin (n + 1) → SimplexCategory}

/-- The value of a symmetric monoidal functor at the image of a cell under a simplicial map lies in
the component of the image of its value. -/
theorem π₀_mk_map_evalAt (g : L ⟶ K) (p : ((A.obj (1 : ℕ)).obj (op K)) _⦋0⦌)
    (Z : (symmMonoidalFun A C).Obj) :
    SSet.π₀.mk (((C.obj (1 : ℕ)).map g.op).app (op ⦋0⦌)
        ((symmMonoidalFun.evalAt C (op K) p).app (op ⦋0⦌) Z)) =
      SSet.π₀.mk ((symmMonoidalFun.evalAt C (op L)
        (((A.obj (1 : ℕ)).map g.op).app (op ⦋0⦌) p)).app (op ⦋0⦌) Z) := by
  let α : (((1 : ℕ), op K) : SegalGamma × (Fin (n + 1) → SimplexCategory)ᵒᵖ) ⟶
      ((1 : ℕ), op L) := Prod.mkHom (𝟙 _) g.op
  have hα : ∀ B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1),
      (Functor.uncurry.obj B).map α = (B.obj (1 : ℕ)).map g.op := fun B => by
    show (B.map (@CategoryStruct.id SegalGamma _ (1 : ℕ))).app _ ≫ (B.obj (1 : ℕ)).map g.op = _
    rw [B.map_id]
    exact Category.id_comp _
  have h := π₀_mk_app_eq_of_mk_eq (coherentNat.homotopyClass_evalAt_comp_map
    (F := objectsDiagram A) (G := Functor.uncurry.obj C) α (withCell p)) Z
  refine (congrArg SSet.π₀.mk (ConcreteCategory.congr_hom (NatTrans.congr_app (hα C).symm (op ⦋0⦌))
    _)).trans (h.trans ?_)
  refine congrArg (fun y => SSet.π₀.mk ((coherentNat.evalAt (F := objectsDiagram A)
    (G := Functor.uncurry.obj C) (((1 : ℕ), op L) : SegalGamma × _) y).app (op ⦋0⦌) Z))
      (Prod.ext ?_ ?_)
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (hα A) (op ⦋0⦌)) p
  · exact congrArg (fun t => ULift.up (Quot.mk _ t)) (hom_zeroIndex_ext _ _)

/-- The values of a symmetric monoidal functor at two cells of one component lie in one
component. -/
theorem π₀_mk_evalAt_congr {p p' : ((A.obj (1 : ℕ)).obj (op K)) _⦋0⦌}
    (h : SSet.π₀.mk p = SSet.π₀.mk p') (Z : (symmMonoidalFun A C).Obj) :
    SSet.π₀.mk ((symmMonoidalFun.evalAt C (op K) p).app (op ⦋0⦌) Z) =
      SSet.π₀.mk ((symmMonoidalFun.evalAt C (op K) p').app (op ⦋0⦌) Z) :=
  π₀_mk_app_eq_of_mk_eq (coherentNat.homotopyClass_evalAt_congr
    (F := objectsDiagram A) (G := Functor.uncurry.obj C) ((1 : ℕ), op K)
    (x := withCell p) (y := withCell p')
    (congrArg (SSet.mapπ₀ (CartesianMonoidalCategory.lift
      (X := (A.obj (1 : ℕ)).obj (op K)) (𝟙 _)
      (SSet.const (Y := ((NUpleSimplicialSpace.cell.{0} (n + 1)).obj (zeroIndex (n + 1))).obj
        (op K)) (ULift.up (Quot.mk _ (toZero K)))))) h)) Z

/-- The source of the value of a theory with free boundary at the half-interval is in the component
of a unit object. -/
theorem exists_π₀_mk_source_evalAt_halfInterval
    (Zb : (symmMonoidalFun (freeBoundaryBord n) C).Obj) :
    ∃ e : (C.obj (0 : ℕ)).Obj, SSet.π₀.mk ((sourceMap (C.obj (1 : ℕ))).app (op ⦋0⦌)
        ((symmMonoidalFun.evalAt C (op (arrowIndex n)) (halfInterval n)).app (op ⦋0⦌) Zb)) =
      SSet.π₀.mk (gammaBase C e (1 : ℕ)) := by
  let w := (evalHalfInterval n C).app (op ⦋0⦌) Zb
  have hw : (unitSourceArrows.arrow C).app (op ⦋0⦌) w =
      (symmMonoidalFun.evalAt C (op (arrowIndex n)) (halfInterval n)).app (op ⦋0⦌) Zb :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (unitSourceEval_fst C (halfInterval n)
      (halfIntervalEmptyEnd n) (sourceMap_halfInterval n)) (op ⦋0⦌)) Zb
  have h₁ := π₀_mk_app_fst_eq (sourceMap (C.obj (1 : ℕ))) _ w
  have h₂ := π₀_mk_app_fst_eq (unitMap C) (𝟙 (C.obj (1 : ℕ)).core)
    ((ConcreteCategory.hom ((hoPullback.snd _ _).app (op ⦋0⦌))) w)
  exact ⟨_, (congrArg (fun x => SSet.π₀.mk ((sourceMap (C.obj (1 : ℕ))).app (op ⦋0⦌) x))
    hw.symm).trans (h₁.trans h₂.symm)⟩

end FurtherTheory.FreeBoundary

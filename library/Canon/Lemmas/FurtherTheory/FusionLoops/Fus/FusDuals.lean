import Canon.Lemmas.CobordismLow.DimensionOne.ComponentInclusion
import Canon.Lemmas.FurtherTheory.FusionLoops.Fus.FusArrow
import Canon.Lemmas.FurtherTheory.FusionLoops.Labels.LabelEdges

/-!
# `Fus` has duals

* `fusEdges`: the classes of semisimple bimodule categories between fusion categories.
* `π₀_mk_labelPoint`: its class is that of the bimodule category.
* `mem_range_fusGamma_iff`: the points of `Fus` are those with all classes of 1-morphisms in its
  classes.
* `homSpaceMapOfEq_comp_homSpaceArrow`: a map sends the arrow underneath a point to the arrow
  underneath its image.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherFusion

open CategoryTheory Simplicial Opposite _root_.HigherCat HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace

open CobordismLow.DualLink TensorCat _root_.FusionFieldTheory FusionFieldTheory
  FusionFieldTheory.Dualizable

noncomputable section

namespace HigherFusion

section External

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A)

/-- The ends of the class of a bimodule category are the objects of its tensor categories. -/
theorem endClass_labelEdge {C D : FinTensorCat.{0, 0, 1} k} (M : FinBimodCat k C D) (i : Fin 2) :
    endClass i (labelEdge P M) = SSet.π₀.mk (P.obj (![C, D] i)) :=
  (endVertex_edgeClassOf P.complete (oneClass P M) i).trans
    (congrArg SSet.π₀.mk (by fin_cases i <;> rfl))

end External

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A)

/-- The classes of semisimple bimodule categories between fusion categories. -/
def fusEdges : Set (EdgeClasses A) :=
  {c | ∃ (C D : FinTensorCat.{0, 0, 1} ℂ) (M : FinBimodCat ℂ C D), IsFusionCat C ∧
    IsFusionCat D ∧ IsSemisimple M.carrier ∧ labelEdge P M = c}

/-- The identity of the object of a fusion category. -/
theorem idClass_mem_fusEdges {C : FinTensorCat.{0, 0, 1} ℂ} (hC : IsFusionCat C) :
    idClass (SSet.π₀.mk (P.obj C)) ∈ fusEdges P :=
  ⟨C, C, FinBimodCat.regular C, hC, hC, hC.1.toIsSemisimple, labelEdge_regular P C⟩

/-- An object whose identity is in the set is the object of a fusion category. -/
theorem exists_fusionCat_of_idClass_mem {x : ObjClasses A} (h : idClass x ∈ fusEdges P) :
    ∃ Φ, IsFusionCat Φ ∧ SSet.π₀.mk (P.obj Φ) = x := by
  obtain ⟨C, D, M, hC, -, -, hM⟩ := h
  refine ⟨C, hC, Eq.trans ?_ (endClass_idClass 0 x)⟩
  rw [← hM, endClass_labelEdge]
  rfl

end HigherFusion

end

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherFusion

open CategoryTheory Simplicial Opposite _root_.HigherCat HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace

open CobordismLow.DualLink TensorCat CobordismProgram

open _root_.FusionFieldTheory FusionFieldTheory FusionFieldTheory.Dualizable

noncomputable section

namespace HigherFusion

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A)

/-- The point of the level of 1-morphisms of `A⟨1⟩` labelled by a bimodule category. -/
def labelPoint {C E : FinTensorCat.{0, 0, 1} k} (M : FinBimodCat k C E) :
    ((A.obj (1 : ℕ)).obj (op (arrowIndex 2))) _⦋0⦌ :=
  objMap (TCPresentation.homSpaceArrow _ (P.obj C) (P.obj E)) (P.one M)

/-- Its class is that of the bimodule category. -/
theorem π₀_mk_labelPoint {C E : FinTensorCat.{0, 0, 1} k} (M : FinBimodCat k C E) :
    SSet.π₀.mk ((edgeLevelMap (A.obj (1 : ℕ))).app (op ⦋0⦌) (labelPoint P M)) = labelEdge P M :=
  ((congrArg (SSet.mapπ₀ (edgeLevelMap _)) (arrowClass_homMk P.complete (P.one M))).trans
    (SSet.mapπ₀_mk _ _)).symm

end HigherFusion

end

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherFusion

open CategoryTheory MonoidalCategory Simplicial Opposite _root_.HigherCat HigherCat
  HigherCat.Bridge

open HigherCat.NUpleSimplicialSpace

open CobordismLow CobordismLow.DualLink TensorCat _root_.FusionFieldTheory FusionFieldTheory
  FusionFieldTheory.Dualizable

noncomputable section

namespace HigherFusion

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A)

/-- An object of a fusion category, by the class of its identity. -/
theorem mem_fusObjects_iff (x : (A.obj (1 : ℕ)).Obj) :
    (∃ Φ, IsFusionCat Φ ∧ IsEquivalentObj (A.obj (1 : ℕ)) (P.obj Φ) x) ↔
      idClass (SSet.π₀.mk x) ∈ fusEdges P := by
  constructor
  · rintro ⟨Φ, hΦ, h⟩
    rw [← (isEquivalentObj_iff_of_isCompleteNFoldSegal P.complete _ _).1 h]
    exact idClass_mem_fusEdges P hΦ
  · intro h
    obtain ⟨Φ, hΦ, e⟩ := exists_fusionCat_of_idClass_mem P h
    exact ⟨Φ, hΦ, (isEquivalentObj_iff_of_isCompleteNFoldSegal P.complete _ _).2 e⟩

/-- A 1-morphism of `Fus`, by its class. -/
theorem mem_fusArrows_iff (a : ((A.obj (1 : ℕ)).curry _⦋1⦌).Obj) :
    a ∈ fusArrows P ↔
      SSet.π₀.mk ((edgeLevelMap (A.obj (1 : ℕ))).app (op ⦋0⦌) a) ∈ fusEdges P := by
  constructor
  · rintro ⟨Φ, Ψ, M, hΦ, hΨ, hM, h⟩
    refine ⟨Φ, Ψ, M, hΦ, hΨ, hM, (π₀_mk_labelPoint P M).symm.trans ?_⟩
    exact π₀_mk_app_eq (edgeLevelMap (A.obj (1 : ℕ)))
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal
        (isCompleteNFoldSegal_firstArrows P.complete) _ _).1 h)
  · rintro ⟨Φ, Ψ, M, hΦ, hΨ, hM, h⟩
    refine mem_fusArrows_of_π₀_mk_eq P
      (f' := labelPoint P M) ⟨Φ, Ψ, M, hΦ, hΨ, hM, IsEquivalentObj.refl _ _⟩ ?_
    refine (isWeakEquivalence_of_isIso
      ((A.obj (1 : ℕ)).map (columnIndex.hom.app ⦋1⦌).op)).bijective_mapπ₀.1 ?_
    exact (SSet.mapπ₀_mk _ _).trans
      (((π₀_mk_labelPoint P M).trans h).trans (SSet.mapπ₀_mk _ _).symm)

/-- The points of `Fus` are those with all classes of 1-morphisms in its classes. -/
theorem mem_range_fusGamma_iff (m : SegalGamma) (K : (Fin 3 → SimplexCategory)ᵒᵖ)
    (z : ((A.obj m).obj K) _⦋0⦌) :
    z ∈ Set.range ((((fusGamma.ι P).app m).app K).app (op ⦋0⦌)) ↔
      HasEdgesIn (fusEdges P) m K z := by
  constructor
  · rintro ⟨⟨z, hz⟩, rfl⟩ g v
    have h := (hz g (𝟙 _)).2 ((columnIndex.inv.app ⦋1⦌ ≫ v).op : K ⟶ op _)
    simp only [CategoryTheory.Functor.map_id, types_id_apply] at h
    have h' := (mem_fusArrows_iff P _).1 h
    refine (congrArg (· ∈ fusEdges P) ?_).mp h'
    refine congrArg SSet.π₀.mk ?_
    refine (congrArg (fun t => t.app (op ⦋0⦌)
      (((A.obj m).map (columnIndex.inv.app ⦋1⦌ ≫ v).op).app (op ⦋0⦌) z))
        ((A.map g).naturality (columnIndex.hom.app ⦋1⦌).op)).symm.trans ?_
    refine congrArg (((A.map g).app (op edgeIndex)).app (op ⦋0⦌)) ?_
    refine (congrArg (fun t => t.app (op ⦋0⦌) z) ((A.obj m).map_comp
      (columnIndex.inv.app ⦋1⦌ ≫ v).op (columnIndex.hom.app ⦋1⦌).op)).symm.trans ?_
    exact congrArg (fun u : edgeIndex ⟶ K.unop => ((A.obj m).map u.op).app (op ⦋0⦌) z)
      (Iso.hom_inv_id_app_assoc columnIndex ⦋1⦌ v)
  · intro hz
    refine ⟨⟨z, fun g v => ?_⟩, rfl⟩
    obtain rfl : v = 𝟙 _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
    simp only [CategoryTheory.Functor.map_id, types_id_apply]
    refine ⟨fun φ => (mem_fusObjects_iff P _).2 ?_, fun φ => (mem_fusArrows_iff P _).2 ?_⟩
    · exact (edgeClass_toZero g φ.unop z) ▸ hz g (toZero edgeIndex ≫ φ.unop)
    · refine (congrArg (· ∈ fusEdges P) ?_).mp (hz g (columnIndex.hom.app ⦋1⦌ ≫ φ.unop))
      refine congrArg SSet.π₀.mk ?_
      refine (congrArg (((A.map g).app (op edgeIndex)).app (op ⦋0⦌))
        (congrArg (fun t => t.app (op ⦋0⦌) z)
          ((A.obj m).map_comp φ (columnIndex.hom.app ⦋1⦌).op))).trans ?_
      exact congrArg (fun t => t.app (op ⦋0⦌) (((A.obj m).map φ).app (op ⦋0⦌) z))
        ((A.map g).naturality (columnIndex.hom.app ⦋1⦌).op)

/-- The levels of `Fus` are unions of components. -/
theorem isComponentInclusion_fusGamma (m : SegalGamma) (K : (Fin 3 → SimplexCategory)ᵒᵖ) :
    IsComponentInclusion (((fusGamma.ι P).app m).app K) where
  injective l := fun _ _ h => Subtype.ext h
  mem_range {n} s w hw := by
    refine ⟨⟨s, fun g v => ?_⟩, rfl⟩
    obtain ⟨u, rfl⟩ : ∃ u, v = Quiver.Hom.op u := ⟨v.unop, rfl⟩
    rw [SimplexCategory.eq_const_of_zero w] at hw
    rw [SimplexCategory.eq_const_of_zero u]
    have h := (mem_range_fusGamma_iff P m K _).1 hw
    have hv : HasEdgesIn (fusEdges P) m K
        (((A.obj m).obj K).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (u.toOrderHom 0)).op s) :=
      fun g' e => (edgeClass_congr g' e
        (π₀_mk_vertex_eq (n := ⦋n⦌) s (u.toOrderHom 0) (w.toOrderHom 0))).symm ▸ h g' e
    obtain ⟨⟨z, hz⟩, e⟩ := (mem_range_fusGamma_iff P m K _).2 hv
    have := hz g (𝟙 _)
    simp only [CategoryTheory.Functor.map_id, types_id_apply] at this
    obtain rfl : z = _ := e
    exact this

/-- The inclusion of `Fus`, as a part on its classes. -/
theorem fusGamma_part (m : SegalGamma) (K : (Fin 3 → SimplexCategory)ᵒᵖ) :
    IsComponentInclusion (((fusGamma.ι P).app m).app K) ∧
      ∀ z, z ∈ Set.range ((((fusGamma.ι P).app m).app K).app (op ⦋0⦌)) ↔
        HasEdgesIn (fusEdges P) m K z :=
  ⟨isComponentInclusion_fusGamma P m K, mem_range_fusGamma_iff P m K⟩

end HigherFusion

end

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherFusion

open CategoryTheory Simplicial Opposite _root_.HigherCat HigherCat HigherCat.NUpleSimplicialSpace

open TensorCat TensorCat.TCPresentation _root_.FusionFieldTheory FusionFieldTheory
  FusionFieldTheory.Core

open _root_.FurtherTheory.FusionLoops.HigherCat.Bridge (π₀_mk_app_eq)

open _root_.FurtherTheory.FusionLoops.FusionFieldTheory.ZeroUniverse
  (isCompleteNFoldSegal_curry_obj)

open _root_.CobordismLow.DualLink (IsComponentInclusion)

noncomputable section

namespace HigherFusion

section Arrows

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{0} (n + 1)}

/-- A map sends the arrow underneath a point to the arrow underneath its image. -/
theorem homSpaceMapOfEq_comp_homSpaceArrow (f : X ⟶ Y) {x y : X.Obj} {x' y' : Y.Obj}
    (hx : objMap f x = x') (hy : objMap f y = y') :
    homSpaceMapOfEq f hx hy ≫ homSpaceArrow Y x' y' =
      homSpaceArrow X x y ≫ (curryMap f).app (op ⦋1⦌) := by
  subst hx hy
  exact NatTrans.ext (funext fun k => homSpaceMap_app_comp_fst f x y k)

end Arrows

end HigherFusion

end

end FurtherTheory.FusionLoops

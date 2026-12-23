/-
The class of the cube complex restricts to the class of the tower.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Norm.Restrict
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Step.RestrictClass
import Canon.Lemmas.RingTheory.CentralQuotientExt.Reduce

/-!
# The restricted class of the cube complex

Reading cycles and cochains along a numbering maps the short exact sequences of the cube complex
to those of the tower, so the restricted class of the cube complex, read along the numbering, is
the class of the tower.

## Main results

* `GarsideBaxter.FiniteGeneration.restrictClass_topClass`: the identification in the top degree.
-/

noncomputable section

universe u

open CategoryTheory Abelian
open Coalgebra (counit)
open Bialgebra (trivialModule trivialModuleEquiv moduleRep tensorObj tensorLeftMap tensorMap)
open scoped TensorProduct ModuleCat

namespace GarsideBaxter.FiniteGeneration

variable {k K H : Type u} [Field k] [Ring K] [HopfAlgebra k K] [Ring H] [HopfAlgebra k H]

/-- The scalar of an element of the trivial module is the same before and after restriction. -/
theorem trivialModuleEquiv_comapTrivialIso (ι : K →ₐc[k] H) (c : trivialModule k H) :
    trivialModuleEquiv k K ((comapTrivialIso ι).hom c) = trivialModuleEquiv k H c :=
  rfl

variable [Coalgebra.IsCocomm k H] [Coalgebra.IsCocomm k K] {Γ : Type u} [Group Γ] {I : Type u}
  [Fintype I] [DecidableEq I] [MulAction Γ I] {π : H →ₐc[k] MonoidAlgebra k Γ}
  (P : Augmented k H) (ι : K →ₐc[k] H) {M : ℕ} (o : I ≃ Fin M)

omit [Coalgebra.IsCocomm k H] [Coalgebra.IsCocomm k K] in
/-- A tower of `Ω` followed by a step and the inclusion. -/
theorem step_comp_towerInclusion (R : Augmented k K) (j : ℕ)
    (x : tensorObj k R.obj (tower k R.omega (trivialModule k K) j)) :
    R.towerInclusion j ((trivialTensor _).hom (tensorMap R.aug _ x)) =
      (trivialTensor _).hom (tensorMap R.aug _ (tensorLeftMap k R.obj (R.towerInclusion j) x)) := by
  have h₁ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (Bialgebra.tensorLeftMap_comp_trivialTensorIso (k := k) (R.towerInclusion j)))
    (tensorMap R.aug _ x)
  have h₂ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    ((Bialgebra.tensorLeftNatTrans k (R.towerInclusion j)).naturality R.aug)) x
  exact h₁.symm.trans (congrArg (fun q => (trivialTensor _).hom q) h₂)

omit [Coalgebra.IsCocomm k H] [DecidableEq I] in
/-- The empty tower reads the augmentation. -/
theorem positionRead_zero (z : ⨂[k] _ : I, P.obj) :
    positionRead P ι o 0 (Nat.zero_le M) z =
      (trivialModuleEquiv k K).symm (augPower I P.functional z) := by
  have key : positionRead P ι o 0 (Nat.zero_le M) =
      (trivialModuleEquiv k K).symm.toLinearMap ∘ₗ augPower I P.functional := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun p => ?_)
    refine (positionRead_tprod P ι o 0 (Nat.zero_le M) p).trans ?_
    show _ = (trivialModuleEquiv k K).symm (augPower I P.functional (PiTensorProduct.tprod k p))
    rw [augPower_tprod, Finset.filter_true_of_mem (fun m _ => Nat.zero_le _),
      Equiv.prod_comp o.symm fun i => P.functional (p i)]
    refine ((trivialModuleEquiv k K).symm.map_smul _ 1).symm.trans (congrArg _ ?_)
    exact mul_one _
  exact LinearMap.congr_fun key z

variable (hπ : ∀ a, π (ι a) = algebraMap k _ (counit (R := k) a))

/-- The first sequence of the cube complex maps to the first step of the tower. -/
def augSequenceMap (hπ : ∀ a, π (ι a) = algebraMap k _ (counit (R := k) a)) (h : 1 ≤ M) :
    (augSequence I π P).map (ModuleCat.restrictScalars (ringHomOf ι)) ⟶
      (P.restrict ι).stepSequence (trivialModule k K) where
  τ₁ := cycleToTower P ι o hπ 0 h
  τ₂ := cubeToMiddle P ι o hπ 0 h
  τ₃ := (comapTrivialIso ι).hom
  comm₁₂ := ModuleCat.hom_ext (LinearMap.ext fun z => by
    refine Module.Flat.lTensor_preserves_injective_linearMap (M := (P.restrict ι).obj)
      (((P.restrict ι).towerInclusion 0).hom.restrictScalars k)
      ((P.restrict ι).towerInclusion_injective 0) ?_
    exact (towerInclusion_cycleToTower P ι o hπ 0 h z).trans
      (tensorLeftMap_cubeToMiddle P ι o hπ 0 h (cyclesInclusion I π P 0 z)).symm)
  comm₂₃ := ModuleCat.hom_ext (LinearMap.ext fun x => by
    refine (step_comp_towerInclusion (P.restrict ι) 0 (cubeToMiddle P ι o hπ 0 h x)).trans ?_
    refine ((congrArg (fun q => (trivialTensor _).hom (tensorMap (P.restrict ι).aug _ q))
      (tensorLeftMap_cubeToMiddle P ι o hπ 0 h x)).trans
        ((step_positionRead P ι o 0 h _).trans (positionRead_zero P ι o _))).trans ?_
    refine (trivialModuleEquiv k K).injective ?_
    rw [LinearEquiv.apply_symm_apply]
    exact (trivialModuleEquiv_cubeAug I π P x).symm.trans
      (trivialModuleEquiv_comapTrivialIso ι (cubeAug I π P x)).symm)

/-- The sequences of the cube complex map to the steps of the tower. -/
def cycleSequenceMap (hπ : ∀ a, π (ι a) = algebraMap k _ (counit (R := k) a)) (j : ℕ)
    (h : j + 2 ≤ M) :
    (cycleSequence I π P j).map (ModuleCat.restrictScalars (ringHomOf ι)) ⟶
      (P.restrict ι).stepSequence (tower k (P.restrict ι).omega (trivialModule k K) (j + 1)) where
  τ₁ := cycleToTower P ι o hπ (j + 1) h
  τ₂ := cubeToMiddle P ι o hπ (j + 1) h
  τ₃ := cycleToTower P ι o hπ j (Nat.le_of_succ_le h)
  comm₁₂ := ModuleCat.hom_ext (LinearMap.ext fun z => by
    refine Module.Flat.lTensor_preserves_injective_linearMap (M := (P.restrict ι).obj)
      (((P.restrict ι).towerInclusion (j + 1)).hom.restrictScalars k)
      ((P.restrict ι).towerInclusion_injective (j + 1)) ?_
    exact (towerInclusion_cycleToTower P ι o hπ (j + 1) h z).trans
      (tensorLeftMap_cubeToMiddle P ι o hπ (j + 1) h (cyclesInclusion I π P (j + 1) z)).symm)
  comm₂₃ := ModuleCat.hom_ext (LinearMap.ext fun x => by
    refine (P.restrict ι).towerInclusion_injective (j + 1) ?_
    refine (step_comp_towerInclusion (P.restrict ι) (j + 1)
      (cubeToMiddle P ι o hπ (j + 1) h x)).trans ?_
    refine ((congrArg (fun q => (trivialTensor _).hom (tensorMap (P.restrict ι).aug _ q))
      (tensorLeftMap_cubeToMiddle P ι o hπ (j + 1) h x)).trans
        (step_positionRead P ι o (j + 1) h _)).trans ?_
    refine (cubeRead_cubeMap P ι o hπ j (Nat.le_of_succ_le h) x).symm.trans ?_
    refine Eq.trans ?_ (towerInclusion_cycleToTower P ι o hπ j (Nat.le_of_succ_le h)
      (cyclesProjection I π P j x)).symm
    exact congrArg _ (cyclesInclusion_projection I π P j x).symm)

/-- The restricted class of the cube complex, read along the numbering. -/
theorem restrictClass_cubeClass : ∀ (j : ℕ) (h : j + 1 ≤ M),
    (restrictClass ι (cubeClass I π P j)).comp (Ext.mk₀ (cycleToTower P ι o hπ j h))
        (add_zero (j + 1)) =
      (P.restrict ι).towerClass (trivialModule k K) (j + 1)
  | 0, h => by
    have hn := ShortComplex.ShortExact.extClass_naturality
      ((augSequence_shortExact I π P).map_of_exact (ModuleCat.restrictScalars (ringHomOf ι)))
      ((P.restrict ι).stepSequence_shortExact (trivialModule k K))
      (augSequenceMap P ι o hπ h)
    rw [restrictClass, cubeClass, Ext.mapExactFunctor_extClass]
    refine (Ext.comp_assoc_of_third_deg_zero _ _ _ _).trans 
      ((congrArg (fun e => (Ext.mk₀ (comapTrivialIso ι).inv).comp e (zero_add 1)) hn).trans ?_)
    show (Ext.mk₀ (comapTrivialIso ι).inv).comp
      ((Ext.mk₀ (comapTrivialIso ι).hom).comp _ _) _ = _
    rw [Ext.mk₀_comp_mk₀_assoc, Iso.inv_hom_id]
    rfl
  | j + 1, h => by
    have hn := ShortComplex.ShortExact.extClass_naturality
      ((cycleSequence_shortExact I π P j).map_of_exact (ModuleCat.restrictScalars (ringHomOf ι)))
      ((P.restrict ι).stepSequence_shortExact _) (cycleSequenceMap P ι o hπ j h)
    rw [cubeClass, restrictClass_comp, Ext.mapExactFunctor_extClass]
    refine (Ext.comp_assoc_of_third_deg_zero _ _ _ _).trans 
      ((congrArg (fun e => (restrictClass ι (cubeClass I π P j)).comp e rfl) hn).trans ?_)
    show (restrictClass ι _).comp ((Ext.mk₀ (cycleToTower P ι o hπ j _)).comp _ _) _ = _
    rw [← Ext.comp_assoc _ _ _ (add_zero (j + 1)) (zero_add 1) (by omega),
      restrictClass_cubeClass j (Nat.le_of_succ_le h)]
    rfl

/-- The cochains of top degree read into the tower of `Ω`. -/
def topRead (hπ : ∀ a, π (ι a) = algebraMap k _ (counit (R := k) a)) (j : ℕ) (h : j + 1 ≤ M) :
    (ModuleCat.restrictScalars (ringHomOf ι)).obj (cubeObj I π P (j + 1)) ⟶
      tower k (P.restrict ι).omega (trivialModule k K) (j + 1) :=
  (ModuleCat.restrictScalars (ringHomOf ι)).map (cyclesProjection I π P j) ≫
    cycleToTower P ι o hπ j h

/-- The inclusion after reading the top degree. -/
theorem towerInclusion_topRead (j : ℕ) (h : j + 1 ≤ M) (x : cubeObj I π P (j + 1)) :
    (P.restrict ι).towerInclusion (j + 1) (topRead P ι o hπ j h x) =
      cubeRead P ι o hπ (j + 1) (j + 1) h x := by
  refine (towerInclusion_cycleToTower P ι o hπ j h (cyclesProjection I π P j x)).trans ?_
  rw [cyclesInclusion_projection, cubeRead_cubeMap P ι o hπ j h x]

/-- **The restricted top class is the class of the tower.** -/
theorem restrictClass_topClass {j : ℕ} (hj : Fintype.card I = j + 1) (h : j + 1 ≤ M) :
    (restrictClass ι (topClass I π P hj)).comp (Ext.mk₀ (topRead P ι o hπ j h))
        (add_zero (j + 1)) =
      (P.restrict ι).towerClass (trivialModule k K) (j + 1) := by
  rw [topClass, restrictClass_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀, topRead, ← Category.assoc, ← Functor.map_comp]
  refine Eq.trans (congrArg (fun f => (restrictClass ι (cubeClass I π P j)).comp (Ext.mk₀ f)
    (add_zero (j + 1))) ?_) (restrictClass_cubeClass P ι o hπ j h)
  refine (congrArg (fun f => (ModuleCat.restrictScalars (ringHomOf ι)).map f ≫ _) ?_).trans
    (by rw [CategoryTheory.Functor.map_id, Category.id_comp])
  exact ModuleCat.hom_ext (LinearMap.ext fun z =>
    (LinearEquiv.ofBijective _ _).apply_symm_apply z)

end GarsideBaxter.FiniteGeneration

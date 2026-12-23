import Canon.LanglandsStatement.HeckeActionOperad.ModuleObject
import Canon.LanglandsStatement.LanglandsFunctor
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.LanglandsTheory.Family.LiftableArrow
import Canon.Lemmas.LanglandsTheory.SpectralFibration.ModuleTransport
import Canon.Lemmas.LanglandsTheory.Sections.Fibres.WithoutPoints

/-!
# The module position of a tuple without points

A tuple without points has an arrow of operations from the identity of the module without labels to
the identity at its module position: the scalars come from nothing and are forgotten.  The spectral
spaces cannot see this arrow and those of the point are the dg algebras, so pullback from the point
has a right adjoint at the module position of the tuple when it has one at the module alone.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.4.

## Main results

* `LanglandsTheory.Sections.withoutPointsHom`: maps of tuples without points from maps of scalars.
* `LanglandsTheory.Sections.exists_rightAdjoint_positionPullback_of_moduleObject`: the adjoint.
-/

universe u w

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite MonoidalCategory SSet
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement
  LanglandsStatement.HeckeActionOperad LanglandsSpectral

noncomputable section

namespace LanglandsTheory.Sections

section Maps

variable {X Y : HeckeActionOperad.{w}}

/-- The map of tuples without points and labels of a map of their scalars. -/
def withoutPointsHom (hX : X.points.index.card = 0) (hY : Y.points.index.card = 0)
    (hs : X.size = 0) (g : X.scalars ⟶ Y.scalars) : X ⟶ Y where
  points :=
    { index := fun _ => none
      label := fun a => (Fin.cast hX a).elim0
      reflects := fun a => (Fin.cast hX a).elim0
      isHecke_eq_false := fun a => (Fin.cast hX a).elim0
      exists_eq_label := fun b => (Fin.cast hY b).elim0
      before := fun _ _ _ _ => False
      before_congr := fun _ _ _ _ => rfl
      meets_of_before := fun _ _ _ _ h => h.elim
      acyclic := fun a => (Fin.cast hX a).elim0
      before_trans := fun _ _ _ _ _ h => h.elim
      before_total := fun b => (Fin.cast hY b).elim0 }
  scalars := g
  act := fun _ => none
  index_of_act := fun a => (Fin.cast hX a).elim0
  cluster_of_act := fun a => (Fin.cast hX a).elim0
  label := fun i => (Fin.cast hs i).elim0
  before := fun _ _ => False
  acting_of_before := fun _ _ h => h.elim
  before_irrefl := fun _ h => h
  before_trans := fun _ _ _ h => h.elim
  before_total := fun a => (Fin.cast hX a).elim0

/-- The module without labels has one map to itself. -/
theorem eq_id_of_moduleObject (f : moduleObject.{w} 0 ⟶ moduleObject 0) : f = 𝟙 _ :=
  Hom.ext_of (FactorisationOperad.Hom.ext (funext fun (a : Fin 0) => a.elim0)
    (Function.hfunext rfl fun (a : Fin 0) => a.elim0) (funext fun (b : Fin 0) => b.elim0))
    (funext fun (a : Fin 0) => a.elim0) (fun (a : Fin 0) => a.elim0)
    (funext fun (a : Fin 0) => a.elim0) fun (a : Fin 0) => a.elim0

end Maps

/-- The arrow from the identity of the module without labels to the identity at the module
position of a tuple without points. -/
def moduleArrow (Y : HeckeActionOperad.{u + 1}) (hY : Y.points.index.card = 0) (hs : Y.size = 0) :
    moduleIdentity.{u} ⟶ Operation.identity Y (modulePosition Y) where
  pre := withoutPointsHom rfl hY rfl fun a => a.elim0
  post := withoutPointsHom hY rfl hs fun _ => none
  fac := eq_id_of_moduleObject _
  map_root := by
    change positionsMap _ _ = _
    rw [positionsMap, Fin.addCases_right, MarkedPos.keepMap, Fin.lastCases_last]
    rfl

/-- The one input at a position of a tuple. -/
theorem toFinPtd_positionPart {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}}
    (σ₀ : ComposableArrows O 0) (r : Fin (π.obj (σ₀.obj 0)).card) :
    (SubOperation.toFinPtd (constantChain σ₀ 0)).obj (positionPart σ₀ r) = FinPtd.of 1 := by
  refine congrArg FinPtd.of (Finset.card_eq_one.2 ⟨r, ?_⟩)
  ext a
  refine SubOperation.mem_leaves.trans (Iff.trans ?_ Finset.mem_singleton.symm)
  have e : positionMap π ((constantChain σ₀ 0).map (homOfLE (positionPart σ₀ r).le_last)) a =
      some a :=
    congrFun ((congrArg (positionMap π) ((constantChain σ₀ 0).map_id _)).trans
      (positionMap_id π _)) a
  exact ⟨fun h => Option.some_injective _ (e.symm.trans h), fun h => e.trans (congrArg some h)⟩

/-- The base of the sections at a position: the base of the points and one input. -/
theorem positionBase_eq {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B W : SSet.{w}}
    (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) (σ₀ : ComposableArrows O 0)
    (r : Fin (π.obj (σ₀.obj 0)).card) :
    positionBase ω β σ₀ r = operationPoints.base ω β (positionOperation σ₀ r) ≫
      lift (𝟙 B) (SSet.const (nerveEquiv.symm (FinPtd.of 1)) : B ⟶ NFin.{w}) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp only [positionBase, toParts, vertexBase, partPoints.base, Category.assoc, lift_fst,
      pullback.lift_snd_assoc, Category.comp_id]
  · simp only [positionBase, toParts, vertexBase, partPoints.base, Category.assoc, lift_snd]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans ?_)
    refine (congrArg (· ≫ _) (SSet.comp_const _ _)).trans ((SSet.const_comp _ _).trans ?_)
    refine Eq.trans (congrArg SSet.const ?_)
      ((congrArg (_ ≫ ·) (SSet.comp_const _ _)).trans (SSet.comp_const _ _)).symm
    exact ComposableArrows.ext₀ (toFinPtd_positionPart σ₀ r)

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

omit [CharZero k] in
/-- The points over an operation are the dg algebras. -/
theorem isIso_operationPoints_base_point (ρ : HeckeOperation.{u}) :
    IsIso (operationPoints.base (pointOperations k) (pointAlgebras k) ρ) :=
  MorphismProperty.of_isPullback (P := MorphismProperty.isomorphisms _)
    (isPullback_operationPoints (pointOperations k) (pointAlgebras k) ρ)
    (inferInstanceAs (IsIso (pointPairsIso k).hom))

variable [Quasicategory (DGAlgebra k ⊗ NFin.{u + 1})] [InnerFibration (moduleFamilyProj k)]

/-- **A right adjoint at the module position of a tuple without points, from one at the module
alone.** -/
theorem exists_rightAdjoint_positionPullback_of_moduleObject
    (σ₀ : ComposableArrows HeckeActionOperad.{u + 1} 0) (hpts : (σ₀.obj 0).points.index.card = 0)
    (hsize : (σ₀.obj 0).size = 0)
    (h : ∃ G, Nonempty (InfinityCat.Adjunction (positionPullback X W
      (ComposableArrows.mk₀ (moduleObject.{u + 1} 0)) (modulePosition _)) G)) :
    ∃ G, Nonempty (InfinityCat.Adjunction
      (positionPullback X W σ₀ (modulePosition (σ₀.obj 0))) G) := by
  obtain ⟨G₀, ⟨adj⟩⟩ := h
  let σ₁ : ComposableArrows HeckeActionOperad.{u + 1} 0 :=
    ComposableArrows.mk₀ (moduleObject.{u + 1} 0)
  let ρ := positionOperation σ₀ (modulePosition (σ₀.obj 0))
  let ρ₁ := positionOperation σ₁ (modulePosition (σ₁.obj 0))
  let f : ρ₁ ⟶ ρ := eqToHom (positionOperation_eq_identity σ₁ _) ≫
    moduleArrow (σ₀.obj 0) hpts hsize ≫ eqToHom (positionOperation_eq_identity σ₀ _).symm
  have hρ : ∀ {Y : HeckeActionOperad.{u + 1}}, Y.size = 0 → ∀ a : HeckeOperation.{u},
      a = Operation.identity Y (modulePosition Y) → outputSlot a = .module ∧ a.tgt.size = 0 := by
    rintro Y hY a rfl
    exact ⟨(slot_natAdd _).trans Fin.lastCases_last, hY⟩
  obtain ⟨hρ₁, hs₁⟩ := hρ (Y := σ₁.obj 0) rfl ρ₁ (positionOperation_eq_identity σ₁ _)
  obtain ⟨hρ₀, hs₀⟩ := hρ hsize ρ (positionOperation_eq_identity σ₀ _)
  have := quasicategory_dgAlgebra k
  let v : DGAlgebra k ⟶ DGAlgebra k ⊗ NFin.{u + 1} :=
    lift (𝟙 _) (SSet.const (nerveEquiv.symm (FinPtd.of 1)))
  let ωS := SpectralFibration.dgOperations X W
  let βS := SpectralFibration.dgAlgebrasOf X W
  -- the transports
  obtain ⟨T, H, hH, hHβ, hH₀, hH₁⟩ :=
    exists_arrowPushforward (ω := ωS) (β := βS) f
      (SpectralFibration.leftFibrations_dgPointsOver X W)
  have hT : T ≫ operationPoints.base ωS βS ρ = operationPoints.base ωS βS ρ₁ := by
    rw [← reassoc_of% hH₁, hHβ, ι₁_fst_assoc]
  have := isIso_operationPoints_base_point (k := k) ρ
  have := isIso_operationPoints_base_point (k := k) ρ₁
  let T' := operationPoints.base (pointOperations k) (pointAlgebras k) ρ₁ ≫
    inv (operationPoints.base (pointOperations k) (pointAlgebras k) ρ)
  have hT' : T' ≫ operationPoints.base (pointOperations k) (pointAlgebras k) ρ =
      operationPoints.base (pointOperations k) (pointAlgebras k) ρ₁ := by simp [T']
  have hdS : MarkedPair.Descends (moduleFamilyProj k) (operationPoints.base ωS βS ρ ≫ v) T :=
    SpectralFibration.descends_module ‹_› v f hρ₁ hρ₀ hs₁ hs₀ T hT H hH hHβ hH₀ hH₁
  have hdP : MarkedPair.Descends (moduleFamilyProj k)
      (positionBase (pointOperations k) (pointAlgebras k) σ₀ (modulePosition (σ₀.obj 0))) T' :=
    MarkedPair.descends_of_isIso ‹_› T'
  have hS : T ≫ positionBase ωS βS σ₀ (modulePosition (σ₀.obj 0)) =
      positionBase ωS βS σ₁ (modulePosition (σ₁.obj 0)) := by
    refine (congrArg (T ≫ ·) (positionBase_eq ωS βS σ₀ _)).trans
      (Eq.trans ?_ (positionBase_eq ωS βS σ₁ _).symm)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ v) hT)
  have hP : T' ≫ positionBase (pointOperations k) (pointAlgebras k) σ₀
        (modulePosition (σ₀.obj 0)) =
      positionBase (pointOperations k) (pointAlgebras k) σ₁ (modulePosition (σ₁.obj 0)) := by
    refine (congrArg (T' ≫ ·) (positionBase_eq _ _ σ₀ _)).trans
      (Eq.trans ?_ (positionBase_eq _ _ σ₁ _).symm)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ v) hT')
  rw [← positionBase_eq] at hdS
  refine exists_rightAdjoint_of_equivalence (positionPullback X W σ₀ _) adj
    (ΦC := restrictionFunctor T' hP) (ΦD := restrictionFunctor T hS)
    ((MarkedPair.descends_iff_isEquivalence hP).1 hdP)
    ((MarkedPair.descends_iff_isEquivalence hS).1 hdS) ?_
  -- the square commutes: the points of the point are the dg algebras
  refine (congrArg (AreNaturallyEquivalent · _) ?_).mpr (areNaturallyEquivalent_refl _)
  simp only [ObjectProperty.homMk_hom]
  rw [MarkedPair.restriction_comp, MarkedPair.restriction_comp]
  congr 1
  rw [← cancel_mono (operationPoints.base (pointOperations k) (pointAlgebras k) ρ)]
  have hg : ∀ σ : ComposableArrows HeckeActionOperad.{u + 1} 0,
      mapPosition σ (toPointMap X W) (toPointMap_operations X W) (modulePosition (σ.obj 0)) ≫
        operationPoints.base (pointOperations k) (pointAlgebras k) _ =
      operationPoints.base ωS βS (positionOperation σ (modulePosition (σ.obj 0))) := fun σ => by
    rw [mapPosition, operationPoints.base, pullback.lift_snd_assoc, Category.assoc,
      toPointMap_algebras]
  exact (Category.assoc _ _ _).trans ((congrArg (T ≫ ·) (hg σ₀)).trans (hT.trans
    (((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hT').trans (hg σ₁))).symm)))

end LanglandsTheory.Sections

end

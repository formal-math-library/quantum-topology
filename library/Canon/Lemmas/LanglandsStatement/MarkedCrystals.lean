import Canon.LanglandsStatement.GlobalAutomorphicFamily
import Canon.LanglandsStatement.PerverseCrystal
import Canon.Lemmas.DerivedGeometry.NegatedSheavesEdge
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Forgetting.CartesianChains
import Canon.Lemmas.LanglandsStatement.GlobalDgPoints
import Canon.Lemmas.SatakeTheory.ModuleFibre.CurveFunctors

/-!
# Crystals on bundles with marked points as sheaves over the module

The chains of the automorphic spaces over an operation with the module as output are chains on the
curve, so the dg points over it go to those of every prestack that such chains map to.  For the
identity of the module with `m` labels this is the prestack of bundles with a root and `m` points of
the curve, and its crystals are sheaves over the module.

## Main results

* `LanglandsStatement.exists_toDgPoints`: the map of dg points.
* `LanglandsStatement.exists_sheaf_of_markedCrystal`: the sheaves.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory
open LanglandsSpectral (operationPoints)
open LanglandsTheory.Hecke (rootedCurveBase rootedCurveFibre)

noncomputable section

namespace LanglandsStatement

/-- A map to the nerve of `E` whose vertices and edges come from `D` comes from the nerve of `D`. -/
theorem exists_comp_nerveMap {D E : Type (u + 1)} [Category.{u} D] [Category.{u} E] (J : D ⥤ E)
    [J.Faithful] (hJ : Function.Injective J.obj) {T : SSet.{u + 1}} (t : T ⟶ nerve E)
    (h₀ : ∀ x : T _⦋0⦌, ∃ y, (nerveMap J).app _ y = t.app _ x)
    (h₁ : ∀ x : T _⦋1⦌, ∃ y, (nerveMap J).app _ y = t.app _ x) :
    ∃ s : T ⟶ nerve D, s ≫ nerveMap J = t := by
  have := isIso_lift_nerveMap J hJ (SSet.Subcomplex.range t ⊔ SSet.Subcomplex.range (nerveMap J))
    le_sup_right (by rintro _ (⟨x, rfl⟩ | h); exacts [h₀ x, h])
    (by rintro _ (⟨x, rfl⟩ | h); exacts [h₁ x, h])
  refine ⟨SSet.Subcomplex.lift t le_sup_left ≫
    inv (SSet.Subcomplex.lift (nerveMap J) le_sup_right), (Category.assoc _ _ _).trans ?_⟩
  rw [(IsIso.inv_comp_eq _).2 (SSet.Subcomplex.lift_ι _ _).symm, SSet.Subcomplex.lift_ι]

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}

/-- The chains of a simplex of points over an operation lie over it and over the reduced quotients
of the algebras. -/
theorem operationPoints_chains {ρ : HeckeOperation.{u}} {d : SimplexCategoryᵒᵖ}
    (x : (operationPoints (globalOperations χ hχ) ρ).obj d) :
    ((pullback.snd _ _ ≫ pullback.fst _ _ ≫ globalAutomorphicPoints.toChains χ hχ).app d x :
        ComposableArrows (HeckeChain χ hχ) _) ⋙ HeckeChain.toBase χ hχ =
      ((Functor.const _).obj ρ : ComposableArrows HeckeOperation.{u} _).prod'
        ((pullback.snd _ _ ≫ pullback.fst _ _ ≫ globalAutomorphicPoints.toAlgebras χ hχ ≫
          animatedAlgebras.reducedPiZero k).app d x) := by
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := (SSet.const (nerveEquiv.symm ρ) : Δ[0] ⟶ nerve HeckeOperation.{u}))
    (g := globalOperations χ hχ)) d) x
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := reducedHeckeChains (k := k)) (g := nerveMap (HeckeChain.toBase χ hχ))) d)
    ((pullback.snd _ _ ≫ pullback.fst _ _ :
      operationPoints (globalOperations χ hχ) ρ ⟶ (globalAutomorphicPoints χ hχ).left).app d x)
  exact h₂.symm.trans
    (congrArg (fun z : ComposableArrows HeckeOperation.{u} _ => z.prod' _) h₁.symm)

/-- The chains on the curve over an operation, among all chains. -/
abbrev curveChains (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
    (ρ : ModuleOperation.{u + 1}) :
    (rootedCurveBase L ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ ⥤ HeckeChain χ hχ :=
  Functor.Fiber.fiberInclusion ⋙ Collage.inclLeft (P := partMaps χ hχ)

/-- The chains of the points over an operation with the module as output are chains on the
curve. -/
theorem exists_curveChains (ρ : ModuleOperation.{u + 1}) :
    ∃ s : operationPoints (globalOperations χ hχ) (ModuleOperation.toOperation.obj ρ) ⟶
        nerve ((rootedCurveBase L ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ),
      s ≫ nerveMap (curveChains χ hχ ρ) =
        pullback.snd _ _ ≫ pullback.fst _ _ ≫ globalAutomorphicPoints.toChains χ hχ := by
  have : (Collage.inclLeft (P := partMaps χ hχ)).Faithful := ⟨fun h => h⟩
  have : ModuleOperation.toOperation.{u + 1}.Faithful := ⟨fun h => h⟩
  refine exists_comp_nerveMap (curveChains χ hχ ρ) (fun a b h => Subtype.ext (Collage.left.inj h)) _
    (fun x => ?_) fun x => ?_
  · obtain ⟨A, h, hA⟩ := LanglandsTheory.exists_left_of_module χ hχ _ ρ
      (congrArg (fun c => (c.obj 0).1) (operationPoints_chains x))
    exact ⟨ComposableArrows.mk₀ ⟨A, hA⟩, ComposableArrows.ext₀ h.symm⟩
  · obtain ⟨a, b, f, hf⟩ := ComposableArrows.mk₁_surjective ((pullback.snd _ _ ≫ pullback.fst _ _ ≫
      globalAutomorphicPoints.toChains χ hχ).app _ x : ComposableArrows (HeckeChain χ hχ) 1)
    have hx : ComposableArrows.mk₁ f ⋙ HeckeChain.toBase χ hχ ⋙ CategoryTheory.Prod.fst _ _ =
        (Functor.const _).obj (ModuleOperation.toOperation.obj ρ) :=
      hf ▸ congrArg (· ⋙ CategoryTheory.Prod.fst _ _) (operationPoints_chains x)
    obtain ⟨A, rfl, hA⟩ := LanglandsTheory.exists_left_of_module χ hχ a ρ
      (CategoryTheory.Functor.congr_obj hx 0)
    obtain ⟨B, rfl, hB⟩ := LanglandsTheory.exists_left_of_module χ hχ b ρ
      (CategoryTheory.Functor.congr_obj hx 1)
    let F := rootedCurveBase L ⋙ CategoryTheory.Prod.fst _ _
    let g : A ⟶ B := f
    have hg : F.map g = eqToHom (hA.trans hB.symm) :=
      ModuleOperation.toOperation.map_injective (((CategoryTheory.Functor.congr_hom hx
        (homOfLE (Nat.zero_le 1) : (0 : Fin 2) ⟶ 1)).trans (by simp; rfl)).trans
          (eqToHom_map ModuleOperation.toOperation _).symm)
    let m : Functor.Fiber.mk hA ⟶ Functor.Fiber.mk hB :=
      ⟨g, IsHomLift.of_fac' F _ _ hA hB (hg.trans ((eqToHom_trans _ _).symm.trans
        (congrArg (eqToHom hA ≫ ·) (Category.id_comp _).symm)))⟩
    exact ⟨ComposableArrows.mk₁ m, (nerveMap_mk₁ (curveChains χ hχ ρ) m).trans hf.symm⟩

/-- **The dg points over an operation** with the module as output go to those of every prestack that
its chains map to. -/
theorem exists_toDgPoints {ρ : ModuleOperation.{u + 1}} {Z : ClassicalPrestack k}
    (Φ : (rootedCurveFibre L ρ).toBasedCategory ⥤ᵇ Z.toBasedCategory) :
    ∃ j : operationPoints (globalOperations χ hχ) (ModuleOperation.toOperation.obj ρ) ⟶
        (Prestack.dgPoints Z.deRham : SSet.{u + 1}),
      j ≫ Prestack.dgPoints.algebra Z.deRham = pullback.snd _ _ ≫ pullback.snd _ _ ∧
      ∀ y : (operationPoints (globalOperations χ hχ) (ModuleOperation.toOperation.obj ρ)) _⦋0⦌,
        ∃ a : (rootedCurveFibre L ρ).obj, (pullback.snd _ _ ≫ pullback.fst _ _ ≫
            globalAutomorphicPoints.toChains χ hχ).app _ y =
              ComposableArrows.mk₀ (Collage.left a.1) ∧
          deRhamPointObject Z (j.app _ y) = Φ.obj a := by
  obtain ⟨s, hs⟩ := exists_curveChains (χ := χ) (hχ := hχ) ρ
  let T := operationPoints (globalOperations χ hχ) (ModuleOperation.toOperation.obj ρ)
  let q : T ⟶ Z.points := (show T ⟶ (rootedCurveFibre L ρ).points from s) ≫
    ClassicalPrestack.pointsMap Φ
  have hr : SSet.Subcomplex.range (lift q (pullback.snd _ _ ≫ pullback.fst _ _ ≫
      globalAutomorphicPoints.toAlgebras χ hχ)) ≤
        DerivedGeometry.fibreProduct Z.pointsProjection (animatedAlgebras.reducedPiZero k) := by
    rintro d _ ⟨x, rfl⟩
    let c : ComposableArrows (rootedCurveFibre L ρ).obj d.unop.len := s.app d x
    have h₁ : c ⋙ curveChains χ hχ ρ = _ := ConcreteCategory.congr_hom (NatTrans.congr_app hs d) x
    refine Eq.trans (b := c ⋙ (rootedCurveFibre L ρ).p) (congrArg (c ⋙ ·) Φ.w) ?_
    exact (congrArg (· ⋙ HeckeChain.toBase χ hχ ⋙ CategoryTheory.Prod.snd _ _) h₁).trans
      (congrArg (· ⋙ CategoryTheory.Prod.snd _ _) (operationPoints_chains x))
  refine ⟨toDgPoints (SSet.Subcomplex.lift _ hr) (pullback.snd _ _ ≫ pullback.snd _ _) ?_, ?_,
    fun y => ?_⟩
  · refine (SSet.Subcomplex.lift_ι_assoc _ _ _).trans ?_
    rw [lift_snd, Category.assoc]
    exact congrArg (_ ≫ ·) pullback.condition
  · dsimp only [toDgPoints, Prestack.dgPoints.algebra]
    erw [SSet.Subcomplex.lift_ι_assoc, lift_snd]
  · let c : ComposableArrows (rootedCurveFibre L ρ).obj 0 := s.app _ y
    have h : c ⋙ curveChains χ hχ ρ = ComposableArrows.mk₀ (Collage.left c.left.1) :=
      ComposableArrows.ext₀ rfl
    exact ⟨c.left, (ConcreteCategory.congr_hom (NatTrans.congr_app hs _) y).symm.trans h, rfl⟩

omit [Algebra.FiniteType k H] in
/-- The root of a chain at the start and its points of the curve. -/
theorem cutTuple_start {ρ : ModuleOperation.{u + 1}} (A : RootedGlobalChain.{u, u + 1} L)
    (hA : A.chain.operation = ρ) :
    let P := (SatakeTheory.ModuleFibre.cutTuple L (GlobalCut.start ρ)).obj ⟨A, hA⟩
    P.fst = A.rootPoint (GlobalCut.start A.chain.operation) ∧
      ∃ h : ρ.tgt.size = A.chain.operation.tgt.size,
        P.snd = ⟨A.chain.algebra, fun i => A.chain.points (i.down.cast h)⟩ := by
  subst hA
  exact ⟨congrArg A.rootPoint (Subtype.ext (GlobalNode.lift_id _)), rfl, rfl⟩

variable [CharZero k]

/-- **Crystals on the bundles with a root and `m` points of the curve are sheaves over the module**
with `m` labels: the module at a chain is the value at its bundle, root and points. -/
theorem exists_sheaf_of_markedCrystal {m : ℕ} (F : (Prestack.QCoh ((squareRootGerbe L).prod
      (pointsStack X (ULift.{u} (Fin m)))).deRham : SSet.{u + 1}) _⦋0⦌) :
    ∃ x : (globalHeckeSheaves χ hχ) _⦋0⦌,
      x.1 = ComposableArrows.mk₀ (HeckeActionOperad.moduleObject m) ∧
      ∀ (w : (partPoints (globalOperations χ hχ) x.1) _⦋0⦌) (A : RootedGlobalChain.{u, u + 1} L),
        let e := (pullback.snd _ (globalOperations χ hχ)).app _ w
        (globalAutomorphicPoints.toChains χ hχ).app _
            ((pullback.fst (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app _ e) =
              ComposableArrows.mk₀ (Collage.left A) →
        ∃ z : (Prestack.dgPoints ((squareRootGerbe L).prod
            (pointsStack X (ULift.{u} (Fin m)))).deRham : SSet.{u + 1}) _⦋0⦌,
          x.2.1.app _ w = (Prestack.sectionMap _ F).app _ z ∧
          (Prestack.dgPoints.algebra _).app _ z =
            (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app _ e ∧
          (deRhamPointObject _ z).fst = A.rootPoint (GlobalCut.start A.chain.operation) ∧
          ∃ h : m = A.chain.operation.tgt.size, (deRhamPointObject _ z).snd =
            ⟨A.chain.algebra, fun i => A.chain.points (i.down.cast h)⟩ := by
  let ρ : ModuleOperation.{u + 1} :=
    ⟨HeckeActionOperad.moduleObject m, HeckeActionOperad.moduleObject m, 𝟙 _⟩
  obtain ⟨j, hj, hΦ⟩ := exists_toDgPoints (χ := χ) (hχ := hχ)
    (SatakeTheory.ModuleFibre.cutTuple L (GlobalCut.start ρ))
  have hr : ∀ s : Fin (HeckeActionOperad.moduleObject.{u + 1} m).positions,
      s = ModuleOperation.modulePosition _ := fun s => Subsingleton.elim (α := Fin 1) s _
  refine ⟨(correspondenceFamily.ofSections hr (globalOperations χ hχ)
    (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) (moduleFamilyProj k)
    (Prestack.dgPoints.algebra _) j hj).app _ F, rfl, fun w A hw => ?_⟩
  let y : (operationPoints (globalOperations χ hχ) (ModuleOperation.toOperation.obj ρ)) _⦋0⦌ :=
    (partPoints.toIdentity hr (globalOperations χ hχ) 0).app _ w
  have h : partPoints.toIdentity hr (globalOperations χ hχ) 0 ≫ pullback.snd _ _ =
      pullback.snd _ _ := pullback.lift_snd _ _ _
  have hy : (pullback.snd (SSet.const (nerveEquiv.symm (ModuleOperation.toOperation.obj ρ)))
      (globalOperations χ hχ)).app _ y = (pullback.snd _ (globalOperations χ hχ)).app _ w :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h _) w
  obtain ⟨⟨B, hB⟩, hB', hz⟩ := hΦ y
  obtain rfl : B = A := Collage.left.inj (congrArg ComposableArrows.left
    (hB'.symm.trans ((congrArg ((pullback.fst (globalAutomorphicPoints.toAlgebras χ hχ)
      (toAnimated k) ≫ globalAutomorphicPoints.toChains χ hχ).app (op ⦋0⦌)) hy).trans hw)))
  obtain ⟨h₁, h₂, h₃⟩ := cutTuple_start B hB
  refine ⟨j.app _ y, ?_, ?_, (congrArg _ hz).trans h₁, h₂, (congrArg _ hz).trans h₃⟩
  · rw [Prestack.sectionMap_eq_qcohFamily]
    exact congrArg (fun θ : ⦋0⦌ ⟶ ⦋0⦌ => (Prestack.qcohFamily _).app _
      (j.app _ y, (Prestack.QCoh _ : SSet.{u + 1}).map θ.op F)) (Subsingleton.elim _ _)
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hj _) y).trans (congrArg
      ((pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app (op ⦋0⦌)) hy)

end LanglandsStatement

end

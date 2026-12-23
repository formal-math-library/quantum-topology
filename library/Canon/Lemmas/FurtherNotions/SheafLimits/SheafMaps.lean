import Canon.DerivedGeometry.SheafModule.Basic
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.DerivedGeometry.LinearSheaves.Module
import Canon.Lemmas.InfinityCat.CoCartesianSectionsInitial

/-!
# Maps to the sheaves on a prestack, as families of modules

A map to the quasi-coherent sheaves on a prestack `Y`, as a module over the sheaves on the point, is
a family of edges of tuples of modules at the dg points of `Y`, with the marked sets over which the
tuples lie and the sheaves on the point that act.

## Main definitions and results

* `FurtherNotions.SheafLimits.modulesOf`: the family of a map.
* `FurtherNotions.SheafLimits.sheafModule_hom_ext`, `FurtherNotions.SheafLimits.exists_hom_sheafModule`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace FurtherNotions.SheafLimits

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k} {T : SSet.{u + 1}}

attribute [local instance] quasicategory_dgAlgebra

/-- The edge of sheaves that a map to the sheaves on `Y`, as a module, gives. -/
def sheavesOf (H : T ⟶ sheafModule Y) : Δ[1] ⊗ T ⟶ (QCohTensor Y : SSet.{u + 1}) :=
  MonoidalClosed.uncurry (H ≫ pullback.fst _ _ ≫ selfModule.arrow (qcohProj Y))

/-- The edges of tuples of modules at the dg points of `Y` that a map to the sheaves on `Y`, as a
module, gives. -/
def modulesOf (H : T ⟶ sheafModule Y) :
    (dgPoints Y : SSet.{u + 1}) ⊗ (Δ[1] ⊗ T) ⟶ moduleFamily k :=
  MonoidalClosed.uncurry (sheavesOf H ≫ (QCohTensor Y).ι ≫ fst _ _)

/-- The edge of sheaves lies over the edge that forgets the marked point. -/
theorem sheavesOf_comp (H : T ⟶ sheafModule Y) : sheavesOf H ≫ qcohProj Y =
    MonoidalClosed.uncurry ((H ≫ functorModule.toBase (qcohProj Y) (pullback (toPoint Y))) ≫
      NMarked.forgetMarkedArrow) := by
  rw [sheavesOf, ← MonoidalClosed.uncurry_natural_right, functorModule.toBase]
  simp only [selfModule.arrow, selfModule.toBase, Category.assoc, pullback.condition]

/-- The family of modules of a composite. -/
theorem modulesOf_whiskerLeft {T' : SSet.{u + 1}} (a : T' ⟶ T) (H : T ⟶ sheafModule Y) :
    modulesOf (a ≫ H) =
      (dgPoints Y : SSet.{u + 1}) ◁ ((Δ[1] : SSet.{u + 1}) ◁ a) ≫ modulesOf H := by
  have h : sheavesOf (a ≫ H) = (Δ[1] : SSet.{u + 1}) ◁ a ≫ sheavesOf H := by
    rw [sheavesOf, Category.assoc, MonoidalClosed.uncurry_natural_left, sheavesOf]
  rw [modulesOf, h, Category.assoc, MonoidalClosed.uncurry_natural_left, modulesOf]

/-- The modules lie over the algebras of the dg points. -/
theorem modulesOf_comp (H : T ⟶ sheafModule Y) : modulesOf H ≫ moduleFamilyProj k =
    (dgPoints Y : SSet.{u + 1}) ◁ MonoidalClosed.uncurry
      ((H ≫ functorModule.toBase (qcohProj Y) (pullback (toPoint Y))) ≫ NMarked.forgetMarkedArrow) ≫
        (dgPoints.algebra Y ▷ NFin.{u + 1}) :=
  (uncurry_coCartesianFamilies_comp (sheavesOf H)).trans
    (congrArg ((dgPoints Y : SSet.{u + 1}) ◁ · ≫ _) (sheavesOf_comp H))

/-- The modules at different dg points are base changes of each other. -/
theorem isCoCartesianEdge_modulesOf (H : T ⟶ sheafModule Y)
    (e : (dgPoints Y : SSet.{u + 1}) _⦋1⦌) (x : (Δ[1] ⊗ T : SSet.{u + 1}) _⦋0⦌) :
    IsCoCartesianEdge (moduleFamilyProj k)
      ((modulesOf H).app _ (e, (Δ[1] ⊗ T : SSet.{u + 1}).σ 0 x)) :=
  isCoCartesianEdge_uncurry_coCartesianFamilies (sheavesOf H) e x

/-- The vertex `1` of the edge. -/
abbrev vertexOne : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

/-- The ends of the edges are the pullbacks of the sheaves that act. -/
theorem modulesOf_end (H : T ⟶ sheafModule Y) :
    (dgPoints Y : SSet.{u + 1}) ◁ lift (SSet.const vertexOne) (𝟙 T) ≫ modulesOf H =
      MonoidalClosed.uncurry (((H ≫ functorModule.toAlgebra (qcohProj Y) (pullback (toPoint Y))) ≫
        pullback (toPoint Y)) ≫ (QCohTensor Y).ι ≫ fst _ _) := by
  have h : (H ≫ pullback.fst _ _ ≫ selfModule.arrow (qcohProj Y)) ≫ arrowEnd _ 1 =
      (H ≫ functorModule.toAlgebra (qcohProj Y) (pullback (toPoint Y))) ≫ pullback (toPoint Y) := by
    simp only [Category.assoc]
    exact congrArg (H ≫ ·) pullback.condition
  rw [modulesOf, ← MonoidalClosed.uncurry_natural_left, ← Category.assoc, sheavesOf,
    ← curry_arrowEnd, MonoidalClosed.curry_uncurry, h]

/-- Maps to the sheaves on `Y`, as a module, are determined by their families of modules, their
marked sets and the sheaves on the point that act. -/
theorem sheafModule_hom_ext {H H' : T ⟶ sheafModule Y} (h₁ : modulesOf H = modulesOf H')
    (h₂ : H ≫ functorModule.toBase _ _ = H' ≫ functorModule.toBase _ _)
    (h₃ : H ≫ functorModule.toAlgebra _ _ = H' ≫ functorModule.toAlgebra _ _) : H = H' := by
  have h : sheavesOf H = sheavesOf H' := by
    refine coCartesianFamilies_hom_ext h₁ ?_
    exact (sheavesOf_comp H).trans ((congrArg (fun b => MonoidalClosed.uncurry
      (b ≫ NMarked.forgetMarkedArrow)) h₂).trans (sheavesOf_comp H').symm)
  refine pullback.hom_ext (pullback.hom_ext ?_ ?_) h₃
  · rw [← cancel_mono (coCartesianArrows _).ι]
    simpa [selfModule.arrow] using MonoidalClosed.uncurry_injective h
  · simpa [functorModule.toBase, selfModule.toBase] using h₂

/-- **Families of edges of tuples of modules give maps to the sheaves on `Y`, as a module.** -/
theorem exists_hom_sheafModule (l : (dgPoints Y : SSet.{u + 1}) ⊗ (Δ[1] ⊗ T) ⟶ moduleFamily k)
    (b : T ⟶ NMarked.{u + 1} Unit) (w : T ⟶ (QCohTensor (point k) : SSet.{u + 1}))
    (hl : l ≫ moduleFamilyProj k = (dgPoints Y : SSet.{u + 1}) ◁
      MonoidalClosed.uncurry (b ≫ NMarked.forgetMarkedArrow) ≫ (dgPoints.algebra Y ▷ NFin.{u + 1}))
    (hw : w ≫ qcohProj (point k) = b ≫ NMarked.collapse)
    (hY : ∀ (e : (dgPoints Y : SSet.{u + 1}) _⦋1⦌) (x : (Δ[1] ⊗ T : SSet.{u + 1}) _⦋0⦌),
      IsCoCartesianEdge (moduleFamilyProj k) (l.app _ (e, (Δ[1] ⊗ T : SSet.{u + 1}).σ 0 x)))
    (hΔ : ∀ (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (x : T _⦋0⦌), IsCoCartesianEdge
      (moduleFamilyProj k) (l.app _ ((dgPoints Y : SSet.{u + 1}).σ 0 y,
        ((SSet.yonedaEquiv (𝟙 Δ[1]), T.σ 0 x) : (Δ[1] ⊗ T : SSet.{u + 1}) _⦋1⦌))))
    (hlw : (dgPoints Y : SSet.{u + 1}) ◁ lift (SSet.const vertexOne) (𝟙 T) ≫ l =
      MonoidalClosed.uncurry ((w ≫ pullback (toPoint Y)) ≫ (QCohTensor Y).ι ≫ fst _ _)) :
    ∃ H : T ⟶ sheafModule Y, modulesOf H = l ∧ H ≫ functorModule.toBase _ _ = b ∧
      H ≫ functorModule.toAlgebra _ _ = w := by
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  obtain ⟨a, ha₁, ha₂⟩ : ∃ a : Δ[1] ⊗ T ⟶ (QCohTensor Y : SSet.{u + 1}),
      MonoidalClosed.uncurry (a ≫ (QCohTensor Y).ι ≫ fst _ _) = l ∧
      a ≫ qcohProj Y = MonoidalClosed.uncurry (b ≫ NMarked.forgetMarkedArrow) :=
    exists_hom_coCartesianFamilies l _ hl hY
  have hc : Subcomplex.range (MonoidalClosed.curry a) ≤ coCartesianArrows (qcohProj Y) := by
    refine range_le_fullSubcomplex _ fun x => ?_
    have h := (hq.1.isCoCartesianEdge_familiesProj_iff (g := dgPoints.algebra Y ▷ NFin.{u + 1})
      (a.app _ ((SSet.yonedaEquiv (𝟙 Δ[1]), T.σ 0 x) : (Δ[1] ⊗ T : SSet.{u + 1}) _⦋1⦌))).2
        fun y => by
      have h' := hΔ y x
      rw [← ha₁] at h'
      exact h'
    rw [Set.mem_ofPred_eq, ihomEdge_app, MonoidalClosed.uncurry_curry, yonedaEquiv_comp]
    refine (congrArg (fun z => IsCoCartesianEdge (qcohProj Y) (a.app _ z)) ?_).mpr h
    exact lift_id_const_app_one x (SSet.yonedaEquiv (𝟙 Δ[1]))
  have hb : Subcomplex.lift (MonoidalClosed.curry a) hc ≫ (coCartesianArrows (qcohProj Y)).ι ≫
      (ihom (Δ[1] : SSet.{u + 1})).map (qcohProj Y) = b ≫ NMarked.forgetMarkedArrow := by
    rw [Subcomplex.lift_ι_assoc, ← MonoidalClosed.curry_natural_right, ha₂,
      MonoidalClosed.curry_uncurry]
  have hα : pullback.lift (Subcomplex.lift (MonoidalClosed.curry a) hc) b hb ≫
      selfModule.toAlgebra (qcohProj Y) = w ≫ pullback (toPoint Y) := by
    rw [selfModule.toAlgebra, selfModule.arrow, Category.assoc, pullback.lift_fst_assoc,
      Subcomplex.lift_ι_assoc, curry_arrowEnd]
    refine coCartesianFamilies_hom_ext (Eq.trans ?_ hlw) ?_
    · exact (congrArg MonoidalClosed.uncurry (Category.assoc _ _ _)).trans
        ((MonoidalClosed.uncurry_natural_left _ _).trans (congrArg (_ ◁ _ ≫ ·) ha₁))
    · have h₁ : (lift (SSet.const vertexOne) (𝟙 T) ≫ a) ≫ qcohProj Y = b ≫ NMarked.collapse := by
        rw [Category.assoc, ha₂, ← curry_arrowEnd, MonoidalClosed.curry_uncurry, Category.assoc]
        exact congrArg (b ≫ ·) (transformationArrow_arrowEnd_one MarkedFin.forgetMarked)
      have h₂ : (w ≫ pullback (toPoint Y)) ≫ qcohProj Y = b ≫ NMarked.collapse := by
        rw [Category.assoc, pullback_proj, hw]
      exact h₁.trans h₂.symm
  refine ⟨pullback.lift (pullback.lift (Subcomplex.lift (MonoidalClosed.curry a) hc) b hb) w hα,
    ?_, ?_, pullback.lift_snd _ _ _⟩
  · rw [modulesOf, sheavesOf, pullback.lift_fst_assoc, selfModule.arrow, pullback.lift_fst_assoc,
      Subcomplex.lift_ι, MonoidalClosed.uncurry_curry]
    exact ha₁
  · rw [functorModule.toBase, pullback.lift_fst_assoc, selfModule.toBase, pullback.lift_snd]

end FurtherNotions.SheafLimits

end

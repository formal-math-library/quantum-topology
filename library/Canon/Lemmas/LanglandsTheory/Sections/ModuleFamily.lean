import Canon.Lemmas.LanglandsTheory.Sections.Fibres.ModuleScalars
import Canon.Lemmas.LanglandsTheory.Sections.PositionCounits
import Canon.Lemmas.LanglandsTheory.Sections.UnderPoints
import Canon.Lemmas.LanglandsTheory.SpectralFibre.PointsFibration
import Canon.Lemmas.LanglandsTheory.SpectralFibre.SectionsToFibre

/-!
# Local systems moved to the operations under the module

A point of the prestack of local systems lifts to one over the identity of the module without
labels and from there moves to every operation under it.  At module positions of tuples without
labels sections descend along these points.

See more: Gaitsgory and Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.4.

## Main results

* `LanglandsTheory.Sections.descends_family_of_module`: descent of sections along moved points.
* `LanglandsTheory.Sections.exists_localSystemFamily`: the moved points of local systems.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite MonoidalCategory SSet
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement
  LanglandsStatement.HeckeActionOperad LanglandsSpectral
open LanglandsTheory.SpectralFibration (dgOperations dgAlgebrasOf)

noncomputable section

namespace LanglandsTheory.Sections

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  [Quasicategory (DGAlgebra k ⊗ NFin.{u + 1})] [InnerFibration (moduleFamilyProj k)]
  {K : SSet.{u + 1}} {a : K ⟶ DGAlgebra k} {ρ₀ : HeckeOperation.{u}}

/-- **Sections at a module position without labels descend along points moved from a module
output without labels**, when they descend along the points there. -/
theorem descends_family_of_module
    (Q : UnderPoints (dgOperations X W) (dgAlgebrasOf X W) ρ₀)
    (h : K ⟶ operationPoints (dgOperations X W) ρ₀)
    (hh : h ≫ operationPoints.base (dgOperations X W) (dgAlgebrasOf X W) ρ₀ = a)
    (hd : MarkedPair.Descends (moduleFamilyProj k)
      (operationPoints.base (dgOperations X W) (dgAlgebrasOf X W) ρ₀ ≫
        lift (𝟙 _) (SSet.const (nerveEquiv.symm (FinPtd.of 1)) : DGAlgebra k ⟶ NFin.{u + 1})) h)
    (hρ₀ : outputSlot ρ₀ = .module) (hs₀ : ρ₀.tgt.size = 0)
    (σ₀ : ComposableArrows HeckeActionOperad.{u + 1} 0)
    {r : Fin (HeckeActionOperad.toFinPtd.obj (σ₀.obj 0)).card}
    (hr : r = modulePosition (σ₀.obj 0)) (hsize : (σ₀.obj 0).size = 0)
    (u : ρ₀ ⟶ positionOperation σ₀ r) :
    MarkedPair.Descends (moduleFamilyProj k)
      (positionBase (dgOperations X W) (dgAlgebrasOf X W) σ₀ r)
      (positionLift ((Q.family h hh).pointsAt u) ((Q.family h hh).pointsAt_toOperation u)) := by
  subst hr
  let ω := dgOperations X W
  let β := dgAlgebrasOf X W
  let ρ := positionOperation σ₀ (modulePosition (σ₀.obj 0))
  let v : DGAlgebra k ⟶ DGAlgebra k ⊗ NFin.{u + 1} :=
    lift (𝟙 _) (SSet.const (nerveEquiv.symm (FinPtd.of 1)))
  obtain ⟨hρ, hs⟩ : outputSlot ρ = .module ∧ ρ.tgt.size = 0 := by
    have key : ∀ c : HeckeOperation.{u},
        c = Operation.identity (σ₀.obj 0) (modulePosition (σ₀.obj 0)) →
          outputSlot c = .module ∧ c.tgt.size = 0 := by
      rintro c rfl
      exact ⟨(slot_natAdd _).trans Fin.lastCases_last, hsize⟩
    exact key _ (positionOperation_eq_identity σ₀ _)
  -- the transport and its path
  let e : (Δ[1] : SSet.{u + 1}) ⟶ nerve (Under ρ₀) :=
    SSet.yonedaEquiv.symm (nerve.edgeMk
      (Under.homMk u (Category.id_comp _) : Under.mk (𝟙 ρ₀) ⟶ Under.mk u)).edge
  let w : operationPoints ω ρ₀ ⟶ _ :=
    lift (𝟙 _) (SSet.const (nerveEquiv.symm (Under.mk u))) ≫ Q.path
  have hw : w ≫ ω = SSet.const (nerveEquiv.symm ρ) := by
    rw [Category.assoc, Q.path_toOperation, lift_snd_assoc]
    exact (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))
  let T : operationPoints ω ρ₀ ⟶ operationPoints ω ρ :=
    pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _) w
      ((SSet.comp_const _ _).trans hw.symm)
  let H : operationPoints ω ρ₀ ⊗ Δ[1] ⟶ _ := _ ◁ e ≫ Q.path
  have hH : H ≫ ω = snd _ _ ≫ operationEdge u := by
    rw [Category.assoc, Q.path_toOperation, whiskerLeft_snd_assoc]
    refine congrArg (snd _ _ ≫ ·) (SSet.yonedaEquiv.injective ?_)
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, operationEdge, Equiv.apply_symm_apply]
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hHβ : H ≫ β = fst _ _ ≫ operationPoints.base ω β ρ₀ := by
    rw [Category.assoc, Q.path_base, whiskerLeft_fst_assoc]
  have hH₀ : ι₀ ≫ H = pullback.snd _ _ := by
    refine Eq.trans ?_ Q.start
    rw [← Category.assoc]
    refine congrArg (· ≫ Q.path) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · rw [Category.assoc, whiskerLeft_fst, ι₀_fst, lift_fst]
    · rw [Category.assoc, whiskerLeft_snd, lift_snd, ← Category.assoc, ι₀_snd]
      erw [SSet.const_comp]
      rw [yonedaEquiv_symm_app_zero, (nerve.edgeMk _).src_eq]
  have hH₁ : ι₁ ≫ H = T ≫ pullback.snd _ _ := by
    rw [pullback.lift_snd, ← Category.assoc]
    refine congrArg (· ≫ Q.path) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · rw [Category.assoc, whiskerLeft_fst, ι₁_fst, lift_fst]
    · rw [Category.assoc, whiskerLeft_snd, lift_snd, ← Category.assoc, ι₁_snd]
      erw [SSet.const_comp]
      rw [yonedaEquiv_symm_app_one, (nerve.edgeMk _).tgt_eq]
  have hT : T ≫ operationPoints.base ω β ρ = operationPoints.base ω β ρ₀ := by
    rw [← reassoc_of% hH₁, hHβ, ι₁_fst_assoc]
  have hdT : MarkedPair.Descends (moduleFamilyProj k) (operationPoints.base ω β ρ ≫ v) T :=
    SpectralFibration.descends_module ‹_› v u hρ₀ hρ hs₀ hs T hT H hH hHβ hH₀ hH₁
  have hd' : MarkedPair.Descends (moduleFamilyProj k) (T ≫ operationPoints.base ω β ρ ≫ v) h := by
    rw [← Category.assoc, hT]
    exact hd
  have he : positionLift ((Q.family h hh).pointsAt u)
      ((Q.family h hh).pointsAt_toOperation u) = h ≫ T := by
    refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    rw [Category.assoc, positionLift, pullback.lift_snd, pullback.lift_snd, ← Category.assoc]
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ Q.path) ?_)
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, whiskerRight_fst, lift_fst, lift_fst_assoc, Category.id_comp]
      exact (Category.comp_id h).symm
    · simp only [Category.assoc, whiskerRight_snd, lift_snd]
      exact (SSet.comp_const _ _).symm
  rw [he, positionBase_eq]
  exact hdT.comp hd'

/-- The tuple of the module without labels has no labels. -/
theorem tgt_size_moduleIdentity : moduleIdentity.{u}.tgt.size = 0 := rfl

variable (X W)

/-- **Points of local systems, moved to the operations under the module without labels**, along
which sections at the module positions without labels descend. -/
theorem exists_localSystemFamily :
    ∃ P : UnderFamily (dgOperations X W) (dgAlgebrasOf X W)
        (Prestack.dgPoints.algebra (localSystems X W)) moduleIdentity.{u},
      ∀ (σ₀ : ComposableArrows HeckeActionOperad.{u + 1} 0)
        (r : Fin (HeckeActionOperad.toFinPtd.obj (σ₀.obj 0)).card),
        r = modulePosition (σ₀.obj 0) → (σ₀.obj 0).size = 0 →
          ∀ u : moduleIdentity.{u} ⟶ positionOperation σ₀ r,
            MarkedPair.Descends (moduleFamilyProj k)
              (positionBase (dgOperations X W) (dgAlgebrasOf X W) σ₀ r)
              (positionLift (P.pointsAt u) (P.pointsAt_toOperation u)) := by
  obtain ⟨Q⟩ := exists_underPoints (dgOperations X W) (dgAlgebrasOf X W)
    (SpectralFibration.leftFibrations_dgPointsOver X W) moduleIdentity.{u}
  let j := identityPointsToDgPoints X W
  have hlift := SpectralFibre.hasLiftingProperty_identityPointsToDgPoints X W
  obtain ⟨h, -, hj, -⟩ := exists_section_homotopy_over j hlift
  have hh : h ≫ operationPoints.base (dgOperations X W) (dgAlgebrasOf X W) moduleIdentity =
      Prestack.dgPoints.algebra (localSystems X W) := by
    refine Eq.trans ?_ ((congrArg (· ≫ _) hj).trans (Category.id_comp _))
    exact (congrArg (h ≫ ·) (identityPointsToDgPoints_algebra X W)).symm.trans
      (Category.assoc _ _ _).symm
  refine ⟨Q.family h hh, fun σ₀ r hr hsize u => descends_family_of_module Q h hh ?_
    outputSlot_moduleIdentity tgt_size_moduleIdentity σ₀ hr hsize u⟩
  let v : DGAlgebra k ⟶ DGAlgebra k ⊗ NFin.{u + 1} :=
    lift (𝟙 _) (SSet.const (nerveEquiv.symm (FinPtd.of 1)))
  have hq : InnerFibration (moduleFamilyProj k) := ‹_›
  have hd := MarkedPair.Descends.of_comp_left
    (SpectralFibre.descends_of_hasLiftingProperty hq
      (Prestack.dgPoints.algebra (localSystems X W) ≫ v) j hlift) (r' := h)
    (by rw [hj]; exact MarkedPair.descends_id hq _)
  rwa [← Category.assoc, identityPointsToDgPoints_algebra] at hd

end LanglandsTheory.Sections

end

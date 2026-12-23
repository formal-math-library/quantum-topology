import Canon.Lemmas.LanglandsTheory.Sections.OperationTransport
import Canon.Lemmas.LanglandsTheory.SpectralFibration.Fibration

/-!
# Transports of spectral spaces between module outputs

Points of spectral spaces over dg algebras lift backwards along arrows of operations that keep
the tuples.  So pullback of sheaves along a transport over such an arrow, in particular over one
between module outputs without labels, is an equivalence.

See more: Gaitsgory and Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.4.

## Main results

* `LanglandsTheory.SpectralFibration.exists_dgPoints_lift`: the lifts.
* `LanglandsTheory.SpectralFibration.isEquivalence_sectionsFunctor_module`, `descends_module`:
  pullback and descent between module outputs without labels.
-/

universe u

open LanglandsSpectral
open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry LanglandsStatement

noncomputable section

namespace LanglandsTheory.SpectralFibration

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- The operations of the points of spectral spaces over dg algebras. -/
abbrev dgOperations :
    pullback (localSystemPoints.toAlgebras X W) (toAnimated k) ⟶ nerve HeckeOperation.{u} :=
  pullback.fst _ _ ≫ localSystemPoints.toOperation X W

/-- The dg algebras of the points of spectral spaces over them. -/
abbrev dgAlgebrasOf :
    pullback (localSystemPoints.toAlgebras X W) (toAnimated k) ⟶ DGAlgebra k :=
  pullback.snd _ _

/-- **Spectral points over dg algebras lift along operations that keep the tuples**, from the end
of a family of arrows, relative to a part where it is constant and over constant algebras. -/
theorem exists_dgPoints_lift {C : SSet.{u + 1}} (θ : C ⟶ nerve (Arrow HeckeOperation.{u}))
    (hθ : ∀ c, KeepsTuples X (arrowAt θ c).hom) (A : C.Subcomplex)
    (w : C ⟶ pullback (localSystemPoints.toAlgebras X W) (toAnimated k))
    (hw : w ≫ dgOperations X W = θ ≫ nerveMap Arrow.rightFunc)
    (hA : A.ι ▷ Δ[1] ≫ nerveArrowCylinder θ = fst _ _ ≫ A.ι ≫ w ≫ dgOperations X W) :
    ∃ l : C ⊗ Δ[1] ⟶ pullback (localSystemPoints.toAlgebras X W) (toAnimated k),
      ι₁ ≫ l = w ∧ A.ι ▷ Δ[1] ≫ l = fst _ _ ≫ A.ι ≫ w ∧
      l ≫ dgOperations X W = nerveArrowCylinder θ ∧
      l ≫ dgAlgebrasOf X W = fst _ _ ≫ w ≫ dgAlgebrasOf X W := by
  obtain ⟨l, hl₁, hlA, hlω, hlβ⟩ := exists_localSystemPoints_lift W θ hθ A
    (w ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans hw)
    (hA.trans (by simp only [dgOperations, Category.assoc]))
  refine ⟨pullback.lift l (fst _ _ ≫ w ≫ pullback.snd _ _)
    (by rw [hlβ]; simp only [Category.assoc, pullback.condition]), ?_, ?_, ?_, ?_⟩
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, hl₁]
    · rw [Category.assoc, pullback.lift_snd, ι₁_fst_assoc]
  · refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc, pullback.lift_fst, hlA]
    · simp only [Category.assoc, pullback.lift_snd, whiskerRight_fst_assoc]
  · rw [pullback.lift_fst_assoc, hlω]
  · rw [pullback.lift_snd]

variable {X W}

/-- Identities and arrows between module outputs without labels lift. -/
theorem exists_dgPoints_lift_module {ρ ρ' : HeckeOperation.{u}} (f : ρ ⟶ ρ')
    (hρ : outputSlot ρ = .module) (hρ' : outputSlot ρ' = .module) (hs : ρ.tgt.size = 0)
    (hs' : ρ'.tgt.size = 0) {C : SSet.{u + 1}} (θ : C ⟶ nerve (Arrow HeckeOperation.{u}))
    (hθ : ∀ c : C _⦋0⦌, nerveEquiv (θ.app _ c) = Arrow.mk (𝟙 ρ) ∨
      nerveEquiv (θ.app _ c) = Arrow.mk f)
    (A : C.Subcomplex) (w : C ⟶ pullback (localSystemPoints.toAlgebras X W) (toAnimated k))
    (hw : w ≫ dgOperations X W = θ ≫ nerveMap Arrow.rightFunc)
    (hA : A.ι ▷ Δ[1] ≫ nerveArrowCylinder θ = fst _ _ ≫ A.ι ≫ w ≫ dgOperations X W) :
    ∃ l : C ⊗ Δ[1] ⟶ pullback (localSystemPoints.toAlgebras X W) (toAnimated k),
      ι₁ ≫ l = w ∧ A.ι ▷ Δ[1] ≫ l = fst _ _ ≫ A.ι ≫ w ∧
      l ≫ dgOperations X W = nerveArrowCylinder θ ∧
      l ≫ dgAlgebrasOf X W = fst _ _ ≫ w ≫ dgAlgebrasOf X W := by
  refine exists_dgPoints_lift X W θ (fun c => ?_) A w hw hA
  have key : ∀ a : Arrow HeckeOperation.{u}, a = Arrow.mk (𝟙 ρ) ∨ a = Arrow.mk f →
      KeepsTuples X a.hom := by
    rintro a (rfl | rfl)
    · exact keepsTuples_of_module _ hρ hρ hs hs
    · exact keepsTuples_of_module _ hρ hρ' hs hs'
  exact key _ (hθ c)

/-- **Pullback along a transport between module outputs without labels is an equivalence.** -/
theorem isEquivalence_sectionsFunctor_module [Algebra ℚ k] {ρ ρ' : HeckeOperation.{u}}
    (f : ρ ⟶ ρ')
    (hρ : outputSlot ρ = .module) (hρ' : outputSlot ρ' = .module) (hs : ρ.tgt.size = 0)
    (hs' : ρ'.tgt.size = 0)
    (h : operationPoints (dgOperations X W) ρ ⟶ operationPoints (dgOperations X W) ρ')
    (hh : h ≫ operationPoints.base (dgOperations X W) (dgAlgebrasOf X W) ρ' =
      operationPoints.base (dgOperations X W) (dgAlgebrasOf X W) ρ)
    (H : operationPoints (dgOperations X W) ρ ⊗ Δ[1] ⟶
      pullback (localSystemPoints.toAlgebras X W) (toAnimated k))
    (hH : H ≫ dgOperations X W = snd _ _ ≫ Sections.operationEdge f)
    (hHβ : H ≫ dgAlgebrasOf X W =
      fst _ _ ≫ operationPoints.base (dgOperations X W) (dgAlgebrasOf X W) ρ)
    (hH₀ : ι₀ ≫ H = pullback.snd _ _) (hH₁ : ι₁ ≫ H = h ≫ pullback.snd _ _) :
    (sectionsFunctor (moduleFamilyProj k) h hh).IsEquivalence := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1}) := quasicategory_tensor_NFin _
  exact Sections.isEquivalence_sectionsFunctor_transport
    (isCoCartesianFamily_moduleFamilyProj k).1 (leftFibrations_dgPointsOver X W) f
    (fun _ θ hθ => exists_dgPoints_lift_module f hρ hρ' hs hs' θ hθ) h hh H hH hHβ hH₀ hH₁

/-- **CoCartesian sections descend along a transport between module outputs without labels**, over
any map out of the dg algebras. -/
theorem descends_module {E S : SSet.{u + 1}} [Quasicategory S] {q : E ⟶ S} (hq : InnerFibration q)
    (v : DGAlgebra k ⟶ S) {ρ ρ' : HeckeOperation.{u}} (f : ρ ⟶ ρ')
    (hρ : outputSlot ρ = .module) (hρ' : outputSlot ρ' = .module) (hs : ρ.tgt.size = 0)
    (hs' : ρ'.tgt.size = 0)
    (h : operationPoints (dgOperations X W) ρ ⟶ operationPoints (dgOperations X W) ρ')
    (hh : h ≫ operationPoints.base (dgOperations X W) (dgAlgebrasOf X W) ρ' =
      operationPoints.base (dgOperations X W) (dgAlgebrasOf X W) ρ)
    (H : operationPoints (dgOperations X W) ρ ⊗ Δ[1] ⟶
      pullback (localSystemPoints.toAlgebras X W) (toAnimated k))
    (hH : H ≫ dgOperations X W = snd _ _ ≫ Sections.operationEdge f)
    (hHβ : H ≫ dgAlgebrasOf X W =
      fst _ _ ≫ operationPoints.base (dgOperations X W) (dgAlgebrasOf X W) ρ)
    (hH₀ : ι₀ ≫ H = pullback.snd _ _) (hH₁ : ι₁ ≫ H = h ≫ pullback.snd _ _) :
    MarkedPair.Descends q
      (operationPoints.base (dgOperations X W) (dgAlgebrasOf X W) ρ' ≫ v) h :=
  Sections.descends_transport hq v (leftFibrations_dgPointsOver X W) f
    (fun _ θ hθ => exists_dgPoints_lift_module f hρ hρ' hs hs' θ hθ) h hh H hH hHβ hH₀ hH₁

end LanglandsTheory.SpectralFibration

end

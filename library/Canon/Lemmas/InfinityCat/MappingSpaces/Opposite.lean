import Canon.InfinityCat.Cofinal
import Canon.Lemmas.SSet.JoyalHorn.Dual
import Canon.Lemmas.SSet.KanHomotopy

/-!
# Homotopy equivalences and opposite simplicial sets

The opposite of a homotopy is a homotopy between the same maps in the reverse order. So between
Kan complexes the opposite of a homotopy equivalence is one.

## Main definitions and results

* `InfinityCat.opTensor`: the comparison `Xᵒᵖ × Yᵒᵖ ⟶ (X × Y)ᵒᵖ`.
* `InfinityCat.kanComplex_op`: the opposite of a Kan complex is one.
* `InfinityCat.isHomotopyEquivalence_op`: the opposite of a homotopy equivalence is one.
* `InfinityCat.IsHomotopyEquivalence.of_arrow_iso`: invariance under isomorphisms.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits
open modelCategoryQuillen HomotopicalAlgebra

namespace InfinityCat

variable {X Y A B : SSet.{u}}

/-- The comparison `Xᵒᵖ × Yᵒᵖ ⟶ (X × Y)ᵒᵖ`, the identity on pairs of simplices. -/
noncomputable def opTensor (X Y : SSet.{u}) : X.op ⊗ Y.op ⟶ (X ⊗ Y).op where
  app _ := ↾fun p ↦ opObjEquiv.symm ((opObjEquiv p.1, opObjEquiv p.2) : (X ⊗ Y).obj _)
  naturality _ _ _ := rfl

/-- The end `1` of `Δ[1]`, seen in the opposite, is the end `0`. -/
theorem const_zero_opIso_inv (Z : SSet.{u}) :
    (const (stdSimplex.obj₀Equiv.symm 0) : Z ⟶ Δ[1]) ≫ (stdSimplex.opIso ⦋1⦌).inv =
      const (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 1)) := by
  rw [const_comp]
  congr 1

/-- The end `0` of `Δ[1]`, seen in the opposite, is the end `1`. -/
theorem const_one_opIso_inv (Z : SSet.{u}) :
    (const (stdSimplex.obj₀Equiv.symm 1) : Z ⟶ Δ[1]) ≫ (stdSimplex.opIso ⦋1⦌).inv =
      const (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0)) := by
  rw [const_comp]
  congr 1

/-- The opposite of a cylinder, as a cylinder on the opposite. -/
noncomputable def opCylinder (A : SSet.{u}) : A.op ⊗ Δ[1] ⟶ (A ⊗ Δ[1]).op :=
  A.op ◁ (stdSimplex.opIso ⦋1⦌).inv ≫ opTensor A Δ[1]

/-- The opposite of the end at `1` is the end at `0`. -/
theorem ι₀_opCylinder (A : SSet.{u}) : ι₀ ≫ opCylinder A = opFunctor.map ι₁ := by
  have e : ι₀ ≫ A.op ◁ (stdSimplex.opIso ⦋1⦌).inv =
      CartesianMonoidalCategory.lift (𝟙 A.op)
        (const (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 1))) := by
    rw [← const_zero_opIso_inv]
    exact CartesianMonoidalCategory.lift_whiskerLeft _ _ _
  rw [opCylinder, reassoc_of% e]
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun a ↦ ?_
  exact congrArg opObjEquiv.symm (Prod.ext rfl rfl)

/-- The opposite of the end at `0` is the end at `1`. -/
theorem ι₁_opCylinder (A : SSet.{u}) : ι₁ ≫ opCylinder A = opFunctor.map ι₀ := by
  have e : ι₁ ≫ A.op ◁ (stdSimplex.opIso ⦋1⦌).inv =
      CartesianMonoidalCategory.lift (𝟙 A.op)
        (const (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0))) := by
    rw [← const_one_opIso_inv]
    exact CartesianMonoidalCategory.lift_whiskerLeft _ _ _
  rw [opCylinder, reassoc_of% e]
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun a ↦ ?_
  exact congrArg opObjEquiv.symm (Prod.ext rfl rfl)

/-- The opposite of a homotopy goes the other way. -/
theorem nonempty_homotopy_op {f g : A ⟶ B} (H : Homotopy f g) :
    Nonempty (Homotopy (opFunctor.map g) (opFunctor.map f)) :=
  ⟨{ h := opCylinder A ≫ opFunctor.map H.h
     h₀ := by
      change ι₀ ≫ opCylinder A ≫ opFunctor.map H.h = opFunctor.map g
      rw [reassoc_of% ι₀_opCylinder, ← Functor.map_comp, H.h₁]
     h₁ := by
      change ι₁ ≫ opCylinder A ≫ opFunctor.map H.h = opFunctor.map f
      rw [reassoc_of% ι₁_opCylinder, ← Functor.map_comp, H.h₀]
     rel := by
      ext n ⟨⟨x, hx⟩, _⟩
      exact hx.elim }⟩

/-- The opposite of a Kan complex is a Kan complex. -/
theorem kanComplex_op [KanComplex X] : KanComplex X.op := by
  have hT : IsTerminal (⊤_ SSet.{u}).op :=
    (terminalIsTerminal (C := SSet.{u})).isTerminalObj opEquivalence.{u}.functor
  have : Fibration (opFunctor.map (terminal.from X)) := by
    rw [modelCategoryQuillen.fibration_iff]
    intro _ _ _ hj
    simp only [J, MorphismProperty.iSup_iff] at hj
    obtain ⟨n, ⟨i⟩⟩ := hj
    refine (opEquivalence.toAdjunction.hasLiftingProperty_iff _ _).1 ?_
    exact (HasLiftingProperty.iff_of_arrow_iso_left (JoyalHorn.opHornArrowIso i) _).2 inferInstance
  exact (isFibrant_iff_of_isTerminal _ hT).2 this

/-- The opposite of a homotopy equivalence of Kan complexes is one. -/
theorem isHomotopyEquivalence_op [KanComplex A] [KanComplex B] {f : A ⟶ B}
    (hf : IsHomotopyEquivalence f) : IsHomotopyEquivalence (opFunctor.map f) := by
  obtain ⟨g, ⟨H⟩, ⟨H'⟩⟩ := hf
  have : KanComplex A.op := kanComplex_op
  have : KanComplex B.op := kanComplex_op
  refine ⟨opFunctor.map g, ?_, ?_⟩
  · rw [← Functor.map_comp, ← opFunctor.map_id]
    exact KanHomotopy.homotopy_symm (nonempty_homotopy_op H)
  · rw [← Functor.map_comp, ← opFunctor.map_id]
    exact KanHomotopy.homotopy_symm (nonempty_homotopy_op H')

/-- A map isomorphic to a homotopy equivalence is a homotopy equivalence. -/
theorem IsHomotopyEquivalence.of_arrow_iso {A' B' : SSet.{u}} {f : A ⟶ B} {f' : A' ⟶ B'}
    (hf : IsHomotopyEquivalence f) (a : A ≅ A') (b : B ≅ B') (w : f ≫ b.hom = a.hom ≫ f') :
    IsHomotopyEquivalence f' := by
  obtain ⟨g, ⟨H⟩, ⟨H'⟩⟩ := hf
  obtain rfl : f' = a.inv ≫ f ≫ b.hom := by rw [w, a.inv_hom_id_assoc]
  refine ⟨b.inv ≫ g ≫ a.hom, ⟨?_⟩, ⟨?_⟩⟩
  · exact
      { h := a.inv ▷ Δ[1] ≫ H.h ≫ a.hom
        h₀ := by
          change ι₀ ≫ _ = (a.inv ≫ f ≫ b.hom) ≫ b.inv ≫ g ≫ a.hom
          rw [ι₀_comp_assoc, H.h₀_assoc]
          simp
        h₁ := by
          rw [ι₁_comp_assoc, H.h₁_assoc, Category.id_comp, a.inv_hom_id]
          rfl
        rel := by
          ext n ⟨⟨x, hx⟩, _⟩
          exact hx.elim }
  · exact
      { h := b.inv ▷ Δ[1] ≫ H'.h ≫ b.hom
        h₀ := by
          change ι₀ ≫ _ = (b.inv ≫ g ≫ a.hom) ≫ a.inv ≫ f ≫ b.hom
          rw [ι₀_comp_assoc, H'.h₀_assoc]
          simp
        h₁ := by
          rw [ι₁_comp_assoc, H'.h₁_assoc, Category.id_comp, b.inv_hom_id]
          rfl
        rel := by
          ext n ⟨⟨x, hx⟩, _⟩
          exact hx.elim }

end InfinityCat

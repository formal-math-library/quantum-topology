import Canon.Lemmas.CategoryTheory.Presentable.AdjointFunctor
import Canon.Lemmas.CoendAlgebra.OfUniversal
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.LoopMap
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.RepPresentable
import Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer

/-!
# The coend algebra of `Rep_q(G)` exists

If a small family `R` of objects with duals meets every isomorphism class of these, the coend
`∫^V Vᘁ ⊗ V` is the multicoequalizer of the objects `(R i)ᘁ ⊗ R i`, and so it exists in a category
with colimits.

## Main results

* `FurtherNotions.ModuliAlgebra.exists_universal_dinatural`: the coend.
* `FurtherNotions.ModuliAlgebra.nonempty_coendAlgebra`: the coend algebra of `Rep_q(G)`.
-/

universe v u

open CategoryTheory Limits MonoidalCategory

namespace FurtherNotions.ModuliAlgebra

section Coend

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasColimitsOfSize.{v, v} C]

/-- **The coend of the objects `Vᘁ ⊗ V`** exists, if a small family of objects with duals meets
every isomorphism class. -/
theorem exists_universal_dinatural {J : Type v} (R : J → C) [∀ i, HasRightDual (R i)]
    (hR : ∀ (V : C) [HasRightDual V], ∃ i, Nonempty (V ≅ R i)) :
    ∃ (X : C) (ι : ∀ (V : C) [HasRightDual V], (Vᘁ : C) ⊗ V ⟶ X),
      (∀ (V W : C) [HasRightDual V] [HasRightDual W] (f : V ⟶ W),
        rightAdjointMate f ▷ V ≫ ι V = Wᘁ ◁ f ≫ ι W) ∧
      ∀ (M : C) (g : ∀ (V : C) [HasRightDual V], (Vᘁ : C) ⊗ V ⟶ M),
        (∀ (V W : C) [HasRightDual V] [HasRightDual W] (f : V ⟶ W),
          rightAdjointMate f ▷ V ≫ g V = Wᘁ ◁ f ≫ g W) →
        ∃! h : X ⟶ M, ∀ (V : C) [HasRightDual V], ι V ≫ h = g V := by
  let S : MultispanShape.{v, v} := ⟨Σ i j, R i ⟶ R j, J, fun x => x.1, fun x => x.2.1⟩
  let D : MultispanIndex S C :=
    ⟨fun x => ((R x.2.1)ᘁ : C) ⊗ R x.1, fun i => ((R i)ᘁ : C) ⊗ R i,
      fun x => rightAdjointMate x.2.2 ▷ R x.1, fun x => ((R x.2.1)ᘁ : C) ◁ x.2.2⟩
  let π : ∀ i, ((R i)ᘁ : C) ⊗ R i ⟶ multicoequalizer D := Multicoequalizer.π D
  have hπ : ∀ {i j} (f : R i ⟶ R j), rightAdjointMate f ▷ R i ≫ π i = ((R j)ᘁ : C) ◁ f ≫ π j :=
    fun {i j} f => Multicoequalizer.condition D ⟨i, j, f⟩
  choose r e using fun (V : C) (_ : HasRightDual V) => hR V
  let iso := fun (V : C) (_ : HasRightDual V) => (e V ‹_›).some
  -- a dinatural family is determined by its values on the family `R`
  have key : ∀ {M : C} (g : ∀ i, ((R i)ᘁ : C) ⊗ R i ⟶ M) (V : C) [HasRightDual V]
      (f : (Vᘁ : C) ⊗ V ⟶ M) {i : J} (a : V ≅ R i), rightAdjointMate a.hom ▷ V ≫ f =
        ((R i)ᘁ : C) ◁ a.hom ≫ g i →
      rightAdjointMate a.inv ▷ V ≫ ((R i)ᘁ : C) ◁ a.hom ≫ g i = f := fun g V _ f i a h => by
    rw [← h, ← comp_whiskerRight_assoc, ← comp_rightAdjointMate, a.hom_inv_id,
      rightAdjointMate_id, id_whiskerRight, Category.id_comp]
  refine ⟨multicoequalizer D, fun V d => rightAdjointMate (iso V d).inv ▷ V ≫
    ((R (r V d))ᘁ : C) ◁ (iso V d).hom ≫ π (r V d), fun V W dV dW f => ?_, fun M g hg => ?_⟩
  · let k : R (r V dV) ⟶ R (r W dW) := (iso V dV).inv ≫ f ≫ (iso W dW).hom
    have h1 : f ≫ (iso W dW).hom = (iso V dV).hom ≫ k := (Iso.hom_inv_id_assoc _ _).symm
    have h2 : k ≫ (iso W dW).inv = (iso V dV).inv ≫ f := by simp [k]
    rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, h1,
      MonoidalCategory.whiskerLeft_comp_assoc, ← hπ k, whisker_exchange_assoc,
      ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, ← comp_rightAdjointMate,
      ← comp_rightAdjointMate, h2]
  · refine ⟨Multicoequalizer.desc D M (fun i => g (R i)) fun x => hg _ _ x.2.2, fun V d => ?_,
      fun h hh => Multicoequalizer.hom_ext D _ _ fun i => ?_⟩
    · rw [Category.assoc, Category.assoc, Multicoequalizer.π_desc]
      exact key (fun i => g (R i)) V (g V) (iso V d) (hg _ _ _)
    · rw [Multicoequalizer.π_desc, ← hh (R i)]
      exact congrArg (· ≫ h) (key π (R i) (π i) (iso (R i) _) (hπ _)).symm

end Coend

open QuantumGroup

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- Tensoring with an object of `Rep_q(G)` is a left adjoint. -/
instance isLeftAdjoint_tensorLeft (X : LocallyFiniteLusztigRep G ℂ q) :
    (tensorLeft X).IsLeftAdjoint := by
  have := isLocallyFinitelyPresentable G ℂ q
  have : IsLocallyPresentable.{0} (LocallyFiniteLusztigRep G ℂ q) :=
    ⟨⟨_, Cardinal.fact_isRegular_aleph0, isLocallyFinitelyPresentable G ℂ q⟩⟩
  have := preservesColimits_tensorLeft X
  exact (tensorLeft X).isLeftAdjoint_of_isLocallyPresentable

variable (G q) in
/-- **The coend algebra of `Rep_q(G)` exists**, for every braiding. -/
theorem nonempty_coendAlgebra [BraidedCategory (LocallyFiniteLusztigRep G ℂ q)] :
    Nonempty (BraidedCategory.CoendAlgebra (LocallyFiniteLusztigRep G ℂ q)) := by
  have := hasColimits G ℂ q
  obtain ⟨P, hP, hfin, hiso⟩ := exists_small_finite G ℂ q
  let R : Shrink.{0} (Subtype P) → LocallyFiniteLusztigRep G ℂ q :=
    fun i => ((equivShrink (Subtype P)).symm i).1
  let _ : ∀ i, HasRightDual (R i) := fun i =>
    have := hfin _ ((equivShrink (Subtype P)).symm i).2
    standardDual (R i)
  obtain ⟨X, ι, hι, h⟩ := exists_universal_dinatural R fun V _ => by
    obtain ⟨Y, hY, ⟨e⟩⟩ := hiso V (finite_of_hasRightDual V)
    exact ⟨equivShrink _ ⟨Y, hY⟩, ⟨e ≪≫ eqToIso (by simp [R])⟩⟩
  exact BraidedCategory.CoendAlgebra.nonempty_of_universal ι h hι

end FurtherNotions.ModuliAlgebra

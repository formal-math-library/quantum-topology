/-
Left and right adjoints in a bicategory with finite semisimple categories of 1-morphisms.
-/
import Canon.Lemmas.BraidedDualizability.AdjointCorrector
import Canon.Lemmas.HigherFusion.FusionTwo.DualCondensate
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.NaturalRetract
import Canon.Lemmas.Semisimple.FamilyEquivalence
import Canon.Lemmas.Semisimple.SimpleRepresentatives
import Canon.Lemmas.TensorCat.HomSymm

/-!
# Right adjoints are left adjoints

Let `f ⊣ g ⊣ f'` in a bicategory whose categories of 1-morphisms are finite semisimple.  The
morphisms into `f'` and into `f` are counted by the morphisms between the identity and the
composites with `g`, so that `f` and `f'` are isomorphic.

## Main results

* `CategoryTheory.Linear.IsFiniteSemisimple.finrank_hom_comm`: in a finite semisimple category the
  spaces of morphisms in the two directions have the same dimension.
* `CategoryTheory.Linear.IsFiniteSemisimple.nonempty_iso_of_finrank_hom_eq`: these dimensions
  determine an object.
* `HigherFusion.nonempty_adjunction_symm`: a right adjoint is a left adjoint.
-/

universe w w' v u

open CategoryTheory Bicategory Limits

namespace CategoryTheory.Linear.IsFiniteSemisimple

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  (h : IsFiniteSemisimple k C)

include h

/-- The spaces of morphisms in the two directions have the same dimension. -/
theorem finrank_hom_comm (X Y : C) : Module.finrank k (X ⟶ Y) = Module.finrank k (Y ⟶ X) := by
  have := h.1
  have := SemisimpleAbelian.hasKernels_of_regular C h.exists_regular
  have hs (X : C) : ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) := by
    obtain ⟨n, S, b, hS, hb, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject X
    exact ⟨n, S, b, hS, hb, ⟨e.symm⟩⟩
  exact (TensorCat.nonempty_hom_linearEquiv_of_isSemisimpleObject (k := k) (hs X)
    (hs Y)).some.finrank_eq

/-- The two notions of a finite semisimple category agree. -/
theorem isFiniteSemisimpleCategory : IsFiniteSemisimpleCategory C k where
  toIsSemisimpleCategory := h.1
  finiteDimensional_hom := h.2.1
  finite_simpleClasses := by
    obtain ⟨s, hs⟩ := h.2.2
    choose S hS e using fun x : {x : _root_.Quotient (isIsomorphicSetoid C) // Simple x.out} =>
      hs x.1.out x.2
    refine Finite.of_injective (fun x => (⟨S x, hS x⟩ : s)) fun x y hxy => Subtype.ext ?_
    rw [← _root_.Quotient.out_eq x.1, ← _root_.Quotient.out_eq y.1]
    exact _root_.Quotient.sound
      ⟨(e x).some ≪≫ eqToIso (congrArg Subtype.val hxy) ≪≫ (e y).some.symm⟩

/-- An object is determined by the dimensions of the spaces of morphisms into it. -/
theorem nonempty_iso_of_finrank_hom_eq [IsAlgClosed k] {X Y : C}
    (hXY : ∀ W : C, Module.finrank k (W ⟶ X) = Module.finrank k (W ⟶ Y)) : Nonempty (X ≅ Y) := by
  have := h.isFiniteSemisimpleCategory
  obtain ⟨I, _, S, o, h0, hs, d⟩ :=
    IsFiniteSemisimpleCategory.exists_homOrthogonal_family (C := C) k
  exact (d X).some.nonempty_iso_of_finrank_hom_eq (d Y).some o hs h0 fun i => hXY (S i)

end CategoryTheory.Linear.IsFiniteSemisimple

namespace HigherFusion

variable {B : Type u} [Bicategory.{w', v} B] [∀ a b : B, Preadditive (a ⟶ b)] {k : Type w} [Field k]
  [∀ a b : B, Linear k (a ⟶ b)]

include k in
/-- **A right adjoint with a right adjoint is a left adjoint** of the same 1-morphism. -/
theorem nonempty_adjunction_symm [IsAlgClosed k] [LocallyLinear k B]
    (hB : ∀ a b : B, Linear.IsFiniteSemisimple k (a ⟶ b)) {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (adj : f ⊣ g) {f' : a ⟶ b} (adj' : g ⊣ f') : Nonempty (g ⊣ f) := by
  obtain ⟨e⟩ := (hB a b).nonempty_iso_of_finrank_hom_eq (X := f') (Y := f) fun h => by
    have := postcomp_additive k a g
    have : (postcomp a g).Linear k := ⟨fun θ r => LocallyLinear.smul_whiskerRight r θ g⟩
    have := postcomp_additive k a f'
    have : (postcomp a f').Linear k := ⟨fun θ r => LocallyLinear.smul_whiskerRight r θ f'⟩
    calc Module.finrank k (h ⟶ f')
        = Module.finrank k (h ⟶ 𝟙 a ≫ f') :=
          (Linear.homCongr k (Iso.refl h) (λ_ f').symm).finrank_eq
      _ = Module.finrank k (h ≫ g ⟶ 𝟙 a) :=
          ((adj'.postcompAdj a).homLinearEquivOfLinear h (𝟙 a)).finrank_eq.symm
      _ = Module.finrank k (𝟙 a ⟶ h ≫ g) := (hB a a).finrank_hom_comm _ _
      _ = Module.finrank k (𝟙 a ≫ f ⟶ h) :=
          ((adj.postcompAdj a).homLinearEquivOfLinear (𝟙 a) h).finrank_eq.symm
      _ = Module.finrank k (f ⟶ h) := (Linear.homCongr k (λ_ f) (Iso.refl h)).finrank_eq
      _ = Module.finrank k (h ⟶ f) := (hB a b).finrank_hom_comm _ _
  exact BraidedDualizability.ThreeCells.nonempty_adjunction_of_iso_right adj' e

end HigherFusion

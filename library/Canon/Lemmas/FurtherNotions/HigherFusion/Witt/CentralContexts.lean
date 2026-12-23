import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.CentralLift
import Canon.Lemmas.TensorCat.Equivalence.Tensor

/-!
# Contexts over the centre

The linear Gray category of a context over a multifusion category is a context over its own central
endomorphisms, which are a symmetric multifusion category.

## Main definitions

* `FurtherNotions.MugerFibre.centre X`: the central endomorphisms of a context.
* `FurtherNotions.MugerFibre.centralContext X`: the context over them.
-/

universe v₁ u₁ w u

open CategoryTheory MonoidalCategory HigherFusion TensorCat
open FurtherProofs.MultifusionClassification

namespace FurtherNotions.MugerFibre

variable {k : Type w} [Field k] {n : ℕ} {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [BraidedCategory E]

/-- The central endomorphisms of a context over a multifusion category are a multifusion
category. -/
theorem isMultifusion_centralEnd [IsMultifusion k E] (X : ContextOver.{v₁, u₁, w, u} k E n) :
    IsMultifusion k X.1.toGrayCat.CentralEnd :=
  have := isEquivalence_lift X
  let _ : X.1.central.lift.asEquivalence.functor.Monoidal :=
    inferInstanceAs X.1.central.lift.Monoidal
  have : X.1.central.lift.asEquivalence.functor.Additive :=
    inferInstanceAs X.1.central.lift.Additive
  have : X.1.central.lift.asEquivalence.functor.Linear k :=
    inferInstanceAs (X.1.central.lift.Linear k)
  IsMultifusion.of_equivalence k X.1.central.lift.asEquivalence

/-- The components of the central endomorphisms are nondegenerate over them. -/
theorem isNondegenerateOver_eval (X : ContextOver.{v₁, u₁, w, u} k E n) (i : Fin (n + 1)) :
    IsNondegenerateOver k ((CentralEnd.ofFunctor (k := k) (𝟭 X.1.toGrayCat.CentralEnd)).fn i) := by
  have := isEquivalence_lift X
  have h := ((exists_contextOver_iff X.1).1 ⟨X, rfl⟩).2 i
  obtain ⟨h₁, -, ⟨_, _⟩, h₂⟩ := h
  let F := LinearGrayCat.CentralEnd.eval (D := X.1.toGrayCat) i
  have e : X.1.central.lift.inv ⋙ X.1.central.lift ⋙ F ≅ 𝟭 _ ⋙ F :=
    Functor.isoWhiskerRight X.1.central.lift.asEquivalence.counitIso F
  have : (X.1.central.lift ⋙ F).Full := inferInstanceAs (X.1.central.fn i).Full
  have : (X.1.central.lift ⋙ F).Faithful := inferInstanceAs (X.1.central.fn i).Faithful
  refine ⟨h₁, (CentralEnd.ofFunctor (𝟭 X.1.toGrayCat.CentralEnd)).linear i,
    ⟨.of_iso e, .of_iso e⟩, ?_⟩
  rw [← h₂]
  exact (Functor.essImage_comp_of_essSurj (F := X.1.central.lift) (G := F)).symm

/-- The linear Gray category of a context over its central endomorphisms. -/
def centralContext (X : ContextOver.{v₁, u₁, w, u} k E n) :
    ContextOver k X.1.toGrayCat.CentralEnd n :=
  ⟨⟨X.1.toGrayCat, CentralEnd.ofFunctor (𝟭 _)⟩, by
    obtain ⟨Y, hY⟩ := (exists_contextOver_iff ⟨X.1.toGrayCat, CentralEnd.ofFunctor (𝟭 _)⟩).2
      ⟨((exists_contextOver_iff X.1).1 ⟨X, rfl⟩).1, isNondegenerateOver_eval X⟩
    exact hY ▸ Y.2⟩

/-- The central endomorphisms of a context, as a symmetric multifusion category. -/
def centre {k : Type 1} [Field k] {A : SymmetricMultifusion k}
    (X : ContextOver.{1, 1, 1, 1} k A.carrier n) : SymmetricMultifusion k where
  carrier := X.1.toGrayCat.CentralEnd
  isMultifusion := have := A.isMultifusion; isMultifusion_centralEnd X
  symmetry := SymmetricCategory.symmetry

end FurtherNotions.MugerFibre

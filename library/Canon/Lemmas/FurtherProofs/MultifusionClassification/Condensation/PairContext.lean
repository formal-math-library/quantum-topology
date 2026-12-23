/-
The Morita context of free modules over split algebras.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Condensation.TrivialAlgebra
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Condensation.WordValues
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.ContextOfCorner
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.UnitEquivalence
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.WordCorner
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.WordFrames
import Canon.Lemmas.FurtherProofs.MultifusionClassification.NonzeroContexts

/-!
# Contexts of free modules over split algebras

Let `D` be a Morita context with one object, and `P i` products of split algebras of `D`, the first
one trivial.  The words of free modules over them are a Morita context.

## Main definitions

* `SplitAlgebra.centralCat P J`: the linear Gray category of words with its central functor.

## Main results

* `SplitAlgebra.invertibleContext`: it is a Morita context.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion Limits TensorCat
open ShortProofs.HigherFusion (InvertibleContext)

namespace FurtherProofs.MultifusionClassification.SplitAlgebra

attribute [local instance 1] StrictBicategory.category

section

variable {k : Type w} [Field k] {D : LinearGrayCat.{w, u} k (Fin 1)} {ι : Type}
  {S : ι → SplitAlgebra D} (P : ∀ i, (S i).Product) {E : Type u₁} [Category.{v₁} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] (J : D.CentralFunctor E)

/-- **The linear Gray category of words** of free modules over split algebras, with its central
functor. -/
noncomputable abbrev centralCat : CentralCat.{w, u} k ι E :=
  Algebroid.wordCentralCat (G := fun _ => PUnit.{u + 1}) (A := fun i => (P i).algebroid)
    (fun i => (P i).isCoherent_algebroid) (fun _ => ⟨PUnit.unit⟩) (fun i => (P i).isSplit_algebroid)
      J

variable {P J} {i j : ι}

/-- Words whose values are not zero are not zero. -/
theorem not_isZero_id_of_value {U : (gray P).hom i j} (h : ¬ IsZero (𝟙 (wordValue P U))) :
    ¬ IsZero (𝟙 U) := fun h' => h (by
  obtain ⟨_, _⟩ := (values P i j).linear U U
  have h₁ := ((values P i j).map U U).map_isZero h'
  rwa [(values P i j).map_id] at h₁)

/-- The object through which a monad splits is not zero if the monad is not. -/
theorem not_isZero_id_obj (S : SplitAlgebra D) (h : ¬ IsZero S.mon) : ¬ IsZero (𝟙 S.obj) :=
  fun h' => h ((isZero_comp_left k ((isZero_comp_right k S.free h').of_iso
    (ρ_ S.free).symm) S.split.r).of_iso S.split.ψ.symm)

end

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {D : LinearGrayCat.{u, u} k (Fin 1)} {J : D.CentralFunctor (SuperVec k).1}
  (hD : InvertibleContext k (⟨D, J⟩ : CentralCat k (Fin 1) (SuperVec k).1)) {n : ℕ}
  {S : Fin (n + 1) → SplitAlgebra D} {P : ∀ i, (S i).Product} {P' : ∀ i, (S i).reverse.Product}
  (hP : ∀ i, (P' i).prod = (P i).prod) (he : (P 0).algebroid.IsTrivial PUnit.unit)

include hD hP he

/-- **The words of free modules are a Morita context.** -/
theorem invertibleContext (hS : ∀ i, ¬ IsZero (S i).mon) (h₃ : (gray P).HasDuals)
    (h₄ : ∀ i, IsFusion k ((gray P).EndUnit i)) : InvertibleContext k (centralCat P J) := by
  refine InvertibleContext.of_corner (fun i j U V => isFiniteSemisimple_gray hP
    (hD.isFiniteSemisimple 0 0)) (fun F => hasAdjoints_gray hP (fun f => hD.hasAdjoints f) F) h₃ h₄
      (fun i j => ?_) ?_
  · refine ⟨Algebroid.wordObject _ _ _ PUnit.unit (D.unit 0) PUnit.unit,
      not_isZero_id_of_value (P := P) ?_⟩
    have h := not_isZero_id_tensor hD (not_isZero_id_obj (S i) (hS i))
      (not_isZero_id_obj (S j) (hS j))
    have e : D.tensor (S i).obj (D.tensor (D.unit 0) (D.tensor (S j).obj (D.unit 0))) =
        D.tensor (S i).obj (S j).obj := by
      rw [D.unit_tensor, D.tensor_unit]
    have key {x y : D.hom 0 0} (h : x = y) (hx : ¬ IsZero (𝟙 x)) : ¬ IsZero (𝟙 y) := h ▸ hx
    exact key e.symm h
  · exact InvertibleContext.of_isWeakEquivalence hD (Algebroid.cornerHom _ _ _ J he)
      (Algebroid.isWeakEquivalence_unitValueFunctor _ _ _ he) fun x => h₃ x

end FurtherProofs.MultifusionClassification.SplitAlgebra

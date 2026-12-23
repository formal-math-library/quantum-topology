/-
Equality of pairs of 1-morphisms and of pure tensors with different ends.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Functors

/-!
# Equality of pairs with different ends

Pairs of 1-morphisms whose components are equal are equal, also if their ends are only equal and not
the same; the same holds for the 2-morphisms of pure tensors.
-/

universe w u v

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open GrayCategories (arr cell_eq_iff)

variable {k : Type w} [Field k] {ι : Type} {E : Type v} [Category.{u} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] {X D : CentralCat.{w, u} k ι E} {i j : ι}
  {P Q P' Q' : Pair X D i j}

/-- Pairs of 1-morphisms are equal if their components are, also as to their ends. -/
theorem PairHom.heq_of_arr {p : PairHom P Q} {p' : PairHom P' Q'} (h : arr p.fst = arr p'.fst)
    (h' : arr p.snd = arr p'.snd) : P = P' ∧ Q = Q' ∧ p ≍ p' := by
  obtain ⟨x, d⟩ := P
  obtain ⟨y, e⟩ := Q
  obtain ⟨x', d'⟩ := P'
  obtain ⟨y', e'⟩ := Q'
  obtain ⟨f, g⟩ := p
  obtain ⟨f', g'⟩ := p'
  obtain ⟨h₁, h₂, h₃, -⟩ := cell_eq_iff.1 h
  obtain ⟨h₁', h₂', h₃', -⟩ := cell_eq_iff.1 h'
  dsimp only at h₁ h₂ h₁' h₂'
  subst h₁ h₂ h₁' h₂'
  obtain rfl := eq_of_heq h₃
  obtain rfl := eq_of_heq h₃'
  exact ⟨rfl, rfl, HEq.rfl⟩

variable [IsAlgClosed k] [IsMultifusion k E] {p q : PairHom P Q} {p' q' : PairHom P' Q'}

/-- 2-morphisms of pure tensors that differ by moving a coefficient are equal. -/
theorem PureTensor.Moves.cell_eq {a : PureTensor p q} {a' : PureTensor p' q'} (h : a.Moves a')
    (hp : arr p.fst = arr p'.fst) (hp' : arr p.snd = arr p'.snd) (hq : arr q.fst = arr q'.fst)
    (hq' : arr q.snd = arr q'.snd) :
    GrayCategories.cell (B := (homCore X D i j).toTwoCat) (show p ⟶ q from a.toHom) =
      GrayCategories.cell (B := (homCore X D i j).toTwoCat) (show p' ⟶ q' from a'.toHom) := by
  obtain ⟨rfl, rfl, hp⟩ := PairHom.heq_of_arr hp hp'
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq (PairHom.heq_of_arr hq hq').2.2
  exact congrArg _ h.toHom_eq

end FurtherProofs.RelativeProduct

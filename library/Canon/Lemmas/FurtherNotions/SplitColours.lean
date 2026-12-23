/-
Coloured homology of a link with one strand on a sublink and the Kirby colour elsewhere.
-/
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.Value

/-!
# The Kirby colour on a part of the components

A functor of tuples that is additive in each variable takes a tuple of sums to the sum over all
choices of summands.  The Kirby colour is the sum of its two halves, so where some components of a
link keep one strand and the others carry the Kirby colour, the homology is the product, over the
parities of the latter, of the homologies coloured by halves.

## Main results

* `FurtherNotions.nonempty_equiv_summands`: the value at a tuple of sums.
* `FurtherNotions.nonempty_splitValue_equiv`: the value at one strand and the Kirby colour.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits FoamCat FoamCat.KirbyColour

attribute [local instance] FoamCat.Indization.preadditive PrTensorLemmas.gradedObjectPreadditive

namespace FurtherNotions

/-- **The value at a tuple of sums**: a functor that is additive in each variable takes a tuple of
finite sums to the product of its values at all tuples of summands. -/
theorem nonempty_equiv_summands {n : ℕ} {k : Type} [Field k] {C : Type*} [Category C]
    [Preadditive C] {F : (Fin n → C) ⥤ ModuleCat.{0} k} (hF : AdditiveInEach F) {X : Fin n → C}
    {α : Fin n → Type} [∀ l, Fintype (α l)] {Y : ∀ l, α l → C}
    (h : ∀ l, ∃ (i : ∀ b, Y l b ⟶ X l) (π : ∀ b, X l ⟶ Y l b), (∀ b, i b ≫ π b = 𝟙 _) ∧
      (∀ b c, b ≠ c → i b ≫ π c = 0) ∧ ∑ b, π b ≫ i b = 𝟙 _) :
    Nonempty (F.obj X ≃ₗ[k] ((a : ∀ l, α l) → F.obj fun l => Y l (a l))) := by
  classical
  choose i π hone hzero hsum using h
  let B : Bicone fun a : ∀ l, α l => F.obj fun l => Y l (a l) :=
    { pt := F.obj X
      π a := F.map fun l => π l (a l)
      ι a := F.map fun l => i l (a l)
      ι_π a b := by
        split_ifs with hab
        · subst hab
          rw [← F.map_comp, eqToHom_refl, ← F.map_id]
          exact congrArg F.map (funext fun l => hone l (a l))
        · obtain ⟨l, hl⟩ := Function.ne_iff.1 hab
          rw [← F.map_comp]
          exact hF.map_eq_zero _ l (hzero l _ _ hl) }
  have total : ∑ a, B.π a ≫ B.ι a = 𝟙 B.pt := by
    simp only [B, ← F.map_comp]
    refine (hF.map_sum (A := X) (B := X) fun l b => π l b ≫ i l b).symm.trans ?_
    exact (congrArg F.map (funext hsum)).trans (F.map_id _)
  exact ⟨(biproduct.uniqueUpToIso _ (isBilimitOfTotal B total) ≪≫
    ModuleCat.biproductIsoPi fun a : ∀ l, α l => F.obj fun l => Y l (a l)).toLinearEquiv⟩

variable {n : ℕ} {k : Type} [Field k] [CharZero k] {Φ : MultilinearFunctor k n}
  {Ψ : (Fin n → AnnularColour k) ⥤ GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}

/-- **One strand on a sublink and the Kirby colour elsewhere**: the value at these colours is the
product, over the parities that are odd on the sublink, of the values at one strand and halves. -/
theorem nonempty_splitValue_equiv (hΨ : IsColourExtension Φ.toFunctor Ψ) (L₁ : Finset (Fin n))
    (p : ℤ × ℤ) :
    Nonempty (Ψ.obj (fun l => if l ∈ L₁ then (colourEmbedding k).obj (ShiftedDottedTL.obj k 0 1)
        else kirbyColour k) p ≃ₗ[k]
      ((a : {a : Fin n → Fin 2 // IsSublinkParity L₁ a}) → Ψ.obj (sublinkLabels k L₁ a) p)) := by
  classical
  let α : Fin n → Type := fun l => {b : Fin 2 // l ∈ L₁ → b = 1}
  let Y : ∀ l, α l → AnnularColour k := fun l b => sublinkLabels k L₁ (fun _ => b.1) l
  have parts : ∀ l, ∃ (i : ∀ b, Y l b ⟶ if l ∈ L₁ then
        (colourEmbedding k).obj (ShiftedDottedTL.obj k 0 1) else kirbyColour k)
      (π : ∀ b, (if l ∈ L₁ then (colourEmbedding k).obj (ShiftedDottedTL.obj k 0 1) else
        kirbyColour k) ⟶ Y l b), (∀ b, i b ≫ π b = 𝟙 _) ∧
      (∀ b c, b ≠ c → i b ≫ π c = 0) ∧ ∑ b, π b ≫ i b = 𝟙 _ := fun l => by
    by_cases hl : l ∈ L₁
    · have : Unique (α l) := ⟨⟨⟨1, fun _ => rfl⟩⟩, fun b => Subtype.ext (b.2 hl)⟩
      have hY : Y l = fun _ => (colourEmbedding k).obj (ShiftedDottedTL.obj k 0 1) :=
        funext fun b => Finset.piecewise_eq_of_mem _ _ _ hl
      rw [hY, if_pos hl]
      exact ⟨fun _ => 𝟙 _, fun _ => 𝟙 _, fun _ => Category.comp_id _,
        fun b c hbc => absurd (Subsingleton.elim b c) hbc, by simp⟩
    · have hY : Y l = fun b => half k b.1 :=
        funext fun b => Finset.piecewise_eq_of_notMem _ _ _ hl
      rw [hY, if_neg hl]
      refine ⟨fun b => halfIncl b.1, fun b => halfProj b.1, fun b => halfIncl_halfProj b.1,
        fun b c hbc => halfIncl_halfProj_ne fun h => hbc (Subtype.ext h), ?_⟩
      exact (Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun b => fun h => absurd h hl) _
        (fun b => halfProj (k := k) b ≫ halfIncl b) fun _ => rfl).trans sum_halfProj_halfIncl
  obtain ⟨e⟩ := nonempty_equiv_summands (additiveInEach_value hΨ p) parts
  let c : {a : Fin n → Fin 2 // IsSublinkParity L₁ a} ≃ ∀ l, α l :=
    { toFun a l := ⟨a.1 l, a.2 l⟩
      invFun a := ⟨fun l => (a l).1, fun l => (a l).2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  exact ⟨e.trans (LinearEquiv.piCongrLeft k
    (fun a : ∀ l, α l => (Ψ ⋙ GradedObject.eval p).obj fun l => Y l (a l)) c).symm⟩

end FurtherNotions

end

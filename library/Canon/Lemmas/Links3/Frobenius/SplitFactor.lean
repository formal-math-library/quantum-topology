import Canon.Lemmas.BordismPresentation.Generation.NormalForm.Laws
import Canon.Lemmas.Links3.Frobenius.Cocommutative
import Canon.Published3.Frobenius.CobordismState

/-!
# Splitting the factors of a tensor power

For a commutative Frobenius object `X` of a symmetric monoidal category,
`Published3.Frobenius.splitFactor X m j` applies the comultiplication to the factor `j` of `X^{⊗m}`
and moves one of the two new factors to the front.

* `Published3.Frobenius.splitFactor_up_self`: splitting a factor twice.
* `Published3.Frobenius.splitFactor_comm`: the splittings of two factors commute.
* `Published3.Frobenius.outgoingState_comp_splitFactor`: splitting the state of a surface at two
  boundary circles of one component gives the same morphism.
* `Published3.Frobenius.outgoingState_succ`: the state of a surface from that of the surface
  without its first boundary circle, for any other circle of the same component.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj BarNatan BraidRep

open BarNatan.Smoothing (circles)

open BordismPresentation.NormalForm

namespace Published3.Frobenius

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] (X : C)
  [FrobeniusObj X]

/-- The first factor is split by the comultiplication. -/
theorem splitFactor_zero (m : ℕ) : splitFactor X (m + 1) 0 = comulFront X m :=
  rfl

/-- The split of a later factor passes the first one. -/
theorem splitFactor_succ {m : ℕ} (i : Fin m) :
    splitFactor X (m + 1) i.succ = up X (splitFactor X m i) ≫ swapFront X m :=
  rfl

/-- Splitting a factor twice is splitting one of the two new factors. -/
theorem splitFactor_up_self : ∀ {m : ℕ} (i : Fin m),
    splitFactor X m i ≫ up X (splitFactor X m i) = splitFactor X m i ≫ comulFront X m
  | m + 1, i => by
    induction i using Fin.cases with
    | zero => exact comulFront_comulFront X m
    | succ i =>
      rw [splitFactor_succ, up_comp, Category.assoc, swapFront_natural_assoc, ← up_comp_assoc,
        splitFactor_up_self i, up_comp, Category.assoc, Category.assoc, comulFront_slide]

/-- The splittings of two factors commute. -/
theorem splitFactor_comm : ∀ {m : ℕ} {i j : Fin m}, i ≠ j →
    splitFactor X m i ≫ up X (splitFactor X m j) =
      splitFactor X m j ≫ up X (splitFactor X m i) ≫ swapFront X m
  | m + 1, i, j, h => by
    have key : ∀ b : Fin m, splitFactor X (m + 1) 0 ≫ up X (splitFactor X (m + 1) b.succ) =
        splitFactor X (m + 1) b.succ ≫ up X (splitFactor X (m + 1) 0) ≫ swapFront X (m + 1) :=
      fun b => by
        rw [splitFactor_zero, splitFactor_succ, up_comp, comulFront_natural_assoc, up_comulFront_eq]
        simp only [Category.assoc, swapFront_swapFront, swapFront_swapFront_assoc, Category.comp_id]
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl h
      | succ b => exact key b
    | succ a =>
      induction j using Fin.cases with
      | zero => rw [reassoc_of% key a, swapFront_swapFront, Category.comp_id]
      | succ b =>
        have hab : a ≠ b := fun e => h (congrArg Fin.succ e)
        rw [splitFactor_succ, splitFactor_succ, up_comp, up_comp]
        simp only [Category.assoc]
        rw [swapFront_natural_assoc, swapFront_natural_assoc, ← up_comp_assoc, splitFactor_comm hab]
        simp only [up_comp, Category.assoc]
        rw [swapFront_yangBaxter]

/-- The split of a later factor of a tensor product of two states. -/
theorem tensorHom_comp_splitFactor {m : ℕ} (g : 𝟙_ C ⟶ X) (s : 𝟙_ C ⟶ tensorPow X m) (i : Fin m) :
    ((λ_ (𝟙_ C)).inv ≫ (g ⊗ₘ s)) ≫ splitFactor X (m + 1) i.succ =
      ((λ_ (𝟙_ C)).inv ≫ (g ⊗ₘ (s ≫ splitFactor X m i))) ≫ (braidFirst X (tensorPow X m)).hom := by
  change ((λ_ (𝟙_ C)).inv ≫ (g ⊗ₘ s)) ≫ X ◁ splitFactor X m i ≫ _ = _
  rw [← tensorHom_comp_whiskerLeft, Category.assoc]
  exact ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))).symm

/-- Two circles of the surface without its first boundary circle lie on one component exactly if
they did so before. -/
theorem dropFirst_rel {m : ℕ} (S : Cobordism (circles 0) (circles (m + 1))) (i j : Fin m) :
    (dropFirst S).rel.r (circle i) (circle j) ↔ S.rel.r (circle i.succ) (circle j.succ) :=
  Iff.rfl

variable (A : CommFrob.Obj C)

/-- Splitting the state of a surface at two boundary circles of one component gives the same
morphism. -/
theorem outgoingState_comp_splitFactor : ∀ {m : ℕ} (S : Cobordism (circles 0) (circles m))
    {i j : Fin m}, S.rel.r (circle i) (circle j) →
      outgoingState A m S ≫ splitFactor A.X m i = outgoingState A m S ≫ splitFactor A.X m j
  | m + 1, S, i, j, hij => by
    have := A.comm
    have : IsCommComonObj A.X := ⟨comul_braiding A.X⟩
    have ih : ∀ {a b : Fin m}, S.rel.r (circle a.succ) (circle b.succ) →
        outgoingState A m (dropFirst S) ≫ splitFactor A.X m a =
          outgoingState A m (dropFirst S) ≫ splitFactor A.X m b :=
      outgoingState_comp_splitFactor (dropFirst S)
    by_cases h : ∃ j : Fin m, S.rel.r (circle 0) (circle j.succ)
    · rw [outgoingState, dif_pos h]
      set f := Fin.find _ h
      have hf : S.rel.r (circle 0) (circle f.succ) := Fin.find_spec h
      simp only [Category.assoc]
      have h1 : ∀ a : Fin m, S.rel.r (circle 0) (circle a.succ) →
          outgoingState A m (dropFirst S) ≫ splitFactor A.X m f ≫ splitFactor A.X _ a.succ =
            outgoingState A m (dropFirst S) ≫ splitFactor A.X m f ≫ splitFactor A.X _ 0 := by
        intro a ha
        have hfa := ih (S.rel.trans (S.rel.symm hf) ha)
        rw [splitFactor_succ, splitFactor_zero]
        by_cases e : a = f
        · rw [e, reassoc_of% splitFactor_up_self A.X f, comulFront_swapFront]
        · rw [← splitFactor_comm A.X e, ← reassoc_of% hfa, splitFactor_up_self]
      have h2 : ∀ a b : Fin m, ¬S.rel.r (circle 0) (circle a.succ) →
          S.rel.r (circle a.succ) (circle b.succ) →
          outgoingState A m (dropFirst S) ≫ splitFactor A.X m f ≫ splitFactor A.X _ a.succ =
            outgoingState A m (dropFirst S) ≫ splitFactor A.X m f ≫ splitFactor A.X _ b.succ := by
        intro a b ha hab
        have ea : a ≠ f := fun e => ha (e ▸ hf)
        have eb : b ≠ f := fun e => ha (S.rel.trans (e ▸ hf) (S.rel.symm hab))
        rw [splitFactor_succ, splitFactor_succ, ← splitFactor_comm A.X ea,
          ← splitFactor_comm A.X eb, reassoc_of% ih hab]
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => rfl
        | succ b => exact (h1 b hij).symm
      | succ a =>
        induction j using Fin.cases with
        | zero => exact h1 a (S.rel.symm hij)
        | succ b =>
          by_cases ha : S.rel.r (circle 0) (circle a.succ)
          · exact (h1 a ha).trans (h1 b (S.rel.trans ha hij)).symm
          · exact h2 a b ha hij
    · rw [outgoingState, dif_neg h]
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => rfl
        | succ b => exact absurd ⟨b, hij⟩ h
      | succ a =>
        induction j using Fin.cases with
        | zero => exact absurd ⟨a, S.rel.symm hij⟩ h
        | succ b =>
          exact (tensorHom_comp_splitFactor A.X _ _ a).trans ((congrArg (fun t =>
            ((λ_ (𝟙_ C)).inv ≫ (_ ⊗ₘ t)) ≫ (braidFirst A.X _).hom) (ih hij)).trans
              (tensorHom_comp_splitFactor A.X _ _ b).symm)

/-- **The state of a surface from the surface without its first boundary circle**: any other
boundary circle of the same component may be split. -/
theorem outgoingState_succ {m : ℕ} (S : Cobordism (circles 0) (circles (m + 1))) {j : Fin m}
    (hj : S.rel.r (circle 0) (circle j.succ)) :
    outgoingState A (m + 1) S = outgoingState A m (dropFirst S) ≫ splitFactor A.X m j := by
  have h : ∃ j : Fin m, S.rel.r (circle 0) (circle j.succ) := ⟨j, hj⟩
  rw [outgoingState, dif_pos h]
  exact outgoingState_comp_splitFactor A (dropFirst S)
    (S.rel.trans (S.rel.symm (Fin.find_spec h)) hj)

/-- The state of a surface whose first boundary circle is alone on its component, of genus `g`: the
state of genus `g` beside the state of the other components. -/
theorem outgoingState_succ_of_forall {m : ℕ} (S : Cobordism (circles 0) (circles (m + 1)))
    (h : ∀ j : Fin m, ¬S.rel.r (circle 0) (circle j.succ)) :
    outgoingState A (m + 1) S = (λ_ (𝟙_ C)).inv ≫
      (genusState A.X (S.genus (circle 0)) ⊗ₘ outgoingState A m (dropFirst S)) := by
  rw [outgoingState, dif_neg (not_exists.2 h)]
  rfl

end Published3.Frobenius

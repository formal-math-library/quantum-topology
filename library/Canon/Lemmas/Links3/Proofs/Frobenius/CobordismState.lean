import Canon.Lemmas.Links3.Frobenius.SplitFactor
import Canon.Lemmas.Links3.Proofs.Category.FrobeniusSchurExponent
import Canon.Lemmas.Links3.Proofs.Frobenius.Handle
import Canon.Other.Proofs.Lemmas.Category.Frobenius.NormalForm.State

/-!
# States of surfaces

The proofs about words of Frobenius operations describe a surface with `m` outgoing boundary circles
by the genera of its closed components, the partition of the circles among the other components and
the genera of these. These are the official cobordisms from no circles to `m` circles, and the
standard state of the proofs is the official state of the surface.

## Main definitions and results

In the namespace `Published3.Links.CobordismState`:

* `cobordismEquiv`: the descriptions of a surface agree.
* `state_eq`: the states agree.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj

namespace Published3.Links.CobordismState

open BarNatan Canon.FrobeniusWord Published3.Frobenius FSExponent
open BarNatan.Smoothing (circles)

/-- The boundary circles of a surface without ingoing circles. -/
def portEquiv (m : ℕ) : Port (circles 0) (circles m) ≃ Fin m where
  toFun := Sum.elim Fin.elim0 (Sum.elim Fin.elim0 id)
  invFun := circle
  left_inv
    | .inl i => i.elim0
    | .inr (.inl i) => Fin.elim0 i
    | .inr (.inr _) => rfl
  right_inv _ := rfl

/-- **Surfaces with `m` outgoing circles.** The invariants of the proofs are the official cobordisms
from no circles to `m` circles: both have the same closed components, the same partition of the
circles among the components, and the same genera. -/
noncomputable def cobordismEquiv (m : ℕ) : Invariant m ≃ Cobordism (circles 0) (circles m) where
  toFun U :=
    { rel := U.rel.comap (portEquiv m)
      decRel := Classical.decRel _
      rel_pair i := i.elim0
      rel_pair' i := i.elim0
      genus := U.genus ∘ portEquiv m
      genus_congr _ _ h := U.genus_congr h
      closed := U.closed }
  invFun S :=
    { closed := S.closed
      rel := S.rel.comap circle
      genus := S.genus ∘ circle
      genus_congr _ _ h := S.genus_congr _ _ h }
  left_inv _ := rfl
  right_inv S := Cobordism.ext'
    (fun x y => by
      obtain ⟨i, rfl⟩ := (portEquiv m).symm.surjective x
      obtain ⟨j, rfl⟩ := (portEquiv m).symm.surjective y
      rfl)
    (fun x => by
      obtain ⟨i, rfl⟩ := (portEquiv m).symm.surjective x
      rfl) rfl

variable {m : ℕ}

/-- Forgetting the first circle is removing it from the surface. -/
theorem dropFirst_cobordismEquiv (U : Invariant (m + 1)) :
    dropFirst (cobordismEquiv (m + 1) U) = cobordismEquiv m U.tail :=
  (cobordismEquiv m).symm.injective rfl

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Split

variable [BraidedCategory C] (X : C) [ComonObj X]

/-- The two ways to split off a factor of a tensor power agree. -/
theorem split_comp_tensorPowIso : ∀ {m : ℕ} (i : Fin m),
    split X i ≫ (tensorPowIso X (m + 1)).hom = (tensorPowIso X m).hom ≫ splitFactor X m i
  | m + 1, i => by
    have h0 {P Q : C} (e : P ⟶ Q) : (Δ[X] ▷ P ≫ (α_ X X P).hom) ≫ X ◁ X ◁ e =
        X ◁ e ≫ Δ[X] ▷ Q ≫ (α_ X X Q).hom := by
      simp [whisker_exchange_assoc]
    have h1 {P P' Q Q' : C} {s : P ⟶ X ⊗ P'} {s' : Q ⟶ X ⊗ Q'} {e : P ⟶ Q} {e' : P' ⟶ Q'}
        (h : s ≫ X ◁ e' = e ≫ s') : (X ◁ s ≫ Canon.tensorCrossing X X P') ≫ X ◁ X ◁ e' =
          X ◁ e ≫ X ◁ s' ≫ (BraidRep.braidFirst X Q').hom := by
      have hn := Canon.tensorCrossing_naturality (𝟙 X) (𝟙 X) e'
      simp only [id_tensorHom] at hn
      rw [Category.assoc, ← hn, ← whiskerLeft_comp_assoc, h, whiskerLeft_comp, Category.assoc]
      rfl
    induction i using Fin.cases with
    | zero => exact h0 _
    | succ i => exact h1 (split_comp_tensorPowIso i)

end Split

/-- The states of the connected surfaces with one boundary circle agree. -/
theorem genusState_eq (X : C) [FrobeniusObj X] (g : ℕ) :
    Canon.genusState X g = genusState X g :=
  have : Canon.IsFrobeniusObj X :=
    ⟨(FrobeniusObj.mul_comul' X).symm, (FrobeniusObj.mul_comul X).symm⟩
  FrobeniusHandle.genusState_eq X g

variable [SymmetricCategory C] (A : CommFrob.Obj C)

/-- The states of the surfaces without boundary agree. -/
theorem state_zero (U : Invariant 0) : state A.X U = outgoingState A 0 (cobordismEquiv 0 U) := by
  have hc (g : ℕ) : closedAct A.X g 0 = genusState A.X g ≫ ε[A.X] := by
    change ((λ_ (𝟙_ C)).inv ≫ Canon.genusState A.X g ▷ 𝟙_ C) ≫ ε[A.X] ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom = _
    rw [genusState_eq, unitors_inv_equal, unitors_equal]
    simp
  let := endUnitCommMonoid (C := C)
  have key (s : Multiset ℕ) : s.foldr (fun g (f : Canon.tensorPow A.X 0 ⟶ Canon.tensorPow A.X 0) =>
      f ≫ closedAct A.X g 0) (𝟙 _) =
        Multiset.prod (M := End (𝟙_ C)) (s.map fun g => genusState A.X g ≫ ε[A.X]) := by
    induction s using Multiset.induction_on with
    | empty => rfl
    | cons g s ih =>
      rw [Multiset.foldr_cons, ih, hc, Multiset.map_cons, Multiset.prod_cons]
      rfl
  exact key _

/-- The states of the surfaces whose boundary circles are outgoing agree. -/
theorem state_eq_outgoingState : ∀ {m : ℕ} (U : Invariant m),
    state A.X U ≫ (tensorPowIso A.X m).hom = outgoingState A m (cobordismEquiv m U)
  | 0, U => (Category.comp_id _).trans (state_zero A U)
  | m + 1, U => by
    by_cases h : ∃ i : Fin m, U.rel 0 i.succ
    · rw [state, dif_pos h, Category.assoc, split_comp_tensorPowIso, reassoc_of% state_eq_outgoingState U.tail,
        outgoingState_succ A (cobordismEquiv (m + 1) U) (j := h.choose) h.choose_spec,
        dropFirst_cobordismEquiv]
      rfl
    · have hs {P Q : C} (g : 𝟙_ C ⟶ A.X) (s : 𝟙_ C ⟶ P) (e : P ⟶ Q) :
          (s ≫ (λ_ P).inv ≫ g ▷ P) ≫ A.X ◁ e = (λ_ (𝟙_ C)).inv ≫ (g ⊗ₘ (s ≫ e)) := by
        simp [tensorHom_def', ← whisker_exchange]
      rw [state_succ_of_not_rel A.X U (not_exists.1 h),
        outgoingState_succ_of_forall A (cobordismEquiv (m + 1) U) (not_exists.1 h),
        dropFirst_cobordismEquiv, ← state_eq_outgoingState U.tail, ← genusState_eq]
      exact hs _ _ _

/-- **States of surfaces.** The standard state of the invariant of a surface is the official value
of the theory at the surface, as a cobordism from no circles to `m` circles. -/
theorem state_eq (U : Invariant m) :
    state A.X U ≫ (tensorPowIso A.X m).hom = cobordismState A 0 m (cobordismEquiv m U) :=
  state_eq_outgoingState A U

end Published3.Links.CobordismState

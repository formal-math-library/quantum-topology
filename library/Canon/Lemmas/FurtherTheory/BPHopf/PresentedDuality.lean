/-
Duality in presented braided monoidal categories with a self-dual generator.
-/
import Canon.Lemmas.FurtherTheory.BPHopf.PresentedTwist
import Canon.Lemmas.FurtherTheory.BPHopf.SelfDual
import Canon.Lemmas.Pivotal.CurlRibbon

/-!
# Presented braided monoidal categories with a self-dual generator

If the generator `H` is its own dual, so is every tensor power `Hⁿ`, by the nested evaluations
`evₙ₊₁ = ev ∘ (id ⊗ evₙ ⊗ id)`.  Let `t` be an automorphism of `H` that commutes with the operations
and slides over the evaluation, with `ev ∘ c ∘ (t ⊗ id) = ev`.  Then the balanced products of `t`
are a ribbon structure, the duality is two-sided and the twist of every object is its curl.

## Main definitions

* `CategoryTheory.PROB.Presented.selfPairing n`: the pairing of `Hⁿ` with itself.
* `CategoryTheory.PROB.Presented.rightRigidCategory`: every object is its own dual.

## Main results

* `CategoryTheory.PROB.Presented.isRibbon_twistOf`: the twist is a ribbon structure.
* `CategoryTheory.PROB.Presented.matesAgree`: the duality is two-sided.
* `CategoryTheory.PROB.Presented.twistOf_eq_curl`: the twist is the curl.
-/

universe u

open CategoryTheory MonoidalCategory SelfDual

namespace CategoryTheory.PROB.Presented

variable {G : ℕ → ℕ → Type u} {R : ∀ a b : ℕ, Word G a b → Word G a b → Prop}

/-- Identities between equal objects can be left out before a pairing. -/
theorem tensorHom_eqToHom_comp_heq {X X' Y Y' Z : Presented R} (h : X = Y) (h' : X' = Y')
    (f : Y ⊗ Y' ⟶ Z) : (eqToHom h ⊗ₘ eqToHom h') ≫ f ≍ f := by
  subst h h'
  simp

/-- Nesting is strictly associative. -/
theorem nest_nest_heq {A A' B B' D D' : Presented R} (f : A' ⊗ A ⟶ 𝟙_ _) (g : B' ⊗ B ⟶ 𝟙_ _)
    (h : D' ⊗ D ⟶ 𝟙_ _) : nest f (nest g h) ≍ nest (nest f g) h := by
  rw [nest_nest, associator_eq, associator_eq, eqToIso.hom, eqToIso.inv]
  exact tensorHom_eqToHom_comp_heq _ _ _

variable [ExactPairing (mk 1 : Presented R) (mk 1)]

/-- The pairing of a tensor power of a self-dual generator with itself: the evaluation of the
generator around that of the power with one factor less. -/
@[instance_reducible]
def selfPairing : (n : ℕ) → ExactPairing (mk n : Presented R) (mk n)
  | 0 => inferInstanceAs (ExactPairing (𝟙_ (Presented R)) (𝟙_ (Presented R)))
  | n + 1 =>
    letI := selfPairing n
    letI : ExactPairing (mk n ⊗ mk 1 : Presented R) (mk 1 ⊗ mk n) := ExactPairing.tensor
    exactPairingCongrRight (X := (mk n ⊗ mk 1 : Presented R)) (Y' := (mk 1 ⊗ mk n : Presented R))
      (eqToIso (congrArg mk (Nat.add_comm n 1)))

/-- The duals of the tensor powers of a self-dual generator: every object is its own dual. -/
@[instance_reducible]
def rightRigidCategory : RightRigidCategory (Presented R) where
  rightDual X := { rightDual := X, exact := selfPairing X.rank }

/-- The evaluation of a tensor power of the generator. -/
abbrev powEv (n : ℕ) : (mk n ⊗ mk n : Presented R) ⟶ 𝟙_ _ :=
  @ExactPairing.evaluation _ _ _ _ _ (selfPairing n)

/-- The evaluation of one factor more is that of the generator around the given one. -/
theorem powEv_succ (n : ℕ) :
    powEv (R := R) (n + 1) ≍ nest (powEv (R := R) n) (ε_ (mk 1) (mk 1)) := by
  have h : powEv (R := R) (n + 1) = eqToHom (congrArg mk (Nat.add_comm n 1)) ▷
      (mk n ⊗ mk 1 : Presented R) ≫ (nest (powEv n) (ε_ (mk 1) (mk 1)) :
        (mk 1 ⊗ mk n : Presented R) ⊗ (mk n ⊗ mk 1) ⟶ 𝟙_ (Presented R)) := rfl
  rw [h, eqToHom_whiskerRight]
  exact eqToHom_comp_heq _ _

/-- The evaluation of one factor more is also the given one around that of the generator. -/
theorem powEv_succ' (n : ℕ) :
    powEv (R := R) (n + 1) ≍ nest (ε_ (mk 1) (mk 1)) (powEv (R := R) n) := by
  induction n with
  | zero =>
    refine (powEv_succ 0).trans ?_
    have h0 : powEv (R := R) 0 = (ρ_ (𝟙_ (Presented R))).hom := rfl
    rw [h0]
    have h1 := nest_unit_left (C := Presented R) (ε_ (mk 1) (mk 1))
    have h2 := nest_unit_right (C := Presented R) (ε_ (mk 1) (mk 1))
    simp only [leftUnitor_eq (mk 1 : Presented R), rightUnitor_eq (mk 1 : Presented R),
      eqToIso.hom] at h1 h2
    exact ((heq_of_eq h1).trans (tensorHom_eqToHom_comp_heq _ _ _)).trans
      ((heq_of_eq h2).trans (tensorHom_eqToHom_comp_heq _ _ _)).symm
  | succ n ih =>
    have e : (mk (n + 1) : Presented R) = mk 1 ⊗ mk n := congrArg mk (Nat.add_comm n 1)
    refine (powEv_succ (n + 1)).trans ((nest_heq (A := mk (n + 1)) (A' := mk (n + 1))
      (A₁ := mk 1 ⊗ mk n) (A₁' := mk n ⊗ mk 1) e rfl rfl rfl ih HEq.rfl).trans ?_)
    exact (nest_nest_heq _ _ _).symm.trans (nest_heq rfl rfl rfl e.symm HEq.rfl (powEv_succ n).symm)

variable {t : (mk 1 : Presented R) ⟶ mk 1}

/-- If the twisted crossing does not change the evaluation of the generator, it does not change
that of a tensor power. -/
theorem balanceApp_turn (ht : t ▷ (mk 1 : Presented R) ≫ (β_ (mk 1 : Presented R) (mk 1)).hom ≫
      ε_ (mk 1) (mk 1) = ε_ (mk 1) (mk 1)) (n : ℕ) :
    balanceApp t (mk n) ▷ (mk n : Presented R) ≫ (β_ (mk n : Presented R) (mk n)).hom ≫ powEv n =
      powEv n := by
  induction n with
  | zero =>
    have h : 𝟙 (𝟙_ (Presented R)) ▷ 𝟙_ (Presented R) ≫ (β_ (𝟙_ (Presented R)) (𝟙_ _)).hom ≫
        (ρ_ (𝟙_ (Presented R))).hom = (ρ_ (𝟙_ (Presented R))).hom := by
      rw [id_whiskerRight, Category.id_comp, braiding_rightUnitor, unitors_equal]
    exact h
  | succ n ih =>
    let := selfPairing (R := R) n
    refine eq_of_heq ((turn_heq (congrArg mk (Nat.add_comm n 1)) _ (powEv_succ n)).trans ?_)
    have h := monodromy_whiskerRight_braiding_nest (mk n : Presented R) (mk n) (mk 1) (mk 1)
      (balanceApp t (mk n)) t
    rw [ht] at h
    exact (heq_of_eq (h.trans (congrArg (nest _) ih))).trans (powEv_succ' n).symm

variable (h : ∀ (a b : ℕ) (g : G a b),
  homMk (.op g) ≫ balanceApp t (mk b) = balanceApp t (mk a) ≫ homMk (.op g))

include h in
/-- The duality of the tensor powers of the generator is two-sided: the transposes of a morphism
by the evaluations on the left and on the right agree. -/
theorem matesAgree (ht : t ▷ (mk 1 : Presented R) ≫ (β_ (mk 1 : Presented R) (mk 1)).hom ≫
      ε_ (mk 1) (mk 1) = ε_ (mk 1) (mk 1)) {m n : ℕ} (f : (mk m : Presented R) ⟶ mk n) :
    letI := selfPairing (R := R) m
    letI := selfPairing (R := R) n
    Pivotal.MatesAgree (mk m) (mk m) (mk n) (mk n) f := by
  let := selfPairing (R := R) m
  let := selfPairing (R := R) n
  obtain ⟨w, rfl⟩ := homMk_surjective f
  exact matesAgree_of_turn (balanceApp_turn ht m) (balanceApp_turn ht n)
    (homMk_comp_balanceApp t h w)

variable [IsIso t]

/-- A twist whose value on the generator slides over the evaluation is a ribbon structure, for any
choice of duals. -/
theorem isRibbon_twistOf [RightRigidCategory (Presented R)]
    (hs : t ▷ (mk 1 : Presented R) ≫ ε_ (mk 1) (mk 1) =
      (mk 1 : Presented R) ◁ t ≫ ε_ (mk 1) (mk 1)) : TensorCat.IsRibbon (twistOf t h) := by
  have key : ∀ n, Pivotal.rightMate (mk n : Presented R) (mk n)ᘁ (mk n) (mk n)ᘁ
      ((twistOf t h).hom.app (mk n)) = (twistOf t h).hom.app (mk n)ᘁ := by
    intro n
    induction n with
    | zero => exact (isTwist_twistOf t h).rightMate_app_unit _
    | succ n ih =>
      refine (isTwist_twistOf t h).rightMate_app_tensor_rightDual (X := mk n) (Y := mk 1) ih
        (TensorCat.rightMate_twist_of_rightMate_twist (mk 1) (mk 1) _ ?_)
      apply Pivotal.eq_of_whiskerRight_comp_evaluation_eq (X := mk 1) (X' := mk 1)
      have e : (twistOf t h).hom.app (mk 1) = t := balanceApp_gen t
      rw [Pivotal.rightMate_evaluation, e]
      exact hs.symm
  exact ⟨isTwist_twistOf t h, fun X => key X.rank⟩

include h in
/-- The balanced products slide over the evaluations. -/
theorem balanceApp_whiskerRight_powEv (hs : t ▷ (mk 1 : Presented R) ≫ ε_ (mk 1) (mk 1) =
      (mk 1 : Presented R) ◁ t ≫ ε_ (mk 1) (mk 1)) (n : ℕ) :
    balanceApp t (mk n) ▷ (mk n : Presented R) ≫ powEv n =
      (mk n : Presented R) ◁ balanceApp t (mk n) ≫ powEv n := by
  have h1 := (@isRibbon_twistOf _ _ _ _ h _ (rightRigidCategory (R := R)) hs).2 (mk n)
  let := selfPairing (R := R) n
  have h2 := Pivotal.rightMate_evaluation (mk n : Presented R) (mk n) (mk n) (mk n)
    (balanceApp t (mk n))
  rwa [show Pivotal.rightMate (mk n : Presented R) (mk n) (mk n) (mk n) (balanceApp t (mk n)) =
    balanceApp t (mk n) from h1] at h2

/-- The twist of a tensor power of the generator is its curl
`(evₙ ⊗ id) ∘ (id ⊗ c) ∘ (coevₙ ⊗ id)`. -/
theorem twistOf_eq_curl (hs : t ▷ (mk 1 : Presented R) ≫ ε_ (mk 1) (mk 1) =
      (mk 1 : Presented R) ◁ t ≫ ε_ (mk 1) (mk 1))
    (ht : t ▷ (mk 1 : Presented R) ≫ (β_ (mk 1 : Presented R) (mk 1)).hom ≫ ε_ (mk 1) (mk 1) =
      ε_ (mk 1) (mk 1)) (n : ℕ) :
    letI := selfPairing (R := R) n
    let X : Presented R := mk n
    (twistOf t h).hom.app X = (λ_ X).inv ≫ η_ X X ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫
      (α_ X X X).inv ≫ ε_ X X ▷ X ≫ (λ_ X).hom := by
  let := selfPairing (R := R) n
  refine (curl_eq (X := (mk n : Presented R)) (t := balanceApp t (mk n)) ?_).symm
  have h1 := balanceApp_turn ht n
  rw [BraidedCategory.braiding_naturality_left_assoc, ← balanceApp_whiskerRight_powEv h hs] at h1
  rw [Iso.inv_comp_eq]
  exact h1.symm

end CategoryTheory.PROB.Presented

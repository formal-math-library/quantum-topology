/-
The universal property of the free category on a Habiro Hopf algebra.
-/
import Canon.Lemmas.CategoryTheory.BPHopf.Universal
import Canon.StatementNotions.FreeHabiroHopfCat
import Canon.StatementNotions.HabiroHopf

/-!
# The universal property of the free category on a Habiro Hopf algebra

The structure morphisms of a Habiro Hopf algebra interpret the generating words, and its axioms are
the relations of the free category.  So they give a braided monoidal functor from the free category.

## Main results

* `StatementNotions.HabiroHopfObj.interp_relation`: the relations hold in every Habiro Hopf algebra.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace StatementNotions.HabiroHopfObj

open PROB FreeHabiroHopfCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X : C}

/-- The generating words as morphisms between tensor powers. -/
def opInterp (A : HabiroHopfObj X) : ∀ a b : ℕ, Op a b → (tpow X a ⟶ tpow X b) :=
  letI := A.hopf
  fun _ _ g => match g with
  | .mul => (λ_ X).hom ▷ X ≫ μ[X] ≫ (λ_ X).inv
  | .unit => η[X] ≫ (λ_ X).inv
  | .comul => (λ_ X).hom ≫ Δ[X] ≫ (λ_ X).inv ▷ X
  | .counit => (λ_ X).hom ≫ ε[X]
  | .antipode => (λ_ X).hom ≫ 𝒮[X] ≫ (λ_ X).inv
  | .antipodeInv => (λ_ X).hom ≫ A.antipodeInv ≫ (λ_ X).inv
  | .copairing => A.copairing ≫ (λ_ X).inv ▷ X
  | .pairing => (λ_ X).hom ▷ X ≫ A.pairing
  | .ribbon => A.ribbon ≫ (λ_ X).inv
  | .ribbonInv => A.ribbonInv ≫ (λ_ X).inv

/-- The crossing of two factors is the braiding. -/
theorem interp_braid_one (J : ∀ a b : ℕ, Op a b → (tpow X a ⟶ tpow X b)) :
    Word.interp X J (.braid 1 1) = (λ_ X).hom ▷ X ≫ (β_ X X).hom ≫ (λ_ X).inv ▷ X := by
  have h : (β_ (𝟙_ C ⊗ X) (𝟙_ C ⊗ X)).hom =
      ((λ_ X).hom ⊗ₘ (λ_ X).hom) ≫ (β_ X X).hom ≫ ((λ_ X).inv ⊗ₘ (λ_ X).inv) := by
    rw [BraidedCategory.braiding_naturality_assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id,
      id_tensorHom_id, Category.comp_id]
  simp only [Word.interp, tpowAdd, tpow, h, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  monoidal

/-- The inverse crossing of two factors is the inverse braiding. -/
theorem interp_braidInv_one (J : ∀ a b : ℕ, Op a b → (tpow X a ⟶ tpow X b)) :
    Word.interp X J (.braidInv 1 1) = (λ_ X).hom ▷ X ≫ (β_ X X).inv ≫ (λ_ X).inv ▷ X := by
  have h : Word.interp X J (.braidInv 1 1) ≫ Word.interp X J (.braid 1 1) = 𝟙 _ :=
    Word.interp_congr X J (R := fun _ _ _ _ => False) (fun h => h.elim) (.inv_braid 1 1)
  rw [interp_braid_one] at h
  rw [← cancel_mono ((λ_ X).hom ▷ X ≫ (β_ X X).hom ≫ (λ_ X).inv ▷ X), h]
  simp

omit [MonoidalCategory C] [BraidedCategory C] in
/-- An equation between morphisms holds between any rebracketings of their ends. -/
private theorem comp_congr_coherence {A A' B B' : C} [MonoidalCoherence A A']
    [MonoidalCoherence B' B]
    {L R : A' ⟶ B'} (h : L = R) : 𝟙 A ⊗≫ L ⊗≫ 𝟙 B = 𝟙 A ⊗≫ R ⊗≫ 𝟙 B := by
  rw [h]

/-- The structure morphisms satisfy the relations of the free category. -/
theorem interp_relation (H : HabiroHopfObj X) (a b : ℕ) (f g : Word Op a b)
    (h : Relation a b f g) : Word.interp X H.opInterp f = Word.interp X H.opInterp g := by
  let := H.hopf
  cases h
  case' mul_assoc =>
    refine (?_ : _ = 𝟙 (((𝟙_ C ⊗ X) ⊗ X) ⊗ X) ⊗≫
      (μ[X] ▷ X ≫ μ[X]) ⊗≫ 𝟙 (𝟙_ C ⊗ X)).trans
      ((comp_congr_coherence (MonObj.mul_assoc X)).trans ?_)
  case' one_mul =>
    refine (?_ : _ = 𝟙 (𝟙_ C ⊗ X) ⊗≫
      ((λ_ X).inv ≫ η[X] ▷ X ≫ μ[X]) ⊗≫ 𝟙 (𝟙_ C ⊗ X)).trans
      ((comp_congr_coherence (R := 𝟙 X) (by simp)).trans ?_)
  case' mul_one =>
    refine (?_ : _ = 𝟙 (𝟙_ C ⊗ X) ⊗≫
      ((ρ_ X).inv ≫ X ◁ η[X] ≫ μ[X]) ⊗≫ 𝟙 (𝟙_ C ⊗ X)).trans
      ((comp_congr_coherence (R := 𝟙 X) (by simp)).trans ?_)
  case' comul_assoc =>
    refine (?_ : _ = 𝟙 (𝟙_ C ⊗ X) ⊗≫
      (Δ[X] ≫ X ◁ Δ[X]) ⊗≫ 𝟙 (((𝟙_ C ⊗ X) ⊗ X) ⊗ X)).trans
      ((comp_congr_coherence (ComonObj.comul_assoc X)).trans ?_)
  case' counit_comul =>
    refine (?_ : _ = 𝟙 (𝟙_ C ⊗ X) ⊗≫
      (Δ[X] ≫ ε[X] ▷ X ≫ (λ_ X).hom) ⊗≫ 𝟙 (𝟙_ C ⊗ X)).trans
      ((comp_congr_coherence (R := 𝟙 X) (by simp)).trans ?_)
  case' comul_counit =>
    refine (?_ : _ = 𝟙 (𝟙_ C ⊗ X) ⊗≫
      (Δ[X] ≫ X ◁ ε[X] ≫ (ρ_ X).hom) ⊗≫ 𝟙 (𝟙_ C ⊗ X)).trans
      ((comp_congr_coherence (R := 𝟙 X) (by simp)).trans ?_)
  case' mul_comul =>
    refine (?_ : _ = 𝟙 ((𝟙_ C ⊗ X) ⊗ X) ⊗≫
      (μ[X] ≫ Δ[X]) ⊗≫ 𝟙 ((𝟙_ C ⊗ X) ⊗ X)).trans
      ((comp_congr_coherence (BimonObj.mul_comul (M := X))).trans ?_) <;>
      (try simp only [tensorμ])
  case' one_comul =>
    refine (?_ : _ = 𝟙 (𝟙_ C) ⊗≫
      (η[X] ≫ Δ[X]) ⊗≫ 𝟙 ((𝟙_ C ⊗ X) ⊗ X)).trans
      ((comp_congr_coherence (BimonObj.one_comul (M := X))).trans ?_) <;>
      (try simp only [MonObj.tensorObj.one_def])
  case' mul_counit =>
    refine (?_ : _ = 𝟙 ((𝟙_ C ⊗ X) ⊗ X) ⊗≫
      (μ[X] ≫ ε[X]) ⊗≫ 𝟙 (𝟙_ C)).trans
      ((comp_congr_coherence (BimonObj.mul_counit (M := X))).trans ?_) <;>
      (try simp only [Comon.tensorObj_counit])
  case' one_counit =>
    refine (?_ : _ = 𝟙 (𝟙_ C) ⊗≫
      (η[X] ≫ ε[X]) ⊗≫ 𝟙 (𝟙_ C)).trans
      ((comp_congr_coherence (BimonObj.one_counit (M := X))).trans ?_)
  case' antipode_left =>
    refine (?_ : _ = 𝟙 (𝟙_ C ⊗ X) ⊗≫
      (Δ[X] ≫ HopfObj.antipode ▷ X ≫ μ[X]) ⊗≫ 𝟙 (𝟙_ C ⊗ X)).trans
      ((comp_congr_coherence (HopfObj.antipode_left X)).trans ?_)
  case' antipode_right =>
    refine (?_ : _ = 𝟙 (𝟙_ C ⊗ X) ⊗≫
      (Δ[X] ≫ X ◁ HopfObj.antipode ≫ μ[X]) ⊗≫ 𝟙 (𝟙_ C ⊗ X)).trans
      ((comp_congr_coherence (HopfObj.antipode_right X)).trans ?_)
  case' antipode_antipodeInv =>
    refine (?_ : _ = 𝟙 (𝟙_ C ⊗ X) ⊗≫
      (HopfObj.antipode ≫ H.antipodeInv) ⊗≫ 𝟙 (𝟙_ C ⊗ X)).trans
      ((comp_congr_coherence H.antipode_antipodeInv).trans ?_)
  case' antipodeInv_antipode =>
    refine (?_ : _ = 𝟙 (𝟙_ C ⊗ X) ⊗≫
      (H.antipodeInv ≫ HopfObj.antipode) ⊗≫ 𝟙 (𝟙_ C ⊗ X)).trans
      ((comp_congr_coherence H.antipodeInv_antipode).trans ?_)
  case' cocommutative =>
    refine (?_ : _ = 𝟙 ((𝟙_ C ⊗ X) ⊗ X) ⊗≫
      (Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫
        adjointAction X ▷ X) ⊗≫ 𝟙 ((𝟙_ C ⊗ X) ⊗ X)).trans
      ((comp_congr_coherence H.isBraidedCocommutative).trans ?_) <;>
      (try simp only [adjointAction])
  case' ribbon_central =>
    refine (?_ : _ = 𝟙 (𝟙_ C ⊗ X) ⊗≫
      ((λ_ X).inv ≫ H.ribbon ▷ X ≫ μ[X]) ⊗≫ 𝟙 (𝟙_ C ⊗ X)).trans
      ((comp_congr_coherence H.ribbon_central).trans ?_)
  case' ribbon_ribbonInv =>
    refine (?_ : _ = 𝟙 (𝟙_ C) ⊗≫
      ((λ_ (𝟙_ C)).inv ≫ (H.ribbon ⊗ₘ H.ribbonInv) ≫ μ[X]) ⊗≫ 𝟙 (𝟙_ C ⊗ X)).trans
      ((comp_congr_coherence H.ribbon_ribbonInv).trans ?_)
  case' ribbon_counit =>
    refine (?_ : _ = 𝟙 (𝟙_ C) ⊗≫ (H.ribbon ≫ ε[X]) ⊗≫ 𝟙 (𝟙_ C)).trans
      ((comp_congr_coherence H.ribbon_counit).trans ?_)
  case' ribbon_antipode =>
    refine (?_ : _ = 𝟙 (𝟙_ C) ⊗≫ (H.ribbon ≫ 𝒮[X]) ⊗≫ 𝟙 (𝟙_ C ⊗ X)).trans
      ((comp_congr_coherence H.ribbon_antipode).trans ?_)
  case' copairing_eq =>
    refine (?_ : _ = 𝟙 (𝟙_ C) ⊗≫ H.copairing ⊗≫ 𝟙 ((𝟙_ C ⊗ X) ⊗ X)).trans
      ((comp_congr_coherence H.copairing_eq).trans ?_) <;>
      simp only [Word.interp, opInterp, tpowAdd, tpow, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
        Iso.symm_inv, whiskerRightIso_hom, whiskerRightIso_inv, tensorHom_def]
  case' copairing_comul =>
    refine (?_ : _ = 𝟙 (𝟙_ C) ⊗≫
      (H.copairing ≫ X ◁ Δ[X]) ⊗≫ 𝟙 (((𝟙_ C ⊗ X) ⊗ X) ⊗ X)).trans
      ((comp_congr_coherence H.copairing_comul).trans ?_) <;>
      (try simp only [BPHopfObj.insertCopairing])
  case' copairing_pairing =>
    refine (?_ : _ = 𝟙 (𝟙_ C ⊗ X) ⊗≫ ((λ_ X).inv ≫ H.copairing ▷ X ≫ (α_ X X X).hom ≫
      X ◁ H.pairing ≫ (ρ_ X).hom) ⊗≫ 𝟙 (𝟙_ C ⊗ X)).trans
      ((comp_congr_coherence H.copairing_pairing).trans ?_)
  case' pairing_copairing =>
    refine (?_ : _ = 𝟙 (𝟙_ C ⊗ X) ⊗≫ ((ρ_ X).inv ≫ X ◁ H.copairing ≫ (α_ X X X).inv ≫
      H.pairing ▷ X ≫ (λ_ X).hom) ⊗≫ 𝟙 (𝟙_ C ⊗ X)).trans
      ((comp_congr_coherence H.pairing_copairing).trans ?_)
  case' ribbon_pairing =>
    refine (?_ : _ = 𝟙 (𝟙_ C) ⊗≫ ((λ_ (𝟙_ C)).inv ≫ (((λ_ (𝟙_ C)).inv ≫
      (H.ribbon ⊗ₘ H.ribbon) ≫ μ[X]) ⊗ₘ H.ribbon) ≫ H.pairing) ⊗≫ 𝟙 (𝟙_ C)).trans
      ((comp_congr_coherence H.ribbon_pairing).trans ?_)
  case' antipode_antipode =>
    refine (?_ : _ = 𝟙 (𝟙_ C ⊗ X) ⊗≫ (𝒮[X] ≫ 𝒮[X]) ⊗≫ 𝟙 (𝟙_ C ⊗ X)).trans
      ((comp_congr_coherence H.antipode_antipode).trans ?_)
  all_goals try simp only [↓interp_braid_one, ↓interp_braidInv_one, Word.interp, opInterp, tpowAdd,
    tpow, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom,
    whiskerRightIso_inv]
  all_goals monoidal

end StatementNotions.HabiroHopfObj

import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ChernMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.NormalCoordinates

/-!
# Euler classes as maps of degree zero

The product with the Euler class of some characters is a map between twists of the constant sheaf.
It does not depend on the order of the characters. For two complementary families of characters it
is the composite of the products with their Euler classes.

## Main definitions

* `FurtherNotions.WebsterWilliamson.eulerMap c χ h`: the product with the Euler class.

## Main results

* `FurtherNotions.WebsterWilliamson.eulerMap_comp_of_bijective`: the order of the characters.
* `FurtherNotions.WebsterWilliamson.eulerMap_comp_eulerMap`: complementary families of characters.
-/

universe w

open CategoryTheory DerivedCategory Functor Limits Abelian WebsterWilliamson QuotientStack
open StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) {m n N : ℕ} {b b' b'' : ℤ}

/-- The product with the Euler class of some characters. -/
def eulerMap (χ : Fin m → Character S) (h : b + m = b') :
    constantTwist F ℓ S b ⟶ constantTwist F ℓ S b' :=
  twistExt (c.euler χ h) (by push_cast; lia)

/-- The Euler class of no characters. -/
theorem eulerMap_zero (χ : Fin 0 → Character S) (h : b + (0 : ℕ) = b) : eulerMap c χ h = 𝟙 _ :=
  twistExt_id (add_zero _)

/-- The Euler class as a product with the Chern class of the last character. -/
theorem eulerMap_succ (χ : Fin (m + 1) → Character S) (h : b + (m + 1 : ℕ) = b'')
    (h₁ : b + m = b') (h₂ : b' + 1 = b'') :
    eulerMap c χ h = eulerMap c (χ ∘ Fin.castSucc) h₁ ≫ chernMap c (χ (Fin.last m)) h₂ := by
  refine Eq.trans ?_ (twistExt_comp _ _ _ _ rfl).symm
  rw [eulerMap, c.euler_succ χ h h₁ h₂]

/-- The Euler class of two families of characters, one after the other. -/
theorem eulerMap_add (χ : Fin (m + n) → Character S) (h : b + (m + n : ℕ) = b'') (h₁ : b + m = b')
    (h₂ : b' + n = b'') : eulerMap c χ h =
      eulerMap c (χ ∘ Fin.castAdd n) h₁ ≫ eulerMap c (χ ∘ Fin.natAdd m) h₂ := by
  induction n generalizing b'' with
  | zero =>
    obtain rfl : b' = b'' := by simpa using h₂
    rw [eulerMap_zero, Category.comp_id]
    rfl
  | succ n ih =>
    have h₃ : b' + n = b'' - 1 := by push_cast at h₂; lia
    have h₄ : b'' - 1 + 1 = b'' := sub_add_cancel b'' 1
    have h₅ : b + (m + n : ℕ) = b'' - 1 := by push_cast; lia
    rw [eulerMap_succ c (χ ∘ Fin.natAdd m) h₂ h₃ h₄, ← Category.assoc]
    exact (eulerMap_succ c (m := m + n) χ h h₅ h₄).trans
      (congrArg (· ≫ _) (ih (χ ∘ Fin.castSucc) h₅ h₃))

variable [IsAlgClosed F]

/-- The product with an Euler class as a product with the Euler class of all characters but one. -/
theorem eulerMap_succAbove (χ : Fin (m + 1) → Character S) (p : Fin (m + 1))
    (h : b + (m + 1 : ℕ) = b'') (h₁ : b + m = b') (h₂ : b' + 1 = b'') :
    eulerMap c χ h = eulerMap c (χ ∘ p.succAbove) h₁ ≫ chernMap c (χ p) h₂ := by
  induction m generalizing b' b'' with
  | zero =>
    rw [eulerMap_succ c χ h h₁ h₂, Fin.fin_one_eq_zero p]
    congr 1
  | succ m ih =>
    cases p using Fin.lastCases with
    | last =>
      rw [eulerMap_succ c χ h h₁ h₂, Fin.succAbove_last]
    | cast p =>
      have h₃ : b + m = b' - 1 := by push_cast at h₁; lia
      have h₄ : b' - 1 + 1 = b' := sub_add_cancel b' 1
      rw [eulerMap_succ c χ h h₁ h₂, ih (χ ∘ Fin.castSucc) p h₁ h₃ h₄, eulerMap_succ c _ h₁ h₃ h₄,
        Category.assoc, Category.assoc, chernMap_comp_chernMap]
      have h₅ : p.castSucc.succAbove (Fin.last m) = Fin.last (m + 1) :=
        Fin.succAbove_ne_last_last (Fin.castSucc_ne_last p)
      have h₆ : p.castSucc.succAbove ∘ Fin.castSucc = Fin.castSucc ∘ p.succAbove :=
        funext fun i ↦ Fin.castSucc_succAbove_castSucc
      rw [Function.comp_assoc, Function.comp_assoc, h₆, Function.comp_apply, Function.comp_apply,
        h₅]

/-- The Euler class does not depend on the order of the characters. -/
theorem eulerMap_comp_of_bijective (χ : Fin m → Character S) {σ : Fin m → Fin m}
    (hσ : Function.Bijective σ) (h : b + m = b') : eulerMap c (χ ∘ σ) h = eulerMap c χ h := by
  induction m generalizing b' with
  | zero => exact congrArg (eulerMap c · h) (Subsingleton.elim _ _)
  | succ m ih =>
    have h₁ : b + m = b' - 1 := by push_cast at h; lia
    have h₂ : b' - 1 + 1 = b' := sub_add_cancel b' 1
    choose τ hτ using fun i : Fin m ↦ Fin.exists_succAbove_eq (x := σ i.castSucc)
      (y := σ (Fin.last m)) (hσ.1.ne (Fin.castSucc_ne_last i))
    have hτ' : Function.Bijective τ := Finite.injective_iff_bijective.1 fun i j hij ↦
      Fin.castSucc_injective m (hσ.1 (by rw [← hτ, hij, hτ]))
    have h₃ : (χ ∘ σ) ∘ Fin.castSucc = (χ ∘ (σ (Fin.last m)).succAbove) ∘ τ :=
      funext fun i ↦ congrArg χ (hτ i).symm
    rw [eulerMap_succ c _ h h₁ h₂, eulerMap_succAbove c χ (σ (Fin.last m)) h h₁ h₂, h₃, ih _ hτ',
      Function.comp_apply]

/-- The Euler class of some characters is the product of the Euler classes of two parts. -/
theorem eulerMap_comp_eulerMap (χ : Fin N → Character S) {σ : Fin m → Fin N} {τ : Fin n → Fin N}
    (hστ : Function.Bijective (Sum.elim σ τ)) (h : b + N = b'') (h₁ : b + m = b')
    (h₂ : b' + n = b'') : eulerMap c (χ ∘ σ) h₁ ≫ eulerMap c (χ ∘ τ) h₂ = eulerMap c χ h := by
  obtain rfl : m + n = N := by simpa using Fintype.card_of_bijective hστ
  have hρ : Function.Bijective (Fin.append σ τ) :=
    Finite.injective_iff_bijective.1 (Fin.append_injective_iff.2 (Sum.elim_injective.1 hστ.1))
  rw [← eulerMap_comp_of_bijective c χ hρ h, eulerMap_add c _ h h₁ h₂]
  congr 2
  · exact funext fun i ↦ congrArg χ (Fin.append_left σ τ i).symm
  · exact funext fun i ↦ congrArg χ (Fin.append_right σ τ i).symm

end FurtherNotions.WebsterWilliamson

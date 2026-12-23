/-
`n` strands of one colour in a Kac–Moody 2-category, without grading: the 1-morphisms `E_i^n` and
`F_i^n` are sums of `n!` copies of the `n`-th divided powers.
-/
import Canon.Lemmas.KacMoody.DividedPowerFactorial
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# The divided powers in a Kac–Moody 2-category, without grading

Let `f` be a 1-morphism of a locally preadditive 2-category with 2-endomorphisms `X r` and `T r`
that satisfy the relations of the nilHecke ring on `n` strands. The dual families of `n!`
polynomials in the `X r` of `Canon.Lemmas.KLR.NilHeckeFactorial` cut the identity of `f` into
`n!` orthogonal idempotents that factor through the idempotent `S * L`, the staircase of the
`X r` times the longest word in the `T r`. Hence the class of `f` in the split Grothendieck
group is `n!` times the class of the image of `S * L`
(`KacMoody.classOf_eq_factorial_nsmul_of_isNilHecke`).

In a 2-category presented with the generators `KacMoody.Gen` whose relations contain the common
ones for a matrix `Q` with zero diagonal, this gives `[E_i^n 1_λ] = n! [E_i^{(n)} 1_λ]`
(`KacMoody.classOf_divHom_single_up`) and `[F_i^n 1_λ] = n! [F_i^{(n)} 1_λ]`
(`KacMoody.classOf_divHom_single_down`) for the idempotents `e_{±i,n}`.
-/

namespace KacMoody

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KLRAlgebra SplitGrothendieck

section General

variable {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] [LocallyPreadditive B]
  {a b : B}

/-- Let `X r` and `T r` be 2-endomorphisms of a 1-morphism `f` with the relations of the
nilHecke ring on `n` strands, and let `e₀` be the idempotent `S * L`, the staircase of the `X r`
times the longest word in the `T r`. Then the class of `f` is `n!` times the class of the image
of `e₀`. -/
theorem classOf_eq_factorial_nsmul_of_isNilHecke (f : a ⟶ b) {X T : ℕ → End f} {n : ℕ}
    (hN : IsNilHecke X T n) {e₀ : f ⟶ f} (he₀ : e₀ ≫ e₀ = e₀)
    (h₀ : e₀ = (nilStair X n * nilLong T n : End f)) :
    classOf f = n.factorial • classOfIdem f e₀ he₀ := by
  obtain ⟨ι, _, _, u, v, e, ho, hs, -, -, hc⟩ := hN.exists_dual_bases
    (fun _ => (⊤ : AddSubgroup (End f))) 0 (AddSubgroup.mem_top _)
    (fun _ _ _ _ _ _ => AddSubgroup.mem_top _) (fun _ _ => AddSubgroup.mem_top _) (le_refl n)
  have hLSL := hN.mul_nilStair_mul_nilLong (le_refl n) (nilLong T n)
    fun a ha => hN.nilLong_mul_cross ha (le_refl n)
  have h₁ : ∀ j j', nilStair X n * nilLong T n * v j' * (u j * nilLong T n) =
      if j = j' then e₀ else 0 := by
    intro j j'
    have e1 : nilStair X n * nilLong T n * v j' * (u j * nilLong T n) =
        nilStair X n * (nilLong T n * v j' * u j * nilLong T n) := by
      simp only [mul_assoc]
    rw [e1, ho j' j, h₀]
    by_cases hjj : j = j'
    · rw [if_pos hjj, if_pos hjj.symm]
    · rw [if_neg hjj, if_neg (Ne.symm hjj), mul_zero]
  have h₂ : ∑ j, u j * nilLong T n * (nilStair X n * nilLong T n * v j) = 1 := by
    rw [← hs]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e2 : u j * nilLong T n * (nilStair X n * nilLong T n * v j) =
        u j * (nilLong T n * nilStair X n * nilLong T n) * v j := by
      simp only [mul_assoc]
    rw [e2, hLSL]
  have key := classOf_eq_sum_of_factor (f := f) (g := f) he₀
    (fun j => (nilStair X n * nilLong T n * v j : End f)) (fun j => (u j * nilLong T n : End f))
    h₁ h₂
  have hcard : Fintype.card ι = n.factorial := by
    have h1 := hc ℕ 1
    simp only [one_pow, Finset.sum_const, Finset.card_univ, Finset.card_range, smul_eq_mul,
      mul_one] at h1
    rw [h1, Finset.prod_range_add_one_eq_factorial]
  rw [key, Finset.sum_const, Finset.card_univ, hcard]

end General

universe u v w w'

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {Ex : Type w'} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}

/-- In a 2-category whose relations contain the common ones, the class of `E_i^n 1_λ` is `n!`
times the class of the image of the idempotent `e_{+i,n}`. -/
theorem classOf_divHom_single_up (i : I) (n : ℕ) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, n)] = mu) (Q : I → I → MvPolynomial (Fin 2) k)
    (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) (hQ0 : ∀ i, Q i i = 0) :
    classOf (divHom [(1, i, n)] lam mu hw : (PresentedBicategory.mk lam :
        PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶
          PresentedBicategory.mk mu) =
      n.factorial • classOfIdem (divHom [(1, i, n)] lam mu hw)
        (KacMoody.divIdem [(1, i, n)] lam mu hw)
        (divIdem_comp_self Q hR hQ0 [(1, i, n)] lam mu hw) := by
  have hf : (divHom [(1, i, n)] lam mu hw : (PresentedBicategory.mk lam :
      PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶
        PresentedBicategory.mk mu).1 = [] ++ List.replicate n (1, i) ++ [] :=
    divHom_single_val i n lam mu hw
  exact classOf_eq_factorial_nsmul_of_isNilHecke _
    (isNilHecke_blockUp _ i [] [] n Q hR (hQ0 i) hf)
    (divIdem_comp_self Q hR hQ0 [(1, i, n)] lam mu hw) (divIdem_single_up i n lam mu hw)

/-- In a 2-category whose relations contain the common ones, the class of `F_i^n 1_λ` is `n!`
times the class of the image of the idempotent `e_{-i,n}`. -/
theorem classOf_divHom_single_down (i : I) (n : ℕ) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(-1, i, n)] = mu)
    (Q : I → I → MvPolynomial (Fin 2) k)
    (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) (hQ0 : ∀ i, Q i i = 0) :
    classOf (divHom [(-1, i, n)] lam mu hw : (PresentedBicategory.mk lam :
        PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶
          PresentedBicategory.mk mu) =
      n.factorial • classOfIdem (divHom [(-1, i, n)] lam mu hw)
        (KacMoody.divIdem [(-1, i, n)] lam mu hw)
        (divIdem_comp_self Q hR hQ0 [(-1, i, n)] lam mu hw) :=
  classOf_eq_factorial_nsmul_of_isNilHecke _ (isNilHecke_divHom_down i n lam mu hw Q hR hQ0)
    (divIdem_comp_self Q hR hQ0 [(-1, i, n)] lam mu hw) (divIdem_single_down i n lam mu hw)

end KacMoody

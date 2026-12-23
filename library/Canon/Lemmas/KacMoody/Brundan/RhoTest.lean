/-
Detecting 2-morphisms into `E_i F_i` and out of `F_i E_i` in Rouquier's 2-category.
-/
import Canon.Lemmas.KacMoody.CalcSwapInv

/-!
# Testing 2-morphisms against the inverted maps

In a 2-category presented with the generators of Rouquier's 2-Kac–Moody algebra whose
relations contain the inversion relations, the identity of `E_i F_i 1_μ` is
`σ ; ψ + ∑_{n < ⟨h_i, μ⟩} x^n ; ε ; φ_n` and the identity of `F_i E_i 1_μ` is
`ψ ; σ + ∑_{n < -⟨h_i, μ⟩} χ_n ; η ; x^n`. Hence:

* `KacMoody.eq_of_Zsigma_of_Zcounit`: two operators that only see the entries at a word
  `… E_i F_i …` agree as soon as they agree after the sideways crossing `σ` and after
  `x^n ; ε` for every `n < ⟨h_i, μ⟩`;
* `KacMoody.eq_of_Zsigma_of_Zunit`: two operators concentrated in the entries at a word
  `… F_i E_i …` agree as soon as they agree before `σ` and before `η ; x^n` for every
  `n < -⟨h_i, μ⟩`;
* `KacMoody.eq_of_Zpsi_of_Zphi`, `KacMoody.eq_of_Zpsi_of_Zchi`: the same with the inverses
  `ψ`, `φ_n`, `χ_n` in place of the inverted maps, for operators concentrated at
  `… E_i F_i …` and for operators that only see `… F_i E_i …`.
-/

universe u v w

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X (InvGen h)))}

/-- Two operators that only see the entries at the word `… E_i F_i …` agree if they agree
after the sideways crossing and after `x^n ; ε` for all `n < ⟨h_i, μ⟩`. -/
theorem eq_of_Zsigma_of_Zcounit [HasInvRel α h R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I))
    (G G' : Module.End k (Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
      (Gen.cod (invCod h)) R a))
    (hG : ∀ f, G (P a ur ((1, i) :: (-1, i) :: v) f) = G f)
    (hG' : ∀ f, G' (P a ur ((1, i) :: (-1, i) :: v) f) = G' f)
    (h1 : ∀ f, G (Zsigma a ur i i v f) = G' (Zsigma a ur i i v f))
    (h2 : ∀ n, n < (h i (wordAct (act α) v a)).toNat → ∀ f,
      G ((Zdot a ur i ((-1, i) :: v) ^ n) (Zcounit a ur i v f)) =
        G' ((Zdot a ur i ((-1, i) :: v) ^ n) (Zcounit a ur i v f)))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    G f = G' f := by
  rw [← hG f, ← hG' f, ← Zsigma_Zpsi, map_add, map_add, map_sum, map_sum, h1]
  exact congrArg _ (Finset.sum_congr rfl fun n hn => h2 n (Finset.mem_range.1 hn) _)

/-- Two operators concentrated in the entries at the word `… F_i E_i …` agree if they agree
before the sideways crossing and before `η ; x^n` for all `n < -⟨h_i, μ⟩`. -/
theorem eq_of_Zsigma_of_Zunit [HasInvRel α h R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I))
    (G G' : Module.End k (Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
      (Gen.cod (invCod h)) R a))
    (hG : ∀ f, P a ur ((-1, i) :: (1, i) :: v) (G f) = G f)
    (hG' : ∀ f, P a ur ((-1, i) :: (1, i) :: v) (G' f) = G' f)
    (h1 : ∀ f, Zsigma a ur i i v (G f) = Zsigma a ur i i v (G' f))
    (h2 : ∀ n, n < (-h i (wordAct (act α) v a)).toNat → ∀ f,
      Zunit a ur i v ((Zdot a ((-1, i) :: ur) i v ^ n) (G f)) =
        Zunit a ur i v ((Zdot a ((-1, i) :: ur) i v ^ n) (G' f)))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    G f = G' f := by
  rw [← hG f, ← hG' f, ← Zpsi_Zsigma, ← Zpsi_Zsigma, h1]
  exact congrArg _ (Finset.sum_congr rfl fun n hn => by rw [h2 n (Finset.mem_range.1 hn)])

/-- Two operators concentrated in the entries at the word `… E_i F_i …` agree if they agree
before `ψ` and before `φ_n` for all `n < ⟨h_i, μ⟩`. -/
theorem eq_of_Zpsi_of_Zphi [HasInvRel α h R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I))
    (G G' : Module.End k (Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
      (Gen.cod (invCod h)) R a))
    (hG : ∀ f, P a ur ((1, i) :: (-1, i) :: v) (G f) = G f)
    (hG' : ∀ f, P a ur ((1, i) :: (-1, i) :: v) (G' f) = G' f)
    (h1 : ∀ f, Zpsi a ur i i v (G f) = Zpsi a ur i i v (G' f))
    (h2 : ∀ n, n < (h i (wordAct (act α) v a)).toNat → ∀ f,
      Zphi a ur i n v (G f) = Zphi a ur i n v (G' f))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    G f = G' f := by
  rw [← hG f, ← hG' f, ← Zsigma_Zpsi, ← Zsigma_Zpsi, h1]
  exact congrArg _ (Finset.sum_congr rfl fun n hn => by rw [h2 n (Finset.mem_range.1 hn)])

/-- Two operators that only see the entries at the word `… F_i E_i …` agree if they agree
after `ψ` and after `χ_n` for all `n < -⟨h_i, μ⟩`. -/
theorem eq_of_Zpsi_of_Zchi [HasInvRel α h R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I))
    (G G' : Module.End k (Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
      (Gen.cod (invCod h)) R a))
    (hG : ∀ f, G (P a ur ((-1, i) :: (1, i) :: v) f) = G f)
    (hG' : ∀ f, G' (P a ur ((-1, i) :: (1, i) :: v) f) = G' f)
    (h1 : ∀ f, G (Zpsi a ur i i v f) = G' (Zpsi a ur i i v f))
    (h2 : ∀ n, n < (-h i (wordAct (act α) v a)).toNat → ∀ f,
      G (Zchi a ur i n v f) = G' (Zchi a ur i n v f))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    G f = G' f := by
  rw [← hG f, ← hG' f, ← Zpsi_Zsigma, map_add, map_add, map_sum, map_sum, h1]
  exact congrArg _ (Finset.sum_congr rfl fun n hn => h2 n (Finset.mem_range.1 hn) _)

end KacMoody

/-
The lowest degree of the 2-morphisms between two words `u^a v^b` and `u^c v^d` of one colour in
the 2-category of Khovanov and Lauda.
-/
import Canon.Lemmas.KacMoody.Lowest.Sort
import Canon.Lemmas.KacMoody.Lowest.Mixed

/-!
# The lowest 2-morphisms between `u^a v^b` and `u^c v^d`

Let `u = (s, i)` and `v = (-s, i)` be the two letters of a colour `i` of the 2-category `U` of
Khovanov and Lauda, in either order (`s = 1`: `u = E_i`, `v = F_i`), and let
`n = s ⟨h_i, λ⟩` for a weight `λ`.

* `KacMoody.U.wordLowest_base`: the 2-morphisms from the word `u^p v^p` at `λ` to the identity
  1-morphism have the lowest degree `d_i p (1 - n)`.  For `s = -1` this is
  `KacMoody.U.isLowest_replicate_F_E`; for `s = 1` the word `E_i^p F_i^p` is rotated to the
  word `F_i^p E_i^p` at the weight `λ - p α_i` (`KacMoody.U.isLowest_rotate`).
* `KacMoody.U.isLowest_sorted`: for `a + d = b + c` and `n ≤ b - a`, the 2-morphisms from
  `u^a v^b` to `u^c v^d` at `λ` have the lowest degree

  `d_i ((c - a)^2 + (b - a - n) |c - a| - (a choose 2) - (b choose 2) - (c choose 2) -
    (d choose 2))`:

  they vanish below it and are the multiples of one of them in this degree.  Bending
  the target to the left closes them up to the 2-morphisms from the word `u^d v^c u^a v^b` to
  the identity, whose lowest degree is `KacMoody.U.wordLowest_sort`.

For `(a, b) = (c, d)` the degree is `-d_i (a (a - 1) + b (b - 1))`, the degree of the crossing
of all the strands of each block; for `(a, b) ≠ (c, d)` it is strictly larger than
`-d_i ((a choose 2) + (b choose 2) + (c choose 2) + (d choose 2))`.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} (c : X → I → kˣ)
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))
  (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
  (ht : ∀ i j, i ≠ j → IsUnit ((Q i j).coeff (Finsupp.single 0 (-C.cartan i j).toNat)))

variable [Fact (IsBubbleCompatible α h Q c)]

include hQsymm ht in
/-- In the 2-category `U` of Khovanov and Lauda, the 2-morphisms from the word `u^p v^p` at a
weight `lam`, for the letters `u = (s, i)` and `v = (-s, i)`, to the identity 1-morphism have the
lowest degree `d_i p (1 - s ⟨h_i, lam⟩)`. -/
theorem U.wordLowest_base (s : ℤˣ) (i : I) (p : ℕ) (lam : U k α h Q c) :
    U.WordLowest C hα hQ0 hQ (𝟙 lam) (List.replicate p (s, i) ++ List.replicate p (-s, i))
      ((C.d i : ℤ) * ((p : ℤ) * (1 - ((s : ℤˣ) : ℤ) * h i lam.as))) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · -- rotate `E_i ^ p F_i ^ p` to `F_i ^ p E_i ^ p`
    let b' : U k α h Q c :=
      PresentedBicategory.mk (wordAct (act α) (List.replicate p (-1, i)) lam.as)
    have e0 : flipWord (List.replicate p ((-1 : ℤˣ), i)) = List.replicate p ((1 : ℤˣ), i) := by
      rw [flipWord_replicate, neg_neg]
    have h1 : wordAct (act α) (flipWord (List.replicate p ((-1 : ℤˣ), i)) ++
        List.replicate p (-1, i)) lam.as = lam.as := by
      simp only [e0, wordAct_append, wordAct_replicate, Units.val_neg, Units.val_one]
      module
    have h2 : wordAct (act α) (List.replicate p (-1, i) ++
        flipWord (List.replicate p ((-1 : ℤˣ), i))) b'.as = b'.as := by
      simp only [e0, wordAct_append, wordAct_replicate, b', as_mk, Units.val_neg, Units.val_one]
      module
    have key := U.isLowest_replicate_F_E c C hα hQ0 hQ hQsymm ht i p b' (homMk _ h2)
      (by
        change List.replicate p (-1, i) ++ flipWord (List.replicate p ((-1 : ℤˣ), i)) = _
        rw [e0])
    have hb' : h i b'.as = h i lam.as - 2 * p := by
      simp only [b', as_mk, wordAct_replicate, map_add, map_zsmul, hα, C.cartan_diag]
      simp only [Units.val_neg, Units.val_one, smul_eq_mul]
      ring
    have hdeg : (C.d i : ℤ) * ((p : ℤ) * (1 + h i b'.as)) =
        (C.d i : ℤ) * ((p : ℤ) * (1 - (((1 : ℤˣ) : ℤˣ) : ℤ) * h i lam.as)) -
          2 * bendDeg C α h (List.replicate p (-1, i)) lam.as := by
      rw [bendDeg_replicate C hα, hb']
      simp only [Units.val_neg, Units.val_one]
      ring
    rw [hdeg] at key
    rw [← e0]
    exact ⟨h1, (U.isLowest_rotate C hα hQ0 hQ (List.replicate p (-1, i))
      (List.replicate p (-1, i)) rfl rfl h1 h2 _).2 key⟩
  · rw [neg_neg]
    have hw : wordAct (act α) (List.replicate p ((-1 : ℤˣ), i) ++ List.replicate p (1, i))
        lam.as = lam.as := by
      simp only [wordAct_append, wordAct_replicate, Units.val_neg, Units.val_one]
      module
    have key := U.isLowest_replicate_F_E c C hα hQ0 hQ hQsymm ht i p lam (homMk _ hw) rfl
    have hdeg : (C.d i : ℤ) * ((p : ℤ) * (1 + h i lam.as)) =
        (C.d i : ℤ) * ((p : ℤ) * (1 - (((-1 : ℤˣ) : ℤˣ) : ℤ) * h i lam.as)) := by
      simp only [Units.val_neg, Units.val_one]
      ring
    rw [hdeg] at key
    exact ⟨hw, key⟩

include hQsymm ht in
/-- In the 2-category `U` of Khovanov and Lauda, let `u = (s, i)` and `v = (-s, i)` be the two
letters of a colour `i`, `a + d = b + c` and `s ⟨h_i, λ⟩ ≤ b - a`. Then the 2-morphisms from
`u^a v^b 1_λ` to `u^c v^d 1_λ` have the lowest degree
`d_i ((c - a)^2 + (b - a - s ⟨h_i, λ⟩) |c - a| - (a choose 2) - (b choose 2) - (c choose 2) -
(d choose 2))`. -/
theorem U.isLowest_sorted (s : ℤˣ) (i : I) {a b c' d : ℕ} (hp : a + d = b + c')
    {lam mu : U k α h Q c} (x y : lam ⟶ mu)
    (hx : x.1 = List.replicate a (s, i) ++ List.replicate b (-s, i))
    (hy : y.1 = List.replicate c' (s, i) ++ List.replicate d (-s, i))
    (hcan : ((s : ℤˣ) : ℤ) * h i lam.as ≤ (b : ℤ) - a) :
    U.IsLowest C hα hQ0 hQ x y
      ((C.d i : ℤ) * (((c' : ℤ) - a) ^ 2 +
        ((b : ℤ) - a - ((s : ℤˣ) : ℤ) * h i lam.as) * |(c' : ℤ) - a| -
          (a.choose 2 + b.choose 2 + c'.choose 2 + d.choose 2))) := by
  obtain ⟨xw, hxw⟩ := x
  obtain ⟨yw, hyw⟩ := y
  obtain rfl : xw = _ := hx
  obtain rfl : yw = _ := hy
  have hpz : (b : ℤ) = a + d - c' := by omega
  have hs : ((s : ℤˣ) : ℤ) * ((s : ℤˣ) : ℤ) = 1 := by
    rcases Int.units_eq_one_or s with h1 | h1 <;> simp [h1]
  obtain ⟨hw, H⟩ := U.wordLowest_sort C hα hQ0 hQ s i
    (U.wordLowest_base c C hα hQ0 hQ hQsymm ht s i) lam d c' a b (by omega) (by linarith)
  have hw₁ : flipWord (List.replicate c' (s, i) ++ List.replicate d (-s, i)) ++
      (List.replicate a (s, i) ++ List.replicate b (-s, i)) =
      List.replicate d (s, i) ++ List.replicate c' (-s, i) ++ List.replicate a (s, i) ++
        List.replicate b (-s, i) := by
    rw [flipWord_append, flipWord_replicate, flipWord_replicate, neg_neg]
    simp only [List.append_assoc]
  have hyx : wordAct (act α) (flipWord (List.replicate c' (s, i) ++ List.replicate d (-s, i)) ++
      (List.replicate a (s, i) ++ List.replicate b (-s, i))) lam.as = lam.as := by
    rw [hw₁]
    exact hw
  refine (U.isLowest_bend_left C hα hQ0 hQ _ _ hxw hyw hyx _).1 ?_
  have e1 : (homMk _ hyx : lam ⟶ lam) = homMk _ hw := Subtype.ext hw₁
  rw [e1]
  have hdeg : (C.d i : ℤ) * (((d : ℤ) + a) * (1 - ((s : ℤˣ) : ℤ) * h i lam.as) -
      2 * ((min a c' : ℕ) : ℤ) *
        ((d : ℤ) + a - ((s : ℤˣ) : ℤ) * h i lam.as - ((min a c' : ℕ) : ℤ))) =
      (C.d i : ℤ) * (((c' : ℤ) - a) ^ 2 +
        ((b : ℤ) - a - ((s : ℤˣ) : ℤ) * h i lam.as) * |(c' : ℤ) - a| -
          (a.choose 2 + b.choose 2 + c'.choose 2 + d.choose 2)) +
        bendDeg C α h (List.replicate c' (s, i) ++ List.replicate d (-s, i)) lam.as := by
    rw [bendDeg_append, bendDeg_replicate C hα, bendDeg_replicate C hα, wordAct_replicate,
      map_add, map_zsmul, hα, C.cartan_diag]
    simp only [Units.val_neg, smul_eq_mul]
    have ha := two_mul_choose_two_cast a
    have hb := two_mul_choose_two_cast b
    have hc := two_mul_choose_two_cast c'
    have hd := two_mul_choose_two_cast d
    refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
    rcases le_total a c' with hac | hac
    · have hac' : (a : ℤ) ≤ c' := by exact_mod_cast hac
      rw [min_eq_left hac, abs_of_nonneg (by linarith)]
      rw [hpz] at hb ⊢
      linear_combination (C.d i : ℤ) * (ha + hb + hc + hd) +
        (4 * (C.d i : ℤ) * d * c') * hs
    · have hac' : (c' : ℤ) ≤ a := by exact_mod_cast hac
      rw [min_eq_right hac, abs_of_nonpos (by linarith)]
      rw [hpz] at hb ⊢
      linear_combination (C.d i : ℤ) * (ha + hb + hc + hd) +
        (4 * (C.d i : ℤ) * d * c') * hs
  rw [← hdeg]
  exact H

end KacMoody

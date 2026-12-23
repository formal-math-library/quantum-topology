/-
The lowest degree of the 2-morphisms between the words `F_i ^ b E_i ^ a` and `E_i ^ c F_i ^ d`
of the 2-category of Khovanov and Lauda.
-/
import Canon.Lemmas.KacMoody.Lowest.Bend
import Canon.Lemmas.KacMoody.Lowest.BaseFE
import Canon.KacMoody.DividedPower

/-!
# The lowest 2-morphisms between `F_i ^ b E_i ^ a` and `E_i ^ c F_i ^ d`

In the 2-category `U` of Khovanov and Lauda, let `a + d = b + c`, so that the words
`F_i ^ b E_i ^ a` and `E_i ^ c F_i ^ d` have the same weights on both sides. Bending
`E_i ^ c` to the left and `F_i ^ d` to the right closes a 2-morphism between them up to a
2-morphism from the one block `F_i ^ (b + c) E_i ^ (a + d)` to an identity 1-morphism, whose
lowest degree is known (`KacMoody.U.isLowest_replicate_F_E`). So the 2-morphisms between the
two words, in either direction, vanish below the degree

`d_i ((c - a) ^ 2 - (c - a) (⟨h_i, λ⟩ - (b - a)) - (a (a - 1) + b (b - 1) + c (c - 1) +
  d (d - 1)) / 2)`

and are the multiples of one of them in this degree (`KacMoody.U.isLowest_FE_EF`,
`KacMoody.U.isLowest_EF_FE`). At the weight with `⟨h_i, λ⟩ = b - a` the bound exceeds the sum
of the grading shifts of the divided powers by `d_i (c - a) ^ 2`; this is what identifies
`E_i ^ (a) F_i ^ (b) 1_λ` with `F_i ^ (b) E_i ^ (a) 1_λ` there.

* `KacMoody.U.isLowest_rotate`: moving the first letters of a closed-up word to its end shifts
  the lowest degree of the 2-morphisms to the identity by twice the bending degree.
* `KacMoody.bendDeg_replicate`: the bending degree of a block of equal letters.
* `KacMoody.U.vanishBelow_word_FE_EF`, `KacMoody.U.vanishBelow_word_EF_FE`: the vanishing
  below this degree for the 1-morphisms `KacMoody.U.word` of the two signed sequences with
  divided powers, with the bound written with their grading shifts `KacMoody.divShift`.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} {α : I → X} {h : I → X →+ ℤ}

/-- A block of `n` equal letters `(s, i)` moves the weight by `n s α_i`. -/
theorem wordAct_replicate (s : ℤˣ) (i : I) (n : ℕ) (lam : X) :
    wordAct (act α) (List.replicate n (s, i)) lam =
      lam + ((n : ℤ) * ((s : ℤˣ) : ℤ)) • α i := by
  induction n with
  | zero => simp [wordAct_nil]
  | succ n ih =>
    rw [List.replicate_succ, wordAct_cons, ih, act]
    push_cast
    rw [add_mul, add_smul, one_mul]
    abel

/-- The bending degree of a block of `n` equal letters `(s, i)` with the weight `lam` on its
right is `d_i (n (1 + s ⟨h_i, lam⟩) + n (n - 1))`. -/
theorem bendDeg_replicate (C : QuantumGroup.CartanDatum I)
    (hα : ∀ i j, h i (α j) = C.cartan i j) (s : ℤˣ) (i : I) (n : ℕ) (lam : X) :
    bendDeg C α h (List.replicate n (s, i)) lam =
      (C.d i : ℤ) * (n * (1 + ((s : ℤˣ) : ℤ) * h i lam) + n * (n - 1)) := by
  have hs : ((s : ℤˣ) : ℤ) * ((s : ℤˣ) : ℤ) = 1 := by
    rcases Int.units_eq_one_or s with h1 | h1 <;> simp [h1]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, bendDeg_cons, ih, wordAct_replicate, map_add, map_zsmul, hα,
      C.cartan_diag]
    push_cast
    rw [smul_eq_mul]
    linear_combination (2 * (C.d i : ℤ) * n) * hs

/-- Twice a binomial coefficient `n choose 2`, as an integer. -/
theorem two_mul_choose_two_cast (n : ℕ) : 2 * (n.choose 2 : ℤ) = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ', Nat.choose_one_right]
    push_cast
    linear_combination ih

section Rotate

variable [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

variable [Fact (IsBubbleCompatible α h Q c)]

/-- Rotating a closed-up word: the 2-morphisms from `flipWord y ++ v` to the identity of the
weight `a` have the lowest degree `M` exactly when the 2-morphisms from `v ++ flipWord y` to
the identity of the weight reached by `v` have the lowest degree `M - 2 bendDeg y a`. -/
theorem U.isLowest_rotate {a b : U k α h Q c} (y v : List (Letter I))
    (hv : wordAct (act α) v a.as = b.as) (hy : wordAct (act α) y a.as = b.as)
    (h1 : wordAct (act α) (flipWord y ++ v) a.as = a.as)
    (h2 : wordAct (act α) (v ++ flipWord y) b.as = b.as) (M : ℤ) :
    U.IsLowest C hα hQ0 hQ (homMk (flipWord y ++ v) h1 : a ⟶ a) (𝟙 a) M ↔
      U.IsLowest C hα hQ0 hQ (homMk (v ++ flipWord y) h2 : b ⟶ b) (𝟙 b)
        (M - 2 * bendDeg C α h y a.as) := by
  have hl := U.isLowest_bend_left C hα hQ0 hQ y v hv hy h1 (M - bendDeg C α h y a.as)
  have hr := U.isLowest_bend_right C hα hQ0 hQ y v hv hy h2 (M - bendDeg C α h y a.as)
  rw [sub_add_cancel] at hl
  rw [show M - bendDeg C α h y a.as - bendDeg C α h y a.as =
    M - 2 * bendDeg C α h y a.as by ring] at hr
  exact hl.trans hr.symm

end Rotate

section Mixed

variable [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k} (c : X → I → kˣ)
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))
  (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
  (ht : ∀ i j, i ≠ j → IsUnit ((Q i j).coeff (Finsupp.single 0 (-C.cartan i j).toNat)))

variable [Fact (IsBubbleCompatible α h Q c)]

include hQsymm ht in
/-- In the 2-category `U` of Khovanov and Lauda, for `a + d = b + c` the 2-morphisms from
`F_i ^ b E_i ^ a 1_λ` to `E_i ^ c F_i ^ d 1_λ` have the lowest degree
`d_i ((c - a) ^ 2 - (c - a) (⟨h_i, λ⟩ - (b - a)) - (a choose 2) - (b choose 2) - (c choose 2) -
(d choose 2))`: bending `E_i ^ c` to the left and `F_i ^ d` to the right closes them up to the
2-morphisms from `F_i ^ (b + c) E_i ^ (a + d)` to an identity 1-morphism. -/
theorem U.isLowest_FE_EF (i : I) {a b c' d : ℕ} (hp : a + d = b + c') {lam mu : U k α h Q c}
    (x y : lam ⟶ mu) (hx : x.1 = List.replicate b (-1, i) ++ List.replicate a (1, i))
    (hy : y.1 = List.replicate c' (1, i) ++ List.replicate d (-1, i)) :
    U.IsLowest C hα hQ0 hQ x y
      ((C.d i : ℤ) * (((c' : ℤ) - a) ^ 2 - ((c' : ℤ) - a) * (h i lam.as - ((b : ℤ) - a)) -
        (a.choose 2 + b.choose 2 + c'.choose 2 + d.choose 2))) := by
  obtain ⟨xw, hxw⟩ := x
  obtain ⟨yw, hyw⟩ := y
  obtain rfl : xw = _ := hx
  obtain rfl : yw = _ := hy
  have hpz : (a : ℤ) = b + c' - d := by omega
  -- the weight on the right of the closed-up block
  let b' : U k α h Q c :=
    PresentedBicategory.mk (wordAct (act α) (List.replicate d (-1, i)) lam.as)
  have hyx : wordAct (act α) (flipWord (List.replicate c' (1, i) ++ List.replicate d (-1, i)) ++
      (List.replicate b (-1, i) ++ List.replicate a (1, i))) lam.as = lam.as := by
    simp only [flipWord_append, flipWord_replicate, wordAct_append, wordAct_replicate, hpz]
    simp only [Units.val_neg, Units.val_one, neg_neg]
    module
  refine (U.isLowest_bend_left C hα hQ0 hQ _ _ hxw hyw hyx _).1 ?_
  -- rotate the block `E_i ^ d` from the left end to the right end
  have hw₁ : flipWord (List.replicate c' (1, i) ++ List.replicate d (-1, i)) ++
      (List.replicate b (-1, i) ++ List.replicate a (1, i)) =
      flipWord (List.replicate d (-1, i)) ++ (flipWord (List.replicate c' (1, i)) ++
        (List.replicate b (-1, i) ++ List.replicate a (1, i))) := by
    rw [flipWord_append, List.append_assoc]
  have h1 : wordAct (act α) (flipWord (List.replicate d (-1, i)) ++
      (flipWord (List.replicate c' (1, i)) ++
        (List.replicate b (-1, i) ++ List.replicate a (1, i)))) lam.as = lam.as := hw₁ ▸ hyx
  have e1 : (homMk _ hyx : lam ⟶ lam) = homMk _ h1 := Subtype.ext hw₁
  have hv : wordAct (act α) (flipWord (List.replicate c' (1, i)) ++
      (List.replicate b (-1, i) ++ List.replicate a (1, i))) lam.as = b'.as := by
    simp only [flipWord_replicate, wordAct_append, wordAct_replicate, hpz, b', as_mk]
    simp only [Units.val_neg, Units.val_one]
    module
  have h2 : wordAct (act α) ((flipWord (List.replicate c' (1, i)) ++
      (List.replicate b (-1, i) ++ List.replicate a (1, i))) ++
        flipWord (List.replicate d (-1, i))) b'.as = b'.as := by
    simp only [flipWord_replicate, wordAct_append, wordAct_replicate, hpz, b', as_mk]
    simp only [Units.val_neg, Units.val_one, neg_neg]
    module
  rw [e1]
  refine (U.isLowest_rotate C hα hQ0 hQ (List.replicate d (-1, i)) _ hv rfl h1 h2 _).2 ?_
  have key := U.isLowest_replicate_F_E c C hα hQ0 hQ hQsymm ht i (b + c') b'
    (homMk _ h2) (by
      change flipWord (List.replicate c' (1, i)) ++
        (List.replicate b (-1, i) ++ List.replicate a (1, i)) ++
          flipWord (List.replicate d (-1, i)) = _
      rw [flipWord_replicate, flipWord_replicate]
      change List.replicate c' (-1, i) ++ (List.replicate b (-1, i) ++ List.replicate a (1, i)) ++
        List.replicate d (- -1, i) = _
      rw [neg_neg, ← List.append_assoc, List.replicate_append_replicate, List.append_assoc,
        List.replicate_append_replicate, hp, add_comm c' b])
  have hdeg : (C.d i : ℤ) * (((b + c' : ℕ) : ℤ) * (1 + h i b'.as)) =
      (C.d i : ℤ) * (((c' : ℤ) - a) ^ 2 - ((c' : ℤ) - a) * (h i lam.as - ((b : ℤ) - a)) -
        (a.choose 2 + b.choose 2 + c'.choose 2 + d.choose 2)) +
          bendDeg C α h (List.replicate c' (1, i) ++ List.replicate d (-1, i)) lam.as -
            2 * bendDeg C α h (List.replicate d (-1, i)) lam.as := by
    have hb' : h i b'.as = h i lam.as - 2 * d := by
      simp only [b', as_mk, wordAct_replicate, map_add, map_zsmul, hα, C.cartan_diag]
      simp only [Units.val_neg, Units.val_one, smul_eq_mul]
      ring
    rw [bendDeg_append, bendDeg_replicate C hα, bendDeg_replicate C hα, wordAct_replicate,
      map_add, map_zsmul, hα, C.cartan_diag, hb']
    simp only [Units.val_neg, Units.val_one, smul_eq_mul]
    have ha := two_mul_choose_two_cast a
    have hb := two_mul_choose_two_cast b
    have hc := two_mul_choose_two_cast c'
    have hd := two_mul_choose_two_cast d
    refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
    push_cast
    rw [hpz] at ha ⊢
    linear_combination (C.d i : ℤ) * (ha + hb + hc + hd)
  rw [← hdeg]
  exact key

include hQsymm ht in
/-- In the 2-category `U` of Khovanov and Lauda, for `a + d = b + c` the 2-morphisms from
`E_i ^ c F_i ^ d 1_λ` to `F_i ^ b E_i ^ a 1_λ` have the lowest degree
`d_i ((c - a) ^ 2 - (c - a) (⟨h_i, λ⟩ - (b - a)) - (a choose 2) - (b choose 2) - (c choose 2) -
(d choose 2))`, the same as in the other direction: bending `F_i ^ b E_i ^ a` to the left and
rotating the block `F_i ^ d` to the left end closes them up to the 2-morphisms from
`F_i ^ (a + d) E_i ^ (b + c)` to an identity 1-morphism. -/
theorem U.isLowest_EF_FE (i : I) {a b c' d : ℕ} (hp : a + d = b + c') {lam mu : U k α h Q c}
    (x y : lam ⟶ mu) (hx : x.1 = List.replicate c' (1, i) ++ List.replicate d (-1, i))
    (hy : y.1 = List.replicate b (-1, i) ++ List.replicate a (1, i)) :
    U.IsLowest C hα hQ0 hQ x y
      ((C.d i : ℤ) * (((c' : ℤ) - a) ^ 2 - ((c' : ℤ) - a) * (h i lam.as - ((b : ℤ) - a)) -
        (a.choose 2 + b.choose 2 + c'.choose 2 + d.choose 2))) := by
  obtain ⟨xw, hxw⟩ := x
  obtain ⟨yw, hyw⟩ := y
  obtain rfl : xw = _ := hx
  obtain rfl : yw = _ := hy
  have hpz : (a : ℤ) = b + c' - d := by omega
  -- the weight on the right of the closed-up block
  let a₀ : U k α h Q c :=
    PresentedBicategory.mk (wordAct (act α) (List.replicate d (-1, i)) lam.as)
  have hyx : wordAct (act α) (flipWord (List.replicate b (-1, i) ++ List.replicate a (1, i)) ++
      (List.replicate c' (1, i) ++ List.replicate d (-1, i))) lam.as = lam.as := by
    simp only [flipWord_append, flipWord_replicate, wordAct_append, wordAct_replicate, hpz]
    simp only [Units.val_neg, Units.val_one, neg_neg]
    module
  refine (U.isLowest_bend_left C hα hQ0 hQ _ _ hxw hyw hyx _).1 ?_
  -- the block `F_i ^ d` at the right end comes from the left end by a rotation
  have hw₁ : flipWord (List.replicate b (-1, i) ++ List.replicate a (1, i)) ++
      (List.replicate c' (1, i) ++ List.replicate d (-1, i)) =
      (flipWord (List.replicate b (-1, i) ++ List.replicate a (1, i)) ++
        List.replicate c' (1, i)) ++ flipWord (List.replicate d (1, i)) := by
    rw [flipWord_replicate d, List.append_assoc]
  have h2 : wordAct (act α) ((flipWord (List.replicate b (-1, i) ++ List.replicate a (1, i)) ++
      List.replicate c' (1, i)) ++ flipWord (List.replicate d (1, i))) lam.as = lam.as :=
    hw₁ ▸ hyx
  have e1 : (homMk _ hyx : lam ⟶ lam) = homMk _ h2 := Subtype.ext hw₁
  have hy' : wordAct (act α) (List.replicate d (1, i)) a₀.as = lam.as := by
    simp only [wordAct_replicate, a₀, as_mk]
    simp only [Units.val_neg, Units.val_one]
    module
  have hv : wordAct (act α) (flipWord (List.replicate b (-1, i) ++ List.replicate a (1, i)) ++
      List.replicate c' (1, i)) a₀.as = lam.as := by
    simp only [flipWord_append, flipWord_replicate, wordAct_append, wordAct_replicate, hpz, a₀,
      as_mk]
    simp only [Units.val_neg, Units.val_one, neg_neg]
    module
  have h1 : wordAct (act α) (flipWord (List.replicate d (1, i)) ++
      (flipWord (List.replicate b (-1, i) ++ List.replicate a (1, i)) ++
        List.replicate c' (1, i))) a₀.as = a₀.as := by
    simp only [flipWord_append, flipWord_replicate, wordAct_append, wordAct_replicate, hpz, a₀,
      as_mk]
    simp only [Units.val_neg, Units.val_one, neg_neg]
    module
  have key := U.isLowest_replicate_F_E c C hα hQ0 hQ hQsymm ht i (a + d) a₀
    (homMk _ h1) (by
      change flipWord (List.replicate d (1, i)) ++
        (flipWord (List.replicate b (-1, i) ++ List.replicate a (1, i)) ++
          List.replicate c' (1, i)) = _
      rw [flipWord_append, flipWord_replicate, flipWord_replicate, flipWord_replicate]
      change List.replicate d (-1, i) ++ (List.replicate a (-1, i) ++
        List.replicate b (- -1, i) ++ List.replicate c' (1, i)) = _
      rw [neg_neg, List.append_assoc, List.replicate_append_replicate, ← List.append_assoc,
        List.replicate_append_replicate, ← hp, add_comm d a])
  have key2 := (U.isLowest_rotate C hα hQ0 hQ (List.replicate d (1, i)) _ hv hy' h1 h2 _).1 key
  have hdeg : (C.d i : ℤ) * (((a + d : ℕ) : ℤ) * (1 + h i a₀.as)) -
      2 * bendDeg C α h (List.replicate d (1, i)) a₀.as =
      (C.d i : ℤ) * (((c' : ℤ) - a) ^ 2 - ((c' : ℤ) - a) * (h i lam.as - ((b : ℤ) - a)) -
        (a.choose 2 + b.choose 2 + c'.choose 2 + d.choose 2)) +
          bendDeg C α h (List.replicate b (-1, i) ++ List.replicate a (1, i)) lam.as := by
    have ha₀ : h i a₀.as = h i lam.as - 2 * d := by
      simp only [a₀, as_mk, wordAct_replicate, map_add, map_zsmul, hα, C.cartan_diag]
      simp only [Units.val_neg, Units.val_one, smul_eq_mul]
      ring
    rw [bendDeg_append, bendDeg_replicate C hα, bendDeg_replicate C hα, bendDeg_replicate C hα,
      wordAct_replicate, map_add, map_zsmul, hα, C.cartan_diag, ha₀]
    simp only [Units.val_neg, Units.val_one, smul_eq_mul]
    have ha := two_mul_choose_two_cast a
    have hb := two_mul_choose_two_cast b
    have hc := two_mul_choose_two_cast c'
    have hd := two_mul_choose_two_cast d
    refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
    push_cast
    rw [hpz] at ha ⊢
    linear_combination (C.d i : ℤ) * (ha + hb + hc + hd)
  rw [e1, ← hdeg]
  exact key2

include hQsymm ht in
/-- The 2-morphisms of `U` from `F_i ^ b E_i ^ a 1_λ` to `E_i ^ c F_i ^ d 1_λ`, `a + d = b + c`,
vanish below the sum of the grading shifts of the divided powers plus
`d_i ((c - a) ^ 2 - (c - a) (⟨h_i, λ⟩ - (b - a)))`. -/
theorem U.vanishBelow_word_FE_EF (i : I) {a b c' d : ℕ} (hp : a + d = b + c') (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(-1, i, b), (1, i, a)] = mu)
    (hw' : lam + QuantumGroup.Udot.wtDiv α [(1, i, c'), (-1, i, d)] = mu) :
    U.VanishBelow C hα hQ0 hQ (U.word k α h Q c [(-1, i, b), (1, i, a)] lam mu hw)
      (U.word k α h Q c [(1, i, c'), (-1, i, d)] lam mu hw')
      (divShift C [(-1, i, b), (1, i, a)] + divShift C [(1, i, c'), (-1, i, d)] +
        (C.d i : ℤ) *
          (((c' : ℤ) - a) ^ 2 - ((c' : ℤ) - a) * (h i lam - ((b : ℤ) - a)))) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  have H := (U.isLowest_FE_EF c C hα hQ0 hQ hQsymm ht i hp
    (U.word k α h Q c [(-1, i, b), (1, i, a)] lam mu hw)
    (U.word k α h Q c [(1, i, c'), (-1, i, d)] lam mu hw')
    (by simp [U.word, divHom, plainWord]) (by simp [U.word, divHom, plainWord])).1
  refine H.mono (le_of_eq ?_)
  simp only [divShift, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  change _ = (C.d i : ℤ) *
    (((c' : ℤ) - a) ^ 2 - ((c' : ℤ) - a) * (h i lam - ((b : ℤ) - a)) -
      (a.choose 2 + b.choose 2 + c'.choose 2 + d.choose 2))
  ring

include hQsymm ht in
/-- The 2-morphisms of `U` from `E_i ^ c F_i ^ d 1_λ` to `F_i ^ b E_i ^ a 1_λ`, `a + d = b + c`,
vanish below the sum of the grading shifts of the divided powers plus
`d_i ((c - a) ^ 2 - (c - a) (⟨h_i, λ⟩ - (b - a)))`. -/
theorem U.vanishBelow_word_EF_FE (i : I) {a b c' d : ℕ} (hp : a + d = b + c') (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(-1, i, b), (1, i, a)] = mu)
    (hw' : lam + QuantumGroup.Udot.wtDiv α [(1, i, c'), (-1, i, d)] = mu) :
    U.VanishBelow C hα hQ0 hQ (U.word k α h Q c [(1, i, c'), (-1, i, d)] lam mu hw')
      (U.word k α h Q c [(-1, i, b), (1, i, a)] lam mu hw)
      (divShift C [(-1, i, b), (1, i, a)] + divShift C [(1, i, c'), (-1, i, d)] +
        (C.d i : ℤ) *
          (((c' : ℤ) - a) ^ 2 - ((c' : ℤ) - a) * (h i lam - ((b : ℤ) - a)))) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  have H := (U.isLowest_EF_FE c C hα hQ0 hQ hQsymm ht i hp
    (U.word k α h Q c [(1, i, c'), (-1, i, d)] lam mu hw')
    (U.word k α h Q c [(-1, i, b), (1, i, a)] lam mu hw)
    (by simp [U.word, divHom, plainWord]) (by simp [U.word, divHom, plainWord])).1
  refine H.mono (le_of_eq ?_)
  simp only [divShift, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  change _ = (C.d i : ℤ) *
    (((c' : ℤ) - a) ^ 2 - ((c' : ℤ) - a) * (h i lam - ((b : ℤ) - a)) -
      (a.choose 2 + b.choose 2 + c'.choose 2 + d.choose 2))
  ring

end Mixed

end KacMoody

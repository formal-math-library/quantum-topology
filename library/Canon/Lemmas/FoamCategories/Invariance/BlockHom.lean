/-
Morphisms of degree zero between blocks of divided powers of one colour over a field.
-/
import Canon.Lemmas.CategoryTheory.KaroubiLinear
import Canon.Lemmas.KacMoody.DividedPowerObject
import Canon.Lemmas.KacMoody.DividedPowerTruncation
import Canon.Lemmas.KacMoody.Lowest.Mixed

/-!
# Hom bounds for blocks of one colour

Over any commutative ring the 2-endomorphisms of a block `E_i ^ n` or `F_i ^ n` vanish below the
degree of its longest crossing and are multiples of one of them in that degree, and so are the
2-morphisms from `F_i ^ b E_i ^ a` to `E_i ^ c F_i ^ d` in their lowest degree: closed up by
bending, all of them are 2-morphisms from one word `F_i ^ p E_i ^ p` to an identity.  Over a
field this bounds the completed category: a single divided power has only scalar endomorphisms
and no morphisms to its higher shifts, and two neighbouring terms of a Rickard complex, written
in the two forms, have at most one morphism up to scalars.

## Main results

* `FoamCat.isLowest_block`, `FoamCat.isLowest_word_FE_EF`: the two degree bounds.
* `FoamCat.exists_smul_id_divPowObj`, `FoamCat.exists_forall_smul_divPowObj`: what they say for
  divided powers.
* `FoamCat.hom_divPowObj_block_eq_zero`, `FoamCat.exists_smul_id_block`: single blocks.
* `FoamCat.exists_forall_smul_FE_EF`: neighbouring terms.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory Idempotents KacMoody

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} {α : I → X} {h : I → X →+ ℤ}

section Degrees

variable [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [Fact (IsBubbleCompatible α h Q c)] (C : QuantumGroup.CartanDatum I)
  (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))
  (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
  (ht : ∀ i j, i ≠ j → IsUnit ((Q i j).coeff (Finsupp.single 0 (-C.cartan i j).toNat)))

include hQsymm ht in
/-- **One block.**  The 2-endomorphisms of `E_{εi} ^ n` have the lowest degree twice the shift of
the divided power: they vanish below it, and those of this degree are multiples of one of them. -/
theorem isLowest_block (e : ℤˣ) (i : I) (n : ℕ) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(e, i, n)] = mu) :
    U.IsLowest C hα hQ0 hQ (U.word k α h Q c [(e, i, n)] lam mu hw)
      (U.word k α h Q c [(e, i, n)] lam mu hw) (2 * divShift C [(e, i, n)]) := by
  let a : U k α h Q c := U.obj k α h Q c lam
  let b : U k α h Q c := U.obj k α h Q c mu
  have hx : wordAct (act α) (List.replicate n (e, i)) a.as = b.as := by
    rw [wordAct_replicate]
    change lam + _ = mu
    rw [← hw]
    simp [QuantumGroup.Udot.wtDiv]
  have e₀ : U.word k α h Q c [(e, i, n)] lam mu hw = (homMk _ hx : a ⟶ b) := by
    refine Subtype.ext ?_
    simp [U.word, divHom, plainWord, homMk]
  have hN : 2 * divShift C [(e, i, n)] = -((C.d i : ℤ) * ((n : ℤ) * (n - 1))) := by
    rw [← two_mul_choose_two_cast]
    simp [divShift]
    ring
  rw [e₀, hN]
  rcases Int.units_eq_one_or e with rfl | rfl
  · have hyx : wordAct (act α) (flipWord (List.replicate n ((1 : ℤˣ), i)) ++
        List.replicate n (1, i)) a.as = a.as := by
      simp only [flipWord_replicate, wordAct_append, wordAct_replicate, Units.val_neg,
        Units.val_one]
      module
    refine (U.isLowest_bend_left C hα hQ0 hQ _ _ hx hx hyx _).1 ?_
    rw [show -((C.d i : ℤ) * ((n : ℤ) * (n - 1))) +
        bendDeg C α h (List.replicate n ((1 : ℤˣ), i)) a.as =
        (C.d i : ℤ) * (n * (1 + h i a.as)) by
      rw [bendDeg_replicate C hα, Units.val_one]; ring]
    exact U.isLowest_replicate_F_E c C hα hQ0 hQ hQsymm ht i n a (homMk _ hyx)
      (by simp [homMk, flipWord_replicate])
  · have hxy : wordAct (act α) (List.replicate n ((-1 : ℤˣ), i) ++
        flipWord (List.replicate n (-1, i))) b.as = b.as := by
      rw [← hx]
      simp only [flipWord_replicate, neg_neg, wordAct_append, wordAct_replicate, Units.val_neg,
        Units.val_one]
      module
    refine (U.isLowest_bend_right C hα hQ0 hQ _ _ hx hx hxy _).1 ?_
    convert U.isLowest_replicate_F_E c C hα hQ0 hQ hQsymm ht i n b (homMk _ hxy)
      (by simp [homMk, flipWord_replicate]) using 1
    have hhb : h i b.as = h i a.as - 2 * n := by
      rw [← hx, wordAct_replicate, map_add, map_zsmul, hα, C.cartan_diag]
      simp only [Units.val_neg, Units.val_one, smul_eq_mul]
      ring
    rw [bendDeg_replicate C hα, hhb]
    simp only [Units.val_neg, Units.val_one]
    ring

include hQsymm ht in
/-- **The two forms.**  For `a + d = b + c` the 2-morphisms from `F_i ^ b E_i ^ a` to
`E_i ^ c F_i ^ d` have the lowest degree of `KacMoody.U.isLowest_FE_EF`, written with the shifts of
the divided powers. -/
theorem isLowest_word_FE_EF (i : I) {a b c' d : ℕ} (hp : a + d = b + c') (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(-1, i, b), (1, i, a)] = mu)
    (hw' : lam + QuantumGroup.Udot.wtDiv α [(1, i, c'), (-1, i, d)] = mu) :
    U.IsLowest C hα hQ0 hQ (U.word k α h Q c [(-1, i, b), (1, i, a)] lam mu hw)
      (U.word k α h Q c [(1, i, c'), (-1, i, d)] lam mu hw')
      (divShift C [(-1, i, b), (1, i, a)] + divShift C [(1, i, c'), (-1, i, d)] +
        (C.d i : ℤ) * (((c' : ℤ) - a) ^ 2 - ((c' : ℤ) - a) * (h i lam - ((b : ℤ) - a)))) := by
  convert U.isLowest_FE_EF c C hα hQ0 hQ hQsymm ht i hp
    (U.word k α h Q c [(-1, i, b), (1, i, a)] lam mu hw)
    (U.word k α h Q c [(1, i, c'), (-1, i, d)] lam mu hw')
    (by simp [U.word, divHom, plainWord]) (by simp [U.word, divHom, plainWord]) using 1
  simp only [divShift, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  change _ = (C.d i : ℤ) *
    (((c' : ℤ) - a) ^ 2 - ((c' : ℤ) - a) * (h i lam - ((b : ℤ) - a)) -
      (a.choose 2 + b.choose 2 + c'.choose 2 + d.choose 2))
  ring

end Degrees

section Generic

variable {K : Type*} [CommRing K] {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
  [Grading B] [∀ a b : B, Linear K (a ⟶ b)] {a b : B}

/-- The morphisms from the image of `e` on `f{t}` to the image of `e' = D ≫ y` on `g{t'}`, with `D`
homogeneous of degree `N`, are the scalar multiples of one 2-morphism when `t - t' + N` is the
lowest degree of the 2-morphisms `f ⟶ g`. -/
theorem exists_smul_of_isLowest {f g : a ⟶ b} (t t' : ℤ) {e : f ⟶ f} {e' D y : g ⟶ g}
    {N : ℤ} (he : e ≫ e = e) (hdeg : e ∈ Grading.deg f f 0) (he' : e' ≫ e' = e')
    (hdeg' : e' ∈ Grading.deg g g 0) (hD : D ∈ Grading.deg g g N) (hDy : e' = D ≫ y)
    (H : Grading.IsLowest K f g (t - t' + N)) :
    ∃ ξ : f ⟶ g, ∀ φ : karOfIdem (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b)
          (Shifted.Hom.mk f t) ⟨e, Grading.mem_of_eq (sub_self t).symm hdeg⟩ (Subtype.ext he) ⟶
        karOfIdem (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b) (Shifted.Hom.mk g t')
          ⟨e', Grading.mem_of_eq (sub_self t').symm hdeg'⟩ (Subtype.ext he'),
      ∃ r : K, (φ.f PUnit.unit PUnit.unit).1 = r • ξ := by
  obtain ⟨x₀, -, hgen⟩ := H.2
  refine ⟨x₀ ≫ y, fun φ => ?_⟩
  obtain ⟨ψ, hψ, hf⟩ := exists_matOfMap_eq_of_karOfIdem_hom (B := Shifted B) _ _ φ
  have h₁ : e ≫ ψ.1 ≫ e' = ψ.1 := congrArg Subtype.val hψ
  have h₂ : ψ.1 ≫ D ≫ y = ψ.1 := by
    rw [← hDy]
    conv_lhs => rw [← h₁]
    simp only [Category.assoc, he']
    exact h₁
  obtain ⟨r, hr⟩ := hgen (ψ.1 ≫ D) (Grading.comp_mem ψ.2 hD)
  refine ⟨r, ?_⟩
  rw [hf]
  change ψ.1 = _
  rw [← h₂, ← Category.assoc, hr, Linear.smul_comp]

end Generic

section Objects

variable [Field k] {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [Fact (IsBubbleCompatible α h Q c)] {C : QuantumGroup.CartanDatum I}
  {hα : ∀ i j, h i (α j) = C.cartan i j} {hQ0 : ∀ i, Q i i = 0}
  {hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j))}

/-- The endomorphisms of a divided power are the scalar multiples of its idempotent when twice its
grading shift is the lowest degree of the 2-endomorphisms of its plain word. -/
theorem exists_smul_id_divPowObj (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) (s : ℤ)
    (H : U.IsLowest C hα hQ0 hQ (U.word k α h Q c w lam mu hw)
      (U.word k α h Q c w lam mu hw) (2 * divShift C w))
    (φ : U.divPowObj k α h Q c C hα hQ0 hQ w lam mu hw s ⟶
      U.divPowObj k α h Q c C hα hQ0 hQ w lam mu hw s) :
    ∃ r : k, (φ.f PUnit.unit PUnit.unit).1 = r • U.divIdem k α h Q c w lam mu hw := by
  by_cases h0 : 𝟙 (U.word k α h Q c w lam mu hw) = 0
  · refine ⟨0, ?_⟩
    rw [zero_smul]
    exact (Limits.IsZero.iff_id_eq_zero _).2 h0 |>.eq_of_src _ _
  · exact U.exists_end_divObj_eq_smul k α h Q c C hα hQ0 hQ w lam mu hw s H
      (fun r hr => (smul_eq_zero.1 hr).resolve_right h0) φ

/-- The morphisms between two divided powers are the scalar multiples of one 2-morphism when the
lowest degree of the 2-morphisms between their plain words is the difference of the two shifts
plus the two grading shifts. -/
theorem exists_forall_smul_divPowObj (w w' : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) (hw' : lam + QuantumGroup.Udot.wtDiv α w' = mu)
    (s s' : ℤ)
    (H : U.IsLowest C hα hQ0 hQ (U.word k α h Q c w lam mu hw)
      (U.word k α h Q c w' lam mu hw') (s - s' + divShift C w + divShift C w')) :
    ∃ ξ : U.word k α h Q c w lam mu hw ⟶ U.word k α h Q c w' lam mu hw',
      ∀ φ : U.divPowObj k α h Q c C hα hQ0 hQ w lam mu hw s ⟶
          U.divPowObj k α h Q c C hα hQ0 hQ w' lam mu hw' s',
        ∃ r : k, (φ.f PUnit.unit PUnit.unit).1 = r • ξ := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  obtain ⟨D, y, hDy, -, hD, -⟩ :=
    U.exists_divIdem_eq_comp k α h Q c C hα hQ0 hQ w' lam mu hw'
  exact exists_smul_of_isLowest (B := U k α h Q c) (divShift C w + s) (divShift C w' + s')
    (U.divIdem_comp_self k α h Q c hQ0 w lam mu hw)
    (U.divIdem_mem_deg k α h Q c C hα hQ0 hQ w lam mu hw)
    (U.divIdem_comp_self k α h Q c hQ0 w' lam mu hw')
    (U.divIdem_mem_deg k α h Q c C hα hQ0 hQ w' lam mu hw') hD hDy
    (by
      rw [show divShift C w + s - (divShift C w' + s') + 2 * divShift C w' =
        s - s' + divShift C w + divShift C w' by ring]
      exact H)

variable (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
  (ht : ∀ i j, i ≠ j → IsUnit ((Q i j).coeff (Finsupp.single 0 (-C.cartan i j).toNat)))
include hQsymm ht

/-- A single divided power has no morphism to its higher shifts. -/
theorem hom_divPowObj_block_eq_zero (e : ℤˣ) (i : I) (n : ℕ) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(e, i, n)] = mu) {s s' : ℤ} (hs : s < s')
    (φ : U.divPowObj k α h Q c C hα hQ0 hQ [(e, i, n)] lam mu hw s ⟶
      U.divPowObj k α h Q c C hα hQ0 hQ [(e, i, n)] lam mu hw s') : φ = 0 := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  exact U.hom_divObj_eq_zero k α h Q c C hα hQ0 hQ _ _ lam mu hw hw s s'
    (Grading.VanishBelow.mono (B := U k α h Q c)
      (isLowest_block C hα hQ0 hQ hQsymm ht e i n lam mu hw).1 (by omega)) φ

/-- A single divided power has only scalar endomorphisms. -/
theorem exists_smul_id_block (e : ℤˣ) (i : I) (n : ℕ) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(e, i, n)] = mu) (s : ℤ)
    (φ : U.divPowObj k α h Q c C hα hQ0 hQ [(e, i, n)] lam mu hw s ⟶
      U.divPowObj k α h Q c C hα hQ0 hQ [(e, i, n)] lam mu hw s) :
    ∃ r : k, (φ.f PUnit.unit PUnit.unit).1 = r • U.divIdem k α h Q c [(e, i, n)] lam mu hw :=
  exists_smul_id_divPowObj _ _ _ _ _ (isLowest_block C hα hQ0 hQ hQsymm ht e i n lam mu hw) φ

/-- **Neighbouring terms.**  At `⟨h_i, λ⟩ = b - a`, the morphisms from `F_i^(b) E_i^(a) 1_λ{s}` to
`E_i^(a+1) F_i^(b+1) 1_λ{s'}` with `s - s' = d_i`, or back by one, `c = a - 1`, are multiples of
one of them. -/
theorem exists_forall_smul_FE_EF (i : I) {a b c' d : ℕ} (hp : a + d = b + c') (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(-1, i, b), (1, i, a)] = mu)
    (hw' : lam + QuantumGroup.Udot.wtDiv α [(1, i, c'), (-1, i, d)] = mu)
    (hh : h i lam = (b : ℤ) - a) (s s' : ℤ)
    (hs : s - s' = (C.d i : ℤ) * ((c' : ℤ) - a) ^ 2) :
    ∃ ξ : U.word k α h Q c [(-1, i, b), (1, i, a)] lam mu hw ⟶
        U.word k α h Q c [(1, i, c'), (-1, i, d)] lam mu hw',
      ∀ φ : U.divPowObj k α h Q c C hα hQ0 hQ [(-1, i, b), (1, i, a)] lam mu hw s ⟶
          U.divPowObj k α h Q c C hα hQ0 hQ [(1, i, c'), (-1, i, d)] lam mu hw' s',
        ∃ r : k, (φ.f PUnit.unit PUnit.unit).1 = r • ξ := by
  refine exists_forall_smul_divPowObj _ _ _ _ _ _ _ _ ?_
  convert isLowest_word_FE_EF C hα hQ0 hQ hQsymm ht i hp lam mu hw hw' using 1
  rw [hh, hs]
  ring

end Objects

end FoamCat

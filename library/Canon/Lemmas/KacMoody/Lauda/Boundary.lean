/-
The isomorphism of `E^(a) F^(b) 1_n` and `F^(b) E^(a) 1_n` at the weight `n = b - a` in the
2-category of Khovanov and Lauda for `sl₂`.
-/
import Canon.Lemmas.KacMoody.Lauda.Family
import Canon.Lemmas.KacMoody.DividedPowerTruncation
import Canon.Lemmas.KacMoody.Lowest.Mixed

/-!
# `E^(a) F^(b) 1_n ≅ F^(b) E^(a) 1_n` at `n = b - a`

At a weight `λ` with `⟨h_i, λ⟩ = b - a` the 2-morphisms between the words `F_i ^ b E_i ^ a 1_λ`
and `E_i ^ c F_i ^ d 1_λ`, in either direction, vanish below the sum of the grading shifts of
the divided powers plus `d_i (c - a) ^ 2` (`Canon.Lemmas.KacMoody.Lowest.Mixed`). So a
morphism `F_i ^ (b) E_i ^ (a) 1_λ {s} ⟶ E_i ^ (c) F_i ^ (d) 1_λ {s'}` of the completed category
is zero unless `d_i (c - a) ^ 2 ≤ s - s'`, and a morphism in the other direction is zero unless
`d_i (c - a) ^ 2 ≤ s' - s`. An isomorphism between the two that is not zero therefore has
`c = a`, `d = b` and `s' = s` (`KacMoody.U.eq_of_iso_divObj_FE_EF`).

For `sl₂` (`KacMoody.Sl2.eq_of_iso_candFE_candEF`) this gives Lauda's Corollary 9.11 in the form
`KacMoody.Sl2.nonempty_iso_candEF_candFE`: at `n + m = 0`, when `F^(b) E^(a) 1_n {s}` is
indecomposable and isomorphic to some candidate `E^(c) F^(d) 1_n {s'}`, it is isomorphic to
`E^(a) F^(b) 1_n {s}`.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits

namespace KacMoody

section General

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
/-- In the 2-category `U` of Khovanov and Lauda, at a weight `λ` with `⟨h_i, λ⟩ = b - a`: if the
divided-power 1-morphism `F_i ^ (b) E_i ^ (a) 1_λ {s}` is not zero and is isomorphic to
`E_i ^ (c) F_i ^ (d) 1_λ {s'}`, then `c = a`, `d = b` and `s' = s`. -/
theorem U.eq_of_iso_divObj_FE_EF (i : I) {a b c' d : ℕ} (hp : a + d = b + c') (lam mu : X)
    (hlam : h i lam = (b : ℤ) - a)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(-1, i, b), (1, i, a)] = mu)
    (hw' : lam + QuantumGroup.Udot.wtDiv α [(1, i, c'), (-1, i, d)] = mu) (s s' : ℤ) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    ∀ (_ : U.divPowObj k α h Q c C hα hQ0 hQ [(-1, i, b), (1, i, a)] lam mu hw s ≅
      U.divPowObj k α h Q c C hα hQ0 hQ [(1, i, c'), (-1, i, d)] lam mu hw' s'),
    ¬ IsZero (U.divPowObj k α h Q c C hα hQ0 hQ [(-1, i, b), (1, i, a)] lam mu hw s) →
    c' = a ∧ d = b ∧ s' = s := by
  intro e hne
  let _ := U.grading k α h Q c C hα hQ0 hQ
  have hd : 0 < (C.d i : ℤ) := by exact_mod_cast C.d_pos i
  have h1 := U.vanishBelow_word_FE_EF c C hα hQ0 hQ hQsymm ht i hp lam mu hw hw'
  have h2 := U.vanishBelow_word_EF_FE c C hα hQ0 hQ hQsymm ht i hp lam mu hw hw'
  rw [hlam, sub_self, mul_zero, sub_zero] at h1 h2
  have hid : 𝟙 (U.divPowObj k α h Q c C hα hQ0 hQ [(-1, i, b), (1, i, a)] lam mu hw s) ≠ 0 :=
    fun h0 => hne ((IsZero.iff_id_eq_zero _).2 h0)
  -- a nonzero morphism in each direction
  have k1 : (C.d i : ℤ) * ((c' : ℤ) - a) ^ 2 ≤ s - s' := by
    by_contra hlt
    rw [not_le] at hlt
    refine hid ?_
    rw [← e.hom_inv_id, U.hom_divObj_eq_zero k α h Q c C hα hQ0 hQ _ _ lam mu hw hw' s s'
      (h1.mono (by omega)) e.hom, zero_comp]
  have k2 : (C.d i : ℤ) * ((c' : ℤ) - a) ^ 2 ≤ s' - s := by
    by_contra hlt
    rw [not_le] at hlt
    refine hid ?_
    rw [← e.hom_inv_id, U.hom_divObj_eq_zero k α h Q c C hα hQ0 hQ _ _ lam mu hw' hw s' s
      (h2.mono (by omega)) e.inv, comp_zero]
  have hD : ((c' : ℤ) - a) ^ 2 = 0 := by nlinarith [sq_nonneg ((c' : ℤ) - a)]
  have hca : (c' : ℤ) - a = 0 := (pow_eq_zero_iff two_ne_zero).1 hD
  refine ⟨by omega, by omega, ?_⟩
  rw [hD, mul_zero] at k1 k2
  omega

end General

namespace Sl2

attribute [local instance] grading hasBinaryBiproducts

variable {k : Type w} [CommRing k]

/-- For `sl₂` and `n + m = 0`: a candidate `F^(b) E^(a) 1_n {s}` that is not zero is isomorphic
to no candidate `E^(c) F^(d) 1_n {s'}` other than the one of the same index. -/
theorem eq_of_iso_candFE_candEF {n m : ℤ} (hnm : n + m = 0) (p q : Idx n m)
    (e : (candFE n m p : Cat k n m) ≅ candEF n m q)
    (hne : ¬ IsZero (candFE n m p : Cat k n m)) : q = p := by
  obtain ⟨⟨a, b, s⟩, hp⟩ := p
  obtain ⟨⟨c', d, s'⟩, hq⟩ := q
  simp only at hp hq
  have hlam : coroot 0 n = (b : ℤ) - a := by
    change n = (b : ℤ) - a
    omega
  obtain ⟨h1, h2, h3⟩ := U.eq_of_iso_divObj_FE_EF bubble cartan coroot_root qmat_self
    qmat_homogeneous (fun _ _ => (map_zero _).symm)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) 0 (a := a) (b := b) (c' := c')
    (d := d) (by omega) n m hlam _ _ s s' e hne
  subst h1 h2 h3
  rfl

/-- **Lauda, Corollary 9.11**, from the properties of the candidates: for `sl₂` and
`n + m = 0`, that is `n = b - a`, the 1-morphisms `E^(a) F^(b) 1_n {s}` and
`F^(b) E^(a) 1_n {s}` are isomorphic, when `F^(b) E^(a) 1_n {s}` is indecomposable and
isomorphic to some candidate `E^(c) F^(d) 1_n {s'}`. -/
theorem nonempty_iso_candEF_candFE {n m : ℤ} (hnm : n + m = 0) (p : Idx n m)
    (hind : Indecomposable (candFE n m p : Cat k n m))
    (hex : ∃ q : Idx n m, Nonempty ((candFE n m p : Cat k n m) ≅ candEF n m q)) :
    Nonempty ((candEF n m p : Cat k n m) ≅ candFE n m p) := by
  obtain ⟨q, ⟨e⟩⟩ := hex
  obtain rfl := eq_of_iso_candFE_candEF hnm p q e hind.1
  exact ⟨e.symm⟩

end Sl2

end KacMoody

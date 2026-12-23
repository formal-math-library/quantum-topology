/-
The morphisms between the candidates `E^(a) F^(b) 1_n {s}` and between the candidates
`F^(b) E^(a) 1_n {s}` of the 2-category of Khovanov and Lauda for `sl₂`.
-/
import Canon.Lemmas.KacMoody.DividedPowerTruncation
import Canon.Lemmas.KacMoody.FixedPoint.Torsion
import Canon.Lemmas.KacMoody.Lauda.Family
import Canon.Lemmas.KacMoody.Lowest.CanonicalWord

/-!
# The two families of candidates are triangular

For the 2-category `U` of Khovanov and Lauda for `sl₂` over an integral domain and weights
`n`, `m`:

* `KacMoody.Sl2.candEF_hom_eq_zero`: for `n + m ≤ 0` there is no nonzero morphism from a
  candidate `E^(a) F^(b) 1_n {s}` to a different candidate `E^(c) F^(d) 1_n {s'}` with `s ≤ s'`;
* `KacMoody.Sl2.candEF_end_eq_smul_id`: for `n + m ≤ 0` the endomorphisms of a candidate are
  the scalar multiples of the identity;
* `KacMoody.Sl2.candEF_eq_zero_of_smul_id_eq_zero`: no nonzero multiple of the identity of a
  candidate vanishes;

and the same for the candidates `F^(b) E^(a) 1_n {s}` when `0 ≤ n + m`. The inputs are the
lowest degrees of the 2-morphisms between the words `E^a F^b 1_n`
(`Canon/Lemmas/KacMoody/Lowest/CanonicalWord.lean`), the truncation by the longest crossings
(`Canon/Lemmas/KacMoody/DividedPowerTruncation.lean`) and the absence of torsion
(`KacMoody.U.sl2_smul_id_ne_zero`).
-/

universe w

open CategoryTheory

namespace KacMoody.Sl2

attribute [local instance] grading hasBinaryBiproducts homLinear

variable {k : Type w} [CommRing k]

/-- The matrix `Q = 0` of `sl₂` is symmetric. -/
theorem qmat_symm (i j : Fin 1) :
    (qmat i j : MvPolynomial (Fin 2) k) =
      MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (qmat j i) :=
  (map_zero _).symm

/-- The condition on the leading coefficients of `Q` is empty for one colour. -/
theorem qmat_isUnit (i j : Fin 1) (hij : i ≠ j) :
    IsUnit ((qmat i j : MvPolynomial (Fin 2) k).coeff
      (Finsupp.single 0 (-cartan.cartan i j).toNat)) :=
  absurd (Subsingleton.elim i j) hij

/-- No nonzero scalar annihilates the identity of a 1-morphism of `U` for `sl₂`. -/
theorem eq_zero_of_smul_id_eq_zero [IsDomain k] {a b : U k root coroot qmat bubble} (f : a ⟶ b)
    (r : k) (hr : r • 𝟙 f = 0) : r = 0 := by
  by_contra h0
  exact U.sl2_smul_id_ne_zero f h0 hr

section EF

variable {n m : ℤ}

/-- For `n + m ≤ 0` there is no nonzero morphism from `E^(a) F^(b) 1_n {s}` to a different
candidate `E^(c) F^(d) 1_n {s'}` with `s ≤ s'`. -/
theorem candEF_hom_eq_zero (hnm : n + m ≤ 0) (p q : Idx n m) (hpq : p ≠ q)
    (hs : p.1.2.2 ≤ q.1.2.2) (φ : (candEF n m p : Cat k n m) ⟶ candEF n m q) : φ = 0 := by
  obtain ⟨⟨a, b, s⟩, hp⟩ := p
  obtain ⟨⟨c', d, s'⟩, hq⟩ := q
  have hp' : n + 2 * (a : ℤ) - 2 * (b : ℤ) = m := hp
  have hq' : n + 2 * (c' : ℤ) - 2 * (d : ℤ) = m := hq
  have hs' : s ≤ s' := hs
  have hcan : coroot 0 n ≤ (b : ℤ) - a := by
    change n ≤ (b : ℤ) - a
    linarith
  by_cases hac : a = c'
  · have hbd : b = d := by omega
    have hss : s ≠ s' := by
      rintro rfl
      subst hac hbd
      exact hpq rfl
    have hv := U.vanishBelow_word_EF (k := k) bubble cartan coroot_root qmat_self qmat_homogeneous
      qmat_symm qmat_isUnit 0 n m ((wtDiv_EF a b n).trans hp) ((wtDiv_EF c' d n).trans hq) hcan
    exact U.hom_divObj_eq_zero k root coroot qmat bubble cartan coroot_root qmat_self
      qmat_homogeneous _ _ n m _ _ s s' (hv.mono (by omega)) φ
  · have hv := U.vanishBelow_word_EF_of_ne (k := k) bubble cartan coroot_root qmat_self
      qmat_homogeneous qmat_symm qmat_isUnit 0 n m ((wtDiv_EF a b n).trans hp)
      ((wtDiv_EF c' d n).trans hq) hcan hac
    exact U.hom_divObj_eq_zero k root coroot qmat bubble cartan coroot_root qmat_self
      qmat_homogeneous _ _ n m _ _ _ _ (hv.mono (by omega)) φ

/-- For `n + m ≤ 0` the endomorphisms of `E^(a) F^(b) 1_n {s}` are the scalar multiples of the
identity. -/
theorem candEF_end_eq_smul_id [IsDomain k] (hnm : n + m ≤ 0) (p : Idx n m)
    (φ : (candEF n m p : Cat k n m) ⟶ candEF n m p) :
    ∃ r : k, φ = r • 𝟙 (candEF n m p : Cat k n m) := by
  have hp' : n + 2 * (p.1.1 : ℤ) - 2 * (p.1.2.1 : ℤ) = m := p.2
  have hcan : coroot 0 n ≤ (p.1.2.1 : ℤ) - p.1.1 := by
    change n ≤ (p.1.2.1 : ℤ) - p.1.1
    linarith
  have hL := U.isLowest_word_EF (k := k) bubble cartan coroot_root qmat_self qmat_homogeneous
    qmat_symm qmat_isUnit 0 p.1.1 p.1.2.1 n m ((wtDiv_EF p.1.1 p.1.2.1 n).trans p.2) hcan
  obtain ⟨r, hr⟩ := U.exists_end_divObj_eq_smul k root coroot qmat bubble cartan coroot_root
    qmat_self qmat_homogeneous _ n m _ _ hL (eq_zero_of_smul_id_eq_zero _) φ
  exact ⟨r, Idempotents.Karoubi.hom_ext _ _ (Mat_.hom_ext _ _ fun _ _ => Subtype.ext hr)⟩

/-- No nonzero scalar annihilates the identity of `E^(a) F^(b) 1_n {s}`. -/
theorem candEF_eq_zero_of_smul_id_eq_zero [IsDomain k] (p : Idx n m) (r : k)
    (hr : r • 𝟙 (candEF n m p : Cat k n m) = 0) : r = 0 :=
  eq_zero_of_smul_id_eq_zero _ r (U.smul_id_word_eq_zero_of_smul_divIdem k root coroot qmat bubble
    qmat_self _ n m _ (congrArg (fun φ => (φ.f PUnit.unit PUnit.unit).1) hr))

end EF

section FE

variable {n m : ℤ}

/-- For `0 ≤ n + m` there is no nonzero morphism from `F^(b) E^(a) 1_n {s}` to a different
candidate `F^(d) E^(c) 1_n {s'}` with `s ≤ s'`. -/
theorem candFE_hom_eq_zero (hnm : 0 ≤ n + m) (p q : Idx n m) (hpq : p ≠ q)
    (hs : p.1.2.2 ≤ q.1.2.2) (φ : (candFE n m p : Cat k n m) ⟶ candFE n m q) : φ = 0 := by
  obtain ⟨⟨a, b, s⟩, hp⟩ := p
  obtain ⟨⟨c', d, s'⟩, hq⟩ := q
  have hp' : n + 2 * (a : ℤ) - 2 * (b : ℤ) = m := hp
  have hq' : n + 2 * (c' : ℤ) - 2 * (d : ℤ) = m := hq
  have hs' : s ≤ s' := hs
  have hcan : (b : ℤ) - a ≤ coroot 0 n := by
    change (b : ℤ) - a ≤ n
    linarith
  by_cases hac : a = c'
  · have hbd : b = d := by omega
    have hss : s ≠ s' := by
      rintro rfl
      subst hac hbd
      exact hpq rfl
    have hv := U.vanishBelow_word_FE (k := k) bubble cartan coroot_root qmat_self qmat_homogeneous
      qmat_symm qmat_isUnit 0 n m ((wtDiv_FE a b n).trans hp) ((wtDiv_FE c' d n).trans hq) hcan
    exact U.hom_divObj_eq_zero k root coroot qmat bubble cartan coroot_root qmat_self
      qmat_homogeneous _ _ n m _ _ s s' (hv.mono (by omega)) φ
  · have hv := U.vanishBelow_word_FE_of_ne (k := k) bubble cartan coroot_root qmat_self
      qmat_homogeneous qmat_symm qmat_isUnit 0 n m ((wtDiv_FE a b n).trans hp)
      ((wtDiv_FE c' d n).trans hq) hcan hac
    exact U.hom_divObj_eq_zero k root coroot qmat bubble cartan coroot_root qmat_self
      qmat_homogeneous _ _ n m _ _ _ _ (hv.mono (by omega)) φ

/-- For `0 ≤ n + m` the endomorphisms of `F^(b) E^(a) 1_n {s}` are the scalar multiples of the
identity. -/
theorem candFE_end_eq_smul_id [IsDomain k] (hnm : 0 ≤ n + m) (p : Idx n m)
    (φ : (candFE n m p : Cat k n m) ⟶ candFE n m p) :
    ∃ r : k, φ = r • 𝟙 (candFE n m p : Cat k n m) := by
  have hp' : n + 2 * (p.1.1 : ℤ) - 2 * (p.1.2.1 : ℤ) = m := p.2
  have hcan : (p.1.2.1 : ℤ) - p.1.1 ≤ coroot 0 n := by
    change (p.1.2.1 : ℤ) - p.1.1 ≤ n
    linarith
  have hL := U.isLowest_word_FE (k := k) bubble cartan coroot_root qmat_self qmat_homogeneous
    qmat_symm qmat_isUnit 0 p.1.1 p.1.2.1 n m ((wtDiv_FE p.1.1 p.1.2.1 n).trans p.2) hcan
  obtain ⟨r, hr⟩ := U.exists_end_divObj_eq_smul k root coroot qmat bubble cartan coroot_root
    qmat_self qmat_homogeneous _ n m _ _ hL (eq_zero_of_smul_id_eq_zero _) φ
  exact ⟨r, Idempotents.Karoubi.hom_ext _ _ (Mat_.hom_ext _ _ fun _ _ => Subtype.ext hr)⟩

/-- No nonzero scalar annihilates the identity of `F^(b) E^(a) 1_n {s}`. -/
theorem candFE_eq_zero_of_smul_id_eq_zero [IsDomain k] (p : Idx n m) (r : k)
    (hr : r • 𝟙 (candFE n m p : Cat k n m) = 0) : r = 0 :=
  eq_zero_of_smul_id_eq_zero _ r (U.smul_id_word_eq_zero_of_smul_divIdem k root coroot qmat bubble
    qmat_self _ n m _ (congrArg (fun φ => (φ.f PUnit.unit PUnit.unit).1) hr))

end FE

end KacMoody.Sl2

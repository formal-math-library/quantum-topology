/-
Lauda's Corollary 9.12 for the candidates `E^(a) F^(b) 1_n {s}` and `F^(b) E^(a) 1_n {s}`.
-/
import Canon.Lemmas.CategoryTheory.TriangularKrullSchmidt
import Canon.Lemmas.KacMoody.Lauda.Assembly
import Canon.Lemmas.KacMoody.Lauda.Boundary
import Canon.Lemmas.KacMoody.Lauda.Candidates
import Canon.Lemmas.KacMoody.Lauda.Exhaustive

/-!
# The candidates are the indecomposable 1-morphisms

For fixed weights `n` and `m` with `n + m ≤ 0`, order the candidates `E^(a) F^(b) 1_n {s}` from
`n` to `m` by their shifts. There is no nonzero morphism from a candidate to a different one of
the same or a larger shift, the endomorphisms of a candidate are the scalar multiples of the
identity, without torsion (`Canon/Lemmas/KacMoody/Lauda/Candidates.lean`), and the identity of
every object is a finite sum of morphisms through candidates
(`Canon/Lemmas/KacMoody/Lauda/Exhaustive.lean`). So the candidates are indecomposable and
pairwise non-isomorphic, and every indecomposable object is isomorphic to one of them
(`Canon/Lemmas/CategoryTheory/TriangularKrullSchmidt.lean`); the same holds for the candidates
`F^(b) E^(a) 1_n {s}` when `0 ≤ n + m`. With the isomorphism of the two candidates of one index
at `n + m = 0` (`KacMoody.Sl2.nonempty_iso_candEF_candFE`) this gives the five properties of
Lauda's Corollary 9.12 for the map `KacMoody.Sl2.canonicalObj`
(`KacMoody.Sl2.exists_canonicalObj_candidates`).
-/

universe w

open CategoryTheory QuantumGroup

namespace KacMoody.Sl2

attribute [local instance] grading hasBinaryBiproducts homLinear

variable {k : Type w} [CommRing k] [IsDomain k]

/-- For `n + m ≤ 0` the 1-morphisms `E^(a) F^(b) 1_n {s}` from `n` to `m` are indecomposable. -/
theorem indecomposable_candEF_of_isDomain {n m : ℤ} (hnm : n + m ≤ 0) (p : Idx n m) :
    Indecomposable (candEF n m p : Cat k n m) :=
  indecomposable_of_end_eq_smul_id (candEF_end_eq_smul_id hnm p)
    (candEF_eq_zero_of_smul_id_eq_zero p)

/-- For `0 ≤ n + m` the 1-morphisms `F^(b) E^(a) 1_n {s}` from `n` to `m` are indecomposable. -/
theorem indecomposable_candFE_of_isDomain {n m : ℤ} (hnm : 0 ≤ n + m) (p : Idx n m) :
    Indecomposable (candFE n m p : Cat k n m) :=
  indecomposable_of_end_eq_smul_id (candFE_end_eq_smul_id hnm p)
    (candFE_eq_zero_of_smul_id_eq_zero p)

/-- For `n + m ≤ 0` every indecomposable 1-morphism from `n` to `m` is isomorphic to some
`E^(a) F^(b) 1_n {s}`. -/
theorem exists_iso_candEF [IsPrincipalIdealRing k] {n m : ℤ} (hnm : n + m ≤ 0) (P : Cat k n m)
    (hP : Indecomposable P) :
    ∃ p : Idx n m, Nonempty (P ≅ candEF n m p) := by
  obtain ⟨τ, _, σ, u, v, huv⟩ := isSumRetract_candEF n m P
  obtain ⟨t, ht⟩ := exists_iso_of_indecomposable_of_sum_comp_eq_id
    (d := fun p : Idx n m => -p.1.2.2)
    (fun p q hpq hs => candEF_hom_eq_zero hnm p q hpq (neg_le_neg_iff.mp hs))
    (candEF_end_eq_smul_id hnm) candEF_eq_zero_of_smul_id_eq_zero hP σ u v huv
  exact ⟨σ t, ht⟩

/-- For `0 ≤ n + m` every indecomposable 1-morphism from `n` to `m` is isomorphic to some
`F^(b) E^(a) 1_n {s}`. -/
theorem exists_iso_candFE [IsPrincipalIdealRing k] {n m : ℤ} (hnm : 0 ≤ n + m) (P : Cat k n m)
    (hP : Indecomposable P) :
    ∃ p : Idx n m, Nonempty (P ≅ candFE n m p) := by
  obtain ⟨τ, _, σ, u, v, huv⟩ := isSumRetract_candFE n m P
  obtain ⟨t, ht⟩ := exists_iso_of_indecomposable_of_sum_comp_eq_id
    (d := fun p : Idx n m => -p.1.2.2)
    (fun p q hpq hs => candFE_hom_eq_zero hnm p q hpq (neg_le_neg_iff.mp hs))
    (candFE_end_eq_smul_id hnm) candFE_eq_zero_of_smul_id_eq_zero hP σ u v huv
  exact ⟨σ t, ht⟩

/-- For `n + m ≤ 0` two isomorphic 1-morphisms `E^(a) F^(b) 1_n {s}` from `n` to `m` have the
same exponents and the same shift. -/
theorem eq_of_iso_candEF {n m : ℤ} (hnm : n + m ≤ 0) {p q : Idx n m}
    (e : (candEF n m p : Cat k n m) ≅ candEF n m q) : p = q :=
  eq_of_iso_of_triangular (d := fun p : Idx n m => -p.1.2.2)
    (fun p q hpq hs => candEF_hom_eq_zero hnm p q hpq (neg_le_neg_iff.mp hs))
    candEF_eq_zero_of_smul_id_eq_zero e

/-- For `0 ≤ n + m` two isomorphic 1-morphisms `F^(b) E^(a) 1_n {s}` from `n` to `m` have the
same exponents and the same shift. -/
theorem eq_of_iso_candFE {n m : ℤ} (hnm : 0 ≤ n + m) {p q : Idx n m}
    (e : (candFE n m p : Cat k n m) ≅ candFE n m q) : p = q :=
  eq_of_iso_of_triangular (d := fun p : Idx n m => -p.1.2.2)
    (fun p q hpq hs => candFE_hom_eq_zero hnm p q hpq (neg_le_neg_iff.mp hs))
    candFE_eq_zero_of_smul_id_eq_zero e

/-- **Lauda, Corollary 9.11.** For `n + m = 0`, that is `n = b - a`, the 1-morphisms
`E^(a) F^(b) 1_n {s}` and `F^(b) E^(a) 1_n {s}` are isomorphic. -/
theorem nonempty_candEF_iso [IsPrincipalIdealRing k] {n m : ℤ} (hnm : n + m = 0)
    (p : Idx n m) : Nonempty ((candEF n m p : Cat k n m) ≅ candFE n m p) :=
  nonempty_iso_candEF_candFE hnm p (indecomposable_candFE_of_isDomain hnm.ge p)
    (exists_iso_candEF hnm.le _ (indecomposable_candFE_of_isDomain hnm.ge p))

/-- **Lauda, Corollary 9.12**, for the candidates: the map `canonicalObj` from Lusztig's canonical
basis, with a grading shift, to the 1-morphisms of the idempotent completion of the 2-category of
Khovanov and Lauda for `sl₂` over a principal ideal domain sends `E^(a) F^(b) 1_n` with
`n ≤ b - a` to `E^(a) F^(b) 1_n {s}` and `F^(b) E^(a) 1_n` with `b - a < n` to
`F^(b) E^(a) 1_n {s}`; for `n = b - a` the two are isomorphic; its values are indecomposable; and
every indecomposable 1-morphism is isomorphic to a value at exactly one element of the canonical
basis. -/
theorem exists_canonicalObj_candidates [IsPrincipalIdealRing k] :
    ∃ f : Sl2Dot.canonicalBasis → ℤ → Σ n m : ℤ, Cat k n m,
      (∀ (x : Sl2Dot.canonicalBasis) (a b : ℕ) (n s : ℤ), n ≤ (b : ℤ) - a →
          (x : Sl2Dot.integralForm) = Sl2Dot.divEF a b n →
        f x s = ⟨n, n + 2 * a - 2 * b, candEF n (n + 2 * a - 2 * b) ⟨(a, b, s), rfl⟩⟩) ∧
      (∀ (x : Sl2Dot.canonicalBasis) (a b : ℕ) (n s : ℤ), (b : ℤ) - a < n →
          (x : Sl2Dot.integralForm) = Sl2Dot.divFE a b n →
        f x s = ⟨n, n + 2 * a - 2 * b, candFE n (n + 2 * a - 2 * b) ⟨(a, b, s), rfl⟩⟩) ∧
      (∀ (a b : ℕ) (s : ℤ),
        Nonempty ((candEF ((b : ℤ) - a) ((b : ℤ) - a + 2 * a - 2 * b) ⟨(a, b, s), rfl⟩ :
            Cat k _ _) ≅
          candFE ((b : ℤ) - a) ((b : ℤ) - a + 2 * a - 2 * b) ⟨(a, b, s), rfl⟩)) ∧
      (∀ (x : Sl2Dot.canonicalBasis) (s : ℤ), Indecomposable (f x s).2.2) ∧
      ∀ (n m : ℤ) (P : Cat k n m),
        Indecomposable P → ∃! x : Sl2Dot.canonicalBasis, ∃ (s : ℤ) (R : _),
          f x s = ⟨n, m, R⟩ ∧ Nonempty (P ≅ R) :=
  exists_canonicalObj (fun _ _ h p => indecomposable_candEF_of_isDomain h p)
    (fun _ _ h p => indecomposable_candFE_of_isDomain h p)
    (fun _ _ h P hP => exists_iso_candEF h P hP) (fun _ _ h P hP => exists_iso_candFE h P hP)
    (fun _ _ h _ _ e => eq_of_iso_candEF h e.some) (fun _ _ h _ _ e => eq_of_iso_candFE h e.some)
    fun _ _ h p => nonempty_candEF_iso h p

end KacMoody.Sl2

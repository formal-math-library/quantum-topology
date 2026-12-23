import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.CharP.Lemmas

/-!
# Polynomials on the charts of a torsor under a vector group

Let rings `R i` over a field `k` of characteristic zero have common targets `S i j`, with
translations `c i j` there, as the functions on the members of a cover over which an affine torsor
has coordinates and on their intersections. A family of polynomials over the `R i` that goes into
itself under the translations is a constant of `k`, if the compatible elements of the `R i` are
constants and no non-zero combination of the translations is a coboundary: the partial
derivatives of such a family are again such families, of smaller degree.

This is the algebra in the proof that the universal vector extension of an abelian variety has
only constant functions (Brion, *Anti-affine algebraic groups*, Proposition 2.3).

## Main results

* `LanglandsSpectral.RankOne.exists_eq_C_algebraMap_of_translated`
-/

noncomputable section

universe u v w

open MvPolynomial

namespace LanglandsSpectral.RankOne

variable {σ : Type v} {R : Type u} [CommRing R]

/-- Partial derivatives commute with translations. -/
theorem pderiv_bind₁_translate (c : σ → R) (s : σ) (p : MvPolynomial σ R) :
    pderiv s (bind₁ (fun t => X t + C (c t)) p) =
      bind₁ (fun t => X t + C (c t)) (pderiv s p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p t hp =>
    simp only [map_mul, bind₁_X_right, Derivation.leibniz, smul_eq_mul, map_add, pderiv_C,
      add_zero, hp, pderiv_X, Pi.single_apply, apply_ite (bind₁ fun t => X t + C (c t)), map_one,
      map_zero]

/-- A partial derivative has smaller total degree. -/
theorem totalDegree_pderiv_le_of_le {n : ℕ} (s : σ) {p : MvPolynomial σ R}
    (hp : p.totalDegree ≤ n + 1) : (pderiv s p).totalDegree ≤ n := by
  refine Finset.sup_le fun m hm => ?_
  have hm' : m + Finsupp.single s 1 ∈ p.support := mem_support_iff.2 fun h =>
    mem_support_iff.1 hm (by rw [coeff_pderiv, h, zero_mul])
  have h := (le_totalDegree hm').trans hp
  simp only [Finsupp.sum_add_index' (h := fun _ b => b) (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index] at h
  omega

/-- Over a ring of characteristic zero without torsion a polynomial with no partial derivatives is
constant. -/
theorem eq_C_of_pderiv_eq_zero {k : Type w} [Field k] [CharZero k] [Algebra k R]
    {p : MvPolynomial σ R} (h : ∀ s, pderiv s p = 0) : p = C (coeff 0 p) := by
  classical
  ext m
  by_cases hm : m = 0
  · simp [hm]
  obtain ⟨s, hs⟩ : ∃ s, m s ≠ 0 := by
    by_contra hne
    exact hm (Finsupp.ext fun s => not_not.1 fun hs => hne ⟨s, hs⟩)
  rw [coeff_C, if_neg (Ne.symm hm)]
  have hle : Finsupp.single s 1 ≤ m := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hs)
  have h0 := congrArg (coeff (m - Finsupp.single s 1)) (h s)
  rw [coeff_pderiv, tsub_add_cancel_of_le hle, coeff_zero] at h0
  have hu : IsUnit (((m - Finsupp.single s 1 : σ →₀ ℕ) s : R) + 1) := by
    rw [← Nat.cast_succ, ← map_natCast (algebraMap k R)]
    exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))).map _
  exact hu.mul_left_eq_zero.1 h0

variable {k : Type w} [Field k] [CharZero k] {ι : Type*} [Finite ι] [Fintype σ]
  {R : ι → Type u} [∀ i, CommRing (R i)] [∀ i, Algebra k (R i)]
  {S : ι → ι → Type u} [∀ i j, CommRing (S i j)] [∀ i j, Algebra k (S i j)]
  (l : ∀ i j, R i →ₐ[k] S i j) (r : ∀ i j, R j →ₐ[k] S i j) (c : ∀ i j, σ → S i j)

/-- A family of polynomials on the charts of a torsor compatible with the translations is constant,
if the compatible functions are constant and no combination of the translations is a
coboundary. -/
theorem exists_eq_C_algebraMap_of_translated
    (hconst : ∀ x : ∀ i, R i, (∀ i j, r i j (x j) = l i j (x i)) →
      ∃ a : k, ∀ i, x i = algebraMap k (R i) a)
    (hlin : ∀ (t : σ → k) (x : ∀ i, R i), (∀ i j, r i j (x j) =
      l i j (x i) + ∑ s, algebraMap k (S i j) (t s) * c i j s) → t = 0)
    (P : ∀ i, MvPolynomial σ (R i))
    (hP : ∀ i j, map (r i j).toRingHom (P j) =
      bind₁ (fun s => X s + C (c i j s)) (map (l i j).toRingHom (P i))) :
    ∃ a : k, ∀ i, P i = C (algebraMap k (R i) a) := by
  obtain ⟨n, hn⟩ := Set.Finite.exists_le (Set.finite_range fun i => (P i).totalDegree)
  replace hn : ∀ i, (P i).totalDegree ≤ n := fun i => hn _ ⟨i, rfl⟩
  induction n generalizing P with
  | zero =>
    have hC : ∀ i, P i = C (coeff 0 (P i)) := fun i =>
      totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 (hn i))
    obtain ⟨a, ha⟩ := hconst (fun i => coeff 0 (P i)) fun i j => C_injective σ (S i j) <| by
      have h := hP i j
      rwa [hC i, hC j, map_C, map_C, bind₁_C_right] at h
    exact ⟨a, fun i => (hC i).trans (congrArg _ (ha i))⟩
  | succ n ih =>
    have hd : ∀ s, ∃ a : k, ∀ i, pderiv s (P i) = C (algebraMap k (R i) a) := fun s =>
      ih (fun i => pderiv s (P i))
        (fun i j => by rw [← pderiv_map, hP, pderiv_bind₁_translate, pderiv_map])
        (fun i => totalDegree_pderiv_le_of_le s (hn i))
    choose t ht using hd
    let L : ∀ i, MvPolynomial σ (R i) := fun i =>
      ∑ s, C (algebraMap k (R i) (t s)) * X s
    let x : ∀ i, R i := fun i => coeff 0 (P i - L i)
    have hx : ∀ i, P i = L i + C (x i) := fun i => by
      rw [← sub_eq_iff_eq_add']
      refine eq_C_of_pderiv_eq_zero (k := k) fun s => ?_
      classical
      simp [L, ht, pderiv_X, Pi.single_apply]
    have hc : ∀ i j, r i j (x j) = l i j (x i) + ∑ s, algebraMap k (S i j) (t s) * c i j s := by
      intro i j
      have h := congrArg (coeff (0 : σ →₀ ℕ)) (hP i j)
      rw [hx i, hx j] at h
      simp only [L, map_add, map_sum, map_mul, map_C, map_X, bind₁_C_right, bind₁_X_right,
        ← constantCoeff_eq] at h
      simpa [add_comm] using h
    obtain rfl := hlin t x hc
    obtain ⟨a, ha⟩ := hconst x fun i j => by simpa using hc i j
    exact ⟨a, fun i => by rw [hx, ← ha i]; simp [L]⟩

end LanglandsSpectral.RankOne

end

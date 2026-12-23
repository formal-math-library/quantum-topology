import Canon.Lemmas.GeometricCanonicalBasis.IntegralMorphism.EtaleSections
import Canon.Lemmas.StatementNotions.EtaleCohomology.StrictlyLocal.Acyclic
import Canon.Lemmas.StatementNotions.EtaleCohomology.TorsionComplex

/-!
# Roots of unity that are trivial on a closed subscheme

Let `J` be a flasque resolution of the functor of units and `S → S'` a surjective homomorphism of
rings for which étale covers split, such that `N` is invertible in `S`. Then the complexes `J[N](S)`
and `J[N](S')` are exact in positive degrees, and the `N`-th roots of unity of `S'` lift to `S`. So
the mapping cone of `J[N](S) → J[N](S')` has cohomology in its lowest degree only: the `N`-th roots
of unity of `S` that are `1` in `S'`.

## Main results

* `exists_pow_eq_one_map_eq`: if étale covers of a ring split, then roots of unity lift along
  surjective homomorphisms.
* `isEquivAt_torsionComplex`: the mapping cone is exact above its lowest degree.
-/

universe u v

open Polynomial CategoryTheory StatementNotions StatementNotions.EtaleCohomology

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- If étale covers of a ring split, then roots of unity lift along surjective homomorphisms. -/
theorem exists_pow_eq_one_map_eq {D D' : Type u} [CommRing D] [HasEtaleSections D] [CommRing D']
    {N : ℕ} (hN0 : N ≠ 0) (hN : IsUnit (N : D)) {f : D →+* D'} (hf : Function.Surjective f) {z : D'}
    (hz : z ^ N = 1) : ∃ y : D, y ^ N = 1 ∧ f y = z := by
  obtain ⟨x, rfl⟩ := hf z
  obtain ⟨M, hM⟩ := hN.exists_right_inv
  let g : D[X] := ∑ i ∈ Finset.range N, X ^ i * C x ^ (N - 1 - i)
  let P : StandardEtalePair D := ⟨X ^ N - 1, by simpa using monic_X_pow_sub_C (1 : D) hN0, g,
    C M * X * g, -g, 1, by
      have h₁ : (C (N : D) * C M : D[X]) = 1 := by rw [← C_mul, hM, C_1]
      rw [derivative_sub, derivative_one, sub_zero, derivative_X_pow]
      have h₃ : (X ^ (N - 1) * X : D[X]) = X ^ N := by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hN0)]
      rw [← h₃]
      linear_combination (X ^ (N - 1) * X * g) * h₁⟩
  obtain ⟨σ⟩ := exists_algHom_prod P.Ring (g := x ^ N - 1) fun p hp ↦ by
    have hxp : Ideal.Quotient.mk p.asIdeal x ^ N = 1 := by
      rw [← map_pow, ← map_one (Ideal.Quotient.mk p.asIdeal), Ideal.Quotient.eq]
      exact hp
    let φ : P.Ring →ₐ[D] D ⧸ p.asIdeal := P.lift (Ideal.Quotient.mk p.asIdeal x)
      ⟨by simp [P, hxp], by
        simp only [P, g, map_sum, map_mul, map_pow, aeval_X, aeval_C, Ideal.Quotient.algebraMap_eq,
          geom_sum₂_self]
        rw [← map_natCast (Ideal.Quotient.mk p.asIdeal)]
        exact (hN.map _).mul ((IsUnit.of_pow_eq_one hxp hN0).pow _)⟩
    refine ⟨⟨RingHom.ker φ, RingHom.ker_isPrime _⟩, PrimeSpectrum.ext (Ideal.ext fun r => ?_)⟩
    change φ (algebraMap D _ r) = 0 ↔ _
    rw [AlgHom.commutes]
    exact Ideal.Quotient.eq_zero_iff_mem
  have h₀ : f (σ (0, 1)) = 0 := by
    obtain ⟨c, hc⟩ := dvd_algHom_zero_one σ
    rw [hc, map_mul, map_sub, map_pow, hz, map_one, sub_self, zero_mul]
  have h₁ (b c) : f (σ (b, c)) = f (σ (b, 0)) := by
    rw [show (b, c) = (b, 0) + (0, c) * (0, 1) by simp, map_add, map_mul, map_add, map_mul, h₀,
      mul_zero, add_zero]
  let y : P.Ring × Localization.Away (x ^ N - 1) := (P.X, 1)
  have hy : y ^ N = 1 := Prod.ext (by simpa [P, sub_eq_zero] using P.hasMap_X.1) (one_pow N)
  refine ⟨σ y, by rw [← map_pow, hy, map_one], ?_⟩
  obtain ⟨v, hv⟩ := P.hasMap_X.2.exists_right_inv
  have hu : (∑ i ∈ Finset.range N, f (σ y) ^ i * f x ^ (N - 1 - i)) * f (σ (v, 0)) = 1 := by
    have h₂ : (∑ i ∈ Finset.range N, y ^ i * algebraMap D _ x ^ (N - 1 - i)) * (v, 0) = (1, 0) := by
      refine Prod.ext (Eq.trans ?_ hv) (mul_zero _)
      simp [P, g, y, Prod.fst_sum]
    have h₃ := congrArg (fun b ↦ f (σ b)) h₂
    simpa [-Prod.algebraMap_apply, ← h₁ 1 1, Prod.mk_one_one] using h₃
  rw [← sub_eq_zero, ← mul_one (f (σ y) - f x), ← hu, ← mul_assoc, mul_comm (f (σ y) - f x),
    geom_sum₂_mul, ← map_pow, ← map_pow, hy, map_one, map_one, hz, sub_self, zero_mul]

section

variable {R : Type u} [CommRing R] (J : UnitsResolution.{u, v} R) {N : ℕ} {S : CommAlgCat.{u} R}
  [HasEtaleSections S] (hN0 : N ≠ 0) (hN : IsUnit (N : S)) {n : ℤ}

include hN0 hN

/-- If étale covers of a ring split, then the complex `J[N]` is exact in positive degrees. -/
theorem isExactAt_torsionComplex (hn : 0 ≤ n) : (J.torsionComplex N).IsExactAt n S := by
  match n with
  | .ofNat n =>
    intro x hx
    obtain ⟨y, hNy, hy⟩ := J.isTorsionAcyclic_of_hasEtaleSections hN0 hN n x.1 x.2
      (congr_arg Subtype.val hx)
    exact ⟨⟨y, hNy⟩, Subtype.ext hy⟩
  | .negSucc n => exact absurd hn (by simp)

/-- The mapping cone of `J[N](S) → J[N](S')` for a surjective homomorphism `S → S'` is exact above
its lowest degree if étale covers split. -/
theorem isEquivAt_torsionComplex {S' : CommAlgCat.{u} R} [HasEtaleSections S'] {g : S ⟶ S'}
    (hg : Function.Surjective g) (hn : -1 ≤ n) : (J.torsionComplex N).IsEquivAt n g := by
  have hS' : IsUnit (N : S') := by simpa using hN.map g.hom
  match n with
  | .ofNat n =>
    exact (isExactAt_torsionComplex J hN0 hN (by simp; omega)).isEquivAt
      (isExactAt_torsionComplex J hN0 hS' (by simp)) g
  | .negSucc 0 =>
    intro (x : (J.torsionComplex N).obj 1 S) (y : (J.torsionComplex N).obj 0 S') hx hy
    obtain ⟨w, hw⟩ := isExactAt_torsionComplex J hN0 hN le_rfl x hx
    let z := (J.torsionComplex N).map 0 g w - y
    have hz : (J.torsionComplex N).d 0 _ z = 0 := by
      rw [map_sub, FunctorComplex.d_map, hw]
      exact sub_eq_zero.2 hy
    obtain ⟨v, hNv, hv, h⟩ := UnitsResolution.exists_map_eq_of_nsmul_eq_zero (f := g.hom) hN0
      (fun z hz ↦ exists_pow_eq_one_map_eq hN0 hN (f := g.hom.toRingHom) hg hz) z.2
      (congr_arg Subtype.val hz)
    let v' : (J.torsionComplex N).obj 0 S := ⟨v, hNv⟩
    have hv' : (J.torsionComplex N).d 0 _ v' = 0 := Subtype.ext hv
    have h' : (J.torsionComplex N).map 0 g v' = z := Subtype.ext h
    refine ⟨w - v', 0, ?_, ?_⟩
    · exact (map_sub ((J.torsionComplex N).d 0 S) w v').trans (by rw [hw, hv', sub_zero])
    · refine (sub_eq_self.2 (map_zero _)).trans ?_
      exact (map_sub ((J.torsionComplex N).map 0 g) w v').trans (by rw [h', sub_sub_cancel])
  | .negSucc (n + 1) => exact absurd hn (by simp; omega)

end

end ComparisonTheorems.GeometricCanonicalBasis

/-
The invertible generators of the Hecke algebra of type A in two normalisations.
-/
import Canon.Lemmas.SharedLemmasB.HeckeUnit
import Mathlib.RingTheory.AdjoinRoot

/-!
# The invertible generators of the Hecke algebra of type A

The standard generators of a Hecke algebra are units.  `CoxeterSystem.heckeUnit` is this unit for
the relation `h ^ 2 = (v⁻¹ - v) h + 1` over the Laurent polynomials in `v`, for every Coxeter
system.  `BMWAlgebraB.heckeUnit` is it for the relation `T ^ 2 = z T - 1` over any ring, for the
symmetric groups.  The two normalisations differ by a square root `c` of `-1`: the generators are
related by `T = c h` and the parameters by `z = c (v⁻¹ - v)`.

A ring with a unit `z` need not contain `c` and `v`, but it has an extension, free of rank four,
that does.  Over this extension the two Hecke algebras of the symmetric group are isomorphic, and
the isomorphism carries the units of one to `c` times the units of the other.

## Main results

* `Published.Links.HeckeUnit.exists_extension`: the extension with `c` and `v`.
* `Published.Links.HeckeUnit.exists_algEquiv`: the units correspond over a ring with `c` and `v`.
* `Published.Links.HeckeUnit.exists_baseChange_algEquiv`: they correspond for every ring and every
  parameter after the extension.
-/

open LaurentPolynomial (T)
open scoped LaurentPolynomial TensorProduct

namespace Published.Links.HeckeUnit

universe u

open Polynomial in
/-- Every quadratic equation `x ^ 2 + a x + b = 0` over a ring has a solution in an extension that
is free of rank two. -/
theorem exists_quadratic {R : Type u} [CommRing R] (a b : R) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S) (x : S),
      Nonempty (Module.Basis (Fin 2) R S) ∧
        x ^ 2 + algebraMap R S a * x + algebraMap R S b = 0 := by
  refine ⟨AdjoinRoot (X ^ 2 + C a * X + C b), inferInstance, inferInstance, .root _, ?_, ?_⟩
  · nontriviality R
    have hf : (X ^ 2 + C a * X + C b).Monic := by monicity!
    have hd : (X ^ 2 + C a * X + C b).natDegree = 2 := by compute_degree!
    exact ⟨(AdjoinRoot.powerBasis' hf).basis.reindex (finCongr (by simp [hd]))⟩
  · have h := AdjoinRoot.eval₂_root (X ^ 2 + C a * X + C b)
    rwa [eval₂_add, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, eval₂_C] at h

/-- Every ring `R` with an element `z` has an extension, free of rank four, that contains a square
root `c` of `-1` and a unit `v` with `z = c (v⁻¹ - v)`. -/
theorem exists_extension {R : Type u} [CommRing R] (z : R) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S) (_ : Algebra ℤ[T;T⁻¹] S) (c : S),
      Nonempty (Module.Basis (Fin 2 × Fin 2) R S) ∧ c * c = -1 ∧
        algebraMap R S z = c * algebraMap ℤ[T;T⁻¹] S (T (-1) - T 1) := by
  obtain ⟨S₁, _, _, c, ⟨b₁⟩, hc⟩ := exists_quadratic (0 : R) 1
  obtain ⟨S₂, _, _, v, ⟨b₂⟩, hv⟩ := exists_quadratic (-(c * algebraMap R S₁ z)) (-1)
  let _ : Algebra R S₂ := ((algebraMap S₁ S₂).comp (algebraMap R S₁)).toAlgebra
  have : IsScalarTower R S₁ S₂ := .of_algebraMap_eq' rfl
  have hc' : c * c = -1 := by
    simp only [map_zero, map_one] at hc
    linear_combination hc
  have hv' : v * (v - algebraMap S₁ S₂ (c * algebraMap R S₁ z)) = 1 := by
    simp only [map_neg, map_one] at hv
    linear_combination hv
  let u : S₂ˣ := ⟨v, _, hv', (mul_comm _ _).trans hv'⟩
  let _ : Algebra ℤ[T;T⁻¹] S₂ := (LaurentPolynomial.eval₂ (Int.castRingHom S₂) u).toAlgebra
  have hT (n : ℤ) : algebraMap ℤ[T;T⁻¹] S₂ (T n) = (u ^ n).val := LaurentPolynomial.eval₂_T _ _ n
  refine ⟨S₂, inferInstance, inferInstance, inferInstance, algebraMap S₁ S₂ c, ⟨b₁.smulTower b₂⟩,
    by rw [← map_mul, hc', map_neg, map_one], ?_⟩
  have h := congrArg (algebraMap S₁ S₂) hc'
  rw [map_sub, hT, hT, zpow_neg_one, zpow_one, IsScalarTower.algebraMap_apply R S₁ S₂]
  simp only [u, Units.inv_mk, map_mul, map_neg, map_one] at h ⊢
  linear_combination algebraMap S₁ S₂ (algebraMap R S₁ z) * h

/-- The left inverse of `c ⊗ h`, where `c ^ 2 = -1` and `h` is a unit, is `-c ⊗ h⁻¹`. -/
theorem eq_tmul_inv {L S H : Type*} [CommSemiring L] [CommRing S] [Algebra L S] [Semiring H]
    [Algebra L H] {c : S} (hc : c * c = -1) {h : Hˣ} {x y : S ⊗[L] H} (hx : x = c ⊗ₜ h.1) (hy : y * x = 1) :
    y = (-c) ⊗ₜ h⁻¹.1 := by
  refine left_inv_eq_right_inv hy ?_
  rw [hx, Algebra.TensorProduct.tmul_mul_tmul, Units.mul_inv, mul_neg, hc, neg_neg]
  rfl

/-- Over a ring with a square root `c` of `-1` and a unit `v` such that `z = c (v⁻¹ - v)`, an
isomorphism of the two Hecke algebras of the symmetric group carries the units
`BMWAlgebraB.heckeUnit` to `c` times the units `CoxeterSystem.heckeUnit`, and their inverses to
`c⁻¹ = -c` times the inverses. -/
theorem exists_algEquiv {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R] (m : ℕ) {c : R}
    (hc : c * c = -1) (z : Rˣ) (hz : (z : R) = c * algebraMap ℤ[T;T⁻¹] R (T (-1) - T 1)) :
    let cs := Equiv.Perm.coxeterSystem m
    ∃ e : HeckeAlgebraB R (z : R) (-1) (m + 1) ≃ₐ[R] R ⊗[ℤ[T;T⁻¹]] cs.heckeAlgebra,
      ∀ i : Fin m,
        e (BMWAlgebraB.heckeUnit (n := m + 1) z i).1 = c ⊗ₜ (cs.heckeUnit i).1 ∧
        e (BMWAlgebraB.heckeUnit (n := m + 1) z i)⁻¹.1 = (-c) ⊗ₜ (cs.heckeUnit i)⁻¹.1 := by
  obtain ⟨e, he⟩ := SharedLemmasB.exists_algEquiv_heckeUnit m hc z hz
  exact ⟨e, fun i => ⟨he i, eq_tmul_inv hc (he i) (by rw [← map_mul, Units.inv_mul, map_one])⟩⟩

/-- **`BMWAlgebraB.heckeUnit` agrees with `CoxeterSystem.heckeUnit`** for the symmetric groups, up
to the square root `c` of `-1` by which the two normalisations differ.  For every ring `R` with a
unit `z` there is an extension `S`, free of rank four, over which the two Hecke algebras are
isomorphic, by an isomorphism that carries the units of the one to `c` times the units of the
other, and their inverses to `c⁻¹ = -c` times the inverses. -/
theorem exists_baseChange_algEquiv {R : Type u} [CommRing R] (z : Rˣ) (m : ℕ) :
    let cs := Equiv.Perm.coxeterSystem m
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S) (_ : Algebra ℤ[T;T⁻¹] S) (c : S),
      Nonempty (Module.Basis (Fin 2 × Fin 2) R S) ∧ c * c = -1 ∧
        algebraMap R S z = c * algebraMap ℤ[T;T⁻¹] S (T (-1) - T 1) ∧
        ∃ e : S ⊗[R] HeckeAlgebraB R (z : R) (-1) (m + 1) ≃ₐ[S] S ⊗[ℤ[T;T⁻¹]] cs.heckeAlgebra,
          ∀ i : Fin m,
            e (1 ⊗ₜ (BMWAlgebraB.heckeUnit (n := m + 1) z i).1) = c ⊗ₜ (cs.heckeUnit i).1 ∧
            e (1 ⊗ₜ (BMWAlgebraB.heckeUnit (n := m + 1) z i)⁻¹.1) =
              (-c) ⊗ₜ (cs.heckeUnit i)⁻¹.1 := by
  obtain ⟨S, _, _, _, c, b, hc, hz⟩ := exists_extension (z : R)
  refine ⟨S, inferInstance, inferInstance, inferInstance, c, b, hc, hz, ?_⟩
  obtain ⟨z', hz'⟩ : ∃ z' : Sˣ, z' = algebraMap R S z := ⟨z.map (algebraMap R S : R →* S), rfl⟩
  obtain ⟨e, he⟩ := exists_algEquiv m hc z' (hz'.trans hz)
  obtain ⟨e', he'⟩ : ∃ e' : S ⊗[R] HeckeAlgebraB R (z : R) (-1) (m + 1) ≃ₐ[S]
      HeckeAlgebraB S (z' : S) (-1) (m + 1), ∀ i : Fin m,
        e' (1 ⊗ₜ HeckeAlgebraB.T (n := m + 1) _ _ i) = HeckeAlgebraB.T (n := m + 1) _ _ i := by
    rw [hz', show (-1 : S) = algebraMap R S (-1) by rw [map_neg, map_one]]
    refine ⟨HeckeAlgebraB.baseChangeEquiv (K := S) (z : R) (-1) (m + 1), fun i => ?_⟩
    exact (HeckeAlgebraB.ofBaseChange_tmul _ _ _ _ _).trans
      ((one_smul _ _).trans (HeckeAlgebraB.mapRingHom_T _ _ _ (m + 1) i))
  have h (i : Fin m) : e (e' (1 ⊗ₜ (BMWAlgebraB.heckeUnit (n := m + 1) z i).1)) =
      c ⊗ₜ ((Equiv.Perm.coxeterSystem m).heckeUnit i).1 :=
    (congrArg e (he' i)).trans (he i).1
  refine ⟨e'.trans e, fun i => ⟨h i, eq_tmul_inv hc (h i) ?_⟩⟩
  rw [AlgEquiv.trans_apply, ← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
    Units.inv_mul, mul_one, ← Algebra.TensorProduct.one_def, map_one, map_one]

end Published.Links.HeckeUnit

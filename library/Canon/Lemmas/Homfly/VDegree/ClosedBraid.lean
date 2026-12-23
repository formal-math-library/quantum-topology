/-
The HOMFLY polynomial of a closed braid by powers of `v`.
-/
import Canon.Braid.Closure
import Canon.Braid.ExponentSum
import Canon.Homfly.Polynomial
import Canon.Lemmas.Hecke.TracePolynomial
import Canon.Lemmas.Homfly.ClosureTrace
import Canon.Lemmas.Homfly.LinkInvariant
import Canon.Lemmas.Homfly.VDegree.Swap
import Canon.Lemmas.LinkPoly.HomflyExistence
import Canon.Lemmas.LinkPoly.SkeinModels
import Canon.Lemmas.Braid.ClosureBridge
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# The HOMFLY polynomial of a closed braid by powers of `v`

For a braid on `N + 1` strands with exponent sum `e` the trace of its image in the Hecke algebra
is a polynomial `Σ c_k τ ^ k` of degree at most `N`, and the HOMFLY polynomial of its closure is
`v ^ (e - N) Σ c_k z ^ (k - N) (1 - v ^ 2) ^ (N - k)`.

## Main definitions

* `Homfly.vExpansion`: the polynomial `Σ c_k z ^ (k - N) (1 - X ^ 2) ^ (N - k)`.

## Main results

* `Homfly.exists_swapVar_polynomial_eq`: the expansion of the polynomial of a closed braid.
-/

noncomputable section

namespace HeckeAlgebraB

variable {P K : Type} [CommRing P] [CommRing K] (φ : P →+* K) (a b : P) [Invertible b]

/-- The induced map carries the image of a braid to the image of the braid. -/
theorem mapRingHom_braidHom [Invertible (φ b)] (n : ℕ) (β : Braid.BraidGroup n) :
    mapRingHom φ a b n (braidHom a b n β) = braidHom (φ a) (φ b) n β := by
  have h : (Units.map (mapRingHom φ a b n).toMonoidHom).comp (braidUnitHom a b n) =
      braidUnitHom (φ a) (φ b) n :=
    Braid.BraidGroup.hom_ext fun i => Units.ext (by
      have e1 : ((braidUnitHom a b n (Braid.BraidGroup.σ i) : (HeckeAlgebraB P a b n)ˣ) :
          HeckeAlgebraB P a b n) = T a b i := braidHom_σ a b i
      have e2 : ((braidUnitHom (φ a) (φ b) n (Braid.BraidGroup.σ i) :
          (HeckeAlgebraB K (φ a) (φ b) n)ˣ) : HeckeAlgebraB K (φ a) (φ b) n) = T (φ a) (φ b) i :=
        braidHom_σ (φ a) (φ b) i
      rw [MonoidHom.comp_apply, Units.coe_map, e2]
      exact (congrArg (mapRingHom φ a b n) e1).trans (mapRingHom_T φ a b n i))
  exact congrArg Units.val (DFunLike.congr_fun h β)

/-- The trace of a braid, after a change of rings, is a value of a trace polynomial. -/
theorem Induced.exists_tracePolynomial_braid (m : ℕ) (β : Braid.BraidGroup (m + 1)) :
    ∃ p : Polynomial P, p.natDegree ≤ m ∧ ∀ (K : Type) [CommRing K] (φ : P →+* K) (a' b' τ : K)
      [Invertible b'], φ a = a' → φ b = b' →
        Induced.trGen τ m (braidHom a' b' (m + 1) β) = p.eval₂ φ τ := by
  obtain ⟨p, hp, hev⟩ := Induced.exists_tracePolynomial a b m (braidHom a b (m + 1) β)
  refine ⟨p, hp, fun K _ φ a' b' τ _ ha hb => ?_⟩
  subst ha hb
  rw [← hev K φ τ, mapRingHom_braidHom]

end HeckeAlgebraB

namespace Homfly

open LaurentPolynomial
open scoped Manifold

/-- The polynomial `Σ_{k ≤ N} c_k z ^ (k - N) (1 - X ^ 2) ^ (N - k)` of a trace polynomial
`Σ c_k τ ^ k`, with `z` the variable of the coefficients. -/
def vExpansion (N : ℕ) (p : Polynomial ℤ[T;T⁻¹]) : Polynomial ℤ[T;T⁻¹] :=
  ∑ k ∈ Finset.range (N + 1),
    Polynomial.C (p.coeff k * T ((k : ℤ) - N)) * (1 - Polynomial.X ^ 2) ^ (N - k)

/-- The value of the expansion at `v` is the value of the trace polynomial at `z / (1 - v ^ 2)`
times `((1 - v ^ 2) / z) ^ N`. -/
theorem eval₂_vExpansion {K : Type*} [Field K] (ι : ℤ[T;T⁻¹] →+* K) {v : K} (hv : 1 - v ^ 2 ≠ 0)
    {N : ℕ} {p : Polynomial ℤ[T;T⁻¹]} (hp : p.natDegree ≤ N) :
    (vExpansion N p).eval₂ ι v =
      ((1 - v ^ 2) / ι (T 1)) ^ N * p.eval₂ ι (ι (T 1) / (1 - v ^ 2)) := by
  have hz : ι (T 1) ≠ 0 := ((isUnit_T 1).map ι).ne_zero
  rw [vExpansion, Polynomial.eval₂_finsetSum, Polynomial.eval₂_eq_sum_range' _
    (Nat.lt_succ_of_le hp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ N := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk'
  have hT : ι (T (((k : ℤ)) - ((k + j : ℕ) : ℤ))) * ι (T 1) ^ j = 1 := by
    rw [← map_pow, ← map_mul, T_pow, ← T_add]
    simp
  have hT' : ι (T (((k : ℤ)) - ((k + j : ℕ) : ℤ))) = (ι (T 1) ^ j)⁻¹ :=
    eq_inv_of_mul_eq_one_left hT
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
    Polynomial.eval₂_one, Polynomial.eval₂_X, map_mul, hT', Nat.add_sub_cancel_left, div_pow,
    pow_add]
  field_simp

/-- **The HOMFLY polynomial of a closed braid.**  With the two variables exchanged it is
`v ^ (e - N)` times the expansion of the trace polynomial of the braid. -/
theorem exists_swapVar_polynomial_eq {N : ℕ} {β : Braid.BraidGroup (N + 1)} {m : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (m + 1)}
    (hL : Braid.IsClosure β L) :
    ∃ p : Polynomial ℤ[T;T⁻¹], p.natDegree ≤ N ∧
      swapVar (polynomial L.toSphere) =
        T (Multiplicative.toAdd (Braid.BraidGroup.exponentSum (N + 1) β) - N) *
          Polynomial.toLaurent (vExpansion N p) ∧
      ∀ (K : Type) [CommRing K] (φ : ℤ[T;T⁻¹] →+* K) (a' b' τ : K) [Invertible b'],
        φ (T 1) = a' → φ 1 = b' →
          HeckeAlgebraB.Induced.trGen τ N (HeckeAlgebraB.braidHom a' b' (N + 1) β) =
            p.eval₂ φ τ := by
  let _ : Invertible (1 : ℤ[T;T⁻¹]) := invertibleOne
  obtain ⟨p, hp, hev⟩ :=
    HeckeAlgebraB.Induced.exists_tracePolynomial_braid (T 1 : ℤ[T;T⁻¹]) 1 N β
  refine ⟨p, hp, ?_, hev⟩
  obtain ⟨w, hw, hd⟩ := hL.exists_isDiagramOfSphere
  have hzu : IsUnit (T 1 : ℤ[T;T⁻¹][T;T⁻¹]) := isUnit_T 1
  obtain ⟨F, hF⟩ := LinkPoly.exists_isHomflyPT (laurentV⁻¹) (T 1 : ℤ[T;T⁻¹][T;T⁻¹])
    ((C (T (-1)) - C (T 1)) * T (-1)) (by
      rw [mul_left_comm, ← T_add, inv_inv]
      simp [laurentV])
  obtain ⟨P', hP', hPF⟩ :=
    exists_isHomflyPolynomial_of_isHomflyPT hzu.isRegular.left hF
  have hP : P' = fun n K => polynomial (n := n) K :=
    hP'.ext (Classical.choose_spec exists_isHomflyPolynomial_laurent)
  have hx : polynomial L.toSphere =
      F ⟨Braid.closureDiagram w, Braid.closureOrientation w⟩ := by
    rw [← hPF m L.toSphere ⟨_, Braid.closureOrientation w⟩ hd, hP]
  set K := FractionRing (ℤ[T;T⁻¹][T;T⁻¹])
  let g : ℤ[T;T⁻¹][T;T⁻¹] →+* K := algebraMap (ℤ[T;T⁻¹][T;T⁻¹]) K
  have hg : Function.Injective g := IsFractionRing.injective (ℤ[T;T⁻¹][T;T⁻¹]) K
  let vK : Kˣ := Units.map g.toMonoidHom laurentV
  let ψ : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹][T;T⁻¹] :=
    eval₂ ((C : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹][T;T⁻¹]).comp C) (isUnit_T 1).unit
  have hψT : ψ (T 1) = T 1 := by simp [ψ]
  have hv : 1 - (vK : K) ^ 2 ≠ 0 := by
    have h1 : (1 : ℤ[T;T⁻¹][T;T⁻¹]) -
        ((laurentV : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) ^ 2 ≠ 0 := fun h => by
      have := congrArg (fun f : ℤ[T;T⁻¹][T;T⁻¹] => (f.coeff 0).coeff 0) h
      simp [laurentV, ← map_pow, T_pow, ← T_zero, LaurentPolynomial.T_apply,
        AddMonoidAlgebra.coeff_sub] at this
    intro h
    exact h1 (hg (by simpa [vK] using h))
  have hz0 : g (T 1) ≠ 0 := (hzu.map g).ne_zero
  have hFK : LinkPoly.IsHomflyPT vK⁻¹ (g (T 1)) fun X => g (F X) := by
    have h := hF.map g
    rwa [map_inv] at h
  let _ : Invertible (1 : K) := invertibleOne
  have htr : HeckeAlgebraB.IsOcneanuTrace (g (T 1)) 1 (g (T 1) / (1 - (vK : K) ^ 2))
      (HeckeAlgebraB.Induced.family (g (T 1) / (1 - (vK : K) ^ 2))) :=
    ⟨HeckeAlgebraB.Induced.family_one _, HeckeAlgebraB.Induced.family_incl _,
      HeckeAlgebraB.Induced.family_comm _, HeckeAlgebraB.Induced.family_mid _⟩
  have hval := hFK.apply_closureDiagram_pow hz0 (div_mul_cancel₀ _ hv) htr
    (n := N + 1) N.succ_pos w
  rw [hw] at hval
  change g (F _) = _ at hval
  rw [← hx] at hval
  change g (polynomial L.toSphere) = _ * HeckeAlgebraB.Induced.trGen _ N _ at hval
  rw [hev K (g.comp ψ) (g (T 1)) 1 _ (by rw [RingHom.comp_apply, hψT]) (map_one _),
    Nat.add_sub_cancel] at hval
  generalize Multiplicative.toAdd (Braid.BraidGroup.exponentSum (N + 1) β) = e at hval ⊢
  have key : polynomial L.toSphere =
      swapVar (T (e - N) * Polynomial.toLaurent (vExpansion N p)) := by
    refine hg ?_
    have hvT : ∀ n : ℤ, g (C (T n)) = (vK : K) ^ n := fun n => by
      rw [← innerUnit_zpow, ← Units.val_zpow_eq_zpow_val]
      have : vK = Units.map g.toMonoidHom innerUnit :=
        Units.ext (by simp [vK, laurentV, innerUnit])
      rw [this, ← map_zpow]
      rfl
    have hsw : g (swapVar (Polynomial.toLaurent (vExpansion N p))) =
        (vExpansion N p).eval₂ (g.comp ψ) (vK : K) := by
      rw [swapVar, eval₂_toLaurent, Polynomial.hom_eval₂]
      congr 1
    rw [map_mul, map_mul, swapVar_T, hvT, hsw, eval₂_vExpansion (g.comp ψ) hv hp,
      RingHom.comp_apply, hψT, hval, zpow_sub₀ vK.ne_zero, zpow_natCast,
      show ((vK : K)⁻¹ - vK) / g (T 1) = (1 - (vK : K) ^ 2) / g (T 1) / vK by
        rw [inv_eq_one_div, div_sub' vK.ne_zero]
        ring, div_pow _ (vK : K)]
    ring
  have hinv : ∀ f : ℤ[T;T⁻¹][T;T⁻¹], swapVar (swapVar f) = f := fun f =>
    LaurentPolynomial.ext fun j => LaurentPolynomial.ext fun k => by
      rw [coeff_coeff_swapVar, coeff_coeff_swapVar]
  rw [key, hinv]

end Homfly

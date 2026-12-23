/-
The potentials of the stable invariants of the curve of a torus knot.
-/
import Canon.Lemmas.Homfly.TorusKnot.LocalCoordinate
import Canon.Lemmas.Homfly.TorusKnot.Recursion
import Canon.Lemmas.TopologicalRecursion.Potential

/-!
# The potentials of the invariants

A stable invariant is a finite sum of products of functions of one point, so its potential in a
local coordinate has the product series, and the recursion identifies the monomials with exponents
divisible by `P` with the coefficients of the expansion data.

## Main results

* `Homfly.TorusKnot.exists_products_of_mem_monomialSpan`: monomials as sums of products.
* `Homfly.TorusKnot.RecursionSetting.exists_hasSum_potential`: the series of the potential and
  of its sum over the roots of unity.
-/

noncomputable section

namespace Homfly.TorusKnot

open Filter TopologicalRecursion
open scoped Topology

/-- At points and at the test functions of exponents a combination of monomials is a sum of
products of functions of one variable. -/
theorem exists_products_of_mem_monomialSpan {R : Finset ℂ} (hR0 : (0 : ℂ) ∉ R) {ρ : ℂ → ℂ}
    (hρ : AnalyticAt ℂ ρ 0) {n : ℕ} {u : (Fin (n + 1) → ℂ → ℂ) → ℂ}
    (hu : u ∈ monomialSpan R Finset.univ) :
    ∃ (N : ℕ) (v : Fin N → Fin (n + 1) → ℂ → ℂ), (∀ j i, AnalyticAt ℂ (v j i) 0) ∧
      (∀ x : Fin (n + 1) → ℂ, (∀ i, x i ∉ R) → u (pointTest ∘ x) = ∑ j, ∏ i, v j i (x i)) ∧
      ∀ m : Fin (n + 1) → ℕ,
        u (fun i => coordTest ρ (m i)) = ∑ j, ∏ i, coordCoeff ρ (v j i) (m i) := by
  obtain ⟨N, a, t, rfl⟩ := Submodule.mem_span_set'.1 hu
  choose q hq hqe using fun j => (t j).2
  have hb : ∀ j i, (q j i).1 ≠ 0 := fun j i =>
    ne_of_mem_of_not_mem (hq j i (Finset.mem_univ i)) hR0
  have hprod : ∀ j, ∏ i : Fin (n + 1), (if i = 0 then a j else 1) = a j := fun j => by
    simp
  have hpole : ∀ j i, AnalyticAt ℂ (fun s => ((s - (q j i).1) ^ ((q j i).2 + 1))⁻¹) 0 :=
    fun j i => ((analyticAt_id.sub analyticAt_const).fun_pow _).fun_inv
      (pow_ne_zero _ (by simpa using hb j i))
  refine ⟨N, fun j i s => (if i = 0 then a j else 1) * ((s - (q j i).1) ^ ((q j i).2 + 1))⁻¹,
    fun j i => analyticAt_const.fun_mul (hpole j i), fun x hx => ?_, fun m => ?_⟩
  · rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, hqe j, Finset.prod_mul_distrib, hprod]
    refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
    exact taylorCoeff_pointTest (ne_of_mem_of_not_mem (hq j i (Finset.mem_univ i)) (hx i)).symm _
  · rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, hqe j]
    simp only [coordCoeff_const_mul hρ (hpole j _)]
    rw [Finset.prod_mul_distrib, hprod]
    exact congrArg _ (Finset.prod_congr rfl fun i _ => taylorCoeff_coordTest hρ _ (hb j i) _)

namespace RecursionSetting

variable {P Q : ℕ} {l : ℂˣ} {cy dd : ℤ} {R : Finset ℂ} {σ : ℂ → ℂ → ℂ}
  {c ins : ℕ → ℤ → List ℕ+ → ℂ} (S : RecursionSetting P Q l cy dd R σ c ins)
include S

/-- **The potential of a stable invariant.**  In a coordinate `ξ` with `ξ^P = X` the monomials
with exponents divisible by `P`, and the sum over the roots of unity, are given by the expansion
data. -/
theorem exists_hasSum_potential {ω : ℕ → (h : ℕ) → (Fin h → ℂ) → ℂ}
    (hω : IsGenusZeroInvariants (spectralDx P Q l) (spectralDy cy dd l) R σ ω) {T : ℂ → ℂ}
    (hT : IsLocalCoordinate P Q l T) {g n : ℕ} (hs : 2 ≤ 2 * g + n)
    {A : (Fin (n + 1) → ℕ+) → ℂ}
    (hA : ∀ (w₀ : ℕ+) (w : Fin n → ℕ+), A (Fin.cons w₀ w) =
      (∏ i, (l : ℂ) ^ (Q * ((Fin.cons w₀ w : Fin (n + 1) → ℕ+) i : ℕ)) /
          (((Fin.cons w₀ w : Fin (n + 1) → ℕ+) i : ℕ) : ℂ)) *
        (l : ℂ) ^ (-((P : ℤ) * (w₀ : ℕ) + ∑ i, (P : ℤ) * (w i : ℕ))) *
        c g ((P : ℤ) * (w₀ : ℕ)) (List.ofFn fun i => P.toPNat S.pos_left * w i)) :
    (∃ cf : (Fin (n + 1) → ℕ) → ℂ,
      (∀ᶠ ξ in 𝓝 (0 : Fin (n + 1) → ℂ),
        HasSum (fun e => cf e * ∏ i, ξ i ^ e i) (potential (ω g (n + 1)) fun i => T (ξ i))) ∧
      ∀ w : Fin (n + 1) → ℕ+,
        (P : ℂ) ^ (n + 1) * cf (fun i => P * w i) = (-1 : ℂ) ^ (n + 1) * A w) ∧
    ∀ᶠ ξ in 𝓝 (0 : Fin (n + 1) → ℂ),
      HasSum (fun w => (-1 : ℂ) ^ (n + 1) * A w * ∏ i, ξ i ^ (P * (w i : ℕ)))
        (∑ ζ ∈ Fintype.piFinset fun _ : Fin (n + 1) => Polynomial.nthRootsFinset P (1 : ℂ),
          potential (ω g (n + 1)) fun i => T (ζ i * ξ i)) := by
  set f := (Q : ℂ) / P with hf
  set lam := (l : ℂ) ^ 2 with hlam
  set ρ := zetaCoord f lam with hρ
  have hP := S.pos_left
  obtain ⟨κ, hκ, hκP, hκT⟩ := hT.exists_scale hP
  rw [Int.cast_natCast] at hκT
  obtain ⟨-, hTa, hT0, hT1, -⟩ := hT
  obtain ⟨u, hu, he⟩ :=
    exists_testInvariant_eq_monomial S.curve.analyticAt_dx S.curve.analyticAt_dy S.deck
      (g := g) (n := n) hs
  obtain ⟨N, v, hv, hvp, hvc⟩ :=
    exists_products_of_mem_monomialSpan S.curve.zero_notMem (analyticAt_zetaCoord f lam) hu
  have hF : ∀ᶠ x in 𝓝 (0 : Fin (n + 1) → ℂ), ω g (n + 1) x = ∑ j, ∏ i, v j i (x i) := by
    have h0 : ∀ᶠ x in 𝓝 (0 : Fin (n + 1) → ℂ), ∀ i, x i ∉ R :=
      eventually_all.2 fun i => ((continuous_apply i).tendsto (0 : Fin (n + 1) → ℂ)).eventually
        (R.finite_toSet.isClosed.isOpen_compl.mem_nhds S.curve.zero_notMem)
    filter_upwards [h0] with x hx
    rw [hω.apply_eq_testInvariant S.curve.analyticAt_dx S.curve.analyticAt_dy S.deck hs hx,
      he _ (isAdmissible_pointTest hx), hvp x hx]
  set cf : (Fin (n + 1) → ℕ) → ℂ := fun e => ∑ j, ∏ i,
    PowerSeries.coeff (e i) (taylorSeries fun z => segmentIntegral (v j i) (T z)) with hcf
  have hstep : ∀ (j : Fin N) (i : Fin (n + 1)) (e : ℕ), 0 < e → (e : ℂ) *
      PowerSeries.coeff e (taylorSeries fun z => segmentIntegral (v j i) (T z)) =
        κ ^ e * coordCoeff ρ (v j i) e := by
    intro j i e he0
    obtain ⟨m, rfl⟩ : ∃ m, e = m + 1 := ⟨e - 1, by omega⟩
    rw [coeff_taylorSeries_segmentIntegral_comp (hv j i) hTa hT0,
      coeff_taylorSeries_comp_of_scale (hv j i) hTa hT0 hT1 hκ hκT]
  have hkey : ∀ w : Fin (n + 1) → ℕ+,
      (P : ℂ) ^ (n + 1) * cf (fun i => P * w i) = (-1 : ℂ) ^ (n + 1) * A w := by
    intro w
    obtain ⟨w₀, w', rfl⟩ : ∃ w₀ w', w = Fin.cons w₀ w' :=
      ⟨w 0, Fin.tail w, (Fin.cons_self_tail w).symm⟩
    set W : Fin (n + 1) → ℕ+ := Fin.cons w₀ w' with hW
    have hcoord : coordTests f lam (Fin.cons (P.toPNat hP * w₀) fun i => P.toPNat hP * w' i) =
        fun i => coordTest ρ (P * (W i : ℕ)) := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i <;> rfl
    have hval : (∑ j, ∏ i, coordCoeff ρ (v j i) (P * (W i : ℕ))) =
        (-1 : ℂ) ^ (n + 1) * c g ((P : ℤ) * (w₀ : ℕ)) (List.ofFn fun i => P.toPNat hP * w' i) := by
      rw [← hvc, ← hcoord, ← he _ (isAdmissible_coordTests S.curve.zero_notMem f lam _),
        S.curve.testInvariant_coordTests_eq hs, PNat.mul_coe, Nat.cast_mul]
      rfl
    have hprod : (∏ i, ((P * (W i : ℕ) : ℕ) : ℂ)) * cf (fun i => P * W i) =
        (∏ i, κ ^ (P * (W i : ℕ))) * ∑ j, ∏ i, coordCoeff ρ (v j i) (P * (W i : ℕ)) := by
      simp only [hcf, Finset.mul_sum, ← Finset.prod_mul_distrib]
      exact Finset.sum_congr rfl fun j _ => Finset.prod_congr rfl fun i _ =>
        hstep j i _ (Nat.mul_pos hP (W i).pos)
    have hscale : (∏ i, (l : ℂ) ^ (Q * (W i : ℕ))) *
        (l : ℂ) ^ (-((P : ℤ) * (w₀ : ℕ) + ∑ i, (P : ℤ) * (w' i : ℕ))) =
          ∏ i, κ ^ (P * (W i : ℕ)) := by
      have hsum : (P : ℤ) * (w₀ : ℕ) + ∑ i, (P : ℤ) * (w' i : ℕ) =
          ((∑ i, P * (W i : ℕ) : ℕ) : ℤ) := by
        rw [hW, Fin.sum_univ_succ]
        simp
      rw [hsum, zpow_neg, zpow_natCast, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_inv_distrib,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [pow_mul κ, hκP, zpow_sub₀ l.ne_zero, zpow_natCast, zpow_natCast, div_pow, ← pow_mul,
        ← pow_mul, div_eq_mul_inv]
    have hne : (∏ i, ((W i : ℕ) : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (W i).pos.ne'
    have hA' : A W * ∏ i, ((W i : ℕ) : ℂ) = (∏ i, κ ^ (P * (W i : ℕ))) *
        c g ((P : ℤ) * (w₀ : ℕ)) (List.ofFn fun i => P.toPNat hP * w' i) := by
      rw [hA, ← hscale, Finset.prod_div_distrib, ← hW]
      field_simp
    rw [hval] at hprod
    simp only [Nat.cast_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at hprod
    refine mul_right_cancel₀ hne ?_
    linear_combination hprod - (-1 : ℂ) ^ (n + 1) * hA'
  refine ⟨⟨cf, hasSum_potential_comp Finset.univ (fun j _ i => hv j i) hF hTa hT0, hkey⟩, ?_⟩
  filter_upwards [hasSum_sum_nthRoots_potential_comp Finset.univ (fun j _ i => hv j i) hF hTa hT0
    hP] with ξ hξ
  exact hξ.congr_fun fun w => by rw [← hkey w]

end RecursionSetting

end Homfly.TorusKnot

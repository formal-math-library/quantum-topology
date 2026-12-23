import Canon.Cluster.TriangulationQuiver
import Canon.Cluster.XMutationRun
import Canon.Lemmas.Cluster.EnsembleMutation
import Canon.Lemmas.Cluster.XMutationModel
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.ChartChange
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.ProdZPow

/-!
# Monomial coordinates under mutations that happen at once

Let `ε` be a skew matrix and let the coordinates of a point be the monomials `∏ j, a j ^ ε i j` of
non-zero elements `a`.  Mutations at pairwise unconnected vertices `k` keep this shape when each
`a k` is replaced by the `a' k` of the exchange relation, as long as the run is regular.

## Main statements

* `GarsideBaxter.DonaldsonThomas.monomialPoint`: the monomials of the rows of a matrix.
* `GarsideBaxter.DonaldsonThomas.monomialPoint_amalgamate`: those of an amalgamation.
* `GarsideBaxter.DonaldsonThomas.xMutationRun_monomialPoint`: mutations at pairwise unconnected
  vertices.
-/

open Cluster

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K] {ε : Matrix I I ℤ}

/-- The point whose coordinate at `i` is the monomial of the row `i` of `ε` in `a`. -/
def monomialPoint (ε : Matrix I I ℤ) (a : I → K) (i : I) : K :=
  ∏ j, a j ^ ε i j

/-- The two monomials of the exchange relation at `k`. -/
def exchangeSum (ε : Matrix I I ℤ) (k : I) (a : I → K) : K :=
  ∏ j, a j ^ (ε k j).toNat + ∏ j, a j ^ (-ε k j).toNat

omit [DecidableEq I] in
/-- Without a pole the two monomials of the exchange relation do not cancel. -/
theorem exchangeSum_ne_zero {a : I → K} (ha : ∀ j, a j ≠ 0) {k : I}
    (h : 1 + monomialPoint ε a k ≠ 0) : exchangeSum ε k a ≠ 0 := by
  have hM : ∏ j, a j ^ (-ε k j).toNat ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (ha j)
  rw [monomialPoint, prod_zpow_eq_div a ha, one_add_div hM, div_ne_zero_iff, add_comm] at h
  exact h.1

omit [DecidableEq I] in
/-- Adding matrices multiplies the monomials. -/
theorem monomialPoint_add {a : I → K} (ha : ∀ j, a j ≠ 0) (ε ε' : Matrix I I ℤ) (i : I) :
    monomialPoint (ε + ε') a i = monomialPoint ε a i * monomialPoint ε' a i := by
  simp [monomialPoint, ← Finset.prod_mul_distrib, zpow_add₀ (ha _)]

/-- The monomials of an amalgamation are products over the identified vertices. -/
theorem monomialPoint_amalgamate {J : Type*} [Fintype J] (g : J → I) (W : Matrix J J ℤ)
    {a : I → K} (ha : ∀ j, a j ≠ 0) (u : I) :
    monomialPoint (amalgamate g W) a u = ∏ p with g p = u, monomialPoint W (a ∘ g) p := by
  simp only [monomialPoint, amalgamate, Matrix.of_apply, ← prod_zpow_eq (ha _)]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← Finset.prod_fiberwise Finset.univ g fun r => (a ∘ g) r ^ W p r]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun r hr => ?_
  rw [Function.comp_apply, (Finset.mem_filter.1 hr).2]

/-- One mutation carries monomials to monomials. -/
theorem xMutationValue_monomialPoint (hε : ∀ i j, ε i j = -ε j i) {k : I} {a : I → K}
    (ha : ∀ j, a j ≠ 0) (h : 1 + monomialPoint ε a k ≠ 0) :
    xMutationValue ε k (monomialPoint ε a) =
      monomialPoint (matrixMutation id ε k) (Function.update a k (exchangeSum ε k a / a k)) := by
  have hkk : ε k k = 0 := by
    have := hε k k
    omega
  funext i
  simp only [monomialPoint, xMutationValue]
  rw [← prod_update_zpow_mutation (fun i j => ε i j) k hkk a ha (exchangeSum_ne_zero ha h)]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [exchangeSum]
  congr 1
  simp only [matrixMutation, id, Matrix.of_apply]
  by_cases hij : i = k ∨ j = k
  · simp [hij]
  · simp only [hij, if_false]
    rcases lt_trichotomy (ε i k) 0 with hx | hx | hx
    · rcases lt_or_ge (ε k j) 0 with hy | hy
      · rw [if_pos (mul_pos_of_neg_of_neg hx hy), abs_of_neg hx, abs_of_neg hy]
        ring_nf; omega
      · rw [if_neg (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg hx.le hy)), abs_of_neg hx,
          abs_of_nonneg hy]
        ring_nf; omega
    · simp [hx]
    · rcases le_or_gt (ε k j) 0 with hy | hy
      · rw [if_neg (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hx.le hy)), abs_of_pos hx,
          abs_of_nonpos hy]
        ring_nf; omega
      · rw [if_pos (mul_pos hx hy), abs_of_pos hx, abs_of_pos hy]
        ring_nf; omega

/-- **Mutations at pairwise unconnected vertices** keep the coordinates monomial, the exchange
relation giving the new elements. -/
theorem xMutationRun_monomialPoint (l : List I) :
    ∀ (ε : Matrix I I ℤ) (_ : ∀ i j, ε i j = -ε j i) (a a' : I → K), (∀ j, a j ≠ 0) → l.Nodup →
      (∀ k ∈ l, ∀ k' ∈ l, ε k k' = 0) → IsRegularRun ε l (monomialPoint ε a) →
      (∀ j, j ∉ l → a' j = a j) → (∀ k ∈ l, a k * a' k = exchangeSum ε k a) →
      (∀ j, a' j ≠ 0) ∧
        xMutationRun ε l (monomialPoint ε a) =
          monomialPoint (l.foldl (matrixMutation id) ε) a' := by
  induction l with
  | nil =>
    intro ε _ a a' ha _ _ _ hout _
    obtain rfl : a' = a := funext fun j => hout j List.not_mem_nil
    exact ⟨ha, rfl⟩
  | cons k l ih =>
    intro ε hε a a' ha hn ho hreg hout hex
    rw [List.nodup_cons] at hn
    obtain ⟨-, hk, hreg⟩ := hreg
    rw [xMutationValue_monomialPoint hε ha hk] at hreg
    have hnew : exchangeSum ε k a / a k = a' k := by
      rw [div_eq_iff (ha k), mul_comm, hex k List.mem_cons_self]
    set b := Function.update a k (exchangeSum ε k a / a k) with hb
    have hbne : ∀ j, b j ≠ 0 := fun j => by
      by_cases hj : j = k
      · subst hj
        rw [hb, Function.update_self]
        exact div_ne_zero (exchangeSum_ne_zero ha hk) (ha j)
      · rw [hb, Function.update_of_ne hj]
        exact ha j
    have hkl : ∀ k' ∈ l, k' ≠ k := fun k' hk' h => hn.1 (h ▸ hk')
    have hrow : ∀ k' ∈ l, ∀ j, matrixMutation id ε k k' j = ε k' j := fun k' hk' j => by
      have h0 : ε k' k = 0 := ho k' (List.mem_cons_of_mem _ hk') k List.mem_cons_self
      by_cases hj : j = k <;> simp [matrixMutation, hkl k' hk', hj, h0]
    have hzero : ∀ k' ∈ l, ε k' k = 0 := fun k' hk' =>
      ho k' (List.mem_cons_of_mem _ hk') k List.mem_cons_self
    have hprod : ∀ k' ∈ l, ∀ g : ℤ → ℕ, g 0 = 0 →
        ∏ j, b j ^ g (ε k' j) = ∏ j, a j ^ g (ε k' j) := fun k' hk' g hg =>
      Finset.prod_congr rfl fun j _ => by
        by_cases hj : j = k
        · rw [hj, hzero k' hk', hg, pow_zero, pow_zero]
        · rw [hb, Function.update_of_ne hj]
    have hsum : ∀ k' ∈ l, exchangeSum (matrixMutation id ε k) k' b = exchangeSum ε k' a :=
      fun k' hk' => by
        simp only [exchangeSum, hrow k' hk']
        rw [hprod k' hk' Int.toNat rfl, hprod k' hk' (fun z => (-z).toNat) rfl]
    obtain ⟨h1, h2⟩ := ih (matrixMutation id ε k)
      (XMutationModel.matrixMutation_skew hε k) b a' hbne hn.2
      (fun c hc c' hc' => by
        rw [hrow c hc]
        exact ho c (List.mem_cons_of_mem _ hc) c' (List.mem_cons_of_mem _ hc'))
      hreg
      (fun j hj => by
        by_cases hjk : j = k
        · rw [hjk, hb, Function.update_self, hnew]
        · rw [hb, Function.update_of_ne hjk]
          exact hout j (by simp [hjk, hj]))
      (fun c hc => by
        rw [hsum c hc, hb, Function.update_of_ne (hkl c hc)]
        exact hex c (List.mem_cons_of_mem _ hc))
    refine ⟨h1, ?_⟩
    rw [xMutationRun, xMutationValue_monomialPoint hε ha hk, List.foldl_cons]
    exact h2

end GarsideBaxter.DonaldsonThomas

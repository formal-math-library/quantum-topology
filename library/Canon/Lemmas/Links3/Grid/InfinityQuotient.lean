import Canon.Lemmas.Grid.FilteredMonomial
import Canon.Published3.Grid.InfinityComplex

/-!
# The grid complex inside `CFK^∞`

The complex `CFK^∞` of a grid diagram is the union of the copies of the grid complex over the powers
of the product of the variables.

## Main definition

* `Published3.Links.InfinityQuotient.over n N`: the chains of the grid complex over
  `(U₁ ⋯ Uₙ) ^ N`.

## Main results

* `Published3.Links.InfinityQuotient.infinityDifferential_over`: the differentials agree.
* `Published3.Links.InfinityQuotient.exists_over`: every chain of `CFK^∞` is such a quotient.
-/

open MvPolynomial

namespace Published3.Links.InfinityQuotient

variable {n : ℕ}

/-- The monomial `g` over `(U₁ ⋯ Uₙ) ^ N`. -/
def lower (N : ℕ) (g : Grid.State n × (Fin n → ℕ)) : Grid.State n × (Fin n → ℤ) :=
  (g.1, fun i => (g.2 i : ℤ) - N)

theorem lower_injective (N : ℕ) : Function.Injective (lower (n := n) N) := fun g g' h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  exact Prod.ext h1 (funext fun i => by simpa [lower] using congrFun h2 i)

/-- The chains of the grid complex over `(U₁ ⋯ Uₙ) ^ N`, as chains of `CFK^∞`. -/
noncomputable def over (n N : ℕ) : (Grid.State n →₀ MvPolynomial (Fin n) (ZMod 2)) →ₗ[ZMod 2]
    (Grid.State n × (Fin n → ℤ) →₀ ZMod 2) :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2) (lower N) ∘ₗ (Grid.monomialEquiv n (ZMod 2)).symm.toLinearMap

theorem over_monomialEquiv (N : ℕ) (v : Grid.State n × (Fin n → ℕ) →₀ ZMod 2) :
    over n N (Grid.monomialEquiv n (ZMod 2) v) = v.mapDomain (lower N) := by
  rw [over, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    Finsupp.lmapDomain_apply]

theorem over_injective (N : ℕ) : Function.Injective (over n N) :=
  (Finsupp.mapDomain_injective (lower_injective N)).comp
    (Grid.monomialEquiv n (ZMod 2)).symm.injective

/-- The monomials of a quotient are the quotients of the monomials. -/
theorem mem_support_over {N : ℕ} {c : Grid.State n →₀ MvPolynomial (Fin n) (ZMod 2)}
    {g : Grid.State n × (Fin n → ℤ)} :
    g ∈ (over n N c).support ↔ ∃ a ∈ (c g.1).support, g = lower N (g.1, a) := by
  classical
  obtain ⟨v, rfl⟩ := (Grid.monomialEquiv n (ZMod 2)).surjective c
  rw [over_monomialEquiv, Finsupp.mapDomain_support_of_injective (lower_injective N),
    Finset.mem_image]
  constructor
  · rintro ⟨⟨x, m⟩, hm, rfl⟩
    refine ⟨Finsupp.equivFunOnFinite.symm m, ?_, rfl⟩
    rw [mem_support_iff, Grid.Diagram.coeff_monomialEquiv]
    exact Finsupp.mem_support_iff.1 hm
  · rintro ⟨a, ha, hg⟩
    rw [mem_support_iff, Grid.Diagram.coeff_monomialEquiv] at ha
    exact ⟨(g.1, a), Finsupp.mem_support_iff.2 ha, hg.symm⟩

/-- The division commutes with the differentials. -/
theorem infinityDifferential_over (G : Grid.Diagram n) (N : ℕ)
    (c : Grid.State n →₀ MvPolynomial (Fin n) (ZMod 2)) :
    Published3.Grid.infinityDifferential G (over n N c) =
      over n N (G.differential (ZMod 2) (fun _ => 1) c) := by
  obtain ⟨v, rfl⟩ := (Grid.monomialEquiv n (ZMod 2)).surjective c
  rw [← G.monomialEquiv_rectOp, over_monomialEquiv, over_monomialEquiv]
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [Finsupp.mapDomain_add, map_add, ha, hb]
  | single g a =>
    obtain ⟨x, m⟩ := g
    rw [G.rectOp_empty_single, Finsupp.mapDomain_single, Published3.Grid.infinityDifferential,
      Finsupp.linearCombination_single, Finset.smul_sum, Finsupp.mapDomain_finsetSum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h (i : Fin n) : 0 ≤ r.rect.chain (i, G.O i) := by
      unfold Grid.RectB.chain
      split_ifs <;> norm_num
    rw [Finsupp.smul_single, Finsupp.mapDomain_single]
    congr 1
    refine Prod.ext rfl (funext fun i => ?_)
    simp only [lower, Pi.add_apply, Grid.Diagram.chainExponent, Nat.cast_add,
      Int.toNat_of_nonneg (h i)]
    ring

/-- Every chain of `CFK^∞` is a quotient of a chain of the grid complex. -/
theorem exists_over (z : Grid.State n × (Fin n → ℤ) →₀ ZMod 2) : ∃ N c, over n N c = z := by
  set N := z.support.sup fun g => Finset.univ.sup fun i => (g.2 i).natAbs
  refine ⟨N, Grid.monomialEquiv n (ZMod 2) (z.comapDomain (lower N) (lower_injective N).injOn), ?_⟩
  rw [over_monomialEquiv]
  refine Finsupp.mapDomain_comapDomain _ (lower_injective N) z fun g hg =>
    ⟨(g.1, fun i => (g.2 i + N).toNat), Prod.ext rfl (funext fun i => ?_)⟩
  have h := (Finset.le_sup (f := fun i => (g.2 i).natAbs) (Finset.mem_univ i)).trans
    (Finset.le_sup (f := fun g : Grid.State n × (Fin n → ℤ) => Finset.univ.sup fun i =>
      (g.2 i).natAbs) hg)
  simp only [lower]
  omega

/-- Quotients over a larger power. -/
theorem over_prod_pow_smul (N k : ℕ) (c : Grid.State n →₀ MvPolynomial (Fin n) (ZMod 2)) :
    over n (N + k) ((∏ i, X i ^ k : MvPolynomial (Fin n) (ZMod 2)) • c) = over n N c := by
  obtain ⟨v, rfl⟩ := (Grid.monomialEquiv n (ZMod 2)).surjective c
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, smul_add, ha, hb]
  | single g a =>
    obtain ⟨x, m⟩ := g
    have h : (Finsupp.equivFunOnFinite.symm (fun _ => k) + Finsupp.equivFunOnFinite.symm m :
        Fin n →₀ ℕ) = Finsupp.equivFunOnFinite.symm ((fun _ => k) + m) := by
      ext
      simp
    rw [Grid.prod_X_pow_eq_monomial_fun (ZMod 2) fun _ => k, Grid.monomialEquiv_single,
      Finsupp.smul_single, smul_eq_mul, monomial_mul, one_mul, h, ← Grid.monomialEquiv_single,
      ← Grid.monomialEquiv_single, over_monomialEquiv, over_monomialEquiv, Finsupp.mapDomain_single,
      Finsupp.mapDomain_single]
    congr 1
    refine Prod.ext rfl (funext fun i => ?_)
    simp only [lower, Pi.add_apply, Nat.cast_add]
    ring

end Published3.Links.InfinityQuotient

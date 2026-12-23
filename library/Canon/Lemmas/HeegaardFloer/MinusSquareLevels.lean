/-
The differential on the levels squares to zero when the minus differential does.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.LevelExact
import Canon.Lemmas.FloerAnalysis.MINUS.Differential

/-!
# From the minus differential to the levels

The coefficient of `U^n y` in `∂⁻ x`, for one basepoint, is the count by which the differential on
the levels sends `[x, i]` to `[y, i - n]`.  So if `∂⁻ ∂⁻ = 0`, then the differential of `CF^∞` on
every set of generators that the counts do not leave squares to zero.

## Main results

* `HeegaardFloer.MinusSquare.coeff_eq_levelCount`: the coefficient is the count.
* `HeegaardFloer.MinusSquare.levelDifferential_comp_self`: the square on all levels vanishes.
-/

open scoped Manifold ContDiff
open FloerAnalysis.FlavourLevels

namespace HeegaardFloer.MinusSquare

/-- A coordinate of the differential on a generator. -/
private theorem levelDifferential_single_apply {R : Type*} [CommRing R] {G : Type*} {L : Set ℤ}
    {c : G → G → ℤ → R} [Finite G]
    (hfin : ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite) (x : G) (i : L) (r : R)
    (y : G) (k : L) :
    levelDifferential c L (Finsupp.single (x, i) r) (y, k) = r * c x y ((i : ℤ) - k) := by
  have hs : (Function.support fun p : G × L =>
      Finsupp.single p (c x p.1 ((i : ℤ) - p.2))).Finite := by
    refine Set.Finite.subset ((((Set.finite_univ (α := G)).prod
      (Set.finite_iUnion fun y => hfin x y i i.2))).preimage
        (f := fun p : G × L => (p.1, (p.2 : ℤ))) ?_) fun p hp =>
      ⟨trivial, Set.mem_iUnion.2 ⟨p.1, p.2.2, fun e => hp (by simp [e])⟩⟩
    exact fun p _ q _ e => Prod.ext (congrArg Prod.fst e :) (Subtype.ext (congrArg Prod.snd e :))
  simp only [levelDifferential, Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul]
  congr 1
  have := (Finsupp.applyAddHom (y, k)).map_finsum hs
  simp only [Finsupp.applyAddHom_apply] at this
  rw [this, finsum_eq_single _ (y, k) fun p hp => Finsupp.single_eq_of_ne hp.symm,
    Finsupp.single_eq_same]

/-- Finitely many multiplicities make the sums of the differential finite on any levels. -/
private theorem finite_of_finite {R : Type*} [CommRing R] {G : Type*} {c : G → G → ℤ → R}
    (hf : ∀ x y, {n | c x y n ≠ 0}.Finite) (L : Set ℤ) (x y : G) (i : ℤ) :
    {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite :=
  ((hf x y).image fun n => i - n).subset fun k hk => ⟨i - k, hk.2, sub_sub_cancel _ _⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {q : (Fin d → S) → X} {a b : Fin d → Set S} {z : S}
  {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  [Finite ↥(torus.model q a ∩ torus.model q b)]

/-- The coefficient of `U^n y` in the minus differential of `x` is the count of level `n`. -/
theorem coeff_eq_levelCount {x y : ↥(torus.model q a ∩ torus.model q b)}
    (hf : {n | levelCount q a b z J (x : X) (y : X) n ≠ 0}.Finite) (k : Fin 1 →₀ ℕ) :
    MvPolynomial.coeff k
        (minusDifferential.model q a b (fun _ : Fin 1 => z) J (Finsupp.single x 1) y) =
      levelCount q a b z J (x : X) (y : X) (k 0 : ℤ) := by
  classical
  have hentry : ∀ j : Fin 1 →₀ ℕ,
      (diskCount q a b J (x : X) (y : X) fun φ =>
        (∀ μ, HasClassMaslovIndex q a b φ μ → μ = 1) ∧
          ∀ (i : Fin 1) n, HasClassMultiplicity q a b z φ n ↔ n = j i) =
        levelCount q a b z J (x : X) (y : X) (j 0 : ℤ) := fun j => by
    rw [levelCount, if_neg (not_lt.2 (Int.natCast_nonneg _))]
    congr 1
    funext φ
    simp only [Fin.forall_fin_one]
  have hs : {j : Fin 1 →₀ ℕ | levelCount q a b z J (x : X) (y : X) (j 0 : ℤ) ≠ 0}.Finite :=
    hf.preimage fun j _ j' _ h => Finsupp.ext fun i => by
      rw [Subsingleton.elim i 0]
      exact_mod_cast h
  rw [FloerAnalysis.MinusDifferential.single_apply]
  simp only [hentry]
  rw [finsum_eq_sum_of_support_subset _ (s := hs.toFinset) (fun j hj => hs.mem_toFinset.2
    fun h0 => hj (by simp only [h0, map_zero]))]
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · by_contra hne
    exact h (hs.mem_toFinset.2 (Ne.symm hne))

/-- **The differential of `CF^∞` squares to zero** on generators that the counts do not leave, if
the minus differential of the one basepoint does. -/
theorem levelDifferential_comp_self
    (hf : ∀ x y : ↥(torus.model q a ∩ torus.model q b),
      {n | levelCount q a b z J (x : X) (y : X) n ≠ 0}.Finite)
    (G : Set ↥(torus.model q a ∩ torus.model q b))
    (hG : ∀ x ∈ G, ∀ (y : ↥(torus.model q a ∩ torus.model q b)) (n : ℤ), levelCount q a b z J (x : X) (y : X) n ≠ 0 → y ∈ G)
    (hsq : minusDifferential.model q a b (fun _ : Fin 1 => z) J ∘ₗ
      minusDifferential.model q a b (fun _ : Fin 1 => z) J = 0) :
    levelDifferential (fun x y : G => levelCount q a b z J (x.1 : X) (y.1 : X))
        Flavour.infinity.levels ∘ₗ
      levelDifferential (fun x y : G => levelCount q a b z J (x.1 : X) (y.1 : X))
        Flavour.infinity.levels = 0 := by
  classical
  set c := fun x y : G => levelCount q a b z J (x.1 : X) (y.1 : X) with hc
  have hneg : ∀ x y n, n < 0 → c x y n = 0 := fun _ _ _ hn => if_pos hn
  have hfin : ∀ x y, ∀ i ∈ Flavour.infinity.levels,
      {k | k ∈ Flavour.infinity.levels ∧ c x y (i - k) ≠ 0}.Finite :=
    fun x y i _ => finite_of_finite (fun x y : G => hf x.1 y.1) _ x y i
  -- the identity of the coefficients
  have key : ∀ (x w : G) (N : ℕ),
      ∑ᶠ y : G, ∑ n ∈ Finset.range (N + 1), c x y n * c y w ((N - n : ℕ) : ℤ) = 0 := by
    intro x w N
    have := congrArg (fun P => MvPolynomial.coeff (Finsupp.single (0 : Fin 1) N) (P w.1))
      (LinearMap.congr_fun hsq (Finsupp.single x.1 1))
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.coe_zero, Pi.zero_apply,
      MvPolynomial.coeff_zero] at this
    have := Fintype.ofFinite ↥(torus.model q a ∩ torus.model q b)
    rw [← Finsupp.univ_sum_single
      (minusDifferential.model q a b (fun _ : Fin 1 => z) J (Finsupp.single x.1 1)), map_sum,
      Finsupp.finsetSum_apply, MvPolynomial.coeff_sum] at *
    rw [finsum_eq_sum_of_fintype]
    refine Eq.trans ?_ this
    rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ G)) (fun _ => by simp)
      (fun y => ∑ n ∈ Finset.range (N + 1), levelCount q a b z J (x.1 : X) (y : X) n *
        levelCount q a b z J (y : X) (w.1 : X) ((N - n : ℕ) : ℤ))]
    refine Finset.sum_subset (Finset.subset_univ _) (fun y _ hy => ?_) |>.trans
      (Finset.sum_congr rfl fun y _ => ?_)
    · refine Finset.sum_eq_zero fun n _ => ?_
      by_contra hne
      exact hy (Finset.mem_filter.2 ⟨Finset.mem_univ _, hG x.1 x.2 y n (left_ne_zero_of_mul hne)⟩)
    · rw [← Finsupp.smul_single_one y, map_smul, Finsupp.smul_apply, smul_eq_mul,
        MvPolynomial.coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [Function.Embedding.coe_prodMap, Function.Embedding.coeFn_mk, Prod.map_apply]
      rw [coeff_eq_levelCount (hf _ _), coeff_eq_levelCount (hf _ _)]
      simp
  refine Finsupp.lhom_ext fun ⟨x, i⟩ r => Finsupp.ext fun ⟨w, k⟩ => ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.coe_zero, Pi.zero_apply]
  rw [show Finsupp.single (x, i) r = r • Finsupp.single (x, i) (1 : ZMod 2) by simp, map_smul,
    map_smul, Finsupp.smul_apply, smul_eq_mul]
  refine mul_eq_zero_of_right r ?_
  set v := levelDifferential c Flavour.infinity.levels (Finsupp.single (x, i) 1) with hv
  conv_lhs => rw [← Finsupp.sum_single v, map_finsuppSum, Finsupp.sum, Finsupp.finsetSum_apply]
  simp only [levelDifferential_single_apply hfin]
  have hvp : ∀ p, v p = c x p.1 ((i : ℤ) - p.2) := fun p => by
    rw [hv, ← Prod.mk.eta (p := p), levelDifferential_single_apply hfin, one_mul]
  simp only [hvp]
  -- the levels between `k` and `i`
  rcases lt_or_ge (i : ℤ) k with hlt | hle
  · refine Finset.sum_eq_zero fun p _ => ?_
    by_cases h : (i : ℤ) - p.2 < 0
    · rw [hneg _ _ _ h, zero_mul]
    · rw [hneg _ _ ((p.2 : ℤ) - k) (by omega), mul_zero]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (N : ℤ) = i - k := ⟨_, Int.toNat_of_nonneg (by omega)⟩
  have := Fintype.ofFinite ↥(torus.model q a ∩ torus.model q b)
  rw [← key x w N, finsum_eq_sum_of_fintype, ← Finset.sum_product']
  refine Finset.sum_bij_ne_zero (fun p _ _ => (p.1, ((i : ℤ) - p.2).toNat)) (fun p _ hne => ?_)
    (fun p _ hne p' _ hne' h => ?_) (fun yn hyn hne => ?_) (fun p _ hne => ?_)
  · have h₁ : ¬ (i : ℤ) - p.2 < 0 := fun h => left_ne_zero_of_mul hne (hneg _ _ _ h)
    have h₂ : ¬ (p.2 : ℤ) - k < 0 := fun h => right_ne_zero_of_mul hne (hneg _ _ _ h)
    simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]
    omega
  · have h₁ : ¬ (i : ℤ) - p.2 < 0 := fun h => left_ne_zero_of_mul hne (hneg _ _ _ h)
    have h₂ : ¬ (i : ℤ) - p'.2 < 0 := fun h => left_ne_zero_of_mul hne' (hneg _ _ _ h)
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (Subtype.ext (by omega))
  · obtain ⟨y, n⟩ := yn
    simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and] at hyn
    let p : G × Flavour.infinity.levels := (y, ⟨(i : ℤ) - n, Set.mem_univ _⟩)
    have e₁ : (i : ℤ) - p.2 = n := sub_sub_cancel _ _
    have e₂ : (p.2 : ℤ) - k = ((N - n : ℕ) : ℤ) := by simp only [p]; omega
    refine ⟨p, ?_, ?_, ?_⟩
    · rw [Finsupp.mem_support_iff, hvp, e₁]
      exact left_ne_zero_of_mul hne
    · rw [e₁, e₂]
      exact hne
    · simp [p]
  · have h₁ : ¬ (i : ℤ) - p.2 < 0 := fun h => left_ne_zero_of_mul hne (hneg _ _ _ h)
    have h₂ : ¬ (p.2 : ℤ) - k < 0 := fun h => right_ne_zero_of_mul hne (hneg _ _ _ h)
    rw [show (((i : ℤ) - p.2).toNat : ℤ) = i - p.2 by omega,
      show ((N - ((i : ℤ) - p.2).toNat : ℕ) : ℤ) = p.2 - k by omega]

end HeegaardFloer.MinusSquare

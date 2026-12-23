import Canon.Lemmas.JonesRep.SuProduct
import Canon.Lemmas.JonesRep.UnitaryLift

/-!
# Density in all factors of a product, from one element of infinite order in each factor

Let `H` be a closed monoid of families of unitary matrices, one matrix for each index `i`, such
as the closure of the image of a braid group acting on several spaces at once. This file proves
`single_mem_lieSet_of_sectors`: the Lie algebra `lieSet H` contains every traceless
skew-Hermitian matrix placed in one factor, provided that

* for every factor of size at least two, some element of `H` has no power that is a scalar in
  that factor, and every real Lie algebra of skew-Hermitian matrices of that size, normalised
  by the matrices of `H` and containing a matrix that is not a scalar, contains all traceless
  skew-Hermitian matrices;
* the factors of size at least two have pairwise different sizes.

The steps: the elements of `lieSet H` are skew-adjoint (`star_eq_neg_of_mem_lieSet`); torus
lifting gives an element of `lieSet H` that is not a scalar in a chosen factor
(`exists_mem_lieSet_apply_ne_smul_one`); the image of `lieSet H` in that factor is therefore
everything; and factors of different sizes are independent (`single_mem_of_card_ne`).
-/

namespace JonesRep

open NormedSpace Matrix

section Star

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [StarRing 𝔸]
  [ContinuousStar 𝔸] [StarModule ℝ 𝔸]

/-- The Lie algebra of a set of unitary elements consists of skew-adjoint elements. -/
theorem star_eq_neg_of_mem_lieSet {H : Set 𝔸} (hH : ∀ h ∈ H, star h * h = 1) {X : 𝔸}
    (hX : X ∈ lieSet H) : star X = -X := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have h1 : ∀ t : ℝ, exp (t • star X) = exp (t • (-X)) := by
    intro t
    have h2 : star (exp (t • X)) * exp (t • X) = 1 := hH _ (hX t)
    have h3 : exp (t • X) * exp (t • (-X)) = 1 := by
      rw [smul_neg, ← exp_add_of_commute (Commute.neg_right (Commute.refl _)), add_neg_cancel,
        exp_zero]
    calc exp (t • star X) = star (exp (t • X)) := by rw [star_exp, star_smul, star_trivial t]
      _ = star (exp (t • X)) * (exp (t • X) * exp (t • (-X))) := by rw [h3, mul_one]
      _ = exp (t • (-X)) := by rw [← mul_assoc, h2, one_mul]
  have h4 := hasDerivAt_exp_smul_zero (star X)
  have h5 := hasDerivAt_exp_smul_zero (-X)
  have h6 : (fun s : ℝ => exp (s • star X)) = fun s : ℝ => exp (s • (-X)) := funext h1
  rw [h6] at h4
  exact h4.unique h5

end Star

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] {N : ι → Type*} [∀ i, Fintype (N i)] [∀ i, DecidableEq (N i)]

/-- **Torus lifting, non-scalar form.** Let `g` be a family of unitary matrices and let `H` be a
closed set of such families that contains the powers of `g`. If no power `g i ^ k`, `k > 0`, of
the matrix at the index `i` is a scalar, then `lieSet H` contains an element whose matrix at `i`
is not a scalar. -/
theorem exists_mem_lieSet_apply_ne_smul_one {H : Set (∀ i, Matrix (N i) (N i) ℂ)}
    (hcl : IsClosed H) {g : ∀ i, Matrix (N i) (N i) ℂ} (hg : star g * g = 1)
    (hpow : ∀ k : ℕ, g ^ k ∈ H) (i : ι)
    (hinf : ∀ k : ℕ, 0 < k → ∀ c : ℂ, g i ^ k ≠ c • (1 : Matrix (N i) (N i) ℂ)) :
    ∃ Y ∈ lieSet H, ∀ c : ℂ, Y i ≠ c • (1 : Matrix (N i) (N i) ℂ) := by
  classical
  have hg' : g * star g = 1 := by
    funext j
    exact mul_eq_one_comm.1 (congrFun hg j)
  have hnt : Nontrivial (∀ i, Matrix (N i) (N i) ℂ) := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    refine hinf 1 one_pos 0 ?_
    rw [zero_smul]
    exact congrFun (Subsingleton.elim (g ^ 1) 0) i
  obtain ⟨s, μ, Q, hQ, hsum, hμ, hS⟩ := exists_spectral_of_unitary hg hg'
  let π : (∀ i, Matrix (N i) (N i) ℂ) →ₐ[ℂ] Matrix (N i) (N i) ℂ :=
    Pi.evalAlgHom ℂ (fun i => Matrix (N i) (N i) ℂ) i
  by_cases hab : ∃ a b, π (Q a) ≠ 0 ∧ π (Q b) ≠ 0 ∧ ∀ m : ℕ, 0 < m → μ a ^ m ≠ μ b ^ m
  · obtain ⟨a, b, ha, hb, hab⟩ := hab
    obtain ⟨w, hw, hne⟩ :=
      exists_mem_lieSet_forall_ne_smul_one π hcl hQ hsum hμ hS hpow ha hb hab
    exact ⟨_, hw, hne⟩
  · exfalso
    push Not at hab
    -- a common exponent for all pairs of eigenvalues present in the factor `i`
    have hm : ∀ a b, ∃ m : ℕ, 0 < m ∧ (π (Q a) ≠ 0 → π (Q b) ≠ 0 → μ a ^ m = μ b ^ m) := by
      intro a b
      by_cases h : π (Q a) ≠ 0 ∧ π (Q b) ≠ 0
      · obtain ⟨m, hm, e⟩ := hab a b h.1 h.2
        exact ⟨m, hm, fun _ _ => e⟩
      · exact ⟨1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
    choose m hm0 hm using hm
    have hM0 : 0 < ∏ a, ∏ b, m a b :=
      Finset.prod_pos fun a _ => Finset.prod_pos fun b _ => hm0 a b
    have hMab : ∀ a b, π (Q a) ≠ 0 → π (Q b) ≠ 0 →
        μ a ^ (∏ a, ∏ b, m a b) = μ b ^ (∏ a, ∏ b, m a b) := by
      intro a b ha hb
      obtain ⟨q, hq⟩ : m a b ∣ ∏ a, ∏ b, m a b :=
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ b)).trans
          (Finset.dvd_prod_of_mem (fun a => ∏ b, m a b) (Finset.mem_univ a))
      rw [hq, pow_mul, pow_mul, hm a b ha hb]
    have hgM : g i ^ (∏ a, ∏ b, m a b) = ∑ j, μ j ^ (∏ a, ∏ b, m a b) • π (Q j) := by
      have h1 := congrArg π (sum_smul_pow hQ hsum μ (∏ a, ∏ b, m a b))
      rw [← hS, map_pow, map_sum] at h1
      simp only [map_smul] at h1
      exact h1
    have h1 : (1 : Matrix (N i) (N i) ℂ) = ∑ j, π (Q j) := by
      rw [← map_sum, hsum, map_one]
    by_cases hP : ∃ a, π (Q a) ≠ 0
    · obtain ⟨a, ha⟩ := hP
      refine hinf _ hM0 (μ a ^ (∏ a, ∏ b, m a b)) ?_
      rw [hgM, h1, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : π (Q j) = 0
      · rw [hj, smul_zero, smul_zero]
      · rw [hMab j a hj ha]
    · push Not at hP
      refine hinf _ hM0 0 ?_
      rw [hgM, zero_smul]
      exact Finset.sum_eq_zero fun j _ => by rw [hP j, smul_zero]

variable [DecidableEq ι]

/-- **Density in all factors from a seed in each factor.** Let `H` be a closed monoid of
families of unitary matrices. Suppose that for every factor `i` of size at least two

* some element of `H` has no power that is a scalar in the factor `i`, and
* every real subspace of skew-Hermitian matrices of the factor `i` that is closed under
  commutators, stable under conjugation by the matrices at `i` of the elements of `H` whose
  adjoints lie in `H`, and contains a matrix that is not a scalar, contains all traceless
  skew-Hermitian matrices,

and that two different factors have different sizes unless one of them has size at most one.
Then `lieSet H` contains every traceless skew-Hermitian matrix placed in one factor. -/
theorem single_mem_lieSet_of_sectors {H : Submonoid (∀ i, Matrix (N i) (N i) ℂ)}
    (hcl : IsClosed (H : Set (∀ i, Matrix (N i) (N i) ℂ)))
    (hunit : ∀ h ∈ H, star h * h = 1)
    (hsector : ∀ i, 2 ≤ Fintype.card (N i) →
      (∃ g ∈ H, ∀ k : ℕ, 0 < k → ∀ c : ℂ, g i ^ k ≠ c • (1 : Matrix (N i) (N i) ℂ)) ∧
      ∀ L : Submodule ℝ (Matrix (N i) (N i) ℂ), LieClosed L → (∀ X ∈ L, Xᴴ = -X) →
        (∀ h ∈ H, star h ∈ H → ∀ X ∈ L, h i * X * (h i)ᴴ ∈ L) →
        (∃ X ∈ L, ∀ c : ℂ, X ≠ c • (1 : Matrix (N i) (N i) ℂ)) →
        ∀ W : Matrix (N i) (N i) ℂ, Wᴴ = -W → W.trace = 0 → W ∈ L)
    (hcard : ∀ i j, i ≠ j → Fintype.card (N i) ≠ Fintype.card (N j) ∨
      Fintype.card (N i) ≤ 1 ∨ Fintype.card (N j) ≤ 1)
    (i : ι) (Z : Matrix (N i) (N i) ℂ) (hZ : Zᴴ = -Z) (hZt : Z.trace = 0) :
    Pi.single i Z ∈ lieSet (H : Set (∀ i, Matrix (N i) (N i) ℂ)) := by
  have hmul : ∀ a ∈ (H : Set (∀ i, Matrix (N i) (N i) ℂ)), ∀ b ∈ (H : Set _), a * b ∈ (H : Set _) :=
    fun _ ha _ hb => mul_mem ha hb
  -- the Lie algebra as a real subspace
  let 𝔤 : Submodule ℝ (∀ i, Matrix (N i) (N i) ℂ) :=
    { carrier := lieSet (H : Set (∀ i, Matrix (N i) (N i) ℂ))
      add_mem' := fun hX hY => lieSet_add_mem hcl hmul hX hY
      zero_mem' := fun t => by
        rw [smul_zero, exp_zero]
        exact one_mem H
      smul_mem' := fun c _ hX => lieSet_smul_mem c hX }
  have hLie : ∀ X ∈ 𝔤, ∀ Y ∈ 𝔤, X * Y - Y * X ∈ 𝔤 := fun X hX Y hY =>
    lieSet_bracket_mem hcl hmul hX hY
  have hskew : ∀ X ∈ 𝔤, ∀ i, (X i)ᴴ = -X i := fun X hX i =>
    congrFun (star_eq_neg_of_mem_lieSet hunit hX) i
  refine single_mem_of_card_ne (𝔤 := 𝔤) hLie hskew (fun i Z hZ hZt => ?_) hcard i Z hZ hZt
  by_cases hc : Fintype.card (N i) ≤ 1
  · exact ⟨0, 𝔤.zero_mem, by
      rw [eq_zero_of_trace_eq_zero_of_card_le_one hc hZt, Pi.zero_apply]⟩
  obtain ⟨⟨g, hgH, hinf⟩, hgen⟩ := hsector i (by omega)
  -- the image of the Lie algebra in the factor `i`
  let L : Submodule ℝ (Matrix (N i) (N i) ℂ) :=
    𝔤.map (LinearMap.proj i : (∀ i, Matrix (N i) (N i) ℂ) →ₗ[ℝ] Matrix (N i) (N i) ℂ)
  have hL : LieClosed L := by
    rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩
    exact ⟨X * Y - Y * X, hLie X hX Y hY, rfl⟩
  have hLs : ∀ X ∈ L, Xᴴ = -X := by
    rintro _ ⟨X, hX, rfl⟩
    exact hskew X hX i
  have hLc : ∀ h ∈ H, star h ∈ H → ∀ X ∈ L, h i * X * (h i)ᴴ ∈ L := by
    rintro h hh hh' _ ⟨X, hX, rfl⟩
    have h1 : h * star h = 1 := by
      have := hunit _ hh'
      rwa [star_star] at this
    exact ⟨h * X * star h, lieSet_conj_mem hmul hh hh' h1 (hunit h hh) hX, rfl⟩
  have hLn : ∃ X ∈ L, ∀ c : ℂ, X ≠ c • (1 : Matrix (N i) (N i) ℂ) := by
    obtain ⟨Y, hY, hYi⟩ := exists_mem_lieSet_apply_ne_smul_one hcl (hunit g hgH)
      (fun k => pow_mem hgH k) i hinf
    exact ⟨Y i, ⟨Y, hY, rfl⟩, hYi⟩
  obtain ⟨X, hX, hXi⟩ := hgen L hL hLs hLc hLn Z hZ hZt
  exact ⟨X, hX, hXi⟩

end JonesRep

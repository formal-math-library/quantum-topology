/-
Free modules on monomial generators: substituting one variable for another.
-/
import Canon.Lemmas.Homology.MonomialGenerators

/-!
# Substituting one variable for another on monomial generators

On the free `k`-module on the pairs `(x, m)` of a generator `x : σ` and an exponent vector
`m : ι → ℕ`, which stands for the free module over the polynomial ring in the variables `U_i` on
the generators `x`, let `p ≠ q` be two variables.

* `MonomialGenerators.substVar p q` substitutes `U_q` for `U_p`: the generator `(x, m)` goes to
  `(x, m')`, where `m'` is `m` with the exponent of `p` moved to `q`.
* `MonomialGenerators.exists_sub_substVar_eq`: every element differs from its image under the
  substitution by a multiple of `U_p - U_q`, supported on the same generators `x`.
* `MonomialGenerators.mulVar_sub_mulVar_injective`: multiplication by `U_p - U_q` is injective.
-/

namespace MonomialGenerators

variable {k : Type*} [Ring k] {σ ι : Type*} [DecidableEq ι]

/-- Multiplications by two variables commute. -/
theorem mulVar_comp_mulVar_comm (i j : ι) :
    mulVar k σ i ∘ₗ mulVar k σ j = mulVar k σ j ∘ₗ mulVar k σ i := by
  apply Finsupp.lhom_ext
  intro g c
  rw [LinearMap.comp_apply, LinearMap.comp_apply, mulVar_single, mulVar_single, mulVar_single,
    mulVar_single, add_right_comm]

/-- Multiplication by a variable keeps the elements supported on the generators `x` of a set. -/
theorem mulVar_mem_supported (j : ι) (S : Set σ) {c : (σ × (ι → ℕ)) →₀ k}
    (hc : c ∈ Finsupp.supported k k {g : σ × (ι → ℕ) | g.1 ∈ S}) :
    mulVar k σ j c ∈ Finsupp.supported k k {g : σ × (ι → ℕ) | g.1 ∈ S} := by
  classical
  rw [Finsupp.mem_supported] at hc ⊢
  intro g' hg'
  rw [mulVar, Finsupp.lmapDomain_apply] at hg'
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hg')
  have h : g.1 ∈ S := hc hg
  exact h

variable (k σ) in
/-- Substituting the variable `U_q` for the variable `U_p`: the generator `(x, m)` goes to
`(x, m')`, where `m'` has exponent `0` at `p` and the exponent of `m` at `p` added at `q`. -/
noncomputable def substVar (p q : ι) : ((σ × (ι → ℕ)) →₀ k) →ₗ[k] ((σ × (ι → ℕ)) →₀ k) :=
  Finsupp.lmapDomain k k fun g => (g.1, Function.update g.2 p 0 + g.2 p • Pi.single q 1)

/-- The value of the substitution on a generator. -/
theorem substVar_single (p q : ι) (g : σ × (ι → ℕ)) (c : k) :
    substVar k σ p q (Finsupp.single g c) =
      Finsupp.single (g.1, Function.update g.2 p 0 + g.2 p • Pi.single q 1) c := by
  rw [substVar, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- A generator and its image under the substitution of `U_q` for `U_p` differ by a multiple of
`U_p - U_q`, supported on the same generator `x`. -/
private theorem single_sub_single_mem (p q : ι) (S : Set σ) (x : σ) (hx : x ∈ S)
    (m₀ : ι → ℕ) (a : ℕ) :
    Finsupp.single (x, m₀ + a • Pi.single p 1) (1 : k) -
        Finsupp.single (x, m₀ + a • Pi.single q 1) 1 ∈
      (Finsupp.supported k k {g : σ × (ι → ℕ) | g.1 ∈ S}).map (mulVar k σ p - mulVar k σ q) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h1 : Finsupp.single (x, m₀ + (a + 1) • Pi.single p 1) (1 : k) -
        Finsupp.single (x, m₀ + (a + 1) • Pi.single q 1) 1 =
        mulVar k σ p (Finsupp.single (x, m₀ + a • Pi.single p 1) (1 : k) -
          Finsupp.single (x, m₀ + a • Pi.single q 1) 1) +
        (mulVar k σ p - mulVar k σ q) (Finsupp.single (x, m₀ + a • Pi.single q 1) 1) := by
      rw [map_sub, LinearMap.sub_apply, mulVar_single, mulVar_single, mulVar_single, succ_nsmul,
        succ_nsmul, ← add_assoc, ← add_assoc]
      abel
    rw [h1]
    refine Submodule.add_mem _ ?_ (Submodule.mem_map_of_mem ?_)
    · obtain ⟨u, hu, hu'⟩ := ih
      refine ⟨mulVar k σ p u, mulVar_mem_supported p S hu, ?_⟩
      have hcomm : mulVar k σ q (mulVar k σ p u) = mulVar k σ p (mulVar k σ q u) :=
        LinearMap.congr_fun (mulVar_comp_mulVar_comm q p) u
      rw [← hu', LinearMap.sub_apply, LinearMap.sub_apply, map_sub, hcomm]
    · exact Finsupp.single_mem_supported k _ hx

/-- **Division by `U_p - U_q`.**  Every element supported on the generators `x` of a set `S`
differs from its image under the substitution of `U_q` for `U_p` by `U_p - U_q` times an element
supported on the generators of `S`. -/
theorem exists_sub_substVar_eq (p q : ι) (S : Set σ) (c : (σ × (ι → ℕ)) →₀ k)
    (hc : c ∈ Finsupp.supported k k {g : σ × (ι → ℕ) | g.1 ∈ S}) :
    ∃ u ∈ Finsupp.supported k k {g : σ × (ι → ℕ) | g.1 ∈ S},
      c - substVar k σ p q c = mulVar k σ p u - mulVar k σ q u := by
  classical
  have key : c - substVar k σ p q c ∈
      (Finsupp.supported k k {g : σ × (ι → ℕ) | g.1 ∈ S}).map (mulVar k σ p - mulVar k σ q) := by
    have hsum : c - substVar k σ p q c =
        ∑ g ∈ c.support,
          c g • (Finsupp.single g (1 : k) - substVar k σ p q (Finsupp.single g 1)) := by
      have h1 : c = ∑ g ∈ c.support, c g • Finsupp.single g (1 : k) := by
        conv_lhs => rw [← Finsupp.sum_single c]
        rw [Finsupp.sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      conv_lhs => rw [h1]
      rw [map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [map_smul, smul_sub]
    rw [hsum]
    refine Submodule.sum_mem _ fun g hg => Submodule.smul_mem _ _ ?_
    have hgS : g.1 ∈ S := hc hg
    have hm : g.2 = Function.update g.2 p 0 + g.2 p • Pi.single p 1 := by
      funext i
      by_cases hi : i = p
      · subst hi
        simp
      · simp [Function.update_of_ne hi, Pi.single_eq_of_ne hi]
    rw [substVar_single]
    have h2 := single_sub_single_mem (k := k) p q S g.1 hgS (Function.update g.2 p 0) (g.2 p)
    rwa [← hm] at h2
  obtain ⟨u, hu, hu'⟩ := key
  exact ⟨u, hu, hu'.symm⟩

/-- If `U_p c + U_q d = 0` and `d` vanishes wherever `c` does, then `c = 0`: look at a generator
in the support of `c` with the largest exponent of `p`. -/
private theorem eq_zero_of_mulVar_add_mulVar_eq_zero {p q : ι} (hpq : p ≠ q)
    (c d : (σ × (ι → ℕ)) →₀ k) (hd : ∀ g, c g = 0 → d g = 0)
    (h : mulVar k σ p c + mulVar k σ q d = 0) : c = 0 := by
  classical
  by_contra hc
  obtain ⟨g₀, hg₀, hmax⟩ := Finset.exists_max_image c.support (fun g => g.2 p)
    (Finsupp.support_nonempty_iff.2 hc)
  have h1 := DFunLike.congr_fun h (g₀.1, g₀.2 + Pi.single p 1)
  rw [Finsupp.add_apply, mulVar_apply_add, Finsupp.zero_apply] at h1
  have h2 : mulVar k σ q d (g₀.1, g₀.2 + Pi.single p 1) = 0 := by
    by_cases hq : (g₀.2 + Pi.single p 1 : ι → ℕ) q = 0
    · exact mulVar_apply_of_eq_zero q d _ hq
    · have hg : ((g₀.1, g₀.2 + Pi.single p 1) : σ × (ι → ℕ)) =
          ((g₀.1, g₀.2 + Pi.single p 1 - Pi.single q 1).1,
            (g₀.1, g₀.2 + Pi.single p 1 - Pi.single q 1).2 + Pi.single q 1) := by
        refine Prod.ext rfl (funext fun i => ?_)
        by_cases hi : i = q
        · subst hi
          simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same] at hq ⊢
          omega
        · simp [Pi.single_eq_of_ne hi]
      rw [hg, mulVar_apply_add]
      refine hd _ ?_
      by_contra hne
      have h3 := hmax _ (Finsupp.mem_support_iff.2 hne)
      simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hpq] at h3
      omega
  rw [h2, add_zero] at h1
  exact (Finsupp.mem_support_iff.1 hg₀) h1

/-- Multiplication by `U_p - U_q`, for two different variables, is injective. -/
theorem mulVar_sub_mulVar_injective {p q : ι} (hpq : p ≠ q) :
    Function.Injective (mulVar k σ p - mulVar k σ q) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  refine eq_zero_of_mulVar_add_mulVar_eq_zero hpq c (-c) (fun g h => ?_) ?_
  · rw [Finsupp.neg_apply, h, neg_zero]
  · rw [map_neg, ← sub_eq_add_neg]
    exact hc

end MonomialGenerators

/-
The cohomological field theory of the constant maps to a curve.
-/
import Canon.Lemmas.FurtherTheory.CohFT.HomogeneousUnit
import Canon.Lemmas.GromovWitten.Mumford.HodgeFamily
import Canon.Lemmas.Supplements.UnitalCohFT.PushForward

/-!
# Constant maps to a curve

The space of constant maps from curves of genus `g` to a curve `X` has the virtual class
`∑_j (-1)^j λ_j χ^{g-j}`, with the Chern classes `λ_j` of the Hodge bundle and the Euler class `χ`
of `X`.  So for a Frobenius algebra `A` with trace `ε` and Euler class `χ`, a number `s` in place of
`-1` and classes with the laws of the `λ_j`, the classes `∑_j s^j ε(χ^{g-j} v₁ ⋯ v_n) λ_j` are a
cohomological field theory.  It is homogeneous for a derivation under which the trace has weight
one.

## Main definitions

* `FurtherTheory.CohFT.constantMapTheory`: the theory.

## Main results

* `FurtherTheory.CohFT.isHomogeneous_constantMapTheory`.
-/

open AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli StableMappingClass.Recon
open Finset GromovWitten

noncomputable section

namespace FurtherTheory.CohFT

/-- A sum over the pairs with a bounded sum, if only the pairs of a rectangle matter. -/
theorem sum_range_sum_antidiagonal {R : Type*} [AddCommMonoid R] {g g₁ g₂ : ℕ} (h : g₁ + g₂ = g)
    (f : ℕ × ℕ → R) (h₁ : ∀ p, g₁ < p.1 → f p = 0) (h₂ : ∀ p, g₂ < p.2 → f p = 0) :
    ∑ j ∈ range (g + 1), ∑ p ∈ antidiagonal j, f p =
      ∑ p ∈ range (g₁ + 1) ×ˢ range (g₂ + 1), f p := by
  rw [← sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2) (t := range (g + 1))
    fun p hp => by simp at hp ⊢; omega]
  refine sum_congr rfl fun j _ => (sum_subset (fun p hp => ?_) fun p hp hp' => ?_).symm
  · simpa using (mem_filter.1 hp).2
  · by_cases hp₁ : g₁ < p.1
    · exact h₁ p hp₁
    · refine h₂ p (not_le.1 fun hp₂ => hp' (mem_filter.2 ⟨?_, mem_antidiagonal.1 hp⟩))
      exact mem_product.2 ⟨mem_range.2 (by omega), mem_range.2 (by omega)⟩

variable {M : ModuliIntersectionData.{1}} (hM : M.IsDeligneMumford)
  {lam : ∀ g n, ℕ → evenRing (M.space g n)} (hl : IsHodgeFamily M lam)
  {A : Type} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A] {ε : A →ₗ[ℂ] ℂ}
  {η : LinearMap.BilinForm ℂ A} (hη : ∀ a b, η a b = ε (a * b)) (hn : η.Nondegenerate) {χ : A}
  (hχ : ∀ {r : ℕ} (b : Module.Basis (Fin r) ℂ A), χ = ∑ i, b i * η.dualBasis hn b i) (s : ℂ)

variable (lam ε χ) in
/-- The classes of the constant maps. -/
def constantMapClass (g n : ℕ) :
    MultilinearMap ℂ (fun _ : Fin n => A) (ComplexCohomology (M.space g n)) :=
  (∑ j ∈ range (g + 1), (s ^ j • ε.comp (LinearMap.mulLeft ℂ (χ ^ (g - j)))).smulRight
    (lam g n j : ComplexCohomology (M.space g n))).compMultilinearMap
      (MultilinearMap.mkPiAlgebra ℂ (Fin n) A)

omit [FiniteDimensional ℂ A] in
/-- The classes of the constant maps. -/
theorem constantMapClass_apply {g n : ℕ} (v : Fin n → A) :
    constantMapClass lam ε χ s g n v = ∑ j ∈ range (g + 1),
      (s ^ j * ε (χ ^ (g - j) * ∏ i, v i)) • (lam g n j : ComplexCohomology (M.space g n)) := by
  simp [constantMapClass, LinearMap.sum_apply]

include hη in
omit [FiniteDimensional ℂ A] in
/-- Contracting two values with a basis and its dual basis. -/
theorem sum_trace_mul_trace [FiniteDimensional ℂ A] {r : ℕ} (b : Module.Basis (Fin r) ℂ A)
    (x y : A) : ∑ i, ε (x * b i) * ε (y * η.dualBasis hn b i) = ε (x * y) := by
  conv_rhs => rw [mul_comm, ← (η.dualBasis hn b).sum_repr x, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, map_smul, LinearMap.BilinForm.dualBasis_repr_apply, hη, smul_eq_mul]

/-- **The theory of the constant maps** to a curve. -/
def constantMapTheory : UnitalCohFT M A where
  isDeligneMumford := hM
  pairing := η
  pairing_isSymm := ⟨fun a b => by rw [hη, hη, mul_comm]⟩
  pairing_nondegenerate := hn
  unit := 1
  omega g n := if 2 < 2 * g + n then constantMapClass lam ε χ s g n else 0
  omega_relabel {g n} hs σ v := by
    rw [if_pos hs, constantMapClass_apply, constantMapClass_apply, map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul, ← coe_evenPullback, hl.relabel g n hs σ j]
    simp [Equiv.prod_comp σ v]
  omega_glueSep {g n g₁ n₁ g₂ n₂} h h' h₁ h₂ {r} b v := by
    have hs : 2 < 2 * g + n := by omega
    have hv : ∏ i, v i = (∏ i, v (Fin.cast h' (Fin.castAdd n₂ i))) *
        ∏ i, v (Fin.cast h' (Fin.natAdd n₁ i)) := by
      subst h'
      exact Fin.prod_univ_add _
    let f : ℕ × ℕ → ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1)) := fun p =>
      (s ^ (p.1 + p.2) * ε (χ ^ (g - (p.1 + p.2)) * ∏ i, v i)) •
        (evenFst (lam g₁ (n₁ + 1) p.1) * evenSnd (lam g₂ (n₂ + 1) p.2) : evenRing _)
    have hf := sum_range_sum_antidiagonal h f
      (fun p hp => by simp [f, hl.eq_zero g₁ (n₁ + 1) h₁ p.1 hp])
      fun p hp => by simp [f, hl.eq_zero g₂ (n₂ + 1) h₂ p.2 hp]
    rw [if_pos hs, if_pos h₁, if_pos h₂, constantMapClass_apply, map_sum]
    refine (sum_congr rfl fun j _ => ?_).trans (hf.trans ?_)
    · rw [map_smul, ← coe_evenPullback, hl.glueSep g n g₁ n₁ g₂ n₂ h h' h₁ h₂ j]
      simp only [AddSubmonoidClass.coe_finsetSum, smul_sum]
      exact sum_congr rfl fun p hp => by simp only [f, mem_antidiagonal.1 hp]; rfl
    · simp only [constantMapClass_apply, map_sum, map_smul, Fin.prod_univ_castSucc,
        Fin.snoc_castSucc, Fin.snoc_last, sum_mul_sum, smul_mul_smul_comm]
      rw [sum_comm (s := univ), sum_product]
      refine sum_congr rfl fun i hi => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j hj => ?_
      rw [← sum_smul]
      refine congrArg (· • _) ?_
      rw [hv, show g - (i + j) = (g₁ - i) + (g₂ - j) by
        have := mem_range.1 hi; have := mem_range.1 hj; omega, pow_add, pow_add, mul_mul_mul_comm,
        ← sum_trace_mul_trace hη hn b, mul_sum]
      exact sum_congr rfl fun x _ => by simp only [mul_assoc]; ring
  omega_glueNonsep {g g' n} h h₁ {r} b v := by
    subst h
    rw [if_pos (show 2 < 2 * (g' + 1) + n by omega), if_pos h₁, constantMapClass_apply, map_sum,
      sum_range_succ]
    simp only [constantMapClass_apply, map_smul, ← coe_evenPullback,
      hl.glueNonsep _ n g' rfl h₁, hl.eq_zero g' (n + 2) h₁ _ (Nat.lt_succ_self g'),
      ZeroMemClass.coe_zero, smul_zero, add_zero]
    rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    rw [← sum_smul, ← mul_sum, ← map_sum]
    refine congrArg (fun x => (_ * ε x) • _) ?_
    rw [show g' + 1 - j = g' - j + 1 by have := mem_range.1 hj; omega, pow_succ, hχ b, mul_assoc,
      sum_mul, mul_sum]
    exact sum_congr rfl fun x _ => by simp [Fin.prod_univ_castSucc]; ring
  omega_forget {g n} h v := by
    rw [if_pos (show 2 < 2 * g + (n + 1) by omega), if_pos h, constantMapClass_apply,
      constantMapClass_apply, map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul, ← coe_evenPullback, hl.forget g n h j]
    simp [Fin.prod_univ_castSucc]
  omega_three u w := by
    rw [if_pos (by norm_num), constantMapClass_apply]
    simp [hl.zero 0 3 (by norm_num), Fin.prod_univ_three, hη]
  omega_unstable h := if_neg (by omega)

/-- The classes of the theory of the constant maps. -/
theorem omega_constantMapTheory {g n : ℕ} (h : 2 < 2 * g + n) (v : Fin n → A) :
    (constantMapTheory hM hl hη hn hχ s).omega g n v = ∑ j ∈ range (g + 1),
      (s ^ j * ε (χ ^ (g - j) * ∏ i, v i)) • (lam g n j : ComplexCohomology (M.space g n)) := by
  rw [← constantMapClass_apply]
  simp only [constantMapTheory, if_pos h]

omit [FiniteDimensional ℂ A] in
/-- A map obeying the rule of Leibniz differentiates a product factor by factor. -/
theorem leibniz_prod {μ : Module.End ℂ A} (h : ∀ x y, μ (x * y) = μ x * y + x * μ y) {n : ℕ}
    (v : Fin n → A) : μ (∏ i, v i) = ∑ i, ∏ j, Function.update v i (μ (v i)) j := by
  induction n with
  | zero =>
    have h1 := h 1 1
    simp only [mul_one, one_mul] at h1
    simpa using left_eq_add.1 h1
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, h, ih fun i => v i.castSucc, Fin.sum_univ_castSucc, sum_mul]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      rw [Fin.prod_univ_castSucc, Function.update_of_ne (Fin.castSucc_ne_last i).symm]
      congr 1
      refine prod_congr rfl fun j _ => ?_
      exact (Function.update_apply_of_injective v (Fin.castSucc_injective n) i _ j).symm
    · rw [Fin.prod_univ_castSucc, Function.update_self]
      congr 1
      exact prod_congr rfl fun j _ => (Function.update_of_ne (Fin.castSucc_ne_last j) _ _).symm

omit [FiniteDimensional ℂ A] in
/-- Such a map multiplies a power by the exponent times the weight. -/
theorem leibniz_pow {μ : Module.End ℂ A} (h : ∀ x y, μ (x * y) = μ x * y + x * μ y) {δ : ℂ}
    {x : A} (hx : μ x = δ • x) (k : ℕ) : μ (x ^ k) = ((k : ℂ) * δ) • x ^ k := by
  induction k with
  | zero => simpa using h 1 1
  | succ k ih => rw [pow_succ, h, ih, hx, smul_mul_assoc, mul_smul_comm, ← add_smul, Nat.cast_succ,
      add_mul, one_mul]

/-- **The theory of the constant maps is homogeneous** of weight one for a derivation under which
the trace and the Euler class have weight one, whatever the value of the Euler field. -/
theorem isHomogeneous_constantMapTheory {μ : Module.End ℂ A}
    (hμ : ∀ x y, μ (x * y) = μ x * y + x * μ y) (hε : ∀ x, ε (μ x) = ε x) (hμχ : μ χ = χ) (r : A) :
    (constantMapTheory hM hl hη hn hχ s).IsHomogeneous μ 1 r := by
  refine Supplements.isHomogeneous_iff_isPushforward.2 fun g n h v => ?_
  have hd : ∀ j, ComplexCohomology.halfDegree (M.space g n) (lam g n j) =
      (j : ℂ) • (lam g n j : ComplexCohomology (M.space g n)) := fun j => by
    obtain ⟨a, ha⟩ := hl.isPureDegree g n h j
    rw [ha, ComplexCohomology.halfDegree, ComplexCohomology.of, DirectSum.toModule_lof]
    simp [ComplexCohomology.of]
  have hz : (((g : ℂ) - 1) * 1) • (constantMapTheory hM hl hη hn hχ s).omega g n v +
      ∑ i, (constantMapTheory hM hl hη hn hχ s).omega g n (Function.update v i (μ (v i))) -
        ComplexCohomology.halfDegree (M.space g n)
          ((constantMapTheory hM hl hη hn hχ s).omega g n v) = 0 := by
    simp only [omega_constantMapTheory hM hl hη hn hχ s h, map_sum, map_smul, hd]
    rw [sum_comm, smul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_eq_zero fun j hj => ?_
    rw [← sum_smul, smul_smul, smul_smul, ← add_smul, ← sub_smul]
    refine smul_eq_zero.2 (Or.inl ?_)
    rw [← mul_sum, ← map_sum, ← mul_sum, ← leibniz_prod hμ]
    have h1 := hε (χ ^ (g - j) * ∏ i, v i)
    rw [hμ, leibniz_pow hμ (hμχ.trans (one_smul ℂ χ).symm), map_add, smul_mul_assoc, map_smul,
      smul_eq_mul, Nat.cast_sub (Nat.lt_succ_iff.1 (mem_range.1 hj))] at h1
    linear_combination s ^ j * h1
  have hr : (constantMapTheory hM hl hη hn hχ s).omega g (n + 1) (Fin.snoc v r) =
      ComplexCohomology.pullback (M.forget h) (∑ j ∈ range (g + 1),
        (s ^ j * ε (χ ^ (g - j) * ((∏ i, v i) * r))) •
          (lam g n j : ComplexCohomology (M.space g n))) := by
    rw [omega_constantMapTheory hM hl hη hn hχ s (by omega), map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul, ← coe_evenPullback, hl.forget g n h j]
    simp [Fin.prod_univ_castSucc]
  intro γ
  rw [hz, hr, ← map_mul, integral_pullback_forget hM h, zero_mul, map_zero]

end FurtherTheory.CohFT

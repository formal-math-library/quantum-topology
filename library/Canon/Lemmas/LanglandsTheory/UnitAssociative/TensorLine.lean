import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# A product of three factors bracketed as a tensor product has a line in the middle

Let `W` be a graded vector space with an associative product for which functionals on the two
factors multiply.  Then `W` lives in degree zero and has dimension at most one.  More generally
let three graded spaces be multiplied in two bracketings that agree as values of one outer
product for which functionals multiply: the inner product on the left is then proportional to its
first factor, so if functionals multiply along it too the middle factor is a line in degree zero.

## Main results

* `LanglandsTheory.TensorLine.middle_degree_eq_zero`,
  `LanglandsTheory.TensorLine.middle_exists_smul_eq`: three factors;
* `LanglandsTheory.TensorLine.degree_eq_zero` and `LanglandsTheory.TensorLine.exists_smul_eq`:
  an associative product.
-/

universe u v

noncomputable section

namespace LanglandsTheory.TensorLine

variable {K : Type u} [Field K]

section

variable {W : ℤ → Type v} [∀ n, AddCommGroup (W n)] [∀ n, Module K (W n)]

/-- A functional supported in one degree with value one at a non-zero element there. -/
theorem exists_functional {p : ℤ} {a : W p} (ha : a ≠ 0) :
    ∃ φ : ∀ i, W i →ₗ[K] K, φ p a = 1 ∧ ∀ i, i ≠ p → φ i = 0 := by
  classical
  obtain ⟨f, hf⟩ := not_forall.1 fun h => ha ((Module.forall_dual_apply_eq_zero_iff K a).1 h)
  exact ⟨fun i => if h : i = p then h ▸ ((f a)⁻¹ • f) else 0, by simp [inv_mul_cancel₀ hf],
    fun i hi => dif_neg hi⟩

end

section Pair

variable {A B C : ℤ → Type v} [∀ n, AddCommGroup (A n)] [∀ n, Module K (A n)]
  [∀ n, AddCommGroup (B n)] [∀ n, Module K (B n)] [∀ n, AddCommGroup (C n)]
  {m : ∀ p q, A p → B q → C (p + q)}
  (hdet : ∀ (φ : ∀ i, A i →ₗ[K] K) (ψ : ∀ i, B i →ₗ[K] K), ∃ Φ : ∀ n, C n →+ K,
    ∀ p q (a : A p) (b : B q), Φ _ (m p q a b) = φ p a * ψ q b)

include hdet in
/-- A product of non-zero elements is non-zero. -/
theorem mul_ne_zero' {p q : ℤ} {a : A p} {b : B q} (ha : a ≠ 0) (hb : b ≠ 0) :
    m p q a b ≠ 0 := by
  obtain ⟨φ, hφ, -⟩ := exists_functional (K := K) ha
  obtain ⟨ψ, hψ, -⟩ := exists_functional (K := K) hb
  obtain ⟨Φ, hΦ⟩ := hdet φ ψ
  intro h
  have h1 := hΦ p q a b
  rw [h, map_zero, hφ, hψ, one_mul] at h1
  exact zero_ne_one h1

end Pair

section Three

variable {K' : Type u} [Field K'] {A B C Q R S : ℤ → Type v}
  [∀ n, AddCommGroup (A n)] [∀ n, Module K (A n)] [∀ n, AddCommGroup (B n)] [∀ n, Module K (B n)]
  [∀ n, AddCommGroup (Q n)] [∀ n, Module K' (Q n)]
  [∀ n, AddCommGroup (R n)] [∀ n, Module K' (R n)] [∀ n, AddCommGroup (S n)]
  {m₁ : ∀ p q, A p → B q → Q (p + q)} {m : ∀ p q, Q p → R q → S (p + q)}
  (hdet₁ : ∀ (φ : ∀ i, A i →ₗ[K] K) (ψ : ∀ i, B i →ₗ[K] K), ∃ Φ : ∀ n, Q n →+ K,
    ∀ p q (a : A p) (b : B q), Φ _ (m₁ p q a b) = φ p a * ψ q b)
  (hdet : ∀ (φ : ∀ i, Q i →ₗ[K'] K') (ψ : ∀ i, R i →ₗ[K'] K'), ∃ Φ : ∀ n, S n →+ K',
    ∀ p q (a : Q p) (b : R q), Φ _ (m p q a b) = φ p a * ψ q b)
  (α : ∀ n, A n →+ Q n) (γ : ∀ n, C n → R n) (β : ∀ p q, B p → C q → R (p + q))
  (heq : ∀ p q r (a : A p) (b : B q) (c : C r),
    (⟨_, m _ r (m₁ p q a b) (γ r c)⟩ : Σ n, S n) = ⟨_, m p _ (α p a) (β q r b c)⟩)

omit [∀ n, Module K (A n)] [∀ n, AddCommGroup (B n)] [∀ n, Module K (B n)] in
include hdet heq in
/-- Products of functionals on the two bracketings agree. -/
theorem functional_mul_eq (φ : ∀ i, Q i →ₗ[K'] K') (ψ : ∀ i, R i →ₗ[K'] K') {p q r : ℤ} (a : A p)
    (b : B q) (c : C r) :
    φ (p + q) (m₁ p q a b) * ψ r (γ r c) = φ p (α p a) * ψ (q + r) (β q r b c) := by
  obtain ⟨Φ, hΦ⟩ := hdet φ ψ
  rw [← hΦ, ← hΦ]
  exact congrArg (fun x : Σ n, S n => Φ x.1 x.2) (heq p q r a b c)

include hdet₁ hdet heq in
/-- **The middle factor lives in degree zero.** -/
theorem middle_degree_eq_zero {p q r : ℤ} {a : A p} (ha : a ≠ 0) {c : C r} (hc : γ r c ≠ 0)
    {b : B q} (hb : b ≠ 0) : q = 0 := by
  by_contra hq
  obtain ⟨φ, hφ, hφ'⟩ := exists_functional (K := K') (mul_ne_zero' hdet₁ ha hb)
  obtain ⟨ψ, hψ, -⟩ := exists_functional (K := K') hc
  have h := functional_mul_eq hdet α γ β heq φ ψ a b c
  rw [hφ, hψ, hφ' p (by omega), one_mul, LinearMap.zero_apply, zero_mul] at h
  exact one_ne_zero h

include hdet₁ hdet heq in
/-- **The middle factor has dimension at most one.**  The inner product is proportional to the
image of its first factor, so it cannot separate two independent second factors. -/
theorem middle_exists_smul_eq {p r : ℤ} {a : A p} (ha : a ≠ 0) {c : C r} (hc : γ r c ≠ 0)
    (hα : ∀ (s : K') (x : A p), ∃ t : K, α p (t • x) = s • α p x) {b : B 0} (hb : b ≠ 0)
    (b' : B 0) : ∃ t : K, t • b = b' := by
  classical
  obtain ⟨ψ, hψ, -⟩ := exists_functional (K := K') hc
  let w : B 0 → K' := fun y => ψ (0 + r) (β 0 r y c)
  have key : ∀ (n : ℤ) (z : Q n) (z' : Q p), n = p →
      (∀ φ : ∀ i, Q i →ₗ[K'] K', φ n z = φ p z') → (⟨n, z⟩ : Σ i, Q i) = ⟨p, z'⟩ := by
    rintro n z z' rfl h
    refine congrArg (Sigma.mk n) (sub_eq_zero.1
      ((Module.forall_dual_apply_eq_zero_iff K' _).1 fun f => ?_))
    have e := h (fun i => if hi : i = n then hi ▸ f else 0)
    rw [show (if hi : n = n then hi ▸ f else 0) = f from dif_pos rfl] at e
    rw [map_sub, e, sub_self]
  have hprop : ∀ (x : A p) (y : B 0),
      (⟨_, m₁ p 0 x y⟩ : Σ i, Q i) = ⟨p, w y • α p x⟩ := fun x y =>
    key _ _ _ (add_zero p) fun φ => by
      have h := functional_mul_eq hdet α γ β heq φ ψ x y c
      rw [hψ, mul_one] at h
      rw [h, map_smul, smul_eq_mul, mul_comm]
  obtain ⟨f, hf, -⟩ := exists_functional (K := K) hb
  refine ⟨f 0 b', (sub_eq_zero.1 (by_contra fun hy => ?_)).symm⟩
  let y := b' - f 0 b' • b
  have hfy : f 0 y = 0 := by simp [y, hf]
  obtain ⟨t, ht⟩ := hα (w y) a
  obtain ⟨t', ht'⟩ := hα (w b) a
  have hy' : w y • α p a ≠ 0 := fun h0 => mul_ne_zero' hdet₁ ha hy
    ((congrArg (fun z : Σ i, Q i => z.2 = 0) (hprop a y)).mpr h0)
  have hta : t ≠ 0 := fun h0 => hy' (by rw [← ht, h0, zero_smul, map_zero])
  obtain ⟨g, hg, -⟩ := exists_functional (K := K) (a := t • a) (smul_ne_zero hta ha)
  obtain ⟨Φ, hΦ⟩ := hdet₁ g f
  have hswap : (⟨_, m₁ p 0 (t • a) b⟩ : Σ i, Q i) = ⟨_, m₁ p 0 (t' • a) y⟩ := by
    rw [hprop, hprop, ht, ht', smul_comm]
  have h := (hΦ p 0 (t • a) b).symm.trans
    ((congrArg (fun z : Σ i, Q i => Φ z.1 z.2) hswap).trans (hΦ p 0 (t' • a) y))
  rw [hg, hf, hfy, mul_zero, one_mul] at h
  exact one_ne_zero h

end Three

variable {W : ℤ → Type v} [∀ n, AddCommGroup (W n)] [∀ n, Module K (W n)]
  {m : ∀ p q, W p → W q → W (p + q)}
  (hdet : ∀ φ ψ : ∀ i, W i →ₗ[K] K, ∃ Φ : ∀ n, W n →+ K,
    ∀ p q (a : W p) (b : W q), Φ _ (m p q a b) = φ p a * ψ q b)
  (hassoc : ∀ p q r (a : W p) (b : W q) (c : W r),
    (⟨_, m _ r (m p q a b) c⟩ : Σ n, W n) = ⟨_, m p _ a (m q r b c)⟩)

include hdet hassoc in
/-- **The space lives in degree zero.** -/
theorem degree_eq_zero {q : ℤ} {b : W q} (hb : b ≠ 0) : q = 0 :=
  middle_degree_eq_zero hdet hdet (fun _ => AddMonoidHom.id _) (fun _ x => x) m hassoc hb hb hb

include hdet hassoc in
/-- **Degree zero has dimension at most one.** -/
theorem exists_smul_eq {a : W 0} (ha : a ≠ 0) (b : W 0) : ∃ c : K, c • a = b :=
  middle_exists_smul_eq hdet hdet (fun _ => AddMonoidHom.id _) (fun _ x => x) m hassoc ha ha
    (fun s _ => ⟨s, rfl⟩) ha b

end LanglandsTheory.TensorLine

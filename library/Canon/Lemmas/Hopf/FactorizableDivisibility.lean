/-
Divisibility of the dimension of a semisimple factorizable Hopf algebra by the squares of the
dimensions of its simple modules.
-/
import Canon.Hopf.Ribbon
import Canon.Lemmas.Hopf.BlockTrace
import Canon.Lemmas.Hopf.DrinfeldMapTrace
import Canon.Lemmas.Hopf.Maschke
import Canon.Lemmas.Hopf.SplitTraceForm
import Mathlib.Algebra.Algebra.Rat
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Simple modules of semisimple factorizable Hopf algebras

Let `A` be a finite-dimensional semisimple factorizable Hopf algebra with `S² = id` over an
algebraically closed field of characteristic zero, with blocks of sizes `d i` and normalised
integral `Λ`. For a trace form `p` let `ω i (p)` be the scalar of `F p = (id ⊗ p)(R₂₁ R)` in the
block `i`, where `t i` is the trace of that block. Then

* the `ω i (t j)` span a subring of `k` that is finitely generated as a group, so they are
  algebraic integers;
* the trace forms `t i`, `t j ∘ S` are dual for `(p, q) ↦ (p * q) Λ`;
* the trace form `p` whose image is the `i`th central idempotent has `n p(Λ) = (d i)²` and
  `1 = p(Λ) ∑ j, ω i (t j ∘ S) ω i (t j)`.

So `n / (d i)²` is an algebraic integer and `(d i)²` divides `n = dim A`
(`Hopf.IsFactorizable.sq_finrank_dvd`).
-/

open TensorProduct Coalgebra HopfAlgebra SplitAlgebra WithConv

namespace Hopf

variable {k A ι : Type*} [Field k] [Ring A] [HopfAlgebra k A] {d : ι → ℕ}

/-- A natural number divides another one when their quotient in a field of characteristic zero
is an algebraic integer. -/
theorem dvd_of_isIntegral_div [CharZero k] {m n : ℕ} (hm : m ≠ 0)
    (h : IsIntegral ℤ ((n : k) / (m : k))) : m ∣ n := by
  have h' : IsIntegral ℤ ((n : ℚ) / (m : ℚ)) := by
    rw [← isIntegral_algebraMap_iff (A := ℚ) (B := k) (algebraMap ℚ k).injective]
    simpa using h
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 h'
  have hz' : (z : ℚ) * (m : ℚ) = (n : ℚ) := by
    have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
    rw [show (z : ℚ) = (n : ℚ) / (m : ℚ) by simpa using hz]
    field_simp
  have : (m : ℤ) ∣ (n : ℤ) := ⟨z, by rw [mul_comm]; exact_mod_cast hz'.symm⟩
  exact_mod_cast this

variable [Fintype ι] [DecidableEq ι] [∀ i, NeZero (d i)]
  (e : A ≃ₐ[k] Π i, Matrix (Fin (d i)) (Fin (d i)) k)

omit [Fintype ι] in
/-- The orthogonality of the block traces: `(t a * (t b ∘ S)) Λ = δ a b` for a left integral `Λ`
of counit one. -/
theorem convMul_blockTrace_antipode_apply {Λ : A} (hΛ : ∀ x, x * Λ = counit (R := k) x • Λ)
    (h1 : counit (R := k) Λ = 1) (a b : ι) :
    (toConv (blockTrace e a) * toConv (blockTrace e b ∘ₗ antipode k)).ofConv Λ =
      if a = b then 1 else 0 := by
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl]
    exact convMul_trace_antipode_apply_integral (blockHom e a) (fun M =>
      ⟨e.symm (Pi.single a M), by
        rw [blockHom_apply, AlgEquiv.apply_symm_apply, Pi.single_eq_same]⟩)
      hΛ h1
  · rw [if_neg hab, LinearMap.convMul_apply]
    -- a central idempotent separates the two blocks
    let P : A := e.symm (Pi.single a 1)
    have h := congrArg (fun W => LinearMap.mul' k k (TensorProduct.map (blockTrace e a)
      (blockTrace e b) W)) (tmul_one_mul_lTensor_antipode_comul hΛ P)
    have hP : ∀ x, blockTrace e a (P * x) = blockTrace e a x := fun x => by
      simp [P, blockTrace_apply, blockHom_apply]
    have hP' : ∀ x, blockTrace e b (x * P) = 0 := fun x => by
      simp [P, blockTrace_apply, blockHom_apply, Pi.single_eq_of_ne (Ne.symm hab)]
    conv_lhs => rw [← (ℛ k Λ).eq]
    rw [← (ℛ k Λ).eq] at h
    simpa [map_sum, Finset.mul_sum, Finset.sum_mul, hP, hP'] using h

/-- The coefficients of a trace form in the basis of block traces are its pairings with the
traces composed with the antipode. -/
theorem convMul_traceForm_antipode_apply {Λ : A}
    (hΛ : ∀ x, x * Λ = counit (R := k) x • Λ) (h1 : counit (R := k) Λ = 1)
    {p : Module.Dual k A} (hp : ∀ x y, p (x * y) = p (y * x)) (b : ι) :
    (toConv p * toConv (blockTrace e b ∘ₗ antipode k)).ofConv Λ =
      p (blockUnit e b) := by
  let L : Module.Dual k A →ₗ[k] k := LinearMap.applyₗ (comul (R := k) Λ) ∘ₗ
    LinearMap.llcomp k _ _ _ (LinearMap.mul' k k) ∘ₗ
      (TensorProduct.mapBilinear (RingHom.id k) A A k k).flip (blockTrace e b ∘ₗ antipode k)
  have hL : ∀ q : Module.Dual k A, L q =
      (toConv q * toConv (blockTrace e b ∘ₗ antipode k)).ofConv Λ :=
    fun q => rfl
  rw [← hL]
  conv_lhs => rw [eq_sum_smul_blockTrace e hp]
  rw [map_sum]
  simp only [map_smul]
  simp only [hL, smul_eq_mul, convMul_blockTrace_antipode_apply e hΛ h1]
  simp

variable {R : A ⊗[k] A}

/-- The scalars of the images of the block traces in a block are algebraic integers. -/
theorem isIntegral_blockHom_contractSnd (hR : IsUniversalRMatrix k R)
    (hS : ∀ x : A, antipode k (antipode k x) = x) (i j : ι) :
    IsIntegral ℤ
      (blockHom e i (contractSnd k (TensorProduct.comm k A A R * R) (blockTrace e j)) 0 0) := by
  set Q := TensorProduct.comm k A A R * R with hQ
  let c : ι → k := fun j => blockHom e i (contractSnd k Q (blockTrace e j)) 0 0
  let M : Submodule ℤ k := Submodule.span ℤ (Set.range c)
  have hsum : ∀ p : Module.Dual k A, (∀ x y, p (x * y) = p (y * x)) →
      (∀ l, ∃ N : ℤ, p (blockUnit e l) = (N : k)) →
        blockHom e i (contractSnd k Q p) 0 0 ∈ M := by
    intro p hp hint
    rw [eq_sum_smul_blockTrace e hp]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Submodule.sum_mem _ fun l _ => ?_
    obtain ⟨N, hN⟩ := hint l
    rw [hN, ← zsmul_eq_mul]
    exact Submodule.smul_mem _ N (Submodule.subset_span ⟨l, rfl⟩)
  have hone : (1 : k) ∈ M := by
    have h := hsum (counit (R := k) (A := A)) (fun x y => by simp [mul_comm])
      (exists_intCast_counit e)
    rwa [hR.contractSnd_monodromy_counit, map_one, Matrix.one_apply_eq] at h
  have hmul : ∀ x y, x ∈ M → y ∈ M → x * y ∈ M := by
    intro x y hx hy
    induction hx using Submodule.span_induction with
    | zero => simp
    | add u v _ _ hu hv => rw [add_mul]; exact M.add_mem hu hv
    | smul n u _ hu => rw [smul_mul_assoc]; exact M.smul_mem n hu
    | mem u hu =>
      induction hy using Submodule.span_induction with
      | zero => simp
      | add v w _ _ hv hw => rw [mul_add]; exact M.add_mem hv hw
      | smul n v _ hv => rw [mul_smul_comm]; exact M.smul_mem n hv
      | mem v hv =>
        obtain ⟨a, rfl⟩ := hu
        obtain ⟨b, rfl⟩ := hv
        have hb : ∀ x, contractSnd k Q (blockTrace e b) * x =
            x * contractSnd k Q (blockTrace e b) :=
          fun x => (hR.contractSnd_monodromy_comm hS (blockTrace_mul_comm e b) x).symm
        have h := hsum _
          (traceForm_convMul (blockTrace_mul_comm e a) (blockTrace_mul_comm e b))
          (fun l => exists_intCast_convMul e a b l)
        rw [hR.contractSnd_monodromy_convMul hS _ (blockTrace_mul_comm e b), map_mul,
          blockHom_eq_scalar e hb i] at h
        simpa [c, mul_comm] using h
  refine IsIntegral.of_mem_of_fg (M.toSubalgebra hone hmul) ?_ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [Submodule.toSubalgebra_toSubmodule]
  exact Submodule.fg_span (Set.finite_range c)

include e in
/-- The key equation: for every block, the dimension divided by the square of the size of the
block is an algebraic integer. -/
theorem isIntegral_finrank_div_sq_block [CharZero k] (hR : IsFactorizable k R)
    (hS : ∀ x : A, antipode k (antipode k x) = x) {Λ : A}
    (hΛ : ∀ x, x * Λ = counit (R := k) x • Λ) (hΛ' : ∀ x, Λ * x = counit (R := k) x • Λ)
    (h1 : counit (R := k) Λ = 1) (i : ι) :
    IsIntegral ℤ ((Module.finrank k A : k) / ((d i ^ 2 : ℕ) : k)) := by
  set Q := TensorProduct.comm k A A R * R with hQ
  have hinj : Function.Injective (contractSnd k Q) := hR.bijective.1
  have hcen : ∀ p : Module.Dual k A, (∀ x y, p (x * y) = p (y * x)) → ∀ a,
      contractSnd k Q p * a = a * contractSnd k Q p :=
    fun p hp a => (hR.toIsUniversalRMatrix.contractSnd_monodromy_comm hS hp a).symm
  have hext : ∀ z z' : A, (∀ a, z * a = a * z) → (∀ a, z' * a = a * z') →
      (∀ j, blockHom e j z 0 0 = blockHom e j z' 0 0) → z = z' := by
    intro z z' hz hz' h
    refine ext_blockHom e fun j => ?_
    rw [blockHom_eq_scalar e hz, blockHom_eq_scalar e hz', h j]
  let sum : (ι → k) →ₗ[k] Module.Dual k A := Fintype.linearCombination k (blockTrace e)
  have hsum_tr : ∀ c x y, sum c (x * y) = sum c (y * x) := by
    intro c x y
    simp [sum, Fintype.linearCombination_apply, blockTrace_mul_comm e _ x y]
  let G : (ι → k) →ₗ[k] (ι → k) := LinearMap.pi (fun j =>
    Matrix.entryLinearMap k k 0 0 ∘ₗ (blockHom e j).toLinearMap) ∘ₗ contractSnd k Q ∘ₗ sum
  have hG : ∀ c j, G c j = blockHom e j (contractSnd k Q (sum c)) 0 0 := fun c j => rfl
  have hGinj : Function.Injective G := by
    refine (injective_iff_map_eq_zero G).2 fun c hc => ?_
    have h0 : contractSnd k Q (sum c) = 0 :=
      hext _ 0 (hcen _ (hsum_tr c)) (fun a => by simp)
        (fun j => by rw [← hG, hc]; simp)
    have hz : sum c = 0 := hinj (by rw [h0, map_zero])
    funext l
    have h := LinearMap.congr_fun hz (blockUnit e l)
    simpa [sum, Fintype.linearCombination_apply, blockTrace_blockUnit] using h
  have hGsurj := LinearMap.injective_iff_surjective.1 hGinj
  obtain ⟨c, hc⟩ := hGsurj (Pi.single i 1)
  obtain ⟨c₀, hc₀⟩ := hGsurj fun j => blockHom e j Λ 0 0
  set p := sum c
  set p₀ := sum c₀
  have hp : ∀ x y, p (x * y) = p (y * x) := hsum_tr c
  have hp₀ : ∀ x y, p₀ (x * y) = p₀ (y * x) := hsum_tr c₀
  have hΛc : ∀ a, Λ * a = a * Λ := fun a => by rw [hΛ, hΛ']
  have hFp₀ : contractSnd k Q p₀ = Λ :=
    hext _ _ (hcen _ hp₀) hΛc fun j => by rw [← hG, hc₀]
  have hFp : ∀ j, blockHom e j (contractSnd k Q p) 0 0 = (if j = i then 1 else 0 : k) := by
    intro j
    rw [← hG, hc, Pi.single_apply]
  -- the forms `p` and `p₀` are eigenvectors of the convolution by trace forms
  have hmulp : ∀ q : Module.Dual k A, (∀ x y, q (x * y) = q (y * x)) →
      (toConv p * toConv q).ofConv =
        blockHom e i (contractSnd k Q q) 0 0 • p := by
    intro q hq
    refine hinj ?_
    rw [hR.toIsUniversalRMatrix.contractSnd_monodromy_convMul hS _ hq, map_smul, ← hQ]
    refine hext _ _ (fun a => by rw [mul_assoc, hcen q hq, ← mul_assoc, hcen p hp, mul_assoc])
      (fun a => by rw [smul_mul_assoc, mul_smul_comm, hcen p hp]) fun j => ?_
    rw [map_mul, blockHom_eq_scalar e (hcen q hq) j, map_smul]
    simp only [mul_smul_comm, mul_one, Matrix.smul_apply, smul_eq_mul, hFp]
    split_ifs with hji
    · subst hji; simp
    · simp
  have hmulp₀ : ∀ q : Module.Dual k A, (∀ x y, q (x * y) = q (y * x)) →
      (toConv p₀ * toConv q).ofConv = q 1 • p₀ := by
    intro q hq
    refine hinj ?_
    rw [hR.toIsUniversalRMatrix.contractSnd_monodromy_convMul hS _ hq, map_smul, ← hQ, hFp₀,
      hΛ', hR.toIsUniversalRMatrix.counit_contractSnd_monodromy]
  have hcoef : ∀ j, p (blockUnit e j) =
      blockHom e i (contractSnd k Q (blockTrace e j ∘ₗ antipode k)) 0 0 * p Λ := by
    intro j
    rw [← convMul_traceForm_antipode_apply e hΛ h1 hp j,
      hmulp _ (traceForm_comp_antipode (blockTrace_mul_comm e j))]
    simp
  have hcoef₀ : ∀ j, p₀ (blockUnit e j) = (d j : k) * p₀ Λ := by
    intro j
    rw [← convMul_traceForm_antipode_apply e hΛ h1 hp₀ j,
      hmulp₀ _ (traceForm_comp_antipode (blockTrace_mul_comm e j))]
    simp [antipode_one, blockTrace_one]
  have hn : (Module.finrank k A : k) = ∑ j, (d j : k) * (d j : k) := by
    rw [e.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
    simp [Module.finrank_matrix]
  -- `n p₀(Λ) = 1` and `n p(Λ) = (d i)²`
  have hτ₀ : p₀ Λ * (Module.finrank k A : k) = 1 := by
    have h := hR.toIsUniversalRMatrix.counit_contractSnd_monodromy p₀
    rw [← hQ, hFp₀, h1, eq_sum_smul_blockTrace e hp₀] at h
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hcoef₀,
      blockTrace_one] at h
    rw [h, hn, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hτ : p Λ * (Module.finrank k A : k) = ((d i ^ 2 : ℕ) : k) := by
    have h : p Λ = p₀ Λ * ∑ j, (d j : k) * blockTrace e j (contractSnd k Q p) := by
      conv_lhs => rw [← hFp₀, hQ, IsUniversalRMatrix.apply_contractSnd_monodromy_symm hp hp₀,
        eq_sum_smul_blockTrace e hp₀]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hcoef₀, ← hQ,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h' : ∀ j, blockTrace e j (contractSnd k Q p) = if j = i then (d j : k) else 0 := by
      intro j
      rw [blockTrace_apply, blockHom_eq_scalar e (hcen p hp) j, hFp]
      split <;> simp
    rw [h, mul_right_comm, hτ₀]
    simp [h', sq]
  -- the expansion of `F p` in the block `i`
  have hone : p Λ * ∑ j, blockHom e i (contractSnd k Q (blockTrace e j ∘ₗ antipode k)) 0 0 *
      blockHom e i (contractSnd k Q (blockTrace e j)) 0 0 = 1 := by
    have h := hFp i
    rw [if_pos rfl, eq_sum_smul_blockTrace e hp] at h
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hcoef] at h
    rw [← h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hd : ((d i ^ 2 : ℕ) : k) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero _ (NeZero.ne (d i)))
  have heq : (Module.finrank k A : k) / ((d i ^ 2 : ℕ) : k) =
      ∑ j, blockHom e i (contractSnd k Q (blockTrace e j ∘ₗ antipode k)) 0 0 *
        blockHom e i (contractSnd k Q (blockTrace e j)) 0 0 := by
    rw [div_eq_iff hd, ← hτ, ← mul_assoc, mul_comm _ (p Λ), hone, one_mul]
  rw [heq]
  refine IsIntegral.sum _ fun j _ => IsIntegral.mul ?_
    (isIntegral_blockHom_contractSnd e hR.toIsUniversalRMatrix hS i j)
  rw [eq_sum_smul_blockTrace e (traceForm_comp_antipode (blockTrace_mul_comm e j))]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine IsIntegral.sum _ fun l _ => ?_
  obtain ⟨N, hN⟩ := exists_intCast_antipode e j l
  rw [LinearMap.comp_apply, hN]
  exact (isIntegral_algebraMap (R := ℤ) (x := N)).mul
    (isIntegral_blockHom_contractSnd e hR.toIsUniversalRMatrix hS i l)

/-- In a finite-dimensional semisimple factorizable Hopf algebra with involutive antipode over
an algebraically closed field of characteristic zero, the square of the dimension of every
simple module divides the dimension of the algebra. -/
theorem IsFactorizable.sq_finrank_dvd {k A : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [Ring A] [HopfAlgebra k A] [FiniteDimensional k A] [IsSemisimpleRing A] {R : A ⊗[k] A}
    (hR : IsFactorizable k R) (hS : ∀ x : A, antipode k (antipode k x) = x)
    (V : Type*) [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
    [IsSimpleModule A V] : Module.finrank k V ^ 2 ∣ Module.finrank k A := by
  classical
  obtain ⟨m, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed k A
  obtain ⟨Λ, hΛ, hΛ', h1⟩ := exists_integral_of_isSemisimpleRing (Bialgebra.counitAlgHom k A)
  obtain ⟨i, hi⟩ := exists_finrank_eq e V
  rw [hi]
  exact dvd_of_isIntegral_div (k := k) (pow_ne_zero _ (NeZero.ne (d i)))
    (isIntegral_finrank_div_sq_block e hR hS hΛ hΛ' h1 i)

end Hopf

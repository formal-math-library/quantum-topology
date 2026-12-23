/-
The symmetrization map of a Lie superalgebra on products of homogeneous elements.
-/
import Canon.Lemmas.LieSuper.SymmetrizationEquivariance

/-!
# The symmetrization map as a signed average

For homogeneous elements `y₀, …, yₙ₋₁` of a Lie superalgebra `g`, the symmetrization map
`χ : S(g) → U(g)` sends `y₀ ⋯ yₙ₋₁` to the average, over all orders, of the products of the `yᵢ`
in `U(g)`, each with the sign by which the product in that order differs from `y₀ ⋯ yₙ₋₁` in
`S(g)`: a factor `-1` for every two odd elements that change their order.

* `LieSuper.symmetrization_prod_eq_signed_average`: the formula.
-/

namespace LieSuper

open UniversalEnveloping SuperSymmetricAlgebra

variable {k : Type*} {L : Type*} [Field k] [CharZero k] [AddCommGroup L] [Module k L]
  {g : LieSuperalgebraB k L}

omit [CharZero k] in
/-- The powers of the parity operator on homogeneous elements. -/
theorem parityOperator_pow_apply_of_mem {j : ZMod 2} {z : L} (hz : z ∈ g.part j) (m : ℕ) :
    (g.parityOperator ^ m) z = (-1 : k) ^ (m * j.val) • z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul]
    change _ • parityOperator g.part g.isCompl z = _
    rw [parityOperator_apply_of_mem g.part g.isCompl hz, smul_smul, ← pow_add]
    congr 2
    ring

omit [CharZero k] in
/-- The convolution at `y * u` for a homogeneous `y` of degree `j`. -/
theorem convolve_ι_mul_of_mem {A : Type*} [Ring A] [Algebra k A]
    (f h : UniversalEnveloping g →ₗ[k] A) {j : ZMod 2} {y : L} (hy : y ∈ g.part j)
    (u : UniversalEnveloping g) :
    convolve g f h (UniversalEnveloping.ι g y * u) =
      convolve g (f ∘ₗ LinearMap.mulLeft k (UniversalEnveloping.ι g y)) h u +
        convolve g (f ∘ₗ (parityHom g).toLinearMap ^ j.val)
          (h ∘ₗ LinearMap.mulLeft k (UniversalEnveloping.ι g y)) u := by
  rw [convolve_apply, convolve_apply, convolve_apply, comul_ι_mul hy, map_add, map_add,
    ← LinearMap.comp_apply (TensorProduct.map f h), ← TensorProduct.map_comp,
    ← LinearMap.comp_apply (TensorProduct.map f h), ← TensorProduct.map_comp, LinearMap.comp_id]

omit [CharZero k] in
/-- For a linear map `φ` on `g`, read as a map on `U(g)` that vanishes off degree one, the
convolution of `φ` and `h` at a product `y₀ ⋯ yₘ` of homogeneous elements of `g` is the sum over
`i` of `φ (yᵢ)` times the value of `h` at the product without `yᵢ`, with the sign of moving `yᵢ` to
the front. -/
theorem convolve_linearPart_prod_of_mem {A : Type*} [Ring A] [Algebra k A] (hg : g.bracket = 0)
    (φ : L →ₗ[k] A) (h : UniversalEnveloping g →ₗ[k] A) (m : ℕ) (p : Fin (m + 1) → ZMod 2)
    (y : Fin (m + 1) → L) (hy : ∀ i, y i ∈ g.part (p i)) :
    convolve g (φ ∘ₗ UniversalEnveloping.linearPart g hg) h
        (List.ofFn fun i => UniversalEnveloping.ι g (y i)).prod =
      ∑ i : Fin (m + 1), (∏ j : Fin m, if i.succAbove j < i then
          (-1 : k) ^ ((p i).val * (p (i.succAbove j)).val) else 1) •
        (φ (y i) * h (List.ofFn fun j => UniversalEnveloping.ι g (y (i.succAbove j))).prod) := by
  have hfirst : ∀ (φ : L →ₗ[k] A) (h : UniversalEnveloping g →ₗ[k] A) (x : L)
      (v : UniversalEnveloping g),
      convolve g ((φ ∘ₗ UniversalEnveloping.linearPart g hg) ∘ₗ
        LinearMap.mulLeft k (UniversalEnveloping.ι g x)) h v = φ x * h v := by
    intro φ h x v
    have e : (φ ∘ₗ UniversalEnveloping.linearPart g hg) ∘ₗ
        LinearMap.mulLeft k (UniversalEnveloping.ι g x) =
        LinearMap.mulLeft k (φ x) ∘ₗ (Algebra.linearMap k A ∘ₗ (counit g).toLinearMap) := by
      ext w
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply,
        Algebra.linearMap_apply]
      rw [linearPart_ι_mul_eq_counit_smul, map_smul, Algebra.smul_def]
      exact Algebra.commutes _ _
    rw [e, convolve_mulLeft_comp, counit_convolve]
  have hpar : ∀ (φ : L →ₗ[k] A) (n : ℕ), (φ ∘ₗ UniversalEnveloping.linearPart g hg) ∘ₗ
      (parityHom g).toLinearMap ^ n = (φ ∘ₗ g.parityOperator ^ n) ∘ₗ
        UniversalEnveloping.linearPart g hg := by
    intro φ n
    ext w
    simp only [LinearMap.comp_apply, linearPart_parityHom_pow]
  induction m generalizing h φ with
  | zero =>
    rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
      convolve_ι_mul_of_mem _ _ (hy 0), hfirst, convolve_one, hpar, LinearMap.comp_apply,
      linearPart_one, map_zero, zero_mul, add_zero, Fin.sum_univ_one, List.ofFn_zero,
      List.prod_nil, Finset.univ_eq_empty, Finset.prod_empty, one_smul]
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, convolve_ι_mul_of_mem _ _ (hy 0), hfirst, hpar,
      ih (φ := φ ∘ₗ g.parityOperator ^ (p 0).val)
        (h := h ∘ₗ LinearMap.mulLeft k (UniversalEnveloping.ι g (y 0)))
        (p := fun i => p i.succ) (y := fun i => y i.succ) (hy := fun i => hy i.succ)]
    conv_rhs => rw [Fin.sum_univ_succ]
    congr 1
    · simp
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      parityOperator_pow_apply_of_mem (hy j.succ), map_smul, smul_mul_assoc, smul_smul,
      List.ofFn_succ (n := m), List.prod_cons, Fin.prod_univ_succ]
    simp only [Fin.succ_succAbove_zero, Fin.succ_succAbove_succ, Fin.succ_lt_succ_iff,
      Fin.succ_pos, if_true]
    rw [mul_comm (p 0).val, mul_comm (Finset.prod _ _)]

/-- Moving the factor `yᵢ` of a product of homogeneous elements in the symmetric algebra to the
front. -/
theorem SuperSymmetricAlgebra.ι_mul_prod_of_mem (n : ℕ) (p : Fin (n + 1) → ZMod 2)
    (y : Fin (n + 1) → L) (hy : ∀ i, y i ∈ g.part (p i)) (i : Fin (n + 1)) :
    SuperSymmetricAlgebra.ι g (y i) *
        (List.ofFn fun j => SuperSymmetricAlgebra.ι g (y (i.succAbove j))).prod =
      (∏ j : Fin n, if i.succAbove j < i then
          (-1 : k) ^ ((p i).val * (p (i.succAbove j)).val) else 1) •
        (List.ofFn fun j => SuperSymmetricAlgebra.ι g (y j)).prod := by
  induction n with
  | zero =>
    rw [Fin.fin_one_eq_zero i]
    simp
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp [List.ofFn_succ]
    | succ i =>
      rw [List.ofFn_succ, List.prod_cons, ← mul_assoc, Fin.succ_succAbove_zero,
        SuperSymmetricAlgebra.ι_mul_ι (hy i.succ) (hy 0), smul_mul_assoc, mul_assoc]
      simp only [Fin.succ_succAbove_succ]
      rw [ih (fun j => p j.succ) (fun j => y j.succ) (fun j => hy j.succ) i, mul_smul_comm,
        smul_smul, Fin.prod_univ_succ]
      simp only [Fin.succ_succAbove_zero, Fin.succ_succAbove_succ, Fin.succ_lt_succ_iff,
        Fin.succ_pos, if_true]
      rw [List.ofFn_succ (n := n + 1), List.prod_cons]

omit [CharZero k] in
/-- The sign of an order of `n + 1` homogeneous elements: the sign of moving the first of them to
the front times the sign of the order of the others. -/
theorem prod_inversions_fin_succ (n : ℕ) (p : Fin (n + 1) → ZMod 2) (i : Fin (n + 1))
    (τ : Equiv.Perm (Fin n)) :
    (∏ a, ∏ b, if a < b ∧ (i.cycleRange.symm * Equiv.Perm.decomposeFin.symm (0, τ)) b <
          (i.cycleRange.symm * Equiv.Perm.decomposeFin.symm (0, τ)) a then
        (-1 : k) ^ ((p ((i.cycleRange.symm * Equiv.Perm.decomposeFin.symm (0, τ)) a)).val *
          (p ((i.cycleRange.symm * Equiv.Perm.decomposeFin.symm (0, τ)) b)).val) else 1) =
      (∏ j : Fin n, if i.succAbove j < i then
          (-1 : k) ^ ((p i).val * (p (i.succAbove j)).val) else 1) *
        ∏ a, ∏ b, if a < b ∧ τ b < τ a then
          (-1 : k) ^ ((p (i.succAbove (τ a))).val * (p (i.succAbove (τ b))).val) else 1 := by
  rw [Fin.prod_univ_succ]
  simp only [Fin.prod_univ_succ, Equiv.Perm.mul_apply, Equiv.Perm.decomposeFin_symm_apply_zero,
    Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply,
    Fin.cycleRange_symm_zero, Fin.cycleRange_symm_succ, lt_self_iff_false, false_and, if_false,
    one_mul, Fin.succ_pos, true_and, Fin.not_lt_zero, Fin.succ_lt_succ_iff,
    i.strictMono_succAbove.lt_iff_lt]
  congr 1
  exact Equiv.prod_comp τ fun j => if i.succAbove j < i then
    (-1 : k) ^ ((p i).val * (p (i.succAbove j)).val) else 1

/-- **The symmetrization map is the signed average over all orders.**  Let `y₀, …, yₙ₋₁` be
homogeneous elements of `g`, of degrees `p₀, …, pₙ₋₁`.  For a permutation `σ` let `ε σ` be `-1` to
the number of pairs of odd elements whose order it changes.  Then `y_σ(0) ⋯ y_σ(n-1)` is
`ε σ • y₀ ⋯ yₙ₋₁` in the symmetric algebra, and the symmetrization map sends `y₀ ⋯ yₙ₋₁` to the
average over `σ` of the products `ε σ • y_σ(0) ⋯ y_σ(n-1)` in `U(g)`. -/
theorem symmetrization_prod_eq_signed_average (n : ℕ) (p : Fin n → ZMod 2) (y : Fin n → L)
    (hy : ∀ i, y i ∈ g.part (p i)) :
    ∃ ε : Equiv.Perm (Fin n) → k,
      (∀ σ, ε σ = ∏ i, ∏ j, if i < j ∧ σ j < σ i then
        (-1 : k) ^ ((p (σ i)).val * (p (σ j)).val) else 1) ∧
      (∀ σ, (List.ofFn fun i => SuperSymmetricAlgebra.ι g (y (σ i))).prod =
        ε σ • (List.ofFn fun i => SuperSymmetricAlgebra.ι g (y i)).prod) ∧
      symmetrization g (List.ofFn fun i => SuperSymmetricAlgebra.ι g (y i)).prod =
        (n.factorial : k)⁻¹ • ∑ σ : Equiv.Perm (Fin n),
          ε σ • (List.ofFn fun i => UniversalEnveloping.ι g (y (σ i))).prod := by
  refine ⟨_, fun σ => rfl, ?_⟩
  induction n with
  | zero => simp [symmetrization_one]
  | succ n ih =>
    have hi := fun i : Fin (n + 1) =>
      ih (fun j => p (i.succAbove j)) (fun j => y (i.succAbove j)) fun j => hy _
    refine ⟨fun σ => ?_, ?_⟩
    · obtain ⟨i, τ, rfl⟩ : ∃ (i : Fin (n + 1)) (τ : Equiv.Perm (Fin n)),
          σ = i.cycleRange.symm * Equiv.Perm.decomposeFin.symm (0, τ) := by
        refine ⟨σ 0, (Equiv.Perm.decomposeFin ((σ 0).cycleRange * σ)).2, ?_⟩
        have h0 : (Equiv.Perm.decomposeFin ((σ 0).cycleRange * σ)).1 = 0 := by
          have h := Equiv.Perm.decomposeFin_symm_apply_zero
            (Equiv.Perm.decomposeFin ((σ 0).cycleRange * σ)).1
            (Equiv.Perm.decomposeFin ((σ 0).cycleRange * σ)).2
          rw [Prod.mk.eta, Equiv.symm_apply_apply, Equiv.Perm.mul_apply, Fin.cycleRange_self] at h
          exact h.symm
        have h1 : ((0 : Fin (n + 1)), (Equiv.Perm.decomposeFin ((σ 0).cycleRange * σ)).2) =
            Equiv.Perm.decomposeFin ((σ 0).cycleRange * σ) := Prod.ext h0.symm rfl
        rw [h1, Equiv.symm_apply_apply]
        ext j
        simp
      rw [prod_inversions_fin_succ, mul_comm, ← smul_smul,
        ← SuperSymmetricAlgebra.ι_mul_prod_of_mem n p y hy i, ← mul_smul_comm, ← (hi i).1 τ,
        List.ofFn_succ, List.prod_cons]
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.decomposeFin_symm_apply_zero,
        Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply,
        Fin.cycleRange_symm_zero, Fin.cycleRange_symm_succ]
    · have hs : ∀ i : Fin (n + 1),
          convPow (LieSuperalgebraB.abelian g.part g.isCompl)
              (UniversalEnveloping.ι g ∘ₗ SuperSymmetricAlgebra.linearPart g) n
              (List.ofFn fun j => SuperSymmetricAlgebra.ι g (y (i.succAbove j))).prod =
            ∑ τ : Equiv.Perm (Fin n), (∏ a, ∏ b, if a < b ∧ τ b < τ a then
                (-1 : k) ^ ((p (i.succAbove (τ a))).val * (p (i.succAbove (τ b))).val) else 1) •
              (List.ofFn fun j => UniversalEnveloping.ι g (y (i.succAbove (τ j)))).prod := by
        intro i
        have h := (hi i).2
        rw [symmetrization, byDegree_prod, LinearMap.smul_apply] at h
        exact smul_right_injective _ (inv_ne_zero (Nat.cast_ne_zero.2 n.factorial_ne_zero)) h
      have hy' : ∀ i, y i ∈ (LieSuperalgebraB.abelian g.part g.isCompl).part (p i) := hy
      rw [symmetrization, byDegree_prod, LinearMap.smul_apply, convPow_succ,
        convolve_linearPart_prod_of_mem _ _ _ n p y hy', sum_perm_fin_succ]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hs i, Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [prod_inversions_fin_succ, mul_smul_comm, smul_smul, List.ofFn_succ (n := n),
        List.prod_cons]
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.decomposeFin_symm_apply_zero,
        Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply,
        Fin.cycleRange_symm_zero, Fin.cycleRange_symm_succ]

end LieSuper

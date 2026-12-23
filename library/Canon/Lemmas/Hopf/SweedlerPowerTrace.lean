/-
A prime dividing the dimension of an involutory Hopf algebra divides every period of its
Sweedler powers.
-/
import Canon.Lemmas.Hopf.Comatrix
import Canon.Lemmas.LinearAlgebra.TracePrimePowerOrder
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# The cyclic operator on invariant tensors of the regular comodule

For an involutory Hopf algebra `H` the cyclic permutation of the `r + 1` factors preserves the
invariant vectors of the `(r + 1)`-st tensor power of the regular comodule, a space of dimension
`(dim H) ^ r`, and its trace there is the trace of `S ∘ Pᵣ`, where `Pᵣ` is the `r`-th Sweedler
power. When `Pᵣ` is trivial the trace is `1`, and in characteristic zero this forbids `r + 1`
to be a power of a prime divisor of the dimension.

* `Hopf.trace_antipode_comp_convPow_eq`: the trace of the cyclic operator.
* `Hopf.prime_dvd_of_convPow_id_eq_one`: if `p ∣ dim H` and `id ^ e = 1` for the convolution
  product, then `p ∣ e`.
-/

open HopfAlgebra TensorProduct Module WithConv
open Coalgebra (comul counit)

namespace Hopf

section Tuples

variable {ι : Type*} (r : ℕ)

/-- The tuples of length `r + 1` as pairs of their initial part and last entry. -/
def snocEquiv : (Fin r → ι) × ι ≃ (Fin (r + 1) → ι) where
  toFun x := Fin.snoc x.1 x.2
  invFun f := (Fin.init f, f (Fin.last r))
  left_inv x := by simp
  right_inv f := Fin.snoc_init_self f

/-- The tuples of length `r + 1` as pairs of their first entry and the rest. -/
def consEquiv : ι × (Fin r → ι) ≃ (Fin (r + 1) → ι) :=
  Fin.consEquiv (fun _ : Fin (r + 1) => ι)

/-- The cyclic shift of tuples, with `shiftEquiv r (snoc b a) = cons a b`. -/
def shiftEquiv : Equiv.Perm (Fin (r + 1) → ι) :=
  Equiv.arrowCongr (finRotate (r + 1)) (Equiv.refl ι)

/-- The shift moves the last entry to the front. -/
theorem shiftEquiv_snoc (b : Fin r → ι) (a : ι) :
    shiftEquiv r (Fin.snoc b a) = Fin.cons a b := by
  ext i
  obtain ⟨j, rfl⟩ := (finRotate (r + 1)).surjective i
  simp only [shiftEquiv, Equiv.arrowCongr_apply, Function.comp_apply, Equiv.symm_apply_apply,
    Equiv.refl_apply]
  rw [finRotate_apply]
  cases j using Fin.lastCases with
  | last => simp
  | cast j => simp [Fin.coeSucc_eq_succ]

open Fin.NatCast in
/-- The shift has order dividing the length of the tuples. -/
theorem iterate_shiftEquiv (f : Fin (r + 1) → ι) : (shiftEquiv r)^[r + 1] f = f := by
  have h : ∀ m (g : Fin (r + 1) → ι) (i : Fin (r + 1)),
      (shiftEquiv r)^[m] g (i + (m : Fin (r + 1))) = g i := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro g i
      rw [Function.iterate_succ', Function.comp_apply]
      have e : i + ((m + 1 : ℕ) : Fin (r + 1)) = finRotate (r + 1) (i + (m : Fin (r + 1))) := by
        rw [finRotate_apply, Nat.cast_succ, add_assoc]
      rw [e]
      simp only [shiftEquiv, Equiv.arrowCongr_apply, Function.comp_apply, Equiv.symm_apply_apply,
        Equiv.refl_apply]
      exact ih g i
  ext i
  simpa using h (r + 1) f i

end Tuples

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The comatrix of the `r`-th tensor power of a comodule. -/
def comatrixPow (M : Matrix ι ι H) : ∀ r : ℕ, Matrix (Fin r → ι) (Fin r → ι) H
  | 0 => Matrix.of fun _ _ => 1
  | r + 1 => (comatrixProd (comatrixPow M r) M).submatrix (snocEquiv r).symm (snocEquiv r).symm

omit [Fintype ι] [DecidableEq ι] in
/-- An entry of a tensor power at tuples split at the last place. -/
theorem comatrixPow_snoc (M : Matrix ι ι H) {r : ℕ} (f g : Fin r → ι) (x y : ι) :
    comatrixPow M (r + 1) (Fin.snoc f x) (Fin.snoc g y) = comatrixPow M r f g * M x y := by
  simp [comatrixPow, snocEquiv]

omit [Fintype ι] [DecidableEq ι] in
/-- An entry of a tensor power at tuples split at the first place. -/
theorem comatrixPow_cons (M : Matrix ι ι H) {r : ℕ} (f g : Fin r → ι) (x y : ι) :
    comatrixPow M (r + 1) (Fin.cons x f) (Fin.cons y g) = M x y * comatrixPow M r f g := by
  induction r with
  | zero => simp [comatrixPow, snocEquiv]
  | succ r ih =>
    conv_lhs =>
      rw [← Fin.snoc_init_self f, ← Fin.snoc_init_self g, Fin.cons_snoc_eq_snoc_cons,
        Fin.cons_snoc_eq_snoc_cons, comatrixPow_snoc, ih]
    conv_rhs => rw [← Fin.snoc_init_self f, ← Fin.snoc_init_self g, comatrixPow_snoc]
    rw [mul_assoc]

/-- Tensor powers of comodules are comodules. -/
theorem IsComatrix.pow {M : Matrix ι ι H} (hM : IsComatrix k M) :
    ∀ r, IsComatrix k (comatrixPow M r)
  | 0 =>
    { comul_eq := fun i j => by
        simp [comatrixPow, Algebra.TensorProduct.one_def]
      counit_eq := fun i j => by simp [comatrixPow, Subsingleton.elim i j] }
  | r + 1 => ((hM.pow r).prod hM).reindex (snocEquiv r).symm

section Cyclic

variable {M : Matrix ι ι H} (hM : IsComatrix k M) (hS : ∀ x : H, antipode k (antipode k x) = x)
include hM hS

/-- The shift preserves the invariant vectors of a tensor power. -/
theorem comp_shiftEquiv_mem_invariantVectors {r : ℕ} {c : (Fin (r + 1) → ι) → k}
    (hc : c ∈ invariantVectors k (comatrixPow M (r + 1))) :
    c ∘ shiftEquiv r ∈ invariantVectors k (comatrixPow M (r + 1)) := by
  have h1 : (comatrixPow M (r + 1)).submatrix (consEquiv r) (consEquiv r) =
      comatrixProd M (comatrixPow M r) := by
    ext x y
    exact comatrixPow_cons M x.2 y.2 x.1 y.1
  have hc' : c ∘ consEquiv r ∈ invariantVectors k (comatrixProd M (comatrixPow M r)) := by
    rw [← h1, mem_invariantVectors_submatrix]
    simpa [Function.comp_assoc] using hc
  have h := mem_invariantVectors_swap hM hS hc'
  rw [comatrixPow, mem_invariantVectors_submatrix]
  have e : (c ∘ shiftEquiv r) ∘ (snocEquiv r).symm.symm = (c ∘ consEquiv r) ∘ Prod.swap := by
    funext x
    exact congrArg c (shiftEquiv_snoc r x.1 x.2)
  rw [e]
  exact h

/-- The cyclic operator on the invariant vectors of a tensor power. -/
noncomputable def cyclicOperator (r : ℕ) :
    Module.End k (invariantVectors k (comatrixPow M (r + 1))) :=
  (LinearMap.funLeft k k (shiftEquiv r)).restrict
    fun _ hc => comp_shiftEquiv_mem_invariantVectors hM hS hc

/-- The cyclic operator on `r + 1` factors has order dividing `r + 1`. -/
theorem cyclicOperator_pow (r : ℕ) : cyclicOperator hM hS r ^ (r + 1) = 1 := by
  have h : ∀ m (c : invariantVectors k (comatrixPow M (r + 1))),
      (((cyclicOperator hM hS r ^ m) c : invariantVectors k _) : (Fin (r + 1) → ι) → k) =
        (c : (Fin (r + 1) → ι) → k) ∘ (shiftEquiv r)^[m] := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro c
      rw [pow_succ', Module.End.mul_apply, Function.iterate_succ, ← Function.comp_assoc, ← ih]
      rfl
  refine LinearMap.ext fun c => Subtype.ext ?_
  rw [h]
  funext f
  exact congrArg _ (iterate_shiftEquiv r f)

end Cyclic

variable (b : Basis ι k H)

/-- The chains of the regular comatrix multiply to the Sweedler powers. -/
theorem sum_comatrixPow_regularComatrix (j : ℕ) (y : ι) :
    ∑ d : Fin j → ι, ∑ z, counit (R := k) (b z) •
        comatrixPow (regularComatrix b) (j + 1) (Fin.cons z d) (Fin.snoc d y) =
      (toConv (LinearMap.id : H →ₗ[k] H) ^ (j + 1)).ofConv (b y) := by
  induction j generalizing y with
  | zero =>
    rw [Fintype.sum_unique]
    have h : ∀ z, comatrixPow (regularComatrix b) (0 + 1) (Fin.cons z default) (Fin.snoc default y)
        = regularComatrix b z y := fun z => by
      simp [comatrixPow, snocEquiv, Fin.snoc]
    simp [h, sum_counit_smul_regularComatrix]
  | succ j ih =>
    rw [pow_succ, LinearMap.convMul_apply, ← sum_tmul_regularComatrix b y,
      ← (snocEquiv j).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.id_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [snocEquiv, Equiv.coe_fn_mk, Fin.cons_snoc_eq_snoc_cons, comatrixPow_snoc,
      ← smul_mul_assoc, ← Finset.sum_mul]
    rw [ih]

/-- The invariant vectors of a tensor power of the regular comodule, in coordinates. -/
noncomputable def invariantPowEquiv (r : ℕ) :
    ((Fin r → ι) → k) ≃ₗ[k] invariantVectors k (comatrixPow (regularComatrix b) (r + 1)) where
  toFun w := ⟨invariantVectorsEquiv b ((isComatrix_regularComatrix b).pow r) w ∘ (snocEquiv r).symm,
    by
      rw [comatrixPow, mem_invariantVectors_submatrix]
      simp [Function.comp_assoc]⟩
  map_add' u v := by ext; simp
  map_smul' a u := by ext; simp
  invFun c := (invariantVectorsEquiv b ((isComatrix_regularComatrix b).pow r)).symm
    ⟨(c : (Fin (r + 1) → ι) → k) ∘ snocEquiv r, by
      refine (mem_invariantVectors_submatrix (snocEquiv r).symm
        (M := comatrixProd (comatrixPow (regularComatrix b) r) (regularComatrix b))
        (c := (c : (Fin (r + 1) → ι) → k))).1 c.2⟩
  left_inv w := by simp [Function.comp_assoc]
  right_inv c := by ext; simp

/-- The trace of the cyclic operator on `r + 2` factors is that of `S ∘ Pᵣ₊₁`. -/
theorem trace_antipode_comp_convPow_eq [Module.Free k H] [Module.Finite k H]
    (hS : ∀ x : H, antipode k (antipode k x) = x) (r : ℕ) :
    LinearMap.trace k _ (cyclicOperator (isComatrix_regularComatrix b) hS (r + 1)) =
      LinearMap.trace k H
        (antipode k ∘ₗ (toConv (LinearMap.id : H →ₗ[k] H) ^ (r + 1)).ofConv) := by
  set C := cyclicOperator (isComatrix_regularComatrix b) hS (r + 1)
  rw [← LinearMap.trace_conj' C (invariantPowEquiv b (r + 1)).symm,
    LinearMap.trace_eq_matrix_trace k (Pi.basisFun k (Fin (r + 1) → ι)),
    LinearMap.trace_eq_matrix_trace k b]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_apply,
    Pi.basisFun_repr]
  rw [← (snocEquiv r).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [LinearMap.comp_apply, ← sum_comatrixPow_regularComatrix, map_sum, map_smul,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [LinearEquiv.conj_apply, LinearEquiv.symm_symm, LinearMap.comp_apply,
    LinearEquiv.coe_coe]
  change ∑ z, counit (R := k) (b z) *
    ((invariantPowEquiv b (r + 1) (Pi.single (Fin.snoc d y) 1) :
      (Fin (r + 2) → ι) → k) (shiftEquiv (r + 1) (Fin.snoc (Fin.snoc d y) z))) = _
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  rw [shiftEquiv_snoc, Fin.cons_snoc_eq_snoc_cons]
  simp [invariantPowEquiv, invariantVectorsEquiv, coinvariantLift, snocEquiv, Pi.single_apply,
    snocEquiv, Equiv.coe_fn_mk]

/-- In an involutory Hopf algebra over a field of characteristic zero, a prime that divides the
dimension divides every period of the Sweedler powers. -/
theorem prime_dvd_of_convPow_id_eq_one {k H : Type*} [Field k] [CharZero k] [Ring H]
    [HopfAlgebra k H] [FiniteDimensional k H] (hS : ∀ x : H, antipode k (antipode k x) = x)
    {e : ℕ} (he : 0 < e) (hP : toConv (LinearMap.id : H →ₗ[k] H) ^ e = 1) {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ Module.finrank k H) : p ∣ e := by
  by_contra hpe
  set q := p ^ e.totient
  have hmod : q ≡ 1 [MOD e] := Nat.ModEq.pow_totient ((hp.coprime_iff_not_dvd).2 hpe)
  have hq : 2 ≤ q := le_trans hp.two_le (Nat.le_self_pow (Nat.totient_pos.2 he).ne' p)
  obtain ⟨r, hr⟩ : ∃ r, q = r + 2 := ⟨q - 2, by omega⟩
  have her : e ∣ r + 1 := by
    have := (Nat.modEq_iff_dvd' (by omega)).1 hmod.symm
    rwa [show q - 1 = r + 1 by omega] at this
  have hPr : toConv (LinearMap.id : H →ₗ[k] H) ^ (r + 1) = 1 := by
    obtain ⟨t, ht⟩ := her
    rw [ht, pow_mul, hP, one_pow]
  have hnt : Nontrivial H := by
    by_contra h
    have := not_nontrivial_iff_subsingleton.1 h
    have h1 := congrArg (counit (R := k) (A := H)) (Subsingleton.elim (1 : H) 0)
    simp at h1
  classical
  let b := Module.finBasis k H
  let C := cyclicOperator (isComatrix_regularComatrix b) hS (r + 1)
  have hC : C ^ q = 1 := by rw [hr]; exact cyclicOperator_pow _ hS (r + 1)
  have htr : LinearMap.trace k _ C = 1 := by
    rw [trace_antipode_comp_convPow_eq, hPr, LinearMap.convOne_def, ofConv_toConv,
      ← LinearMap.comp_assoc]
    have : antipode k ∘ₗ Algebra.linearMap k H = LinearMap.toSpanSingleton k H (1 : H) := by
      ext; simp
    rw [LinearMap.trace_eq_matrix_trace k b]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, this, LinearMap.comp_apply,
      LinearMap.toSpanSingleton_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
    have h1 := congrArg (counit (R := k)) (b.sum_repr (1 : H))
    simp only [map_sum, map_smul, smul_eq_mul, Bialgebra.counit_one] at h1
    simpa [mul_comm] using h1
  refine LinearMap.not_dvd_finrank_of_pow_prime_pow_eq_one_of_trace_eq_one hp hC htr ?_
  rw [← (invariantPowEquiv b (r + 1)).finrank_eq, Module.finrank_pi, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]
  exact dvd_pow hdvd (Nat.succ_ne_zero r)

end Hopf

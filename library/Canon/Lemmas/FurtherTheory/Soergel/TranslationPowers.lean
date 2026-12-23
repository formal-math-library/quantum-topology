/-
Divided powers of the translation of all the variables on Rouquier complexes.
-/
import Canon.Lemmas.Soergel.InternalDegreeBound
import Canon.Lemmas.Soergel.Yified.DiagonalTranslation

/-!
# Divided powers of the simultaneous translation

Adding the same quantity `t` to all the variables acts on a polynomial, and on the Rouquier complex
of a braid word. The coefficients of the powers of `t` are operators that behave as the divided
powers of a derivation with value one at every variable, over any commutative ring.

## Main definitions

* `FurtherTheory.totalHasse k n m`: the coefficient of `t ^ m` of a polynomial after translation.
* `FurtherTheory.TranslationPowers M`: such a family of operators on a complex of bimodules.

## Main results

* `FurtherTheory.nonempty_translationPowers_rouquierEH`.
-/

open TensorProduct

noncomputable section

namespace FurtherTheory

open Soergel BimoduleComplex MvPolynomial

section Polynomials

variable (k : Type) [CommRing k] (n : ℕ)

/-- Adding a new variable to all the variables. -/
def totalTranslate : MvPolynomial (Fin n) k →ₐ[k] Polynomial (MvPolynomial (Fin n) k) :=
  aeval fun i => Polynomial.C (X i) + Polynomial.X

/-- The coefficient of `t ^ m` of a polynomial after `t` is added to all the variables. -/
def totalHasse (m : ℕ) : Module.End k (MvPolynomial (Fin n) k) :=
  (Polynomial.lcoeff (MvPolynomial (Fin n) k) m).restrictScalars k ∘ₗ
    (totalTranslate k n).toLinearMap

theorem totalHasse_apply (m : ℕ) (f : MvPolynomial (Fin n) k) :
    totalHasse k n m f = (totalTranslate k n f).coeff m :=
  rfl

theorem totalHasse_zero : totalHasse k n 0 = 1 := by
  refine LinearMap.ext fun f => ?_
  have h : ((Polynomial.aeval (0 : MvPolynomial (Fin n) k)).restrictScalars k).comp
      (totalTranslate k n) = AlgHom.id k _ := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp [totalTranslate]
  rw [totalHasse_apply, Polynomial.coeff_zero_eq_eval_zero]
  exact AlgHom.congr_fun h f

theorem totalHasse_succ_X_mul (m : ℕ) (j : Fin n) (f : MvPolynomial (Fin n) k) :
    totalHasse k n (m + 1) (X j * f) = X j * totalHasse k n (m + 1) f + totalHasse k n m f := by
  rw [totalHasse_apply, map_mul, totalTranslate, aeval_X, add_mul, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
  rfl

/-- A difference of variables is a constant for the translation. -/
theorem totalHasse_X_sub_X_mul (m : ℕ) (i j : Fin n) (f : MvPolynomial (Fin n) k) :
    totalHasse k n m ((X i - X j) * f) = (X i - X j) * totalHasse k n m f := by
  cases m with
  | zero => rw [totalHasse_zero]; rfl
  | succ m =>
    rw [sub_mul, map_sub, totalHasse_succ_X_mul, totalHasse_succ_X_mul, sub_mul]
    abel

theorem coeff_mul_mem_polyPiece {p q : Polynomial (MvPolynomial (Fin n) k)} {a b : ℤ}
    (hp : ∀ m : ℕ, p.coeff m ∈ polyPiece k n (a - 2 * m))
    (hq : ∀ m : ℕ, q.coeff m ∈ polyPiece k n (b - 2 * m)) (m : ℕ) :
    (p * q).coeff m ∈ polyPiece k n (a + b - 2 * m) := by
  rw [Polynomial.coeff_mul]
  refine sum_mem fun x hx => ?_
  have h := mul_mem_polyPiece k n _ _ _ _ (hp x.1) (hq x.2)
  have hx' : (x.1 : ℤ) + x.2 = m := by exact_mod_cast Finset.mem_antidiagonal.1 hx
  rwa [show a - 2 * (x.1 : ℤ) + (b - 2 * x.2) = a + b - 2 * m by rw [← hx']; ring] at h

theorem totalHasse_monomial_mem_polyPiece (d : Fin n →₀ ℕ) : ∀ (c : k) (m : ℕ),
    totalHasse k n m (monomial d c) ∈
      polyPiece k n (Finsupp.weight (fun _ : Fin n => (2 : ℤ)) d - 2 * m) := by
  have hC : ∀ (c : k) (m : ℕ), (totalTranslate k n (C c)).coeff m ∈ polyPiece k n (0 - 2 * m) := by
    intro c m
    rw [totalTranslate, aeval_C, Polynomial.algebraMap_apply, Polynomial.coeff_C]
    split_ifs with h
    · subst h
      have := Submodule.smul_mem _ c (one_mem_polyPiece k n)
      rwa [smul_eq_C_mul, mul_one] at this
    · exact zero_mem _
  induction d using Finsupp.induction_linear with
  | zero =>
    intro c m
    rw [map_zero]
    exact hC c m
  | add d e hd he =>
    intro c m
    rw [← mul_one c, ← monomial_mul, map_add, totalHasse_apply, map_mul]
    exact coeff_mul_mem_polyPiece k n (hd c) (he 1) m
  | single i e =>
    intro c m
    rw [← C_mul_X_pow_eq_monomial, totalHasse_apply, map_mul, ← zero_add (Finsupp.weight _ _)]
    refine coeff_mul_mem_polyPiece k n (hC c) ?_ m
    induction e with
    | zero =>
      rw [pow_zero, Finsupp.single_zero, map_zero, ← C_1]
      exact hC 1
    | succ e ih =>
      rw [pow_succ, map_mul, Finsupp.single_add, map_add]
      refine coeff_mul_mem_polyPiece k n ih fun m => ?_
      rw [totalTranslate, aeval_X, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X]
      rcases m with _ | _ | m
      · simpa [Finsupp.weight_single] using X_mem_polyPiece k n i
      · simpa [Finsupp.weight_single] using one_mem_polyPiece k n
      · simp

/-- The `m`-th operator lowers the degree by `2 m`. -/
theorem totalHasse_mem_polyPiece (m : ℕ) {a : ℤ} {f : MvPolynomial (Fin n) k}
    (hf : f ∈ polyPiece k n a) : totalHasse k n m f ∈ polyPiece k n (a - 2 * m) := by
  rw [polyPiece, mem_weightedHomogeneousSubmodule] at hf
  rw [← f.support_sum_monomial_coeff, map_sum]
  refine sum_mem fun d hd => ?_
  rw [← hf (mem_support_iff.1 hd)]
  exact totalHasse_monomial_mem_polyPiece k n d _ m

end Polynomials

variable {k : Type} [CommRing k] {n : ℕ}

/-- A family of operators on a complex of graded bimodules that behave as the divided powers of a
derivation whose value at every variable, on either side, is one. -/
structure TranslationPowers (M : BimoduleComplex k n) where
  /-- The operators. -/
  Δ : ℕ → Module.End k M.carrier
  hasBidegree : ∀ m : ℕ, M.HasBidegree (Δ m) (-(2 * m)) 0
  zero : Δ 0 = 1
  succ_xl : ∀ m l v, Δ (m + 1) (M.xl l v) = M.xl l (Δ (m + 1) v) + Δ m v
  succ_xr : ∀ m l v, Δ (m + 1) (M.xr l v) = M.xr l (Δ (m + 1) v) + Δ m v
  map_d : ∀ m v, Δ m (M.d v) = M.d (Δ m v)

namespace TranslationPowers

/-- On a two-term complex whose map commutes with the families of the terms. -/
def cone {A B : BimoduleComplex k n} {φ : A.carrier →ₗ[k] B.carrier}
    {hφ : A.IsHom B 1 φ} {hd : B.d ∘ₗ φ + φ ∘ₗ A.d = 0} (a : TranslationPowers A)
    (b : TranslationPowers B) (h : ∀ m v, b.Δ m (φ v) = φ (a.Δ m v)) :
    TranslationPowers (BimoduleComplex.cone A B φ hφ hd) where
  Δ m := (a.Δ m).prodMap (b.Δ m)
  hasBidegree m p q v hv := ⟨a.hasBidegree m p q v.1 hv.1, b.hasBidegree m p q v.2 hv.2⟩
  zero := LinearMap.ext fun v => by rw [a.zero, b.zero]; rfl
  succ_xl m l v := Prod.ext (a.succ_xl m l v.1) (b.succ_xl m l v.2)
  succ_xr m l v := Prod.ext (a.succ_xr m l v.1) (b.succ_xr m l v.2)
  map_d m v := Prod.ext (a.map_d m v.1) (by
    change b.Δ m (φ v.1 + B.d v.2) = φ (a.Δ m v.1) + B.d (b.Δ m v.2)
    rw [map_add, h, b.map_d])

/-- On a shifted complex. -/
def shift {M : BimoduleComplex k n} (t : TranslationPowers M) (s u : ℤ) :
    TranslationPowers (M.shift s u) where
  Δ := t.Δ
  hasBidegree m a b v hv := by
    have h := t.hasBidegree m _ _ v hv
    change t.Δ m v ∈ M.piece (a + -(2 * m) - s) (b + 0 - u)
    rwa [show a + -(2 * (m : ℤ)) - s = a - s + -(2 * m) by ring,
      show b + 0 - u = b - u + 0 by ring]
  zero := t.zero
  succ_xl := t.succ_xl
  succ_xr := t.succ_xr
  map_d m v := (map_smul (t.Δ m) ((u.negOnePow : ℤ) : k) _).trans (congrArg _ (t.map_d m v))

section Tensor

variable {M N : BimoduleComplex k n} (a : TranslationPowers M) (b : TranslationPowers N)

/-- The sum over `i + j = m` of the tensor products of `Δ i u` and `Δ j v`. -/
def tensorSum (m : ℕ) (u : M.carrier) (v : N.carrier) : (M.tensor N).carrier :=
  ∑ x ∈ Finset.antidiagonal m, tmul M N (a.Δ x.1 u) (b.Δ x.2 v)

theorem tensorSum_succ_left (m : ℕ) {f : Module.End k M.carrier}
    (hf : ∀ m v, a.Δ (m + 1) (f v) = f (a.Δ (m + 1) v) + a.Δ m v) (u : M.carrier)
    (v : N.carrier) : tensorSum a b (m + 1) (f u) v =
      ∑ x ∈ Finset.antidiagonal (m + 1), tmul M N (f (a.Δ x.1 u)) (b.Δ x.2 v) +
        tensorSum a b m u v := by
  rw [tensorSum, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ, tensorSum,
    add_assoc, ← Finset.sum_add_distrib]
  simp only [hf, a.zero, Module.End.one_apply, BimoduleComplex.add_tmul]

theorem tensorSum_succ_right (m : ℕ) {f : Module.End k N.carrier}
    (hf : ∀ m v, b.Δ (m + 1) (f v) = f (b.Δ (m + 1) v) + b.Δ m v) (u : M.carrier)
    (v : N.carrier) : tensorSum a b (m + 1) u (f v) =
      ∑ x ∈ Finset.antidiagonal (m + 1), tmul M N (a.Δ x.1 u) (f (b.Δ x.2 v)) +
        tensorSum a b m u v := by
  rw [tensorSum, Finset.Nat.sum_antidiagonal_succ', Finset.Nat.sum_antidiagonal_succ', tensorSum,
    add_assoc, ← Finset.sum_add_distrib]
  simp only [hf, b.zero, Module.End.one_apply, BimoduleComplex.tmul_add]

/-- The sum is balanced over the polynomial ring. -/
theorem tensorSum_xr (m : ℕ) (j : Fin n) (u : M.carrier) (v : N.carrier) :
    tensorSum a b m (M.xr j u) v = tensorSum a b m u (N.xl j v) := by
  cases m with
  | zero => simp [tensorSum, a.zero, b.zero, xr_tmul]
  | succ m =>
    rw [tensorSum_succ_left a b m fun m => a.succ_xr m j,
      tensorSum_succ_right a b m fun m => b.succ_xl m j]
    simp only [xr_tmul]

/-- On a tensor product. -/
theorem nonempty_tensor (a : TranslationPowers M) (b : TranslationPowers N) :
    Nonempty (TranslationPowers (M.tensor N)) := by
  have hΔ : ∀ m : ℕ, ∃ Δ : Module.End k (M.tensor N).carrier, ∀ u v,
      Δ (tmul M N u v) = tensorSum a b m u v := by
    intro m
    have h : ∀ u v, (∑ x ∈ Finset.antidiagonal m, ((tmulₗ M N).compl₂ (b.Δ x.2)) ∘ₗ a.Δ x.1) u v =
        tensorSum a b m u v := fun u v => by
      rw [LinearMap.sum_apply, LinearMap.sum_apply]
      rfl
    exact ⟨tensorLift M N _ fun j u v => by rw [h, h, tensorSum_xr], fun u v => h u v⟩
  choose Δ hΔ using hΔ
  have hsign : ∀ m u, M.sign (a.Δ m u) = a.Δ m (M.sign u) := fun m =>
    LinearMap.congr_fun ((a.hasBidegree m).commute_sign (by decide)).eq
  refine ⟨⟨Δ, fun m p q t ht => ?_, tensor_ext M N fun u v => ?_,
    fun m l => LinearMap.congr_fun (f := Δ (m + 1) * (M.tensor N).xl l)
      (g := (M.tensor N).xl l * Δ (m + 1) + Δ m) (tensor_ext M N fun u v => ?_),
    fun m l => LinearMap.congr_fun (f := Δ (m + 1) * (M.tensor N).xr l)
      (g := (M.tensor N).xr l * Δ (m + 1) + Δ m) (tensor_ext M N fun u v => ?_),
    fun m => LinearMap.congr_fun (f := Δ m * (M.tensor N).d) (g := (M.tensor N).d * Δ m)
      (tensor_ext M N fun u v => ?_)⟩⟩
  · refine tensor_piece_induction M N
      (motive := fun t => Δ m t ∈ (M.tensor N).piece (p + -(2 * m)) (q + 0)) ?_ (by simp)
      (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
      (fun c x hx => by rw [map_smul]; exact Submodule.smul_mem _ c hx) t ht
    intro r s u v hu hv
    rw [hΔ]
    refine sum_mem fun x hx => ?_
    have h := tmul_mem_piece M N (a.hasBidegree x.1 r s u hu) (b.hasBidegree x.2 _ _ v hv)
    have hx' : (x.1 : ℤ) + x.2 = m := by exact_mod_cast Finset.mem_antidiagonal.1 hx
    rwa [show r + -(2 * (x.1 : ℤ)) + (p - r + -(2 * x.2)) = p + -(2 * m) by rw [← hx']; ring,
      show s + 0 + (q - s + 0) = q + 0 by ring] at h
  · rw [hΔ]
    simp [tensorSum, a.zero, b.zero]
  · simp only [Module.End.mul_apply, LinearMap.add_apply, tensor_xl_tmul, hΔ]
    rw [tensorSum_succ_left a b m fun m => a.succ_xl m l]
    refine congrArg (· + _) ?_
    rw [tensorSum, map_sum]
    rfl
  · simp only [Module.End.mul_apply, LinearMap.add_apply, tensor_xr_tmul, hΔ]
    rw [tensorSum_succ_right a b m fun m => b.succ_xr m l]
    refine congrArg (· + _) ?_
    rw [tensorSum, map_sum]
    rfl
  · simp only [Module.End.mul_apply, tensor_d_tmul, hΔ, map_add, tensorSum, map_sum, a.map_d,
      b.map_d, hsign, Finset.sum_add_distrib]

end Tensor

end TranslationPowers

section Letters

variable (k : Type) [CommRing k] (n : ℕ)

theorem totalHasse_mem (m : ℕ) {a b : ℤ} {f : MvPolynomial (Fin n) k}
    (hf : f ∈ (if b = 0 then polyPiece k n a else ⊥)) :
    totalHasse k n m f ∈ (if b + 0 = 0 then polyPiece k n (a + -(2 * m)) else ⊥) := by
  rw [add_zero, ← sub_eq_add_neg]
  split_ifs at hf ⊢
  · exact totalHasse_mem_polyPiece k n m hf
  · rw [(Submodule.mem_bot k).1 hf, map_zero]
    exact zero_mem _

/-- On the regular bimodule. -/
def regularPowers : TranslationPowers (regular k n) where
  Δ := totalHasse k n
  hasBidegree m _ _ _ hf := totalHasse_mem k n m hf
  zero := totalHasse_zero k n
  succ_xl := totalHasse_succ_X_mul k n
  succ_xr := totalHasse_succ_X_mul k n
  map_d _ _ := map_zero _

open Crossing

variable (i : Fin (n - 1))

/-- The operators on the two coordinates of the bimodule of a crossing. -/
def coordHasse (m : ℕ) :
    Module.End k (MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :=
  incl k n i ∘ₗ totalHasse k n m ∘ₗ mulMap k n i -
    LinearMap.mulLeft k (xi k n i (lo n i)) ∘ₗ incl k n i ∘ₗ totalHasse k n m ∘ₗ nu k n i

theorem coordHasse_apply (m : ℕ)
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    coordHasse k n i m t = incl k n i (totalHasse k n m (mulMap k n i t)) -
      xi k n i (lo n i) * incl k n i (totalHasse k n m (nu k n i t)) :=
  rfl

theorem mulMap_coordHasse (m : ℕ)
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    mulMap k n i (coordHasse k n i m t) = totalHasse k n m (mulMap k n i t) := by
  rw [coordHasse_apply, map_sub, mulMap_incl, mulMap_xi_mul, sub_zero]

theorem nu_incl (f : MvPolynomial (Fin n) k) : nu k n i (incl k n i f) = 0 := by
  rw [incl_apply, nu_tmul, demazure_one (Soergel.lo_ne_hi n i), mul_zero]

theorem nu_coordHasse (m : ℕ)
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    nu k n i (coordHasse k n i m t) = totalHasse k n m (nu k n i t) := by
  rw [coordHasse_apply, map_sub, nu_xi_mul, nu_incl, nu_incl, mulMap_incl]
  ring

theorem coordHasse_zero : coordHasse k n i 0 = 1 := by
  refine LinearMap.ext fun t => ?_
  rw [coordHasse_apply, totalHasse_zero]
  exact (eq_incl_mulMap_sub k n i t).symm

theorem coordHasse_succ_tmul_one_mul (m : ℕ) (j : Fin n)
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    coordHasse k n i (m + 1) ((X j ⊗ₜ[invariants k n i] 1) * t) =
      (X j ⊗ₜ[invariants k n i] 1) * coordHasse k n i (m + 1) t + coordHasse k n i m t := by
  rw [eq_incl_mulMap_sub k n i ((X j ⊗ₜ[invariants k n i] 1) * coordHasse k n i (m + 1) t),
    coordHasse_apply, coordHasse_apply k n i m, mulMap_mul, mulMap_mul, mulMap_tmul, mul_one,
    nu_tmul_one_mul, nu_tmul_one_mul, mulMap_coordHasse, nu_coordHasse, totalHasse_succ_X_mul,
    totalHasse_succ_X_mul, map_add, map_add, mul_add]
  abel

theorem coordHasse_succ_one_tmul_mul (m : ℕ) (j : Fin n)
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    coordHasse k n i (m + 1) ((1 ⊗ₜ[invariants k n i] X j) * t) =
      (1 ⊗ₜ[invariants k n i] X j) * coordHasse k n i (m + 1) t + coordHasse k n i m t := by
  have hc : ∀ f, totalHasse k n (m + 1) ((crossingCoeff i j : MvPolynomial (Fin n) k) * f) =
      (crossingCoeff i j : MvPolynomial (Fin n) k) * totalHasse k n (m + 1) f := fun f => by
    rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
  rw [eq_incl_mulMap_sub k n i ((1 ⊗ₜ[invariants k n i] X j) * coordHasse k n i (m + 1) t),
    coordHasse_apply, coordHasse_apply k n i m, mulMap_mul, mulMap_mul, mulMap_tmul, one_mul,
    nu_one_tmul_X_mul, nu_one_tmul_X_mul, mulMap_coordHasse, nu_coordHasse,
    map_add (totalHasse _ _ _), hc, totalHasse_succ_X_mul, totalHasse_succ_X_mul]
  simp only [map_add, mul_add]
  abel

theorem coordHasse_unitMap (m : ℕ) (f : MvPolynomial (Fin n) k) :
    coordHasse k n i m (unitMap k n i f) = unitMap k n i (totalHasse k n m f) := by
  have h : ∀ c, mulMap k n i (unitMap k n i c) = (X (lo n i) - X (hi n i)) * c ∧
      nu k n i (unitMap k n i c) = c := fun c => by
    rw [unitMap_eq_incl_sub]
    constructor
    · rw [map_sub, mulMap_incl, mulMap_xi_mul, sub_zero]
    · rw [map_sub, nu_xi_mul, nu_incl, nu_incl, mulMap_incl]
      ring
  rw [coordHasse_apply, (h f).1, (h f).2, totalHasse_X_sub_X_mul, ← unitMap_eq_incl_sub]

theorem coordHasse_mem (m : ℕ) {a : ℤ}
    {t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k}
    (ht : t ∈ soergelPiece k n i a) : coordHasse k n i m t ∈ soergelPiece k n i (a - 2 * m) := by
  have h1 := totalHasse_mem_polyPiece k n m (mulMap_mem_polyPiece k n i ht)
  have h2 := totalHasse_mem_polyPiece k n m (nu_mem k n i ht)
  have h3 : (X (lo n i) - X (hi n i)) * totalHasse k n m (nu k n i t) ∈
      polyPiece k n (a - 2 * m) := by
    have := mul_mem_polyPiece k n _ _ _ _ (sub_mem (X_mem_polyPiece k n (lo n i))
      (X_mem_polyPiece k n (hi n i))) h2
    rwa [show 2 + (a - 2 - 2 * (m : ℤ)) = a - 2 * m by ring] at this
  have h4 := unitMap_mem_soergelPiece k n i h2
  rw [show a - 2 - 2 * (m : ℤ) + 2 = a - 2 * m by ring] at h4
  rw [coordHasse_apply, eq_sub_of_add_eq (eq_sub_iff_add_eq'.mp (unitMap_eq_incl_sub k n i
    (totalHasse k n m (nu k n i t))))]
  exact sub_mem (incl_mem k n i h1) (sub_mem (incl_mem k n i h3) h4)

theorem coordHasse_mem_piece (m : ℕ) {a b : ℤ}
    {t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k}
    (ht : t ∈ (if b = 0 then soergelPiece k n i (a + 1) else ⊥)) :
    coordHasse k n i m t ∈ (if b + 0 = 0 then soergelPiece k n i (a + -(2 * m) + 1) else ⊥) := by
  rw [add_zero]
  split_ifs at ht ⊢
  · rw [show a + -(2 * (m : ℤ)) + 1 = a + 1 - 2 * m by ring]
    exact coordHasse_mem k n i m ht
  · rw [(Submodule.mem_bot k).1 ht, map_zero]
    exact zero_mem _

/-- On the bimodule of a crossing. -/
def soergelPowers : TranslationPowers (soergel k n i) where
  Δ := coordHasse k n i
  hasBidegree m _ _ _ ht := coordHasse_mem_piece k n i m ht
  zero := coordHasse_zero k n i
  succ_xl := coordHasse_succ_tmul_one_mul k n i
  succ_xr := coordHasse_succ_one_tmul_mul k n i
  map_d _ _ := map_zero _

/-- On the complex of a letter. -/
theorem nonempty_translationPowers_letter (a : Fin (n - 1) × Bool) :
    Nonempty (TranslationPowers (if a.2 then positiveEH k n a.1 else negativeEH k n a.1)) := by
  obtain ⟨i, _ | _⟩ := a
  · change Nonempty (TranslationPowers (negativeEH k n i))
    rw [negativeEH]
    exact ⟨.cone ((regularPowers k n).shift 1 (-1)) (soergelPowers k n i)
      (coordHasse_unitMap k n i)⟩
  · change Nonempty (TranslationPowers (positiveEH k n i))
    rw [positiveEH]
    exact ⟨.cone (soergelPowers k n i) ((regularPowers k n).shift (-1) 1)
      fun m t => (mulMap_coordHasse k n i m t).symm⟩

/-- **On the Rouquier complex of every braid word**, over every commutative ring. -/
theorem nonempty_translationPowers_rouquierEH (w : List (Fin (n - 1) × Bool)) :
    Nonempty (TranslationPowers (rouquierEH k n w)) := by
  induction w with
  | nil => exact ⟨regularPowers k n⟩
  | cons a w ih =>
    obtain ⟨t⟩ := ih
    obtain ⟨s⟩ := nonempty_translationPowers_letter k n a
    exact s.nonempty_tensor t

end Letters

end FurtherTheory

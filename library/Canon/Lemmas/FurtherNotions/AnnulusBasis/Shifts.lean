/-
Operators on polynomial rings that are given by their brackets with the variables.
-/
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Derivation.Lie

/-!
# Operators given by their brackets with the variables

On the polynomials in variables `X_i` of degrees `d_i` consider families of operators `F_n`, `n` an
integer, with `[F_n, X_i] = a_i F_(n + d_i)`.  Such a family is fixed by its values at `1`, and
every sequence of values occurs.

Let `τ` be an involution of the variables that changes the sign of the degree.  The operator
`U = exp (-½ ∑ w_i ∂_i ∂_(τ i))` takes `X_i f` to `X_i U f - w_i ∂_(τ i) U f`.  Conjugation with it
changes the numbers `a_i` of a family.  So, when each of two families moves one half of the
variables only, a product of eigenvectors in the two halves gives an eigenvector of a family which
moves all of them.

## Main definitions

* `FurtherNotions.AnnulusBasis.IsShiftFamily d a F`: the bracket.

## Main results

* `FurtherNotions.AnnulusBasis.exists_linearMap_mul_X`: linear maps with given behaviour at products.
* `FurtherNotions.AnnulusBasis.exists_isShiftFamily`, `FurtherNotions.AnnulusBasis.IsShiftFamily.ext`:
  existence and uniqueness.
* `FurtherNotions.AnnulusBasis.exists_twist`: the operator `U`.
* `FurtherNotions.AnnulusBasis.apply_twist_mul`: the eigenvectors.
-/

noncomputable section

open MvPolynomial

namespace FurtherNotions.AnnulusBasis

variable {K σ W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- Linear maps that agree at `1` and multiply by the variables alike are equal. -/
theorem linearMap_ext_mul_X {F G : MvPolynomial σ K →ₗ[K] W} {B : σ → Module.End K W}
    (h1 : F 1 = G 1) (hF : ∀ i f, F (X i * f) = B i (F f)) (hG : ∀ i f, G (X i * f) = B i (G f)) :
    F = G := by
  refine LinearMap.ext fun f => ?_
  induction f using MvPolynomial.induction_on with
  | C c => rw [C_eq_smul_one, map_smul, map_smul, h1]
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | mul_X f i hf => rw [mul_comm, hF, hG, hf]

open scoped IsMulCommutative in
/-- Commuting operators `B_i` and a vector `w` give a linear map with the value `w` at `1` which
takes the product with `X_i` to `B_i`. -/
theorem exists_linearMap_mul_X (B : σ → Module.End K W) (hB : ∀ i j, B i * B j = B j * B i)
    (w : W) : ∃ F : MvPolynomial σ K →ₗ[K] W, F 1 = w ∧ ∀ i f, F (X i * f) = B i (F f) := by
  have : IsMulCommutative (Algebra.adjoin K (Set.range B)) := Algebra.isMulCommutative_adjoin K (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact hB i j)
  let E : MvPolynomial σ K →ₐ[K] Algebra.adjoin K (Set.range B) :=
    aeval fun i => ⟨B i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  refine ⟨(LinearMap.applyₗ w).comp ((Algebra.adjoin K (Set.range B)).val.toLinearMap.comp
    E.toLinearMap), ?_, fun i f => ?_⟩
  · simp
  · simp [E]

variable {d : σ → ℤ} {a : σ → K}

/-- The family of operators has the brackets `[F_n, X_i] = a_i F_(n + d_i)`. -/
def IsShiftFamily (d : σ → ℤ) (a : σ → K)
    (F : ℤ → MvPolynomial σ K →ₗ[K] MvPolynomial σ K) : Prop :=
  ∀ n i f, F n (X i * f) = X i * F n f + a i • F (n + d i) f

/-- A family of operators is given by its values at `1`. -/
theorem IsShiftFamily.ext {F G : ℤ → MvPolynomial σ K →ₗ[K] MvPolynomial σ K}
    (hF : IsShiftFamily d a F) (hG : IsShiftFamily d a G) (h : ∀ n, F n 1 = G n 1) : F = G := by
  suffices H : ∀ f n, F n f = G n f from funext fun n => LinearMap.ext fun f => H f n
  intro f
  induction f using MvPolynomial.induction_on with
  | C c => exact fun n => by rw [C_eq_smul_one, map_smul, map_smul, h]
  | add f g hf hg => exact fun n => by rw [map_add, map_add, hf, hg]
  | mul_X f i hf => exact fun n => by rw [mul_comm, hF, hG, hf, hf]

/-- Every sequence is the sequence of the values at `1` of a family. -/
theorem exists_isShiftFamily (d : σ → ℤ) (a : σ → K) (y : ℤ → MvPolynomial σ K) :
    ∃ F, IsShiftFamily d a F ∧ ∀ n, F n 1 = y n := by
  let B : σ → Module.End K (ℤ → MvPolynomial σ K) := fun i =>
    LinearMap.pi fun n => (LinearMap.mulLeft K (X i)).comp (LinearMap.proj n) +
      a i • LinearMap.proj (n + d i)
  obtain ⟨F, h1, hF⟩ := exists_linearMap_mul_X B (fun i j => by
    refine LinearMap.ext fun f => funext fun n => ?_
    simp only [B, Module.End.mul_apply, LinearMap.pi_apply, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.proj_apply, LinearMap.mulLeft_apply,
      smul_add, smul_smul, mul_add, mul_smul_comm, add_right_comm n (d i)]
    rw [mul_left_comm, mul_comm (a i)]
    abel) y
  exact ⟨fun n => (LinearMap.proj n).comp F, fun n i f => congrFun (hF i f) n, fun n =>
    congrFun h1 n⟩

/-- Partial derivatives commute. -/
theorem pderiv_comm (i j : σ) (f : MvPolynomial σ K) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  classical
  have h : ⁅(pderiv i : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)), pderiv j⁆ = 0 :=
    derivation_ext fun k => by
      rw [Derivation.commutator_apply, pderiv_X, pderiv_X, Pi.single_apply, Pi.single_apply]
      split_ifs <;> simp
  exact sub_eq_zero.1 (congrArg (fun D => D f) h)

/-- The partial derivative of the product with a variable. -/
theorem pderiv_X_mul [DecidableEq σ] (i j : σ) (f : MvPolynomial σ K) :
    pderiv i (X j * f) = X j * pderiv i f + if j = i then f else 0 := by
  rw [Derivation.leibniz, pderiv_X, Pi.single_apply, smul_eq_mul, smul_eq_mul, mul_ite, mul_one,
    mul_zero]

variable {τ : σ → σ} {w : σ → K}

/-- The exponential of `-t / 2` times the sum of the `w_i ∂_i ∂_(τ i)`. -/
theorem exists_twist_smul (hτ : Function.Involutive τ) (hw : ∀ i, w (τ i) = w i) (t : K) :
    ∃ U : MvPolynomial σ K →ₗ[K] MvPolynomial σ K, U 1 = 1 ∧
      (∀ i f, U (X i * f) = X i * U f - (t * w i) • pderiv (τ i) (U f)) ∧
      ∀ i f, pderiv i (U f) = U (pderiv i f) := by
  classical
  have hswap : ∀ i j, τ i = j ↔ τ j = i := fun i j =>
    ⟨fun h => by rw [← h, hτ], fun h => by rw [← h, hτ]⟩
  let B : σ → Module.End K (MvPolynomial σ K) := fun i =>
    LinearMap.mulLeft K (X i) - (t * w i) • (pderiv (τ i)).toLinearMap
  have hB : ∀ i f, B i f = X i * f - (t * w i) • pderiv (τ i) f := fun i f => rfl
  obtain ⟨U, h1, hU⟩ := exists_linearMap_mul_X B (fun i j => by
    refine LinearMap.ext fun f => ?_
    simp only [Module.End.mul_apply, hB, map_sub, Derivation.map_smul, pderiv_X_mul, mul_sub,
      smul_sub, smul_add, mul_smul_comm]
    rw [pderiv_comm (τ i) (τ j), smul_comm (t * w i), mul_left_comm (X i) (X j)]
    by_cases h : τ i = j
    · rw [if_pos h.symm, if_pos ((hswap i j).1 h).symm, show w j = w i by rw [← h, hw]]
      abel
    · rw [if_neg (Ne.symm h), if_neg fun h' => h ((hswap i j).2 h'.symm), smul_zero, smul_zero]
      abel) 1
  refine ⟨U, h1, hU, fun i f => ?_⟩
  induction f using MvPolynomial.induction_on with
  | C c => rw [C_eq_smul_one, map_smul, h1, ← C_eq_smul_one, pderiv_C, map_zero]
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
  | mul_X f j hf =>
    rw [mul_comm, hU, hB, map_sub, Derivation.map_smul, pderiv_X_mul, pderiv_X_mul, map_add, hU, hB,
      pderiv_comm i, hf]
    split_ifs
    · abel
    · rw [map_zero]
      abel

/-- The exponential of half the sum of the `-w_i ∂_i ∂_(τ i)`. -/
theorem exists_twist (hτ : Function.Involutive τ) (hw : ∀ i, w (τ i) = w i) :
    ∃ U : MvPolynomial σ K ≃ₗ[K] MvPolynomial σ K, U 1 = 1 ∧
      (∀ i f, U (X i * f) = X i * U f - w i • pderiv (τ i) (U f)) ∧
      ∀ i f, pderiv i (U f) = U (pderiv i f) := by
  have key : ∀ t : K, ∀ U V : MvPolynomial σ K →ₗ[K] MvPolynomial σ K, U 1 = 1 → V 1 = 1 →
      (∀ i f, U (X i * f) = X i * U f - (t * w i) • pderiv (τ i) (U f)) →
      (∀ i f, V (X i * f) = X i * V f - (-t * w i) • pderiv (τ i) (V f)) →
      (∀ i f, pderiv i (V f) = V (pderiv i f)) → V ∘ₗ U = LinearMap.id :=
    fun t U V hU hV hUX hVX hVd => linearMap_ext_mul_X (B := fun i => LinearMap.mulLeft K (X i))
      (by simp [hU, hV])
      (fun i f => by
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, hUX, map_sub, map_smul, hVX, hVd]
        rw [neg_mul, neg_smul]
        abel) fun i f => rfl
  obtain ⟨U, hU, hUX, hUd⟩ := exists_twist_smul hτ hw (1 : K)
  obtain ⟨V, hV, hVX, hVd⟩ := exists_twist_smul hτ hw (-1 : K)
  exact ⟨LinearEquiv.ofLinearMap U V (key (-1) V U hV hU hVX (by simpa using hUX) hUd)
    (key 1 U V hU hV hUX hVX hVd), hU, by simpa using hUX, hUd⟩

/-- A partial derivative and a family: their bracket is a multiple of a shift of the family as soon
as this holds at `1`. -/
theorem IsShiftFamily.smul_pderiv_apply {F : ℤ → MvPolynomial σ K →ₗ[K] MvPolynomial σ K}
    (hF : IsShiftFamily d a F) {b c : K} {j : σ} {e : ℤ}
    (h : ∀ n, b • pderiv j (F n 1) = c • F (n + e) 1) (n : ℤ) (f : MvPolynomial σ K) :
    b • pderiv j (F n f) = b • F n (pderiv j f) + c • F (n + e) f := by
  classical
  let G : ℤ → MvPolynomial σ K →ₗ[K] MvPolynomial σ K := fun n =>
    b • ((pderiv j).toLinearMap ∘ₗ F n - F n ∘ₗ (pderiv j).toLinearMap)
  have hG : ∀ n f, G n f = b • (pderiv j (F n f) - F n (pderiv j f)) := fun n f => rfl
  have key : G = fun n => c • F (n + e) := IsShiftFamily.ext (d := d) (a := a)
    (fun n i f => by
      rw [hG, hG, hG, hF, pderiv_X_mul, map_add, map_add, hF, pderiv_X_mul, Derivation.map_smul]
      simp only [smul_sub, smul_add, mul_sub, mul_smul_comm, smul_comm (a i) b]
      split_ifs
      · abel
      · rw [map_zero]
        abel)
    (fun n i f => by
      simp only [LinearMap.smul_apply]
      rw [hF, smul_add, mul_smul_comm, smul_comm (a i) c, add_right_comm n (d i)])
    fun n => by rw [hG, pderiv_one, map_zero, sub_zero, h, LinearMap.smul_apply]
  have h' := LinearMap.congr_fun (congrFun key n) f
  rw [hG, smul_sub, LinearMap.smul_apply, sub_eq_iff_eq_add'] at h'
  exact h'

variable {U : MvPolynomial σ K ≃ₗ[K] MvPolynomial σ K}
  (hU : ∀ i f, U (X i * f) = X i * U f - w i • pderiv (τ i) (U f))
  (hUd : ∀ i f, pderiv i (U f) = U (pderiv i f))

include hU hUd in
/-- Conjugation with the twist gives a family with other coefficients. -/
theorem IsShiftFamily.conj {F : ℤ → MvPolynomial σ K →ₗ[K] MvPolynomial σ K}
    (hF : IsShiftFamily d a F) {q : σ → K}
    (h : ∀ i n, w i • pderiv (τ i) (F n 1) = (a i - q i) • F (n + d i) 1) :
    IsShiftFamily d q fun n => U.toLinearMap ∘ₗ F n ∘ₗ U.symm.toLinearMap := by
  intro n i f
  obtain ⟨f, rfl⟩ := U.surjective f
  have e : X i * U f = U (X i * f + w i • pderiv (τ i) f) := by
    rw [map_add, map_smul, hU, hUd, sub_add_cancel]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [e, U.symm_apply_apply, U.symm_apply_apply, map_add, hF, map_smul]
  have h' := hF.smul_pderiv_apply (h i) n f
  rw [← sub_eq_iff_eq_add] at h'
  rw [← h', sub_smul, map_add, map_add, map_sub, map_sub, map_smul, map_smul, map_smul, hU, hUd]
  abel

/-- A family which does not move the variables of `S` multiplies by their polynomials. -/
theorem IsShiftFamily.apply_mul {F : ℤ → MvPolynomial σ K →ₗ[K] MvPolynomial σ K}
    (hF : IsShiftFamily d a F) {S : Set σ} (ha : ∀ i ∈ S, a i = 0) {g : MvPolynomial σ K}
    (hg : g ∈ supported K S) (n : ℤ) (f : MvPolynomial σ K) : F n (g * f) = g * F n f := by
  induction hg using Algebra.adjoin_induction generalizing f with
  | mem g hg =>
    obtain ⟨i, hi, rfl⟩ := hg
    rw [hF, ha i hi, zero_smul, add_zero]
  | algebraMap r => rw [← Algebra.smul_def, map_smul, Algebra.smul_def]
  | add g g' _ _ h h' => rw [add_mul, map_add, h, h', add_mul]
  | mul g g' _ _ h h' => rw [mul_assoc, h, h', mul_assoc]

include hU in
/-- The twist fixes the polynomials in variables none of which is the partner of another. -/
theorem twist_of_mem_supported (h1 : U 1 = 1) {S : Set σ} (hS : ∀ i ∈ S, τ i ∉ S)
    {f : MvPolynomial σ K} (hf : f ∈ supported K S) : U f = f := by
  rw [supported_eq_range_rename] at hf
  obtain ⟨f, rfl⟩ := hf
  induction f using MvPolynomial.induction_on with
  | C c => rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_C, C_eq_smul_one, map_smul, h1]
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | mul_X f i hf =>
    have h : pderiv (τ i) (rename Subtype.val f : MvPolynomial σ K) = 0 := by
      classical
      refine pderiv_eq_zero_of_notMem_vars fun h => ?_
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (vars_rename Subtype.val f h)
      exact hS i i.2 (hj ▸ j.2)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hf ⊢
    rw [map_mul, rename_X, mul_comm, hU, hf, h, smul_zero, sub_zero]

include hU hUd in
open scoped Classical in
/-- **The twisted product of eigenvectors in the two halves of the variables** is an eigenvector of
a family whose values at `1` are sums of values in the two halves. -/
theorem apply_twist_mul (h1 : U 1 = 1) {S : Set σ} (hS : ∀ i, τ i ∈ S ↔ i ∉ S) {q : σ → K}
    {F : ℤ → MvPolynomial σ K →ₗ[K] MvPolynomial σ K} (hF : IsShiftFamily d q F)
    {y z : ℤ → MvPolynomial σ K} (hyz : ∀ n, F n 1 = y n + z n)
    (hy : ∀ n, y n ∈ supported K S) (hz : ∀ n, z n ∈ supported K Sᶜ)
    (hyd : ∀ i ∉ S, ∀ n, w i • pderiv (τ i) (y n) = -q i • y (n + d i))
    (hzd : ∀ i ∈ S, ∀ n, w i • pderiv (τ i) (z n) = -q i • z (n + d i))
    {b c : K} (hb : y 0 = C b) (hc : z 0 = C c) {f g : MvPolynomial σ K}
    (hf : f ∈ supported K S) (hg : g ∈ supported K Sᶜ) {α β : K} (hα : F 0 f = α • f)
    (hβ : F 0 g = β • g) : F 0 (U (f * g)) = (α + β - (b + c)) • U (f * g) := by
  have hS₁ : ∀ i ∈ S, τ i ∉ S := fun i hi h => (hS i).1 h hi
  have hS₂ : ∀ i ∈ Sᶜ, τ i ∉ Sᶜ := fun i hi h => h ((hS i).2 hi)
  have hzero : ∀ {T : Set σ} {i : σ} {p : MvPolynomial σ K}, p ∈ supported K T → i ∉ T →
      pderiv i p = 0 := fun hp hi =>
    pderiv_eq_zero_of_notMem_vars fun h => hi (mem_supported.1 hp h)
  obtain ⟨Y, hY, hY1⟩ := exists_isShiftFamily d (S.indicator q) y
  obtain ⟨Z, hZ, hZ1⟩ := exists_isShiftFamily d (Sᶜ.indicator q) z
  have hYc := hY.conj hU hUd (q := q) fun i n => by
    rw [hY1, hY1]
    by_cases hi : i ∈ S
    · rw [hzero (hy n) (hS₁ i hi), Set.indicator_of_mem hi, sub_self, zero_smul, smul_zero]
    · rw [hyd i hi, Set.indicator_of_notMem hi, zero_sub]
  have hZc := hZ.conj hU hUd (q := q) fun i n => by
    rw [hZ1, hZ1]
    by_cases hi : i ∈ S
    · rw [hzd i hi, Set.indicator_of_notMem (by simpa using hi), zero_sub]
    · rw [hzero (hz n) (hS₂ i hi), Set.indicator_of_mem hi, sub_self, zero_smul, smul_zero]
  have key : ∀ h, F 0 (U h) = U (Y 0 h + Z 0 h) := fun h => by
    have e := hF.ext (G := fun n => U.toLinearMap ∘ₗ Y n ∘ₗ U.symm.toLinearMap +
      U.toLinearMap ∘ₗ Z n ∘ₗ U.symm.toLinearMap)
      (fun n i f => by
        rw [LinearMap.add_apply, hYc, hZc, LinearMap.add_apply, LinearMap.add_apply, mul_add,
          smul_add]
        abel)
      fun n => by
        have h1' : U.symm 1 = 1 := by rw [LinearEquiv.symm_apply_eq, h1]
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [h1', hY1, hZ1, twist_of_mem_supported hU h1 hS₁ (hy n),
          twist_of_mem_supported hU h1 hS₂ (hz n), hyz]
    have e' := LinearMap.congr_fun (congrFun e 0) (U h)
    simpa using e'
  have hYS : ∀ i ∈ Sᶜ, S.indicator q i = 0 := fun i hi => Set.indicator_of_notMem hi q
  have hZS : ∀ i ∈ S, Sᶜ.indicator q i = 0 := fun i hi => Set.indicator_of_notMem (not_not.2 hi) q
  have hYf : Y 0 f = (α - c) • f := by
    have e := key f
    rw [twist_of_mem_supported hU h1 hS₁ hf, hα] at e
    nth_rw 1 [← twist_of_mem_supported hU h1 hS₁ hf] at e
    rw [← map_smul] at e
    have e' := hZ.apply_mul hZS hf 0 1
    rw [mul_one, hZ1, hc, mul_comm, C_mul'] at e'
    rw [sub_smul, ← e', eq_sub_iff_add_eq, ← U.injective e]
  have hZg : Z 0 g = (β - b) • g := by
    have e := key g
    rw [twist_of_mem_supported hU h1 hS₂ hg, hβ] at e
    nth_rw 1 [← twist_of_mem_supported hU h1 hS₂ hg] at e
    rw [← map_smul] at e
    have e' := hY.apply_mul hYS hg 0 1
    rw [mul_one, hY1, hb, mul_comm, C_mul'] at e'
    rw [sub_smul, ← e', eq_sub_iff_add_eq', ← U.injective e]
  rw [key, hZ.apply_mul hZS hf, hZg, mul_comm f, hY.apply_mul hYS hg, hYf, mul_comm f, ← map_smul]
  congr 1
  rw [mul_smul_comm, smul_mul_assoc, ← add_smul]
  congr 1
  ring

end FurtherNotions.AnnulusBasis

import Canon.Lemmas.LieSuper.Duflo.Functorial
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# The convolution exponential

For a zero bracket and a field of characteristic zero, `LieSuper.UniversalEnveloping.cexp s hs f`
is the convolution exponential `∑ f ^ n / n!` of a linear map `f : U(s) → A` and `clog` is the
convolution logarithm; both are transported from the graded completion along `pieces`.
-/

namespace LieSuper

namespace UniversalEnveloping

open scoped TensorProduct

section Exp

variable {k : Type*} [Field k] [CharZero k] {W : Type*} [AddCommGroup W] [Module k W]
  (s : LieSuperalgebraB k W) (hs : s.bracket = 0) {A : Type*} [Ring A] [Algebra k A]

/-- The convolution exponential `exp⋆ f = ∑ f ^ n / n!` of a linear map `U(s) → A`, for a zero
bracket; it is meant for `f` with `f 1 = 0`. -/
noncomputable def cexp (f : WithConv (UniversalEnveloping s →ₗ[k] A)) :
    WithConv (UniversalEnveloping s →ₗ[k] A) :=
  (pieces s hs).symm (GradedCompletion.exp (pieces s hs f))

/-- The convolution logarithm, meant for `f` with `f 1 = 1`. -/
noncomputable def clog (f : WithConv (UniversalEnveloping s →ₗ[k] A)) :
    WithConv (UniversalEnveloping s →ₗ[k] A) :=
  (pieces s hs).symm (GradedCompletion.log (pieces s hs f))

variable {s hs}

/-- The rational number `1 / n!`, read in the field `k`. -/
theorem algebraMap_inv_factorial (n : ℕ) :
    algebraMap ℚ k ((n.factorial : ℚ)⁻¹) = (n.factorial : k)⁻¹ := by
  rw [map_inv₀, map_natCast]

omit [CharZero k] in
/-- The formal sum of the parts of a map that vanishes at `1` has no term of degree `0`. -/
theorem component_zero_pieces_of_apply_one_eq_zero
    {f : WithConv (UniversalEnveloping s →ₗ[k] A)} (hf : f.ofConv 1 = 0) :
    GradedCompletion.component (convDegree s hs A) 0 (pieces s hs f) = 0 := by
  rw [component_pieces]
  apply WithConv.ofConv_injective
  ext u
  rw [piece_zero_apply, hf, smul_zero]
  rfl

omit [CharZero k] in
/-- The formal sum of the parts of a map with the value `1` at `1` has the term `1` in degree
`0`. -/
theorem component_zero_pieces_of_apply_one_eq_one
    {f : WithConv (UniversalEnveloping s →ₗ[k] A)} (hf : f.ofConv 1 = 1) :
    GradedCompletion.component (convDegree s hs A) 0 (pieces s hs f) = 1 := by
  rw [component_pieces]
  apply WithConv.ofConv_injective
  ext u
  rw [piece_zero_apply, hf, ← Algebra.algebraMap_eq_smul_one]
  rfl

/-- The part of degree `d` of the convolution exponential. -/
theorem piece_cexp (d : ℕ) (f : WithConv (UniversalEnveloping s →ₗ[k] A)) :
    piece s hs d (cexp s hs f) =
      ∑ n ∈ Finset.range (d + 1), (n.factorial : k)⁻¹ • piece s hs d (f ^ n) := by
  rw [cexp, piece_pieces_symm, GradedCompletion.component_exp]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← map_pow, component_pieces, algebraMap_inv_factorial]

omit [CharZero k] in
/-- A sum by degrees does not change when each of its terms is restricted to the homogeneous
component of its degree. -/
theorem byDegree_comp_degreeComp {M : Type*} [AddCommGroup M] [Module k M]
    (G : ℕ → UniversalEnveloping s →ₗ[k] M) :
    byDegree s hs (fun d => G d ∘ₗ degreeComp s hs d) = byDegree s hs G := by
  ext u
  obtain ⟨N, hN⟩ := exists_degreeComp_eq_zero s hs u
  rw [byDegree_eq_sum s hs _ u hN, byDegree_eq_sum s hs _ u hN]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [LinearMap.comp_apply, degreeComp_degreeComp, if_pos rfl]

/-- The convolution exponential on the component of degree `n`: the sum of the terms
`f ^ m / m!` with `m ≤ n`. -/
theorem ofConv_cexp (f : WithConv (UniversalEnveloping s →ₗ[k] A)) :
    (cexp s hs f).ofConv = byDegree s hs fun n =>
      ∑ m ∈ Finset.Iic n, (m.factorial : k)⁻¹ • convPow s f.ofConv m := by
  rw [← byDegree_comp_degreeComp]
  ext u
  rw [cexp, pieces_symm_apply]
  congr 2
  funext d
  rw [← piece_pieces_symm, ← cexp, piece_cexp]
  ext v
  have hI : Finset.Iic d = Finset.range (d + 1) := by
    ext m
    rw [Finset.mem_Iic, Finset.mem_range, Nat.lt_succ_iff]
  rw [hI, WithConv.ofConv_sum, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [WithConv.ofConv_smul, LinearMap.smul_apply, LinearMap.smul_apply, piece_apply,
    convPow_eq_pow, WithConv.toConv_ofConv]

/-- The convolution exponential of a map supported in degree one: `f ^ n / n!` on the
component of degree `n`. -/
theorem ofConv_cexp_of_mem {f : WithConv (UniversalEnveloping s →ₗ[k] A)}
    (hf : f ∈ convDegree s hs A 1) :
    (cexp s hs f).ofConv = byDegree s hs fun n => (n.factorial : k)⁻¹ • convPow s f.ofConv n := by
  ext u
  rw [cexp, pieces_symm_apply]
  congr 2
  funext d
  rw [← piece_pieces_symm, ← cexp, piece_cexp]
  have hpow : ∀ n : ℕ, f ^ n ∈ convDegree s hs A n := fun n => by
    have h := SetLike.pow_mem_graded n hf
    rwa [smul_eq_mul, mul_one] at h
  rw [Finset.sum_eq_single d]
  · rw [piece_of_mem s hs (hpow d), if_pos rfl, WithConv.ofConv_smul, convPow_eq_pow,
      WithConv.toConv_ofConv]
  · intro n _ hn
    rw [piece_of_mem s hs (hpow n), if_neg (Ne.symm hn), smul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_self d)) h

/-- The value of a convolution exponential at `1`. -/
theorem cexp_apply_one (f : WithConv (UniversalEnveloping s →ₗ[k] A)) :
    (cexp s hs f).ofConv 1 = 1 := by
  have h1 : piece s hs 0 (cexp s hs f) = 1 := by
    rw [cexp, piece_pieces_symm, GradedCompletion.component_zero_exp]
  have h2 := piece_zero_apply s hs (cexp s hs f) 1
  rw [h1, map_one (counit s), one_smul] at h2
  rw [← h2]
  change algebraMap k A (counit s 1) = 1
  rw [map_one, map_one]

/-- The convolution exponential of a sum of two commuting maps without constant term. -/
theorem cexp_add {f h : WithConv (UniversalEnveloping s →ₗ[k] A)} (hf : f.ofConv 1 = 0)
    (hh : h.ofConv 1 = 0) (hc : Commute f h) :
    cexp s hs (f + h) = cexp s hs f * cexp s hs h := by
  rw [cexp, map_add, GradedCompletion.exp_add (component_zero_pieces_of_apply_one_eq_zero hf)
    (component_zero_pieces_of_apply_one_eq_zero hh) (hc.map (pieces s hs)), map_mul]
  rfl

/-- The convolution exponential of a convolution logarithm. -/
theorem cexp_clog {f : WithConv (UniversalEnveloping s →ₗ[k] A)} (hf : f.ofConv 1 = 1) :
    cexp s hs (clog s hs f) = f := by
  rw [cexp, clog, AlgEquiv.apply_symm_apply,
    GradedCompletion.exp_log (component_zero_pieces_of_apply_one_eq_one hf),
    AlgEquiv.symm_apply_apply]

/-- The convolution exponential commutes with every algebra map of convolution algebras that
commutes with the parts on the homogeneous components. -/
theorem cexp_algHom {W' : Type*} [AddCommGroup W'] [Module k W'] {s' : LieSuperalgebraB k W'}
    {hs' : s'.bracket = 0} {B : Type*} [Ring B] [Algebra k B]
    (Φ : WithConv (UniversalEnveloping s' →ₗ[k] A) →ₐ[k] WithConv (UniversalEnveloping s →ₗ[k] B))
    (hΦ : ∀ d f, piece s hs d (Φ f) = Φ (piece s' hs' d f))
    (f : WithConv (UniversalEnveloping s' →ₗ[k] A)) :
    cexp s hs (Φ f) = Φ (cexp s' hs' f) := by
  refine conv_ext s hs fun d => ?_
  rw [hΦ, piece_cexp, piece_cexp, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, ← map_pow, hΦ]

/-- Composition with an algebra map of the coefficients, as an algebra map of convolution
algebras. -/
noncomputable def convMapRight {B : Type*} [Ring B] [Algebra k B] (ρ : A →ₐ[k] B) :
    WithConv (UniversalEnveloping s →ₗ[k] A) →ₐ[k] WithConv (UniversalEnveloping s →ₗ[k] B) where
  toFun f := WithConv.toConv (ρ.toLinearMap ∘ₗ f.ofConv)
  map_one' := by
    apply WithConv.ofConv_injective
    ext u
    change ρ (algebraMap k A (counit s u)) = algebraMap k B (counit s u)
    rw [AlgHom.commutes]
  map_mul' f h := by
    apply WithConv.ofConv_injective
    exact LinearMap.algHom_comp_convMul_distrib ρ f h
  map_zero' := by
    apply WithConv.ofConv_injective
    ext u
    change ρ 0 = 0
    rw [map_zero]
  map_add' f h := by
    apply WithConv.ofConv_injective
    ext u
    change ρ (f.ofConv u + h.ofConv u) = ρ (f.ofConv u) + ρ (h.ofConv u)
    rw [map_add]
  commutes' c := by
    apply WithConv.ofConv_injective
    ext u
    change ρ (c • algebraMap k A (counit s u)) = c • algebraMap k B (counit s u)
    rw [map_smul, AlgHom.commutes]

/-- An algebra map of the coefficients commutes with the convolution exponential. -/
theorem algHom_comp_cexp {B : Type*} [Ring B] [Algebra k B] (ρ : A →ₐ[k] B)
    (f : WithConv (UniversalEnveloping s →ₗ[k] A)) :
    ρ.toLinearMap ∘ₗ (cexp s hs f).ofConv =
      (cexp s hs (WithConv.toConv (ρ.toLinearMap ∘ₗ f.ofConv))).ofConv := by
  have h := cexp_algHom (hs := hs) (hs' := hs) (convMapRight ρ) (fun d f => rfl) f
  exact (congrArg WithConv.ofConv h).symm

/-- Composition with an induced map commutes with the convolution exponential. -/
theorem cexp_convComap {W' : Type*} [AddCommGroup W'] [Module k W'] {s' : LieSuperalgebraB k W'}
    {hs' : s'.bracket = 0} (p : W →ₗ[k] W')
    (hp : ∀ (i : ZMod 2) (x : W), x ∈ s.part i → p x ∈ s'.part i)
    (hb : ∀ x y : W, p (s.bracket x y) = s'.bracket (p x) (p y))
    (f : WithConv (UniversalEnveloping s' →ₗ[k] A)) :
    cexp s hs (convComap p hp hb f) = convComap p hp hb (cexp s' hs' f) :=
  cexp_algHom (convComap p hp hb) (fun d f => piece_convComap p hp hb hs hs' d f) f

end Exp

end UniversalEnveloping

end LieSuper

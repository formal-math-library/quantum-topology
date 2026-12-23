/-
Norms of roots of unity in the fibres of a finite cover of the affine line.
-/
import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Norm.Basic

/-!
# Norms of roots of unity

Let `R` be a Dedekind domain over a field `k`. The norm of an element modulo an ideal is
multiplicative in the ideal, with coefficients in any `k`-algebra. So a root of unity of order `N`
modulo `𝔭 J ^ N` has the norm of its value modulo `𝔭`. This applies to the fibres of a finite cover
of the affine line in which all points but one have multiplicities divisible by `N`.

## Main results

* `CurveLine.norm_reduction_mul`: norms are multiplicative in the ideal.
* `CurveLine.norm_eq_of_pow_eq_one`: the norm of a root of unity in a fibre.
-/

open Polynomial TensorProduct

namespace ComparisonTheorems.GeometricCanonicalBasis.CurveLine

section Exact

variable {E K V Q : Type*} [CommRing E] [AddCommGroup K] [AddCommGroup V] [AddCommGroup Q]
  [Module E K] [Module E V] [Module E Q] [Module.Free E K] [Module.Finite E K] [Module.Finite E V]
  [Module.Free E Q]

/-- The determinant is multiplicative in short exact sequences of free modules. -/
theorem det_eq_mul_of_exact {j : K →ₗ[E] V} {p : V →ₗ[E] Q} (hj : Function.Injective j)
    (hp : Function.Surjective p) (hex : Function.Exact j p) {TK : K →ₗ[E] K} {T : V →ₗ[E] V}
    {TQ : Q →ₗ[E] Q} (h1 : ∀ x, T (j x) = j (TK x)) (h2 : ∀ x, p (T x) = TQ (p x)) :
    T.det = TK.det * TQ.det := by
  have he : LinearMap.ker p ≤ (LinearMap.ker p).comap T := fun x hx => by
    rw [Submodule.mem_comap, LinearMap.mem_ker, h2, LinearMap.mem_ker.1 hx, map_zero]
  let e₁ : K ≃ₗ[E] LinearMap.ker p :=
    (LinearEquiv.ofInjective j hj).trans (LinearEquiv.ofEq _ _ hex.linearMap_ker_eq.symm)
  let e₂ : (V ⧸ LinearMap.ker p) ≃ₗ[E] Q := p.quotKerEquivOfSurjective hp
  have := Module.Free.of_equiv e₁
  have := Module.Finite.equiv e₁
  have := Module.Free.of_equiv e₂.symm
  rw [LinearMap.det_eq_det_mul_det (LinearMap.ker p) T he, ← LinearMap.det_conj TK e₁,
    ← LinearMap.det_conj TQ e₂.symm]
  congr 2
  · refine LinearMap.ext fun w => ?_
    obtain ⟨x, rfl⟩ := e₁.surjective w
    refine Subtype.ext ?_
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.symm_apply_apply]
    exact h1 x
  · refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    refine e₂.injective ?_
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearEquiv.symm_symm,
      LinearEquiv.apply_symm_apply]
    exact h2 x

end Exact

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R] (E : Type*) [CommRing E] [Algebra k E]

/-- Reduction modulo an ideal. -/
noncomputable abbrev reduction (I : Ideal R) : E ⊗[k] R →ₐ[E] E ⊗[k] (R ⧸ I) :=
  Algebra.TensorProduct.map (AlgHom.id E E) (Ideal.Quotient.mkₐ k I)

/-- Linear maps between quotients commute with multiplication. -/
theorem baseChange_reduction_mul {I J : Ideal R} (f : (R ⧸ I) →ₗ[R] R ⧸ J) (x : E ⊗[k] R)
    (y : E ⊗[k] (R ⧸ I)) : (f.restrictScalars k).baseChange E (reduction E I x * y) =
      reduction E J x * (f.restrictScalars k).baseChange E y := by
  induction x with
  | zero => simp
  | add x x' h h' => rw [map_add, add_mul, map_add, h, h', map_add, add_mul]
  | tmul e r =>
    induction y with
    | zero => simp
    | add x x' h h' => rw [mul_add, map_add, h, h', map_add, mul_add]
    | tmul e' y =>
      simp only [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        LinearMap.baseChange_tmul]
      exact congrArg ((e * e') ⊗ₜ[k] ·) (f.map_smul r y)

variable [IsDedekindDomain R]

/-- Norms modulo ideals are multiplicative in the ideal. -/
theorem norm_reduction_mul {I J : Ideal R} (h : I * J ≠ ⊥) [Module.Finite k (R ⧸ I * J)]
    (x : E ⊗[k] R) : Algebra.norm E (reduction E (I * J) x) =
      Algebra.norm E (reduction E I x) * Algebra.norm E (reduction E J x) := by
  have hI : I ≠ 0 := left_ne_zero_of_mul h
  have : Module.Finite k (R ⧸ J) := Module.Finite.of_surjective
    (Ideal.Quotient.factorₐ k (Ideal.mul_le_right : I * J ≤ J)).toLinearMap
    (Ideal.Quotient.factor_surjective Ideal.mul_le_right)
  obtain ⟨a, ha⟩ := IsDedekindDomain.exists_sup_span_eq (Ideal.mul_le_left : I * J ≤ I) h
  have haI : a ∈ I := ha ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self a)
  -- the exact sequence
  let j : (R ⧸ J) →ₗ[R] R ⧸ I * J := Submodule.mapQ J (I * J) (LinearMap.mulLeft R a)
    fun r hr => Ideal.mul_mem_mul haI hr
  let p : (R ⧸ I * J) →ₗ[R] R ⧸ I := Submodule.factor Ideal.mul_le_left
  have hj : Function.Injective j := (injective_iff_map_eq_zero _).2 fun y hy => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h1 : I * Ideal.span {r} ≤ I * J := by
      conv_lhs => rw [← ha, Ideal.sup_mul, Ideal.span_singleton_mul_span_singleton]
      rw [sup_le_iff, Ideal.span_singleton_le_iff_mem]
      exact ⟨Ideal.mul_le_left, Ideal.Quotient.eq_zero_iff_mem.1 hy⟩
    rw [Ideal.Quotient.eq_zero_iff_mem, ← Ideal.span_singleton_le_iff_mem, ← Ideal.dvd_iff_le]
    exact (mul_dvd_mul_iff_left hI).1 (Ideal.dvd_iff_le.2 h1)
  have hp : Function.Surjective p := Submodule.factor_surjective Ideal.mul_le_left
  have hex : Function.Exact j p := fun y => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    constructor
    · intro h
      have h1 : r ∈ I := Ideal.Quotient.eq_zero_iff_mem.1 h
      rw [← ha] at h1
      obtain ⟨b, hb, c, hc, hbc⟩ := Submodule.mem_sup.1 h1
      obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.1 hc
      refine ⟨Ideal.Quotient.mk J d, Ideal.Quotient.eq.2 ?_⟩
      rw [LinearMap.mulLeft_apply, ← hbc, ← hd, sub_add_cancel_right]
      exact neg_mem hb
    · rintro ⟨z, hz⟩
      obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [← hz]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (I.mul_mem_right d haI)
  have h1 : Function.Injective ((j.restrictScalars k).baseChange E) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := E) (j.restrictScalars k) hj
  have h2 : Function.Surjective ((p.restrictScalars k).baseChange E) :=
    LinearMap.lTensor_surjective E (g := p.restrictScalars k) hp
  exact (det_eq_mul_of_exact h1 h2
    (lTensor_exact E (f := j.restrictScalars k) (g := p.restrictScalars k) hex hp)
    (TK := Algebra.lmul E _ (reduction E J x)) (T := Algebra.lmul E _ (reduction E (I * J) x))
    (TQ := Algebra.lmul E _ (reduction E I x))
    (fun y => (baseChange_reduction_mul E j x y).symm)
    (baseChange_reduction_mul E p x)).trans (mul_comm _ _)

/-- Norms modulo powers of an ideal. -/
theorem norm_reduction_pow {J : Ideal R} (hJ : J ≠ ⊥) (n : ℕ) [h : Module.Finite k (R ⧸ J ^ n)]
    (x : E ⊗[k] R) : Algebra.norm E (reduction E (J ^ n) x) =
      Algebra.norm E (reduction E J x) ^ n := by
  induction n generalizing h with
  | zero =>
    have : Subsingleton (R ⧸ J ^ 0) := Ideal.Quotient.subsingleton_iff.2
      ((pow_zero J).trans Ideal.one_eq_top)
    rw [Algebra.norm_apply, LinearMap.det_eq_one_of_subsingleton, pow_zero]
  | succ n ih =>
    have hle : J ^ (n + 1) ≤ J ^ n := Ideal.pow_le_pow_right n.le_succ
    have : Module.Finite k (R ⧸ J ^ n) := Module.Finite.of_surjective
      (Ideal.Quotient.factorₐ k hle).toLinearMap (Ideal.Quotient.factor_surjective hle)
    have : Module.Finite k (R ⧸ J ^ n * J) := by rwa [← pow_succ]
    rw [pow_succ J n, norm_reduction_mul E (mul_ne_zero (pow_ne_zero n hJ) hJ), ih, pow_succ]

/-- **The norm of a root of unity** modulo a prime times an `N`-th power is its value at the
prime. -/
theorem norm_reduction_of_pow_eq_one {z : R →ₐ[k] k} {I J : Ideal R} (hI : I ≠ ⊥) {N : ℕ}
    (hN : N ≠ 0) (h : I = RingHom.ker z * J ^ N) [Module.Finite k (R ⧸ I)] {x : E ⊗[k] R}
    (hx : reduction E I x ^ N = 1) : Algebra.norm E (reduction E I x) =
      Algebra.TensorProduct.rid k E E (Algebra.TensorProduct.map (AlgHom.id E E) z x) := by
  subst h
  have hJ : J ≠ ⊥ := ne_zero_pow hN (right_ne_zero_of_mul hI)
  have : Module.Finite k (R ⧸ J ^ N) := Module.Finite.of_surjective
    (Ideal.Quotient.factorₐ k (Ideal.mul_le_right : RingHom.ker z * J ^ N ≤ J ^ N)).toLinearMap
    (Ideal.Quotient.factor_surjective Ideal.mul_le_right)
  have hle : RingHom.ker z * J ^ N ≤ J := Ideal.mul_le_right.trans (Ideal.pow_le_self hN)
  have h1 : reduction E J x = Algebra.TensorProduct.map (AlgHom.id E E)
      (Ideal.Quotient.factorₐ k hle) (reduction E _ x) := by
    rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp]
    rfl
  rw [norm_reduction_mul E hI, norm_reduction_pow E hJ, ← map_pow, h1, ← map_pow, hx, map_one,
    map_one, mul_one]
  let e : (R ⧸ RingHom.ker z) ≃ₐ[k] k :=
    Ideal.quotientKerAlgEquivOfSurjective fun c => ⟨algebraMap k R c, z.commutes c⟩
  rw [← Algebra.norm_eq_of_algEquiv ((Algebra.TensorProduct.congr AlgEquiv.refl e).trans
    (Algebra.TensorProduct.rid k E E)), Algebra.norm_self]
  have h2 : z = e.toAlgHom.comp (Ideal.Quotient.mkₐ k (RingHom.ker z)) := rfl
  conv_rhs => rw [h2, Algebra.TensorProduct.map_id_comp]
  rfl

section Line

omit [IsDedekindDomain R]

variable [Algebra k[X] R] [IsScalarTower k k[X] R] [Algebra k[X] E] [IsScalarTower k k[X] E]

/-- **The fibre of a finite cover of the line** over a constant point. -/
theorem exists_fibreEquiv {c : k} (hE : algebraMap k[X] E X = algebraMap k E c) :
    ∃ e : E ⊗[k[X]] R ≃ₐ[E] E ⊗[k] (R ⧸ Ideal.span {algebraMap k[X] R (X - C c)}),
      ∀ r : R, e (1 ⊗ₜ r) = 1 ⊗ₜ Ideal.Quotient.mk _ r := by
  set I := Ideal.span {algebraMap k[X] R (X - C c)}
  have h1 : ((Algebra.TensorProduct.includeRight : R ⧸ I →ₐ[k] E ⊗[k] (R ⧸ I)).comp
      (Ideal.Quotient.mkₐ k I)).comp (IsScalarTower.toAlgHom k k[X] R) =
        IsScalarTower.toAlgHom k k[X] (E ⊗[k] (R ⧸ I)) := by
    refine Polynomial.algHom_ext ?_
    have h2 : Ideal.Quotient.mk I (algebraMap k[X] R X) = algebraMap k (R ⧸ I) c :=
      Ideal.Quotient.eq.2 (by
        rw [IsScalarTower.algebraMap_apply k k[X] R, ← map_sub]
        exact Ideal.mem_span_singleton_self _)
    change (1 : E) ⊗ₜ[k] Ideal.Quotient.mk I (algebraMap k[X] R X) = algebraMap k[X] E X ⊗ₜ 1
    rw [h2, hE, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_tmul]
  let f : R →ₐ[k[X]] E ⊗[k] (R ⧸ I) :=
    { toRingHom := ((Algebra.TensorProduct.includeRight : R ⧸ I →ₐ[k] E ⊗[k] (R ⧸ I)).comp
        (Ideal.Quotient.mkₐ k I)).toRingHom
      commutes' := fun p => DFunLike.congr_fun h1 p }
  let g : (R ⧸ I) →ₐ[k] E ⊗[k[X]] R := Ideal.Quotient.liftₐ I
    (Algebra.TensorProduct.includeRight.restrictScalars k) fun r hr => by
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.1 hr
      change (1 : E) ⊗ₜ[k[X]] (algebraMap k[X] R (X - C c) * s) = 0
      rw [← Algebra.smul_def, ← TensorProduct.smul_tmul, Algebra.smul_def, map_sub, hE,
        ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, sub_self, zero_mul, zero_tmul]
  refine ⟨AlgEquiv.ofAlgHom (Algebra.TensorProduct.lift (Algebra.ofId E _) f fun _ _ => .all _ _)
    (Algebra.TensorProduct.lift (Algebra.ofId E _) g fun _ _ => .all _ _) ?_ ?_, fun r => ?_⟩
  · ext r
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
    simp [f, g]
  · ext r
    simp [f, g]
  · simp [f]

omit [CommRing E] [Algebra k E] [Algebra k[X] E] [IsScalarTower k k[X] E] in
/-- The fibres of a finite cover of the line are finite. -/
theorem finite_fibre [Module.Finite k[X] R] (c : k) :
    Module.Finite k (R ⧸ Ideal.span {algebraMap k[X] R (X - C c)}) := by
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := k[X]) (M := R)
  refine Module.Finite.of_surjective (Fintype.linearCombination k fun i : Fin n =>
    Ideal.Quotient.mk (Ideal.span {algebraMap k[X] R (X - C c)}) (v i)) fun y => ?_
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨p, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k[X]).1
    (hv ▸ Submodule.mem_top : r ∈ _)
  refine ⟨fun i => (p i).eval c, ?_⟩
  rw [Fintype.linearCombination_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change Ideal.Quotient.mk (Ideal.span {algebraMap k[X] R (X - C c)}) ((p i).eval c • v i) = _
  refine Ideal.Quotient.eq.2 ?_
  obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (p := p i) (a := c)
  refine Ideal.mem_span_singleton.2 ⟨algebraMap k[X] R (-q) * v i, ?_⟩
  rw [← mul_assoc, ← map_mul, mul_neg, ← hq, neg_sub, ← Algebra.smul_def, sub_smul,
    ← Polynomial.algebraMap_eq, algebraMap_smul]

/-- **The norm of a root of unity** in a fibre of a finite cover of the line is its value at the one
point of multiplicity prime to the order. -/
theorem norm_eq_of_pow_eq_one [IsDedekindDomain R] [Module.Finite k[X] R] [FaithfulSMul k[X] R]
    {c : k} (hE : algebraMap k[X] E X = algebraMap k E c) {z : R →ₐ[k] k} {J : Ideal R} {N : ℕ}
    (hN : N ≠ 0) (h : Ideal.span {algebraMap k[X] R (X - C c)} = RingHom.ker z * J ^ N)
    {g : E ⊗[k[X]] R →ₐ[E] E} (hg : ∀ r, g (1 ⊗ₜ r) = algebraMap k E (z r)) {ζ : E ⊗[k[X]] R}
    (hζ : ζ ^ N = 1) : Algebra.norm E ζ = g ζ := by
  have := finite_fibre (R := R) c
  have hI := Ideal.span_singleton_eq_bot.not.2
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective k[X] R)).2 (X_sub_C_ne_zero c))
  obtain ⟨e, he⟩ := exists_fibreEquiv (R := R) E hE
  generalize Ideal.span {algebraMap k[X] R (X - C c)} = I at *
  obtain ⟨x, hx⟩ : ∃ x, reduction E I x = e ζ :=
    LinearMap.lTensor_surjective E (g := (Ideal.Quotient.mkₐ k I).toLinearMap)
      Ideal.Quotient.mk_surjective _
  rw [← Algebra.norm_eq_of_algEquiv e, ← hx, norm_reduction_of_pow_eq_one E
    hI hN h (by rw [hx, ← map_pow, hζ, map_one])]
  have h1 : ((Algebra.TensorProduct.rid k E E).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id E E) z)) =
        (g.comp e.symm.toAlgHom).comp (reduction E I) := by
    ext r
    have h2 : e.symm (1 ⊗ₜ Ideal.Quotient.mk I r) = 1 ⊗ₜ r := by rw [← he, e.symm_apply_apply]
    simp [h2, hg, Algebra.algebraMap_eq_smul_one]
  refine (DFunLike.congr_fun h1 x).trans ?_
  simp [hx]

end Line

end ComparisonTheorems.GeometricCanonicalBasis.CurveLine

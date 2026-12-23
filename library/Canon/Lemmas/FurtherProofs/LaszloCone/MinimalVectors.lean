/-
Vectors of minimal length in the orbits of the commutant of a family of matrices.
-/
import Canon.Lemmas.FurtherProofs.LaszloCone.Stable
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Vectors of minimal length

The units of the algebra of matrices that commute with `S` act by conjugation on an inner product
space of tuples of matrices.  The orbit of a stable vector contains a vector of minimal length,
which is the conjugate by a unique positive matrix of norm one and depends continuously on the
vector.  A stable vector has minimal length in its orbit exactly when its moment is zero.

## Main definitions

* `LaszloCone.conj`: the action.
* `LaszloCone.bracket`: its derivative.
* `LaszloCone.IsMinimal`: the vectors of minimal length.

## Main results

* `LaszloCone.IsBimodel.exists_retraction`: the stable vectors with zero moment are a retract of the
  stable vectors.
* `LaszloCone.IsBimodel.isConnected_moment`: the stable vectors with zero moment form a connected
  set if the stable vectors do.
-/

open Matrix Filter Topology Metric Set NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

noncomputable section

namespace LaszloCone

variable {n : ℕ} {κ : Type*} {𝕍 : Type*} [NormedAddCommGroup 𝕍] [InnerProductSpace ℂ 𝕍]
  {S : Set (Matrix (Fin n) (Fin n) ℂ)} {j : 𝕍 →ₗ[ℂ] κ → Matrix (Fin n) (Fin n) ℂ}
  {A B g : Matrix (Fin n) (Fin n) ℂ} {v w : 𝕍}

/-- The conjugation of a vector by a matrix. -/
def conj (j : 𝕍 →ₗ[ℂ] κ → Matrix (Fin n) (Fin n) ℂ) (g : Matrix (Fin n) (Fin n) ℂ) : 𝕍 →ₗ[ℂ] 𝕍 :=
  act j g g⁻¹

/-- The commutator of a matrix with a vector. -/
def bracket (j : 𝕍 →ₗ[ℂ] κ → Matrix (Fin n) (Fin n) ℂ) (A : Matrix (Fin n) (Fin n) ℂ) : 𝕍 →ₗ[ℂ] 𝕍 :=
  act j A 1 - act j 1 A

variable (S j) in
/-- The vectors of minimal length in their orbits. -/
def IsMinimal (v : 𝕍) : Prop :=
  ∀ g ∈ Subalgebra.centralizer ℂ S, IsUnit g → ‖v‖ ≤ ‖conj j g v‖

/-- The inverse of a matrix that commutes with `S`. -/
theorem inv_mem_centralizer (hA : A ∈ Subalgebra.centralizer ℂ S) :
    A⁻¹ ∈ Subalgebra.centralizer ℂ S := by
  by_cases h : IsUnit A
  · obtain ⟨u, rfl⟩ := h
    rw [← coe_units_inv]
    exact fun s hs => (Commute.units_inv_right (hA s hs : Commute s _)).eq
  · rw [nonsing_inv_apply_not_isUnit _ (mt (isUnit_iff_isUnit_det A).2 h)]
    exact zero_mem _

/-- The exponential of a matrix that commutes with `S`. -/
theorem exp_mem_centralizer (hA : A ∈ Subalgebra.centralizer ℂ S) (t : ℝ) :
    exp (t • A) ∈ Subalgebra.centralizer ℂ S := fun s hs =>
  (Commute.smul_right (hA s hs : Commute s A) t).exp_right.eq

/-- A positive unit that commutes with `S` is the exponential of a Hermitian matrix that does. -/
theorem exists_exp_eq {p : Matrix (Fin n) (Fin n) ℂ} (hp : p ∈ Subalgebra.centralizer ℂ S)
    (h0 : 0 ≤ p) (hu : IsUnit p) :
    ∃ A ∈ Subalgebra.centralizer ℂ S, IsSelfAdjoint A ∧ exp A = p :=
  ⟨CFC.log p, fun s hs =>
    (Commute.cfc_real (show Commute p s from (hp s hs).symm) Real.log).symm.eq, .log,
    CFC.exp_log p (IsStrictlyPositive.iff_of_unital.2 ⟨h0, hu⟩)⟩

variable (S) in
/-- The positive matrices of norm one that commute with `S`. -/
def normalised : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {t | t ∈ Subalgebra.centralizer ℂ S ∧ 0 ≤ t ∧ ‖t‖ = 1}

variable (S) in
/-- The positive matrices of norm one that commute with `S` form a compact set. -/
theorem isCompact_normalised : IsCompact (normalised S) := by
  have h1 : IsClosed (normalised S) := by
    have h2 : IsClosed {t : Matrix (Fin n) (Fin n) ℂ | t ∈ Subalgebra.centralizer ℂ S} := by
      have h3 : {t : Matrix (Fin n) (Fin n) ℂ | t ∈ Subalgebra.centralizer ℂ S} =
          ⋂ s ∈ S, {t | s * t = t * s} := by
        ext t
        simp [Subalgebra.mem_centralizer_iff]
      rw [h3]
      exact isClosed_biInter fun s _ => isClosed_eq (by fun_prop) (by fun_prop)
    exact h2.inter ((isClosed_le continuous_const continuous_id).inter
      (isClosed_eq continuous_norm continuous_const))
  exact Metric.isCompact_of_isClosed_isBounded h1
    (isBounded_closedBall.subset fun t ht => mem_closedBall_zero_iff.2 ht.2.2.le)

/-- A unit times its inverse. -/
theorem mul_inv_of_isUnit (hg : IsUnit g) : g * g⁻¹ = 1 :=
  mul_nonsing_inv _ ((isUnit_iff_isUnit_det g).1 hg)

namespace IsBimodel

variable (hj : IsBimodel S j)
include hj

/-- The matrices of a conjugated vector. -/
theorem apply_conj (hg : g ∈ Subalgebra.centralizer ℂ S) (v : 𝕍) (i : κ) :
    j (conj j g v) i = g * j v i * g⁻¹ :=
  hj.apply_act hg (inv_mem_centralizer hg) v i

/-- Conjugations compose. -/
theorem conj_conj (hA : A ∈ Subalgebra.centralizer ℂ S) (hB : B ∈ Subalgebra.centralizer ℂ S)
    (v : 𝕍) : conj j A (conj j B v) = conj j (A * B) v := hj.injective (funext fun i => by
  rw [hj.apply_conj hA, hj.apply_conj hB, hj.apply_conj (mul_mem hA hB), Matrix.mul_inv_rev]
  simp only [mul_assoc])

/-- The conjugation by the identity. -/
theorem conj_one (v : 𝕍) : conj j 1 v = v := by
  rw [conj, inv_one, hj.act_one]

/-- The square of the length of a conjugated vector. -/
theorem norm_conj_sq (hg : g ∈ Subalgebra.centralizer ℂ S) (v : 𝕍) :
    ((‖conj j g v‖ ^ 2 : ℝ) : ℂ) = ⟪v, act j (star g * g) (star g * g)⁻¹ v⟫_ℂ := by
  have h : ((‖conj j g v‖ ^ 2 : ℝ) : ℂ) = ⟪conj j g v, conj j g v⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  rw [h, conj, hj.inner_act hg (inv_mem_centralizer hg),
    hj.act_act (hj.star_mem_centralizer hg) (hj.star_mem_centralizer (inv_mem_centralizer hg)) hg
      (inv_mem_centralizer hg), Matrix.mul_inv_rev, star_eq_conjTranspose g⁻¹,
    conjTranspose_nonsing_inv, star_eq_conjTranspose g]

/-- The absolute value of a matrix that commutes with `S`. -/
theorem abs_mem_centralizer (hg : g ∈ Subalgebra.centralizer ℂ S) :
    CFC.abs g ∈ Subalgebra.centralizer ℂ S := fun s hs =>
  (Commute.cfcAbs_right (a := g) (b := s) (hg s hs : Commute s g).symm (by
    have h := hg (star s) (hj.star_mem s hs)
    exact (h : Commute (star s) g).symm)).eq

/-- The length of a conjugated vector depends only on the absolute value of the matrix. -/
theorem norm_conj_abs (hg : g ∈ Subalgebra.centralizer ℂ S) (v : 𝕍) :
    ‖conj j (CFC.abs g) v‖ = ‖conj j g v‖ := by
  have h1 := hj.norm_conj_sq (hj.abs_mem_centralizer hg) v
  rw [(CFC.abs_nonneg g).isSelfAdjoint.star_eq, CFC.abs_mul_abs, ← hj.norm_conj_sq hg] at h1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (Complex.ofReal_injective h1)

/-- The matrices of a commutator. -/
theorem apply_bracket (hA : A ∈ Subalgebra.centralizer ℂ S) (v : 𝕍) (i : κ) :
    j (bracket j A v) i = A * j v i - j v i * A := by
  rw [bracket, LinearMap.sub_apply, map_sub, Pi.sub_apply, hj.apply_act hA (one_mem _),
    hj.apply_act (one_mem _) hA, mul_one, one_mul]

/-- The commutator with a Hermitian matrix is symmetric. -/
theorem inner_bracket (hA : A ∈ Subalgebra.centralizer ℂ S) (hAs : IsSelfAdjoint A) (v w : 𝕍) :
    ⟪bracket j A v, w⟫_ℂ = ⟪v, bracket j A w⟫_ℂ := by
  rw [bracket, LinearMap.sub_apply, LinearMap.sub_apply, inner_sub_left, inner_sub_right,
    hj.inner_act hA (one_mem _), hj.inner_act (one_mem _) hA, hAs.star_eq, star_one]

/-- The derivative of a curve of conjugated vectors. -/
theorem hasDerivAt_conj_exp [Finite κ] (hA : A ∈ Subalgebra.centralizer ℂ S) (v : 𝕍) (t : ℝ) :
    HasDerivAt (fun t : ℝ => conj j (exp (t • A)) v) (bracket j A (conj j (exp (t • A)) v)) t := by
  have := Fintype.ofFinite κ
  have h1 : HasDerivAt (fun t : ℝ => fun i => exp (t • A) * j v i * exp (t • -A))
      (fun i => A * exp (t • A) * j v i * exp (t • -A) +
        exp (t • A) * j v i * (-A * exp (t • -A))) t :=
    hasDerivAt_pi.2 fun i => ((hasDerivAt_exp_smul_const' A t).mul_const (j v i)).mul
      (hasDerivAt_exp_smul_const' (-A) t)
  let L : (κ → Matrix (Fin n) (Fin n) ℂ) →L[ℂ] 𝕍 := LinearMap.toContinuousLinearMap j.leftInverse
  have h2 := (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h1
  have hL : ∀ x, L (j x) = x := fun x =>
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.2 hj.injective) x
  have h3 : ∀ t : ℝ, exp (t • -A) = (exp (t • A))⁻¹ := fun t => by
    rw [smul_neg, Matrix.exp_neg]
  refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  · rw [← hL (bracket j A _)]
    refine congrArg L (funext fun i => ?_)
    have h4 : Commute A (exp (t • A))⁻¹ := by
      rw [← h3]
      exact ((Commute.refl A).neg_right.smul_right t).exp_right
    rw [hj.apply_bracket hA, hj.apply_conj (exp_mem_centralizer hA t), h3, neg_mul, h4.eq]
    simp only [mul_neg, mul_assoc, sub_eq_add_neg]
  · refine (hL (conj j (exp (t • A)) v)).symm.trans (congrArg L (funext fun i => ?_))
    rw [hj.apply_conj (exp_mem_centralizer hA t), ← h3]

/-- The derivative of the square of the length of a curve of conjugated vectors. -/
theorem hasDerivAt_norm_conj_exp [Finite κ] (hA : A ∈ Subalgebra.centralizer ℂ S) (v : 𝕍) (t : ℝ) :
    HasDerivAt (fun t : ℝ => ‖conj j (exp (t • A)) v‖ ^ 2)
      (2 * (⟪conj j (exp (t • A)) v, bracket j A (conj j (exp (t • A)) v)⟫_ℂ).re) t := by
  have h := hj.hasDerivAt_conj_exp hA v t
  refine ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    (h.inner ℂ h)).congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t =>
      (inner_self_eq_norm_sq (𝕜 := ℂ) (conj j (exp (t • A)) v)).symm)
  rw [Complex.reCLM_apply, Complex.add_re, ← inner_conj_symm, Complex.conj_re, two_mul]

/-- A vector of minimal length has zero moment. -/
theorem inner_bracket_of_isMinimal [Finite κ] (hv : IsMinimal S j v)
    (hA : A ∈ Subalgebra.centralizer ℂ S) : (⟪v, bracket j A v⟫_ℂ).re = 0 := by
  have h1 := hj.hasDerivAt_norm_conj_exp hA v 0
  rw [zero_smul, exp_zero, hj.conj_one] at h1
  have h2 : IsLocalMin (fun t : ℝ => ‖conj j (exp (t • A)) v‖ ^ 2) 0 :=
    Eventually.of_forall fun t => by
      show ‖conj j (exp ((0 : ℝ) • A)) v‖ ^ 2 ≤ ‖conj j (exp (t • A)) v‖ ^ 2
      rw [zero_smul, exp_zero, hj.conj_one]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (hv _ (exp_mem_centralizer hA t) (Matrix.isUnit_exp _)) 2
  simpa using h2.hasDerivAt_eq_zero h1

/-- If the moment vanishes at the ends of a curve of conjugated vectors, the curve is constant. -/
theorem commute_of_inner_bracket [Finite κ] [FiniteDimensional ℂ 𝕍]
    (hA : A ∈ Subalgebra.centralizer ℂ S) (hAs : IsSelfAdjoint A)
    (h0 : (⟪v, bracket j A v⟫_ℂ).re = 0)
    (h1 : (⟪conj j (exp A) v, bracket j A (conj j (exp A) v)⟫_ℂ).re = 0) (i : κ) :
    Commute (j v i) A := by
  let c : ℝ → 𝕍 := fun t => conj j (exp (t • A)) v
  have hc : ∀ t, HasDerivAt c (bracket j A (c t)) t := hj.hasDerivAt_conj_exp hA v
  let L : 𝕍 →L[ℂ] 𝕍 := LinearMap.toContinuousLinearMap (bracket j A)
  have hL : ∀ t, HasDerivAt (fun t => bracket j A (c t)) (bracket j A (bracket j A (c t))) t :=
    fun t => (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hc t)
  have hψ : ∀ t, HasDerivAt (fun t => (⟪c t, bracket j A (c t)⟫_ℂ).re)
      (2 * ‖bracket j A (c t)‖ ^ 2) t := fun t => by
    refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((hc t).inner ℂ (hL t))).congr_deriv ?_
    rw [← hj.inner_bracket hA hAs, ← two_mul, Complex.reCLM_apply,
      ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    simp
  obtain ⟨t, -, ht⟩ := exists_hasDerivAt_eq_zero (a := 0) (b := 1) one_pos
    (fun t _ => (hψ t).continuousAt.continuousWithinAt)
    (by simpa [c, hj.conj_one, h0] using h1.symm)
    fun t _ => hψ t
  have h2 : bracket j A (c t) = 0 := by simpa using ht
  have h3 := hj.apply_bracket hA (c t) i
  rw [h2, map_zero, Pi.zero_apply, hj.apply_conj (exp_mem_centralizer hA t), eq_comm,
    sub_eq_zero] at h3
  have h4 : Commute A (exp (t • A)) := ((Commute.refl A).smul_right t).exp_right
  obtain ⟨u, hu⟩ := Matrix.isUnit_exp (t • A)
  rw [← hu] at h3 h4
  rw [← coe_units_inv] at h3
  have h5 : j v i =
      ((u⁻¹ : _ˣ) : Matrix (Fin n) (Fin n) ℂ) * (u.1 * j v i * (u⁻¹ : _ˣ).1) * u.1 := by
    simp only [mul_assoc, Units.inv_mul, mul_one, Units.inv_mul_cancel_left]
  rw [h5]
  exact ((h4.symm.units_inv_left).mul_left (Commute.symm h3)).mul_left h4.symm

/-- A positive unit that joins two stable vectors with zero moment is a scalar. -/
theorem exists_eq_smul_one [Finite κ] [FiniteDimensional ℂ 𝕍] (hv : IsStable S (j v))
    (h0 : ∀ A ∈ Subalgebra.centralizer ℂ S, IsSelfAdjoint A → (⟪v, bracket j A v⟫_ℂ).re = 0)
    (hg : g ∈ Subalgebra.centralizer ℂ S) (hg0 : 0 ≤ g) (hgu : IsUnit g)
    (h1 : ∀ A ∈ Subalgebra.centralizer ℂ S, IsSelfAdjoint A →
      (⟪conj j g v, bracket j A (conj j g v)⟫_ℂ).re = 0) : ∃ c : ℂ, g = c • 1 := by
  obtain ⟨A, hA, hAs, rfl⟩ := exists_exp_eq hg hg0 hgu
  exact hv.exists_eq_smul_one hg fun i =>
    (hj.commute_of_inner_bracket hA hAs (h0 A hA hAs) (h1 A hA hAs) i).exp_right

/-- **Normalised positive units that keep vectors near a stable vector bounded** have a unit as
limit. -/
theorem exists_tendsto [Finite κ] [FiniteDimensional ℂ 𝕍] {ι : Type*} {u : Ultrafilter ι}
    {x : ι → 𝕍} {t : ι → Matrix (Fin n) (Fin n) ℂ} (hx : Tendsto x u (𝓝 v)) (hv : IsStable S (j v))
    (ht : ∀ᶠ i in u, t i ∈ normalised S ∧ IsUnit (t i)) {C : ℝ}
    (hC : ∀ᶠ i in u, ‖conj j (t i) (x i)‖ ≤ C) :
    ∃ t₀ ∈ normalised S, IsUnit t₀ ∧ Tendsto t u (𝓝 t₀) ∧
      Tendsto (fun i => conj j (t i) (x i)) u (𝓝 (conj j t₀ v)) := by
  have := Fintype.ofFinite κ
  have : ProperSpace 𝕍 := FiniteDimensional.proper ℂ 𝕍
  obtain ⟨t₀, ht₀, htu'⟩ := (isCompact_normalised S).ultrafilter_le_nhds' (u.map t)
    (Ultrafilter.mem_map.2 (ht.mono fun i h => h.1))
  obtain ⟨w, -, hwu⟩ := (isCompact_closedBall (0 : 𝕍) C).ultrafilter_le_nhds'
    (u.map fun i => conj j (t i) (x i)) (Ultrafilter.mem_map.2 (hC.mono fun i h =>
      mem_closedBall_zero_iff.2 h))
  have htu : Tendsto t u (𝓝 t₀) := htu'
  have hj0 : Continuous j := j.continuous_of_finiteDimensional
  have hw : ∀ i, j w i * t₀ = t₀ * j v i := fun i => by
    have h1 : Tendsto (fun k => j (conj j (t k) (x k)) i * t k) u (𝓝 (j w i * t₀)) :=
      (((continuous_apply i).comp hj0).tendsto w |>.comp hwu).mul htu
    have h2 : Tendsto (fun k => t k * j (x k) i) u (𝓝 (t₀ * j v i)) :=
      htu.mul ((((continuous_apply i).comp hj0).tendsto v).comp hx)
    refine tendsto_nhds_unique (h1.congr' ?_) h2
    filter_upwards [ht] with k hk
    rw [hj.apply_conj hk.1.1, mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hk.2),
      mul_one]
  have hu : IsUnit t₀ := by
    have h1 := hv (LinearMap.ker (toLin' t₀)) (fun s hs y hy => by
      rw [LinearMap.mem_ker, toLin'_apply] at hy ⊢
      rw [mulVec_mulVec, ← ht₀.1 s hs, ← mulVec_mulVec, hy, mulVec_zero]) fun i y hy => by
        rw [LinearMap.mem_ker, toLin'_apply] at hy ⊢
        rw [mulVec_mulVec, ← hw, ← mulVec_mulVec, hy, mulVec_zero]
    rcases h1 with h | h
    · rw [← isUnit_toLin'_iff, LinearMap.isUnit_iff_ker_eq_bot]
      exact h
    · have h2 : t₀ = 0 := toLin'.injective ((LinearMap.ker_eq_top.1 h).trans (map_zero _).symm)
      have h3 := ht₀.2.2
      rw [h2, norm_zero] at h3
      exact absurd h3 zero_ne_one
  refine ⟨t₀, ht₀, hu, htu, ?_⟩
  have h1 : conj j t₀ v = w := hj.injective (funext fun i => by
    rw [hj.apply_conj ht₀.1, ← hw, mul_assoc, mul_inv_of_isUnit hu, mul_one])
  rw [h1]
  exact hwu

/-- Multiples of a matrix act in the same way. -/
theorem conj_smul (hg : g ∈ Subalgebra.centralizer ℂ S) (hu : IsUnit g) {c : ℂ} (hc : c ≠ 0)
    (v : 𝕍) : conj j (c • g) v = conj j g v := hj.injective (funext fun i => by
  have := invertibleOfNonzero hc
  rw [hj.apply_conj (Subalgebra.smul_mem _ hg c), hj.apply_conj hg,
    Matrix.inv_smul g c ((isUnit_iff_isUnit_det g).1 hu), smul_mul_assoc, smul_mul_assoc,
    mul_smul_comm, smul_smul, mul_invOf_self, one_smul])

/-- The normalised absolute value of a unit that commutes with `S`. -/
theorem exists_normalised [NeZero n] (hg : g ∈ Subalgebra.centralizer ℂ S) (hu : IsUnit g) :
    ∃ t ∈ normalised S, IsUnit t ∧ ∀ v, ‖conj j t v‖ = ‖conj j g v‖ := by
  have hg0 : ‖g‖ ≠ 0 := norm_ne_zero_iff.2 hu.ne_zero
  have hau : IsUnit (CFC.abs g) := by
    rw [← isUnit_pow_iff two_ne_zero, CFC.abs_sq]
    exact hu.star.mul hu
  have hc : ((‖g‖⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (inv_ne_zero hg0)
  have hs : ‖g‖⁻¹ • CFC.abs g = ((‖g‖⁻¹ : ℝ) : ℂ) • CFC.abs g := (Complex.coe_smul _ _).symm
  refine ⟨‖g‖⁻¹ • CFC.abs g, ⟨?_, smul_nonneg (inv_nonneg.2 (norm_nonneg _)) (CFC.abs_nonneg _),
    ?_⟩, ?_, fun v => ?_⟩
  · rw [hs]
    exact Subalgebra.smul_mem _ (hj.abs_mem_centralizer hg) _
  · rw [norm_smul, norm_inv, norm_norm, CFC.norm_abs, inv_mul_cancel₀ hg0]
  · rw [hs]
    exact hau.smul (Units.mk0 _ hc)
  · rw [hs, hj.conj_smul (hj.abs_mem_centralizer hg) hau hc, hj.norm_conj_abs hg]

end IsBimodel

variable (S j v) in
/-- A normalised positive unit that makes the vector `v` as short as possible. -/
structure IsShortening (t : Matrix (Fin n) (Fin n) ℂ) : Prop where
  mem : t ∈ normalised S
  isUnit : IsUnit t
  norm_le : ∀ g ∈ Subalgebra.centralizer ℂ S, IsUnit g → ‖conj j t v‖ ≤ ‖conj j g v‖

namespace IsBimodel

variable (hj : IsBimodel S j)
include hj

/-- The shortened vector has minimal length. -/
theorem isMinimal_conj {t : Matrix (Fin n) (Fin n) ℂ} (ht : IsShortening S j v t) :
    IsMinimal S j (conj j t v) := fun g hg hgu => by
  rw [hj.conj_conj hg ht.mem.1]
  exact ht.norm_le _ (mul_mem hg ht.mem.1) (hgu.mul ht.isUnit)

/-- Every stable vector can be made as short as possible. -/
theorem exists_isShortening [Finite κ] [FiniteDimensional ℂ 𝕍] [NeZero n] (hv : IsStable S (j v)) :
    ∃ t, IsShortening S j v t := by
  let N : Set ℝ := {r | ∃ g ∈ Subalgebra.centralizer ℂ S, IsUnit g ∧ ‖conj j g v‖ = r}
  have hN : N.Nonempty := ⟨_, 1, one_mem _, isUnit_one, rfl⟩
  have hN0 : BddBelow N := ⟨0, by
    rintro _ ⟨g, -, -, rfl⟩
    exact norm_nonneg _⟩
  obtain ⟨r, -, hr, hrN⟩ := exists_seq_tendsto_sInf hN hN0
  have hrt : ∀ k, ∃ t ∈ normalised S, IsUnit t ∧ ‖conj j t v‖ = r k := fun k => by
    obtain ⟨g, hg, hgu, hgr⟩ := hrN k
    obtain ⟨t, ht, htu, h⟩ := hj.exists_normalised hg hgu
    exact ⟨t, ht, htu, (h v).trans hgr⟩
  choose t ht htu htr using hrt
  have hr' := hr.mono_left (Ultrafilter.of_le atTop)
  obtain ⟨t₀, ht₀, htu₀, -, h⟩ := hj.exists_tendsto (u := Ultrafilter.of atTop) (x := fun _ => v)
    (t := t) (C := sInf N + 1) tendsto_const_nhds hv
    (Eventually.of_forall fun k => ⟨ht k, htu k⟩) (by
      filter_upwards [hr'.eventually_le_const (lt_add_one (sInf N))] with k hk
      rwa [htr])
  refine ⟨t₀, ht₀, htu₀, fun g hg hgu => ?_⟩
  have h1 : ‖conj j t₀ v‖ = sInf N := tendsto_nhds_unique h.norm (hr'.congr fun k => (htr k).symm)
  rw [h1]
  exact csInf_le hN0 ⟨g, hg, hgu, rfl⟩

/-- There is only one normalised positive unit that makes a stable vector as short as possible. -/
theorem eq_of_isShortening [Finite κ] [FiniteDimensional ℂ 𝕍] [NeZero n] (hv : IsStable S (j v))
    {t t' : Matrix (Fin n) (Fin n) ℂ} (ht : IsShortening S j v t) (ht' : IsShortening S j v t') :
    t' = t := by
  have hti := inv_mem_centralizer ht.mem.1
  have htt : t⁻¹ * t = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 ht.isUnit)
  have htt' : t * t⁻¹ = 1 := mul_inv_of_isUnit ht.isUnit
  have hg : t' * t⁻¹ ∈ Subalgebra.centralizer ℂ S := mul_mem ht'.mem.1 hti
  have hgu : IsUnit (t' * t⁻¹) := ht'.isUnit.mul (isUnit_nonsing_inv_iff.2 ht.isUnit)
  have hp := hj.abs_mem_centralizer hg
  have hpu : IsUnit (CFC.abs (t' * t⁻¹)) := by
    rw [← isUnit_pow_iff two_ne_zero, CFC.abs_sq]
    exact hgu.star.mul hgu
  have h1 : IsMinimal S j (conj j (CFC.abs (t' * t⁻¹)) (conj j t v)) := fun h hh hhu => by
    rw [hj.norm_conj_abs hg, hj.conj_conj hg ht.mem.1, mul_assoc, htt, mul_one, hj.conj_conj hh hp,
      hj.conj_conj (mul_mem hh hp) ht.mem.1]
    exact ht'.norm_le _ (mul_mem (mul_mem hh hp) ht.mem.1) ((hhu.mul hpu).mul ht.isUnit)
  obtain ⟨c, hc⟩ := hj.exists_eq_smul_one
    (hj.isStable_act ht.mem.1 hti htt' hv)
    (fun A hA _ => hj.inner_bracket_of_isMinimal (hj.isMinimal_conj ht) hA) hp (CFC.abs_nonneg _)
    hpu fun A hA _ => hj.inner_bracket_of_isMinimal h1 hA
  have hc0 : 0 ≤ c := by
    have h2 := (nonneg_iff_posSemidef.1 (CFC.abs_nonneg (t' * t⁻¹))).diag_nonneg (i := 0)
    rw [hc] at h2
    simpa using h2
  have h2 : t' * t' = (c • t) * (c • t) := by
    have h3 := CFC.abs_mul_abs (t' * t⁻¹)
    rw [hc, star_mul, ht'.mem.2.1.isSelfAdjoint.star_eq, star_eq_conjTranspose t⁻¹,
      conjTranspose_nonsing_inv, ← star_eq_conjTranspose, ht.mem.2.1.isSelfAdjoint.star_eq] at h3
    have h4 := congrArg (fun M => t * M * t) h3
    simp only [smul_mul_assoc, mul_smul_comm, mul_one] at h4 ⊢
    rw [h4]
    simp only [mul_assoc, htt, mul_one]
    rw [← mul_assoc t t⁻¹, htt', one_mul]
  have h3 : t' = c • t := by
    rw [← CFC.sqrt_mul_self t' ht'.mem.2.1, h2,
      CFC.sqrt_mul_self (c • t) (smul_nonneg hc0 ht.mem.2.1)]
  have h4 := ht'.mem.2.2
  rw [h3, norm_smul, ht.mem.2.2, mul_one] at h4
  rw [h3, Complex.eq_coe_norm_of_nonneg hc0, h4, Complex.ofReal_one, one_smul]

/-- **The stable vectors with zero moment are a retract** of the stable vectors: every stable vector
is made as short as possible. -/
theorem exists_retraction [Finite κ] [FiniteDimensional ℂ 𝕍] [NeZero n] :
    ∃ ρ : 𝕍 → 𝕍, ContinuousOn ρ {v | IsStable S (j v)} ∧
      (∀ v, IsStable S (j v) → IsStable S (j (ρ v)) ∧
        ∀ A ∈ Subalgebra.centralizer ℂ S, IsSelfAdjoint A →
          (⟪ρ v, bracket j A (ρ v)⟫_ℂ).re = 0) ∧
      ∀ v, IsStable S (j v) → (∀ A ∈ Subalgebra.centralizer ℂ S, IsSelfAdjoint A →
        (⟪v, bracket j A v⟫_ℂ).re = 0) → ρ v = v := by
  choose! T hT using fun (v : 𝕍) (hv : IsStable S (j v)) => hj.exists_isShortening hv
  have h1 : ∀ v, IsStable S (j v) → ∀ A ∈ Subalgebra.centralizer ℂ S, IsSelfAdjoint A →
      (⟪conj j (T v) v, bracket j A (conj j (T v) v)⟫_ℂ).re = 0 := fun v hv A hA _ =>
    hj.inner_bracket_of_isMinimal (hj.isMinimal_conj (hT v hv)) hA
  refine ⟨fun v => conj j (T v) v, fun v hv => ?_, fun v hv => ⟨hj.isStable_act (hT v hv).mem.1
    (inv_mem_centralizer (hT v hv).mem.1) (mul_inv_of_isUnit (hT v hv).isUnit) hv, h1 v hv⟩,
      fun v hv hv' => ?_⟩
  · refine tendsto_iff_ultrafilter _ _ _ |>.2 fun u hu => ?_
    have hu1 : ∀ᶠ x in u, IsStable S (j x) := hu self_mem_nhdsWithin
    have hu2 : Tendsto (fun x : 𝕍 => x) u (𝓝 v) := hu.trans nhdsWithin_le_nhds
    obtain ⟨t₀, ht₀, htu₀, -, h⟩ := hj.exists_tendsto (t := T) (C := ‖v‖ + 1) hu2 hv
      (hu1.mono fun x hx => ⟨(hT x hx).mem, (hT x hx).isUnit⟩) (by
        filter_upwards [hu1, hu2.norm.eventually_le_const (lt_add_one ‖v‖)] with x hx hxv
        have h1 := (hT x hx).norm_le 1 (one_mem _) isUnit_one
        rw [hj.conj_one] at h1
        exact h1.trans hxv)
    have h1 : IsShortening S j v t₀ := ⟨ht₀, htu₀, fun g hg hgu => by
      have h2 : Tendsto (fun x => ‖conj j g x‖) u (𝓝 ‖conj j g v‖) :=
        (((conj j g).continuous_of_finiteDimensional.tendsto v).comp hu2).norm
      exact le_of_tendsto_of_tendsto h.norm h2 (hu1.mono fun x hx => (hT x hx).norm_le g hg hgu)⟩
    rwa [hj.eq_of_isShortening hv (hT v hv) h1] at h
  · have h2 := (hT v hv).mem
    obtain ⟨c, hc⟩ := hj.exists_eq_smul_one hv hv' h2.1 h2.2.1 (hT v hv).isUnit (h1 v hv)
    have hc0 : c ≠ 0 := fun h0 => by
      have h3 := h2.2.2
      rw [hc, h0, zero_smul, norm_zero] at h3
      exact zero_ne_one h3
    simp only [hc]
    rw [hj.conj_smul (one_mem _) isUnit_one hc0, hj.conj_one]

/-- **The stable vectors with zero moment form a connected set** if the stable vectors do. -/
theorem isConnected_moment [Finite κ] [FiniteDimensional ℂ 𝕍] [NeZero n]
    (hc : IsConnected {v | IsStable S (j v)}) :
    IsConnected {v | IsStable S (j v) ∧ ∀ A ∈ Subalgebra.centralizer ℂ S, IsSelfAdjoint A →
      (⟪v, bracket j A v⟫_ℂ).re = 0} := by
  obtain ⟨ρ, hcont, hρ, hρ'⟩ := hj.exists_retraction
  convert hc.image _ hcont
  exact Subset.antisymm (fun v hv => ⟨v, hv.1, hρ' v hv.1 hv.2⟩) (image_subset_iff.2 hρ)

end IsBimodel

end LaszloCone

end

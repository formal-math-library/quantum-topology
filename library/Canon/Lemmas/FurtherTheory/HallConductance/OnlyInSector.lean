/-
The only ground state in its sector and the simple eigenvalue of the bulk Hamiltonian.
-/
import Canon.Lemmas.Analysis.CStarAlgebra.KadisonTransitivity
import Canon.Lemmas.Checks.Quantum.BulkHamiltonian

/-!
# The only ground state in its sector

For bounded terms of finite range a ground state with a bulk gap is the only one in its sector
exactly when the eigenvalue `0` of the Hamiltonian in its representation is simple.

If the eigenvalue is simple, the representation is irreducible: the projection onto an invariant
subspace takes the cyclic vector `Ω` to a vector whose coefficients have frequencies of both signs,
so only the frequency `0`.  By Kaplansky's density theorem a norm limit of vector functionals is
then the functional of a vector `y`.  If it is a ground state, the coefficients of `y` against
the vectors `π a Ω` again have frequencies of both signs, so `y` is fixed, a multiple of `Ω`.

* `UnitaryGroup.apply_eq_of_inner_eq`: coefficients with frequencies of both signs.
* `StarAlgHom.IsIrreducibleRep.exists_inner_eq`: norm limits of vector functionals.
* `FurtherTheory.isIrreducibleRep_of_fixed`: irreducible representations.
* `FurtherTheory.isOnlyInSector_iff_fixed`: the equivalence.
-/

open Filter Topology MeasureTheory Complex
open scoped InnerProductSpace BoundedContinuousFunction ComplexOrder

namespace UnitaryGroup

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {U : ℝ → H →L[ℂ] H} {V : ℝ → K →L[ℂ] K}

/-- The spectral measures of a positive generator live on the nonnegative numbers. -/
theorem ae_nonneg (hU : UnitaryGroup U)
    (hnn : ∀ x y, HasDerivAt (fun t => U t x) (I • y) 0 → 0 ≤ (⟪x, y⟫_ℂ).re) (v : H) :
    ∀ᵐ x ∂hU.spectralMeasure v, 0 ≤ x :=
  (hU.ae_eq_zero_or_le le_rfl hnn (fun x y _ => by rw [zero_mul]; positivity) v).mono
    fun x hx => hx.elim (fun h => h.ge) id

/-- **Opposite frequencies.** Let the generators of `U` and `V` be positive.  If the coefficients of
`t ↦ U (-t) v` against the vectors of a dense family are coefficients of `V`, then `v` is fixed. -/
theorem apply_eq_of_inner_eq (hU : UnitaryGroup U) (hV : UnitaryGroup V)
    (hUn : ∀ x y, HasDerivAt (fun t => U t x) (I • y) 0 → 0 ≤ (⟪x, y⟫_ℂ).re)
    (hVn : ∀ x y, HasDerivAt (fun t => V t x) (I • y) 0 → 0 ≤ (⟪x, y⟫_ℂ).re)
    {B : Type*} {e : B → H} (he : DenseRange e) {v : H}
    (h : ∀ b, ∃ u x : K, ∀ t, ⟪e b, U (-t) v⟫_ℂ = ⟪u, V t x⟫_ℂ) (t : ℝ) : U t v = v := by
  set p : ℝ → ℝ := fun x => min (max (-x) 0) 1 with hp
  have hpc : Continuous p := by fun_prop
  have hp1 : ∀ x, |p x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (le_min (le_max_right _ _) zero_le_one)]
    exact min_le_right _ _
  let k : ℝ →ᵇ ℂ := .ofNormedAddCommGroup (fun x : ℝ => (p x : ℂ)) (by fun_prop) 1 fun x => by
    rw [norm_real]
    exact hp1 x
  obtain ⟨P, ⟨C, hC⟩, hP⟩ := TrigPoly.exists_tendsto k
  have h0 : (hU.affine (-1) 0).calculus k v = 0 := he.eq_zero_of_inner_right ℂ fun b => by
    obtain ⟨u, x, hux⟩ := h b
    have key : ∀ P, ⟪e b, (hU.affine (-1) 0).trigOp P v⟫_ℂ = ⟪u, hV.trigOp P x⟫_ℂ := fun P => by
      induction P using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add P Q hP hQ =>
        simp only [_root_.map_add, add_apply, inner_add_right, hP, hQ]
      | single t a => simp [trigOp_single, inner_smul_right, hux]
    have hx : hV.calculus k x = 0 := by
      rw [hV.calculus_apply_congr (g := 0) ((hV.ae_nonneg hVn x).mono fun r hr => ?_)]
      · simp
      · show (p r : ℂ) = 0
        simp [hp, hr]
    have h1 : Tendsto (fun n => ⟪e b, (hU.affine (-1) 0).trigOp (P n) v⟫_ℂ) atTop
        (𝓝 ⟪e b, (hU.affine (-1) 0).calculus k v⟫_ℂ) :=
      tendsto_const_nhds.inner ((hU.affine (-1) 0).tendsto_trigOp hC hP v)
    have h2 : Tendsto (fun n => ⟪u, hV.trigOp (P n) x⟫_ℂ) atTop (𝓝 ⟪u, hV.calculus k x⟫_ℂ) :=
      tendsto_const_nhds.inner (hV.tendsto_trigOp hC hP x)
    simp only [key] at h1
    rw [tendsto_nhds_unique h1 h2, hx, inner_zero_right]
  have h1 : ∀ᵐ x ∂hU.spectralMeasure v, x = 0 := by
    rw [hU.calculus_affine] at h0
    have h2 := hU.inner_calculus_ofReal v
      (k := k.compContinuous ⟨fun x => -1 * x + 0, by fun_prop⟩) (g := fun x => p (-x))
      (fun x => by simp [k]) (l := k.compContinuous ⟨fun x => -1 * x + 0, by fun_prop⟩)
      (m := fun x => p (-x)) fun x => by simp [k]
    rw [h0, inner_zero_right, eq_comm, ofReal_eq_zero, integral_eq_zero_iff_of_nonneg
      (fun x => mul_self_nonneg _) (.of_bound (C := 1 * 1)
        (by fun_prop : Continuous fun x => p (-x) * p (-x)).aestronglyMeasurable
        (.of_forall fun x => by
        rw [norm_mul]
        exact mul_le_mul (hp1 _) (hp1 _) (norm_nonneg _) zero_le_one))] at h2
    filter_upwards [hU.ae_nonneg hUn v, h2] with x hx hx2
    refine hx.eq_or_lt.elim Eq.symm fun hlt => absurd hx2 ?_
    have : 0 < p (-x) := lt_min (lt_max_of_lt_left (by rwa [neg_neg])) zero_lt_one
    exact (mul_pos this this).ne'
  have h2 := hU.calculus_apply_congr (f := TrigPoly.char t) (g := 1) (h1.mono fun x hx => by
    simp [hx])
  rwa [hU.calculus_char, map_one, one_apply_eq_self] at h2

end UnitaryGroup

namespace StarAlgHom.IsIrreducibleRep

variable {A : Type*} [CStarAlgebra A] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)}

/-- In an irreducible representation the projections onto two vectors are as close as their
functionals. -/
theorem norm_inner_smul_sub_le (hπ : π.IsIrreducibleRep) {v w : H} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ a, ‖⟪v, π a v⟫_ℂ - ⟪w, π a w⟫_ℂ‖ ≤ ε * ‖a‖) (x : H) :
    ‖⟪v, x⟫_ℂ • v - ⟪w, x⟫_ℂ • w‖ ≤ ε * ‖x‖ := by
  set y := ⟪v, x⟫_ℂ • v - ⟪w, x⟫_ℂ • w with hy
  rcases eq_or_ne y 0 with hy0 | hy0
  · rw [hy0, norm_zero]
    positivity
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [hy]
  have hxy : 0 < ‖x‖ * ‖y‖ := mul_pos (norm_pos_iff.2 hx0) (norm_pos_iff.2 hy0)
  let T : H →L[ℂ] H := InnerProductSpace.rankOne ℂ x y + InnerProductSpace.rankOne ℂ y x
  have hT : IsSelfAdjoint T := by
    rw [IsSelfAdjoint, star_add, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne,
      InnerProductSpace.adjoint_rankOne, add_comm]
  have hTn : ‖T‖ ≤ 2 * (‖x‖ * ‖y‖) := (norm_add_le _ _).trans (by
    rw [InnerProductSpace.norm_rankOne, InnerProductSpace.norm_rankOne, mul_comm ‖y‖, two_mul])
  set c : ℝ := (2 * (‖x‖ * ‖y‖))⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have hval : ⟪v, T v⟫_ℂ - ⟪w, T w⟫_ℂ = 2 * (‖y‖ : ℂ) ^ 2 := by
    have h1 : ∀ z : H, ⟪z, T z⟫_ℂ = ⟪y, ⟪z, x⟫_ℂ • z⟫_ℂ + ⟪⟪z, x⟫_ℂ • z, y⟫_ℂ := fun z => by
      simp only [T, add_apply, InnerProductSpace.rankOne_apply, inner_add_right, inner_smul_right,
        inner_smul_left, inner_conj_symm]
      ring
    rw [h1, h1, add_sub_add_comm, ← inner_sub_right, ← inner_sub_left, ← hy,
      inner_self_eq_norm_sq_to_K, two_mul]
    rfl
  refine le_of_mul_le_mul_right (?_ : _ ≤ ε * ‖x‖ * (2 * ‖y‖)) (by positivity)
  have key : c * (2 * ‖y‖ ^ 2) ≤ ε := le_of_forall_pos_le_add fun δ hδ => by
    obtain ⟨b, -, hb1, hb⟩ := hπ.exists_isSelfAdjoint_norm_le_norm_apply_sub_lt (x := c • T)
      ((IsSelfAdjoint.all _).smul hT) (by
        rw [norm_smul, Real.norm_of_nonneg hc0.le, hc, inv_mul_le_iff₀ (by positivity), mul_one]
        exact hTn) ![v, w] (ε := δ / (‖v‖ + ‖w‖ + 1)) (by positivity)
    have hv := hb 0
    have hw := hb 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hv hw
    have h1 : ((c * (2 * ‖y‖ ^ 2) : ℝ) : ℂ) = (⟪v, π b v⟫_ℂ - ⟪w, π b w⟫_ℂ) -
        ⟪v, π b v - (c • T) v⟫_ℂ + ⟪w, π b w - (c • T) w⟫_ℂ := by
      have h2 : ∀ z : H, (c • T) z = (c : ℂ) • T z := fun z => rfl
      rw [h2, h2, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right]
      push_cast
      rw [← hval]
      ring
    have h3 : c * (2 * ‖y‖ ^ 2) = ‖((c * (2 * ‖y‖ ^ 2) : ℝ) : ℂ)‖ := by
      rw [norm_real, Real.norm_of_nonneg (by positivity)]
    rw [h3, h1]
    refine (norm_add_le _ _).trans ?_
    have h4 := norm_sub_le (⟪v, π b v⟫_ℂ - ⟪w, π b w⟫_ℂ) ⟪v, π b v - (c • T) v⟫_ℂ
    have h5 := (norm_inner_le_norm (𝕜 := ℂ) v (π b v - (c • T) v)).trans
      (mul_le_mul_of_nonneg_left hv.le (norm_nonneg _))
    have h6 := (norm_inner_le_norm (𝕜 := ℂ) w (π b w - (c • T) w)).trans
      (mul_le_mul_of_nonneg_left hw.le (norm_nonneg _))
    have h7 := (h b).trans (mul_le_of_le_one_right hε hb1)
    have h8 : ‖v‖ * (δ / (‖v‖ + ‖w‖ + 1)) + ‖w‖ * (δ / (‖v‖ + ‖w‖ + 1)) ≤ δ := by
      rw [← add_mul, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  rw [hc, inv_mul_le_iff₀ (by positivity)] at key
  linarith

/-- In an irreducible representation the norm limits of vector functionals are again vector
functionals. -/
theorem exists_inner_eq (hπ : π.IsIrreducibleRep) {φ : A →ₗ[ℂ] ℂ} (h1 : φ 1 = 1)
    (h : ∀ ε > 0, ∃ w : H, ∀ a, ‖φ a - ⟪w, π a w⟫_ℂ‖ ≤ ε * ‖a‖) :
    ∃ y : H, y ≠ 0 ∧ ∀ a, ⟪y, π a y⟫_ℂ = ⟪y, y⟫_ℂ * φ a := by
  set ε : ℕ → ℝ := fun n => 1 / 8 * (1 / ((n : ℝ) + 1)) with hε
  have hε0 : ∀ n, 0 < ε n := fun n => by positivity
  have hεt : Tendsto ε atTop (𝓝 0) := by
    have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 8)
    rwa [mul_zero] at h2
  have hεa : ∀ {m n}, m ≤ n → ε n ≤ ε m := fun {m n} hmn =>
    mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hmn)) (by norm_num)
  choose w hw using fun n => h (ε n) (hε0 n)
  set x := w 0 with hx
  set r : ℕ → H := fun n => ⟪w n, x⟫_ℂ • w n with hr
  have hrr : ∀ m n, ‖r m - r n‖ ≤ (ε m + ε n) * ‖x‖ := fun m n =>
    hπ.norm_inner_smul_sub_le (add_pos (hε0 m) (hε0 n)).le (fun a => by
      have h2 := norm_sub_le (φ a - ⟪w n, π a (w n)⟫_ℂ) (φ a - ⟪w m, π a (w m)⟫_ℂ)
      rw [sub_sub_sub_cancel_left] at h2
      linarith [hw m a, hw n a]) x
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (u := r) (cauchySeq_of_le_tendsto_0
    (fun N => 2 * ε N * ‖x‖) (fun m n N hm hn => by
      rw [dist_eq_norm]
      refine (hrr m n).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x))
      linarith [hεa hm, hεa hn]) (by simpa using (hεt.const_mul 2).mul_const ‖x‖))
  have hφ : ∀ a, ⟪y, π a y⟫_ℂ = ⟪x, y⟫_ℂ * φ a := fun a => by
    have h2 : Tendsto (fun n => ⟪w n, π a (w n)⟫_ℂ) atTop (𝓝 (φ a)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun n => norm_nonneg _)
        (fun n => ?_) (by simpa using hεt.mul_const ‖a‖))
      rw [norm_sub_rev]
      exact hw n a
    refine tendsto_nhds_unique (hy.inner (((π a).continuous.tendsto y).comp hy))
      (((tendsto_const_nhds.inner hy).mul h2).congr fun n => ?_)
    simp only [hr, Function.comp_apply, map_smul, inner_smul_left, inner_smul_right,
      inner_conj_symm]
    ring
  have h2 := hφ 1
  rw [map_one, one_apply_eq_self, h1, mul_one] at h2
  refine ⟨y, ?_, fun a => by rw [hφ, h2]⟩
  rintro rfl
  have h3 : ‖0 - r 0‖ ≤ 2 * ε 0 * ‖x‖ := le_of_tendsto (hy.sub_const (r 0)).norm
    (.of_forall fun n => (hrr n 0).trans (mul_le_mul_of_nonneg_right
      (by linarith [hεa n.zero_le]) (norm_nonneg x)))
  have h4 : ‖r 0‖ = ‖x‖ ^ 2 * ‖x‖ := by
    rw [hr]
    simp only [← hx]
    rw [norm_smul, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
  have h5 : |1 - ‖x‖ ^ 2| ≤ ε 0 := by
    have h6 := hw 0 1
    rw [h1, map_one, one_apply_eq_self, ← hx, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, ← ofReal_one, ← ofReal_pow, ← ofReal_sub, norm_real] at h6
    exact h6.trans (mul_le_of_le_one_right (hε0 0).le (IsStarProjection.norm_le _ (.one A)))
  have h6 : ε 0 = 1 / 8 := by simp [hε]
  rw [zero_sub, norm_neg, h4, h6] at h3
  rw [h6, abs_le] at h5
  nlinarith [norm_nonneg x, sq_nonneg ‖x‖]

end StarAlgHom.IsIrreducibleRep

namespace FurtherTheory

open Quantum.Lattice LatticeDynamics

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {Φ : ∀ X : Finset V, VolumeOp d X}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {Ω : H} {ψ : A →ₗ[ℂ] ℂ} {G : SiteGeometry V} {R : ℕ} {M : ℝ}
  {τ : ℝ → (A ≃⋆ₐ[ℂ] A)} {U : ℝ → H →L[ℂ] H}
  (hR : ∀ X, Φ X ≠ 0 → ∀ x ∈ X, ∀ y ∈ X, G.dist x y ≤ R) (x₀ : V) (hM : ∀ X, ‖Φ X‖ ≤ M)
  (hτ : IsDynamics ι Φ τ)
include hR x₀ hM hτ

/-- The group that implements the dynamics in the representation of a ground state has a positive
generator. -/
theorem re_inner_nonneg_of_isGroundState (hψ : IsGroundState ι Φ ψ) (hπ : π.IsGNSTriple ψ Ω)
    (hcov : ∀ t a, U t (π a Ω) = π (τ t a) Ω) {x y : H}
    (h : HasDerivAt (fun t => U t x) (I • y) 0) : 0 ≤ (⟪x, y⟫_ℂ).re := by
  obtain ⟨T, ⟨hT, W, -, rfl, hW⟩, -⟩ :=
    Checks.Quantum.existsUnique_bulkHamiltonian hR x₀ hM hτ hψ hπ
  obtain rfl : U = W := funext fun t => DFunLike.coe_injective (hπ.denseRange.equalizer
    (U t).continuous (W t).continuous (funext fun a => (hcov t a).trans (hW t a).symm))
  obtain ⟨z, rfl, hz⟩ := (LinearPMap.mem_graph_iff _).1
    ((UnitaryGroup.mem_graph_generator _ _).2 h)
  have h0 := hT z
  rw [hz] at h0
  exact (Complex.nonneg_iff.1 h0).1

/-- If only the multiples of the cyclic vector are fixed by the dynamics, the representation of the
ground state is irreducible. -/
theorem isIrreducibleRep_of_fixed (hψ : IsGroundState ι Φ ψ) (hπ : π.IsGNSTriple ψ Ω)
    (hU : UnitaryGroup U) (hcov : ∀ t a, U t (π a Ω) = π (τ t a) Ω)
    (hfix : ∀ v, (∀ t, U t v = v) → ∃ c : ℂ, v = c • Ω) : π.IsIrreducibleRep := by
  have hΩ0 : Ω ≠ 0 := hπ.ne_zero hψ.isState.apply_one
  refine ⟨⟨Ω, 0, hΩ0⟩, fun S hS hinv => ?_⟩
  have : CompleteSpace S := hS.completeSpace_coe
  have hadj : ∀ a x y, ⟪π a x, y⟫_ℂ = ⟪x, π (star a) y⟫_ℂ := fun a x y => by
    rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  set P := S.starProjection with hP
  have hPs : ∀ x y, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ := fun x y => S.inner_starProjection_left_eq_right x y
  have hcomm : ∀ a x, P (π a x) = π a (P x) := fun a x =>
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (hinv a _ (S.starProjection_apply_mem x)) fun w hw => by
      rw [← map_sub, hadj]
      exact S.starProjection_inner_eq_zero x _ (hinv _ w hw)
  have hpos := fun x y => re_inner_nonneg_of_isGroundState hR x₀ hM hτ hψ hπ hcov (x := x) (y := y)
  obtain ⟨c, hc⟩ := hfix (P Ω) (hU.apply_eq_of_inner_eq hU hpos hpos hπ.denseRange fun a =>
    ⟨P Ω, π (star a) Ω, fun t => by
      rw [← hU.inner_map t, hU.apply_apply, add_neg_cancel, hU.zero_apply, hcov, hadj, ← hcomm,
        ← hPs, hcov, map_star (τ t)]⟩)
  have hPx : ∀ x, P x = c • x := congrFun (hπ.denseRange.equalizer P.continuous
    (continuous_const_smul c) (funext fun a => by
      show P (π a Ω) = c • π a Ω
      rw [hcomm, hc, map_smul]))
  rcases eq_or_ne c 1 with rfl | hc1
  · refine Or.inr (eq_top_iff.2 fun x _ => ?_)
    have hx := hPx x
    rw [one_smul] at hx
    exact hx ▸ S.starProjection_apply_mem x
  · refine Or.inl ((Submodule.eq_bot_iff _).2 fun x hx => ?_)
    have hx := (hPx x).symm.trans (Submodule.starProjection_eq_self_iff.2 hx)
    rw [← sub_eq_zero, ← one_smul ℂ x, smul_smul, mul_one, ← sub_smul] at hx
    exact (smul_eq_zero.1 hx).resolve_left (sub_ne_zero.2 hc1)

/-- **The only ground state in its sector.** For bounded terms of finite range let `U` be the group
of the dynamics in a representation of the ground state `ψ`, with a bulk gap.  There is no other
ground state in the sector of `ψ` exactly when the eigenvalue `0` of its generator is simple: only
the multiples of the cyclic vector are fixed. -/
theorem isOnlyInSector_iff_fixed {γ : ℝ} (hψ : HasBulkGap ι Φ ψ γ) (hπ : π.IsGNSTriple ψ Ω)
    (hU : UnitaryGroup U) (hcov : ∀ t a, U t (π a Ω) = π (τ t a) Ω) :
    IsOnlyInSector ι Φ ψ ↔ ∀ v, (∀ t, U t v = v) → ∃ c : ℂ, v = c • Ω := by
  have hg := hψ.isGroundState
  have hs := hg.isState
  have hadj : ∀ a x y, ⟪π a x, y⟫_ℂ = ⟪x, π (star a) y⟫_ℂ := fun a x y => by
    rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  have hΩ1 : ⟪Ω, Ω⟫_ℂ = 1 := by
    simpa only [map_one, one_apply_eq_self, hs.apply_one] using hπ.inner_apply 1
  constructor
  · intro hu v hv
    obtain ⟨W, -, hW, hcore⟩ := Checks.Quantum.exists_bulkGroup hR x₀ hM hτ hg hπ
    obtain rfl : U = W := funext fun t => DFunLike.coe_injective (hπ.denseRange.equalizer
      (U t).continuous (W t).continuous (funext fun a => (hcov t a).trans (hW t a).symm))
    have hd : HasDerivAt (fun t => U t v) (I • (0 : H)) 0 := by
      simpa only [hv, smul_zero] using hasDerivAt_const (0 : ℝ) v
    have h0 : γ * (‖v‖ ^ 2 - ‖⟪Ω, v⟫_ℂ‖ ^ 2) ≤ (⟪v, (0 : H)⟫_ℂ).re := by
      refine closure_minimal (t := {q : H × H |
        γ * (‖q.1‖ ^ 2 - ‖⟪Ω, q.1⟫_ℂ‖ ^ 2) ≤ (⟪q.1, q.2⟫_ℂ).re}) ?_
        (isClosed_le (by fun_prop) (by fun_prop)) (hcore _ _ hd)
      rintro _ ⟨X, a, c, hc, rfl⟩
      show γ * (‖π (ι X a) Ω‖ ^ 2 - ‖⟪Ω, π (ι X a) Ω⟫_ℂ‖ ^ 2) ≤ (⟪π (ι X a) Ω, π c Ω⟫_ℂ).re
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hπ.inner_apply_apply, hπ.inner_apply_apply,
        hπ.inner_apply]
      exact mul_variance_le hR x₀ hM hτ hψ hu X a c hc
    refine ⟨⟪Ω, v⟫_ℂ, sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm ?_ (sq_nonneg _))))⟩
    have h1 : ‖v - ⟪Ω, v⟫_ℂ • Ω‖ ^ 2 = ‖v‖ ^ 2 - ‖⟪Ω, v⟫_ℂ‖ ^ 2 := by
      have h2 : ‖Ω‖ = 1 := by
        rw [@norm_eq_sqrt_re_inner ℂ, hΩ1, RCLike.one_re, Real.sqrt_one]
      rw [norm_sub_sq (𝕜 := ℂ), norm_smul, h2, mul_one, inner_smul_right, ← inner_conj_symm v Ω,
        RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
      ring
    rw [inner_zero_right, zero_re] at h0
    rw [h1]
    exact nonpos_of_mul_nonpos_right h0 hψ.pos
  · intro hfix φ hφ hn
    have hirr := isIrreducibleRep_of_fixed hR x₀ hM hτ hg hπ hU hcov hfix
    obtain ⟨y, hy0, hy⟩ := hirr.exists_inner_eq hφ.isState.apply_one fun ε hε => by
      obtain ⟨X, c, hc⟩ := hn ε hε
      refine ⟨π (ι X c) Ω, fun a => ?_⟩
      rw [hadj, ← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul, hπ.inner_apply]
      exact hc a
    obtain ⟨K, _, _, _, ρ, ξ, -, hξ⟩ := hφ.isState.exists_gns
    obtain ⟨L, _, _, _, σ, Θ, hσ⟩ := StarAlgHom.exists_isGNSTriple_of_vector ρ ξ φ fun a =>
      (hξ a).symm
    obtain ⟨W, hW, hWcov, -⟩ := Checks.Quantum.exists_bulkGroup hR x₀ hM hτ hφ hσ
    let e : A →ₗ[ℂ] L := (ContinuousLinearMap.apply ℂ L Θ).toLinearMap.comp σ.toAlgHom.toLinearMap
    let f : A →ₗ[ℂ] H := (ContinuousLinearMap.apply ℂ H y).toLinearMap.comp π.toAlgHom.toLinearMap
    have hf : ∀ a, ‖f a‖ ≤ ‖y‖ * ‖e a‖ := fun a => by
      refine le_of_sq_le_sq (le_of_eq ?_) (by positivity)
      have h1 : ⟪f a, f a⟫_ℂ = ⟪y, y⟫_ℂ * φ (star a * a) := by
        rw [← hy, map_mul, mul_apply_eq_comp]
        exact hadj a y _
      have h2 : ⟪e a, e a⟫_ℂ = φ (star a * a) := hσ.inner_apply_apply a a
      rw [mul_pow, @norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ _ _ _ _ (e a), h1, h2,
        inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.re_ofReal_mul]
    set T : L →L[ℂ] H := f.extendOfNorm e
    have hT : ∀ a, T (σ a Θ) = π a y := LinearMap.extendOfNorm_eq hσ.denseRange ⟨‖y‖, hf⟩
    obtain ⟨c, rfl⟩ := hfix y (hU.apply_eq_of_inner_eq hW
      (fun _ _ => re_inner_nonneg_of_isGroundState hR x₀ hM hτ hg hπ hcov)
      (fun _ _ => re_inner_nonneg_of_isGroundState hR x₀ hM hτ hφ hσ hWcov) hπ.denseRange fun a =>
        ⟨ContinuousLinearMap.adjoint T Ω, σ (star a) Θ, fun t => by
          rw [← hU.inner_map t, hU.apply_apply, add_neg_cancel, hU.zero_apply, hcov, hadj, hWcov,
            ContinuousLinearMap.adjoint_inner_left, hT, map_star (τ t)]⟩)
    refine LinearMap.ext fun a => ?_
    have h1 := hy a
    rw [map_smul, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      hπ.inner_apply, hΩ1, mul_one, ← mul_assoc] at h1
    have hc : c ≠ 0 := fun h => hy0 (by rw [h, zero_smul])
    exact (mul_left_cancel₀ (mul_ne_zero ((map_ne_zero _).2 hc) hc) h1).symm

end FurtherTheory

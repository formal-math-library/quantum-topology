/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.TwistProjection
import Canon.Lemmas.FurtherProofs.PushForward.CoherentStates.Basic
import Canon.Lemmas.FurtherProofs.PushForward.CoherentStates.Toeplitz

/-!
# The quantisation of invariant elements by coherent states

An element of a Banach algebra on which a compact group acts has the matrix of its orbit in the
dual frames that coherent states of the group give: the translates of the vector and of the
covector.  This matrix is fixed by the group, it is the element itself when the group fixes it, and
for elements fixed by all `g` with `|Δ(g)| = 1` the matrices are asymptotically multiplicative.

## Main results

* `KTheory.CoherentStates.dualFrame`: the dual frames.
* `KTheory.CoherentStates.quantize`: the matrix of an element.
* `KTheory.CoherentStates.twistAlgHom_quantize`: it is fixed by the group.
* `KTheory.CoherentStates.eventually_norm_operator_quantize_mul_sub_le`: it is asymptotically
  multiplicative on invariant elements.
-/

open Filter Matrix MeasureTheory Topology
open scoped Matrix.Norms.Operator

namespace KTheory.CoherentStates

variable {K : Type*} [Group K] [TopologicalSpace K] (S : CoherentStates K) (N : ℕ)

/-- The matrix coefficient is continuous. -/
theorem continuous_overlap : Continuous S.overlap := by
  have h : S.overlap = fun g => S.costate 1 ⬝ᵥ S.rep 1 g *ᵥ S.state 1 :=
    funext fun g => by rw [S.costate_dotProduct, pow_one]
  rw [h]
  exact continuous_const.dotProduct ((S.irreducible 1).continuous.matrix_mulVec continuous_const)

/-- The dimensions are positive. -/
theorem dim_pos : (0 : ℝ) < S.dim N := Nat.cast_pos.2 (S.irreducible N).pos

/-- The bound of the growth is positive. -/
theorem growth_pos : 0 < S.growth :=
  (mul_pos_iff_of_pos_right (S.dim_pos _)).1 ((S.dim_pos 0).trans_le (S.dim_le 0))

/-- The dimensions grow more slowly than every exponential. -/
theorem tendsto_dim_mul_pow {q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1) :
    Tendsto (fun N => (S.dim N : ℝ) * q ^ N) atTop (𝓝 0) := by
  have hhalf : Tendsto (fun N : ℕ => N - N / 2) atTop atTop :=
    tendsto_atTop_mono (fun N => by omega) (Nat.tendsto_div_const_atTop two_ne_zero)
  have hlim : Tendsto (fun N : ℕ => S.growth * q ^ (N - N / 2)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).comp hhalf).const_mul S.growth
  have hstep : ∀ N, (S.dim N : ℝ) * q ^ N ≤
      S.growth * q ^ (N - N / 2) * (S.dim (N / 2) * q ^ (N / 2)) := fun N => by
    have h : q ^ N = q ^ (N - N / 2) * q ^ (N / 2) := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.div_le_self N 2)]
    calc (S.dim N : ℝ) * q ^ N ≤ S.growth * S.dim (N / 2) * q ^ N :=
          mul_le_mul_of_nonneg_right (S.dim_le N) (pow_nonneg hq0 N)
      _ = _ := by rw [h]; ring
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hlim.eventually_le_const one_pos)
  obtain ⟨B, hB⟩ : ∃ B, ∀ N, (S.dim N : ℝ) * q ^ N ≤ B := by
    refine ⟨∑ N ∈ Finset.range (M + 1), (S.dim N : ℝ) * q ^ N, fun N => ?_⟩
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      have h0 : ∀ N, 0 ≤ (S.dim N : ℝ) * q ^ N := fun N =>
        mul_nonneg (S.dim_pos N).le (pow_nonneg hq0 N)
      rcases lt_or_ge N (M + 1) with h | h
      · exact Finset.single_le_sum (f := fun N => (S.dim N : ℝ) * q ^ N) (fun i _ => h0 i)
          (Finset.mem_range.2 h)
      · exact (hstep N).trans ((mul_le_of_le_one_left (h0 _) (hM N (by omega))).trans
          (ih (N / 2) (by omega)))
  refine squeeze_zero (fun N => mul_nonneg (S.dim_pos N).le (pow_nonneg hq0 N))
    (fun N => (hstep N).trans (mul_le_mul_of_nonneg_left (hB (N / 2))
      (mul_nonneg S.growth_pos.le (pow_nonneg hq0 _)))) ?_
  simpa using hlim.mul_const B

/-- The matrix coefficients, multiplied by the dimensions, are uniformly small on closed sets where
none has absolute value one. -/
theorem eventually_dim_mul_norm_overlap_le [CompactSpace K] {C : Set K} (hC : IsClosed C)
    (hC1 : ∀ g ∈ C, ‖S.overlap g‖ ≠ 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ g ∈ C, (S.dim N : ℝ) * ‖S.overlap g‖ ^ N ≤ ε := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact .of_forall fun N g hg => hg.elim
  obtain ⟨x, hx, hmax⟩ := hC.isCompact.exists_isMaxOn hne S.continuous_overlap.norm.continuousOn
  have hlt : ‖S.overlap x‖ < 1 := lt_of_le_of_ne (S.norm_overlap_le x) (hC1 x hx)
  filter_upwards [(S.tendsto_dim_mul_pow (norm_nonneg _) hlt).eventually_le_const hε] with N hN g hg
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hmax hg) N)
    (S.dim_pos N).le).trans hN

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Schur's lemma for the vector and the covector. -/
theorem integral_state_mul_costate (k l : Fin (S.dim N)) :
    ∫ g, (S.rep N g *ᵥ S.state N) k * (S.costate N ᵥ* S.rep N g⁻¹) l ∂compactHaar K =
      ((S.dim N : ℂ)⁻¹ • (1 : Matrix (Fin (S.dim N)) (Fin (S.dim N)) ℂ)) k l := by
  have h := congrFun (congrFun ((S.irreducible N).matrixAvg_conj (compactHaar K)
    (vecMulVec (S.state N) (S.costate N))) k) l
  have h₁ : S.state N ⬝ᵥ S.costate N = 1 := by
    have h₂ := S.costate_dotProduct N 1
    rwa [map_one, one_mulVec, S.overlap_one, one_pow, dotProduct_comm] at h₂
  rw [trace_vecMulVec, h₁, one_div, WittenVolume.matrixAvg_apply] at h
  rw [← h]
  refine integral_congr_ae (.of_forall fun g => ?_)
  beta_reduce
  rw [mul_vecMulVec, vecMulVec_mul, vecMulVec_apply]

/-- The integrals of the even powers of the absolute value of the matrix coefficient. -/
theorem integral_norm_overlap_pow : ∫ g, ‖S.overlap g‖ ^ (2 * N) ∂compactHaar K =
    (S.dim N : ℝ)⁻¹ := by
  refine Complex.ofReal_injective ?_
  have h : ∀ g, ((‖S.overlap g‖ ^ (2 * N) : ℝ) : ℂ) = ∑ k, ∑ l, S.costate N k * S.state N l *
      ((S.rep N g *ᵥ S.state N) k * (S.costate N ᵥ* S.rep N g⁻¹) l) := fun g => by
    have h₁ : ((‖S.overlap g‖ ^ (2 * N) : ℝ) : ℂ) = S.overlap g ^ N * S.overlap g⁻¹ ^ N := by
      rw [S.overlap_inv, ← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_mul]
      push_cast
      rfl
    rw [h₁, ← S.costate_dotProduct, ← S.costate_dotProduct, dotProduct_mulVec (S.costate N)
      (S.rep N g⁻¹), dotProduct, dotProduct, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hint : ∀ k l, Integrable (fun g => S.costate N k * S.state N l *
      ((S.rep N g *ᵥ S.state N) k * (S.costate N ᵥ* S.rep N g⁻¹) l)) (compactHaar K) := fun k l =>
    DualFrame.integrable_of_continuous (continuous_const.mul (((continuous_apply k).comp
      ((S.irreducible N).continuous.matrix_mulVec continuous_const)).mul ((continuous_apply l).comp
        (continuous_const.matrix_vecMul ((S.irreducible N).continuous.comp continuous_inv)))))
  have h₁ : S.costate N ⬝ᵥ S.state N = 1 := by
    have h₂ := S.costate_dotProduct N 1
    rwa [map_one, one_mulVec, S.overlap_one, one_pow] at h₂
  rw [← integral_complex_ofReal]
  simp only [h]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint k l]
  simp only [integral_finsetSum _ fun l _ => hint _ l, integral_const_mul,
    integral_state_mul_costate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.sum_mul]
  rw [← dotProduct, h₁]
  push_cast
  ring

/-- The translates of the vector, multiplied by the dimension, and those of the covector. -/
noncomputable def dualFrame : DualFrame (compactHaar K) (Fin (S.dim N)) where
  vec k := ⟨fun g => S.dim N * (S.rep N g *ᵥ S.state N) k, continuous_const.mul
    ((continuous_apply k).comp ((S.irreducible N).continuous.matrix_mulVec continuous_const))⟩
  form l := ⟨fun g => (S.costate N ᵥ* S.rep N g⁻¹) l,
    (continuous_apply l).comp
      (continuous_const.matrix_vecMul ((S.irreducible N).continuous.comp continuous_inv))⟩
  integral_vec_mul_form k l := by
    have h : (S.dim N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (S.irreducible N).pos.ne'
    simp only [ContinuousMap.coe_mk, mul_assoc, integral_const_mul, integral_state_mul_costate]
    rw [Matrix.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ h]

/-- The kernel is the matrix coefficient of the quotient. -/
theorem kernel_dualFrame (g h : K) :
    (S.dualFrame N).kernel g h = S.dim N * S.overlap (g⁻¹ * h) ^ N := by
  rw [← S.costate_dotProduct, map_mul, ← mulVec_mulVec, dotProduct_mulVec, dotProduct,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _

/-- The integrals of the kernels are bounded. -/
theorem integral_norm_kernel_le (g : K) :
    ∫ h, ‖(S.dualFrame N).kernel g h‖ ∂compactHaar K ≤ S.growth := by
  have hint : ∀ M, Integrable (fun h => ‖S.overlap h‖ ^ M) (compactHaar K) := fun M =>
    DualFrame.integrable_of_continuous (S.continuous_overlap.norm.pow M)
  simp only [kernel_dualFrame, norm_mul, norm_pow, Complex.norm_natCast]
  rw [integral_mul_left_eq_self (fun h => (S.dim N : ℝ) * ‖S.overlap h‖ ^ N) g⁻¹,
    integral_const_mul]
  calc (S.dim N : ℝ) * ∫ h, ‖S.overlap h‖ ^ N ∂compactHaar K
      ≤ S.dim N * ∫ h, ‖S.overlap h‖ ^ (2 * (N / 2)) ∂compactHaar K :=
        mul_le_mul_of_nonneg_left (integral_mono (hint _) (hint _) fun h =>
          pow_le_pow_of_le_one (norm_nonneg _) (S.norm_overlap_le h) (Nat.mul_div_le N 2))
          (S.dim_pos N).le
    _ ≤ S.growth := by
        rw [integral_norm_overlap_pow, ← div_eq_mul_inv, div_le_iff₀ (S.dim_pos _)]
        exact S.dim_le N

section Action

variable {M : Type*} [NormedRing M] [NormedAlgebra ℂ M] {a : K →* (M →ₐ[ℂ] M)}
  (ha : Continuous fun q : K × M => a q.1 q.2)

/-- The orbit of an element. -/
def orbit (ha : Continuous fun q : K × M => a q.1 q.2) (e : M) : C(K, M) :=
  ⟨fun g => a g e, ha.comp (continuous_id.prodMk continuous_const)⟩

omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
/-- The values of an orbit. -/
theorem orbit_apply (e : M) (g : K) : orbit ha e g = a g e := rfl

omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
/-- The orbit of a product is the product of the orbits. -/
theorem orbit_mul (e f : M) : orbit ha (e * f) = orbit ha e * orbit ha f :=
  ContinuousMap.ext fun g => map_mul (a g) e f

omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
/-- The orbit of a fixed element is constant. -/
theorem orbit_of_fixed {b : M} (hb : ∀ g, a g b = b) : orbit ha b = ContinuousMap.const K b :=
  ContinuousMap.ext hb

/-- The matrix of an element in the `N`-th frame. -/
noncomputable def quantize (e : M) : Matrix (Fin (S.dim N)) (Fin (S.dim N)) M :=
  (S.dualFrame N).toeplitz (orbit ha e)

variable [CompleteSpace M]

/-- The matrix of a fixed element is the element. -/
theorem quantize_of_fixed {b : M} (hb : ∀ g, a g b = b) :
    S.quantize N ha b = Matrix.diagonal fun _ => b := by
  rw [quantize, orbit_of_fixed ha hb, DualFrame.toeplitz_const]

/-- The matrix of an element is fixed by the group. -/
theorem twistAlgHom_quantize (g : K) (e : M) :
    twistAlgHom a (S.rep N) g (S.quantize N ha e) = S.quantize N ha e := by
  have hg : Continuous (a g) := ha.comp (continuous_const.prodMk continuous_id)
  ext k l
  change ((S.rep N g).map (algebraMap ℂ M) * (S.quantize N ha e).map (a g) *
    (S.rep N g⁻¹).map (algebraMap ℂ M)) k l = _
  rw [quantize, DualFrame.map_toeplitz _ (a g) hg, DualFrame.map_mul_toeplitz_mul_map,
    DualFrame.toeplitz_apply,
    ← integral_mul_left_eq_self (fun h => ((S.dualFrame N).vec k h * (S.dualFrame N).form l h) •
      orbit ha e h) g]
  refine integral_congr_ae (.of_forall fun h => ?_)
  have h₁ : ∑ i, S.rep N g k i * (S.dualFrame N).vec i h = (S.dualFrame N).vec k (g * h) := by
    have h₄ : (S.rep N g *ᵥ S.rep N h *ᵥ S.state N) k = (S.rep N (g * h) *ᵥ S.state N) k := by
      rw [map_mul, mulVec_mulVec]
    exact Eq.trans (by simp [dualFrame, mulVec, dotProduct, Finset.mul_sum, mul_left_comm])
      (congrArg (fun z => (S.dim N : ℂ) * z) h₄)
  have h₂ : ∑ j, (S.dualFrame N).form j h * S.rep N g⁻¹ j l = (S.dualFrame N).form l (g * h) := by
    change ((S.costate N ᵥ* S.rep N h⁻¹) ᵥ* S.rep N g⁻¹) l =
      (S.costate N ᵥ* S.rep N (g * h)⁻¹) l
    rw [_root_.mul_inv_rev, map_mul, vecMul_vecMul]
  have h₃ : a g (orbit ha e h) = orbit ha e (g * h) := by
    rw [orbit_apply, orbit_apply, map_mul]
    rfl
  beta_reduce
  rw [h₁, h₂, ← h₃]
  rfl

/-- The matrices of an element are bounded. -/
theorem norm_operator_quantize_le (e : M) :
    ‖(S.dualFrame N).operator (S.quantize N ha e)‖ ≤ S.growth ^ 2 * ‖orbit ha e‖ :=
  (S.dualFrame N).norm_operator_toeplitz_le S.growth_pos.le (S.integral_norm_kernel_le N) _

omit [CompleteSpace M] in
/-- An invariant element varies little along its orbit where the matrix coefficients are large. -/
theorem eventually_integral_le {f : M} (hf : ∀ t, ‖S.overlap t‖ = 1 → a t f = f) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ N in atTop, ∀ g, ∫ h, ‖(S.dualFrame N).kernel g h‖ *
      ‖orbit ha f h - orbit ha f g‖ ∂compactHaar K ≤ δ := by
  have hC0 := S.growth_pos
  let F : C(K × K, M) := ⟨fun q => orbit ha f (q.2 * q.1) - orbit ha f q.2,
    ((orbit ha f).continuous.comp (continuous_snd.mul continuous_fst)).sub
      ((orbit ha f).continuous.comp continuous_snd)⟩
  have hF : ∀ k g, ‖orbit ha f (g * k) - orbit ha f g‖ ≤ ‖F.curry k‖ := fun k g =>
    (F.curry k).norm_coe_le_norm g
  have hB : ∀ k g, ‖orbit ha f (g * k) - orbit ha f g‖ ≤ 2 * ‖orbit ha f‖ := fun k g => by
    refine (norm_sub_le _ _).trans ?_
    linarith [(orbit ha f).norm_coe_le_norm (g * k), (orbit ha f).norm_coe_le_norm g]
  have hT : ∀ t, ‖S.overlap t‖ = 1 → F.curry t = 0 := fun t ht => ContinuousMap.ext fun g => by
    change a (g * t) f - a g f = 0
    rw [map_mul, AlgHom.mul_apply, hf t ht, sub_self]
  have hB0 := norm_nonneg (orbit ha f)
  have hε₁ : 0 < δ / (2 * S.growth) := by positivity
  have hε₂ : 0 < δ / (2 * (2 * ‖orbit ha f‖ + 1)) := by positivity
  filter_upwards [S.eventually_dim_mul_norm_overlap_le
    (isClosed_le continuous_const F.curry.continuous.norm)
    (fun t (ht : δ / (2 * S.growth) ≤ ‖F.curry t‖) htT =>
      not_le.2 hε₁ (by rwa [hT t htT, norm_zero] at ht)) hε₂] with N hN g
  rw [← integral_mul_left_eq_self (fun h => ‖(S.dualFrame N).kernel g h‖ *
    ‖orbit ha f h - orbit ha f g‖) g]
  have hk : ∀ k, (S.dualFrame N).kernel g (g * k) = (S.dualFrame N).kernel 1 k := fun k => by
    rw [kernel_dualFrame, kernel_dualFrame, inv_mul_cancel_left, inv_one, one_mul]
  have hint : Integrable (fun k => ‖(S.dualFrame N).kernel 1 k‖) (compactHaar K) :=
    DualFrame.integrable_of_continuous ((S.dualFrame N).continuous_kernel 1).norm
  have hle : ∀ k, ‖(S.dualFrame N).kernel g (g * k)‖ * ‖orbit ha f (g * k) - orbit ha f g‖ ≤
      δ / (2 * S.growth) * ‖(S.dualFrame N).kernel 1 k‖ +
        δ / (2 * (2 * ‖orbit ha f‖ + 1)) * (2 * ‖orbit ha f‖) := fun k => by
    rw [hk, mul_comm]
    by_cases h : δ / (2 * S.growth) ≤ ‖F.curry k‖
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      rw [mul_comm]
      refine mul_le_mul ?_ (hB k g) (norm_nonneg _) hε₂.le
      rw [kernel_dualFrame, inv_one, one_mul, norm_mul, norm_pow, Complex.norm_natCast]
      exact hN k h
    · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right ((hF k g).trans (not_le.1 h).le)
        (norm_nonneg _)) (by positivity)
  refine (integral_mono_of_nonneg (.of_forall fun k => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    ((hint.const_mul _).add (integrable_const _)) (.of_forall hle)).trans ?_
  rw [integral_add' (hint.const_mul _) (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul]
  have h₁ : δ / (2 * S.growth) * ∫ k, ‖(S.dualFrame N).kernel 1 k‖ ∂compactHaar K ≤ δ / 2 := by
    refine (mul_le_mul_of_nonneg_left (S.integral_norm_kernel_le N 1) hε₁.le).trans_eq ?_
    field_simp
  have h₂ : δ / (2 * (2 * ‖orbit ha f‖ + 1)) * (2 * ‖orbit ha f‖) ≤ δ / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  linarith

/-- The matrices of elements are asymptotically multiplicative when the second element is
invariant. -/
theorem eventually_norm_operator_quantize_mul_sub_le (e : M) {f : M}
    (hf : ∀ t, ‖S.overlap t‖ = 1 → a t f = f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ‖(S.dualFrame N).operator
      (S.quantize N ha e * S.quantize N ha f - S.quantize N ha (e * f))‖ ≤ ε := by
  have hB := norm_nonneg (orbit ha e)
  have hδ : 0 < ε / (S.growth ^ 2 * ‖orbit ha e‖ + 1) := by positivity
  filter_upwards [S.eventually_integral_le ha hf hδ] with N hN
  rw [quantize, quantize, quantize, orbit_mul]
  refine ((S.dualFrame N).norm_operator_toeplitz_mul_sub_le S.growth_pos.le
    (S.integral_norm_kernel_le N) hδ.le _ _ hN).trans ?_
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg S.growth) hB]

end Action

end KTheory.CoherentStates

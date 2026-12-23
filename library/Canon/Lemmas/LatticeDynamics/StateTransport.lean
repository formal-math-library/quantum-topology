/-
The spectral flow transports a differentiable family of gapped ground states.
-/
import Canon.Lemmas.Analysis.CStarAlgebra.Regularization
import Canon.Lemmas.LatticeDynamics.GappedGroundState

/-!
# Transport of gapped ground states

Along a path of finite-range Hamiltonians whose states are ground states with a uniform gap and
depend differentiably on the parameter on rapidly approximated elements, the derivative of the
state on a local element is `i` times the state of its commutator with the generators of the
spectral flow in large volumes, so the conjugations by the propagators of these generators carry
the state at the start of the path to the state at its end.

* `LatticeDynamics.hasDerivAt_apply_eq_zero`: a self-adjoint element null in one state of the
  family has derivative zero there.
* `LatticeDynamics.tendsto_apply_commutator_add_eq_zero`: the averaged evolution changes sides in
  a commutator.
* `LatticeDynamics.tendsto_deriv_apply`: the derivative of the state.
* `LatticeDynamics.tendsto_apply_flow`: the transport.
-/

open MeasureTheory Filter Complex
open scoped Topology InnerProductSpace ComplexOrder

namespace LatticeDynamics

section States

variable {A : Type*} [CStarAlgebra A]

/-- The derivative of a differentiable family of functionals of norm at most one on a differentiable
family of elements. -/
theorem hasDerivAt_apply_family {ω : ℝ → A →ₗ[ℂ] ℂ} {y : ℝ → A} {y' : A} {d : ℂ} {s : ℝ}
    (hbd : ∀ᶠ r in 𝓝 s, ∀ x, ‖ω r x‖ ≤ ‖x‖) (hy : HasDerivAt y y' s)
    (hd : HasDerivAt (fun r => ω r (y s)) d s) (hc : ContinuousAt (fun r => ω r y') s) :
    HasDerivAt (fun r => ω r (y r)) (d + ω s y') s := by
  rw [hasDerivAt_iff_tendsto_slope] at hy hd ⊢
  have h1 : Tendsto (fun r => ω r (slope y s r - y')) (𝓝[≠] s) (𝓝 0) :=
    squeeze_zero_norm' ((hbd.filter_mono nhdsWithin_le_nhds).mono fun r hr => hr _)
      (tendsto_iff_norm_sub_tendsto_zero.1 hy)
  have h := hd.add (h1.add (hc.tendsto.mono_left nhdsWithin_le_nhds))
  rw [zero_add] at h
  refine h.congr fun r => ?_
  simp only [slope_def_module, map_sub, LinearMap.map_smul_of_tower, smul_sub]
  abel

/-- A state at `C k C` is at most `‖k‖` times the state at `C²`. -/
theorem norm_apply_conj_le {ω : A →ₗ[ℂ] ℂ} (hω : CStarAlgebra.IsState ω) {C : A}
    (hC : IsSelfAdjoint C) (k : A) : ‖ω (C * k * C)‖ ≤ ‖k‖ * (ω (C * C)).re := by
  obtain ⟨E, _, _, _, π, Ω, -, h⟩ := hω.exists_gns
  have key : ∀ x y, ω (C * x * y) = ⟪π C Ω, π x (π y Ω)⟫_ℂ := fun x y => by
    conv_lhs => rw [← hC.star_eq, mul_assoc, h, map_mul, map_mul, StarHomClass.map_star π,
      mul_apply_eq_comp, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  have h1 : ω (C * C) = ⟪π C Ω, π C Ω⟫_ℂ := by simpa using key 1 C
  rw [key, h1, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← ofReal_pow, ofReal_re]
  refine (norm_inner_le_norm _ _).trans ?_
  calc ‖π C Ω‖ * ‖π k (π C Ω)‖ ≤ ‖π C Ω‖ * (‖k‖ * ‖π C Ω‖) :=
        mul_le_mul_of_nonneg_left (((π k).le_opNorm _).trans (mul_le_mul_of_nonneg_right
          (NonUnitalStarAlgHom.norm_apply_le π k) (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

end States

variable {V : Type*} {G : SiteGeometry V} {A : Type*} [CStarAlgebra A]
  {P : Finset V → StarSubalgebra ℂ A} {x₀ : V} {ω : ℝ → A →ₗ[ℂ] ℂ} {η Cω : ℝ}
  (hω : ∀ r ∈ Set.Icc (0 : ℝ) 1, CStarAlgebra.IsState (ω r)) (hη₀ : 0 ≤ η) (hη : η < 1)
  (hreg : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ (a : A) (K : ℝ),
    (∀ n : ℕ, ∃ b ∈ P (G.ball x₀ n), ‖a - b‖ ≤ K * Real.exp (-((n : ℝ) ^ η))) →
      DifferentiableWithinAt ℝ (fun u => ω u a) (Set.Icc 0 1) r ∧
        ‖derivWithin (fun u => ω u a) (Set.Icc 0 1) r‖ ≤ Cω * (‖a‖ + K))

include hη₀ hη hreg

/-- The family is differentiable inside on rapidly approximated elements. -/
theorem differentiableAt_apply {a : A} {K c s : ℝ} (ha : HasRapidApprox P G x₀ a K c) (hc : 0 < c)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) : DifferentiableAt ℝ (fun u => ω u a) s := by
  obtain ⟨K', hK'⟩ := ha.exists_approx_rpow hc hη₀ hη
  exact (hreg s (Set.Ioo_subset_Icc_self hs) a K' hK').1.differentiableAt
    (Icc_mem_nhds hs.1 hs.2)

omit hη₀ hη in
/-- The bound of the derivative inside. -/
theorem norm_deriv_apply_le {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (a : A) (K : ℝ)
    (ha : ∀ n : ℕ, ∃ b ∈ P (G.ball x₀ n), ‖a - b‖ ≤ K * Real.exp (-((n : ℝ) ^ η))) :
    ‖deriv (fun u => ω u a) s‖ ≤ Cω * (‖a‖ + K) := by
  rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]
  exact (hreg s (Set.Ioo_subset_Icc_self hs) a K ha).2

/-- The derivatives on a norm convergent, uniformly rapidly approximated sequence converge. -/
theorem tendsto_deriv_apply_of_tendsto {f : ℕ → A} {a : A} {K K' c s : ℝ} (hc : 0 < c)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hf : ∀ m, HasRapidApprox P G x₀ (f m) K c)
    (ha : HasRapidApprox P G x₀ a K' c) (hlim : Tendsto f atTop (𝓝 a)) :
    Tendsto (fun m => deriv (fun u => ω u (f m)) s) atTop (𝓝 (deriv (fun u => ω u a) s)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hsmall⟩ := HasRapidApprox.exists_pos_norm_apply_le (A := A) (P := P) (G := G)
    (x₀ := x₀) hη₀ hη (norm_deriv_apply_le hreg hs) (K + K') hc (half_pos hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((tendsto_iff_norm_sub_tendsto_zero.1 hlim).eventually (eventually_le_nhds hδ))
  refine ⟨N, fun m hm => ?_⟩
  rw [dist_zero_right, norm_norm,
    ← deriv_fun_sub (differentiableAt_apply hη₀ hη hreg (hf m) hc hs)
      (differentiableAt_apply hη₀ hη hreg ha hc hs)]
  simp only [← map_sub]
  exact (hsmall _ ((hf m).sub ha) (hN m hm)).trans_lt (half_lt_self hε)

include hω

/-- **Null elements.** A self-adjoint rapidly approximated element whose square has value zero in
one state of the family has derivative zero there. -/
theorem hasDerivAt_apply_eq_zero [DecidableEq V] (hP : IsLocalNet P) {C : A} {K c s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hC : IsSelfAdjoint C) (hc : 0 < c)
    (hK : HasRapidApprox P G x₀ C K c) (h0 : ω s (C * C) = 0) :
    HasDerivAt (fun r => ω r C) 0 s := by
  have hmem := Icc_mem_nhds hs.1 hs.2
  have hnonneg : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ω r (C * C) := fun r hr => by
    have h := (hω r hr).apply_star_mul_self_nonneg C
    rwa [hC.star_eq] at h
  obtain ⟨d, hd⟩ : ∃ d, HasDerivAt (fun r => (ω r (C * C)).re) d s :=
    ⟨_, Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
      (differentiableAt_apply hη₀ hη hreg (hK.mul hK hc.le) hc hs).hasDerivAt⟩
  have hf : HasDerivAt (fun r => (ω r (C * C)).re) 0 s := by
    have hmin : IsLocalMin (fun r => (ω r (C * C)).re) s := by
      filter_upwards [hmem] with r hr
      rw [h0]
      exact (Complex.nonneg_iff.1 (hnonneg r hr)).1
    rwa [hmin.hasDerivAt_eq_zero hd] at hd
  have hCd := (differentiableAt_apply hη₀ hη hreg hK hc hs).hasDerivAt
  suffices h : deriv (fun r => ω r C) s = 0 by rwa [h] at hCd
  rw [← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε' hε' => ?_
  rw [zero_add]
  obtain ⟨δ, hδ, hsmall⟩ := HasRapidApprox.exists_pos_norm_apply_le (A := A) (P := P) (G := G)
    (x₀ := x₀) hη₀ hη (norm_deriv_apply_le hreg hs) (2 * K + 1) hc hε'
  set ε := min δ 1
  have hε : 0 < ε := lt_min hδ one_pos
  obtain ⟨k, hk⟩ := CStarAlgebra.exists_regularization (A := A) hε
  obtain ⟨-, hkn, hsplit, hlip, -⟩ := hk C hC
  have hR : ‖ε ^ 2 • k C‖ ≤ ε := by
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg ε), sq, mul_assoc]
    refine mul_le_of_le_one_right hε.le ?_
    exact (mul_le_mul_of_nonneg_left hkn hε.le).trans_eq (mul_inv_cancel₀ hε.ne')
  have hRapid : HasRapidApprox P G x₀ (ε ^ 2 • k C) (2 * K + 1) c := by
    refine ⟨hR.trans ((min_le_right δ 1).trans (by linarith [hK.nonneg])), fun n => ?_⟩
    obtain ⟨b, hb, hCb⟩ := hK.2 n
    set b' := (1 / 2 : ℂ) • (b + star b)
    have hb' : b' ∈ P (G.ball x₀ n) := SMulMemClass.smul_mem _ (add_mem hb (star_mem hb))
    have hb'sa : IsSelfAdjoint b' := by
      simp [b', isSelfAdjoint_iff, star_smul, add_comm]
    refine ⟨ε ^ 2 • k b', ?_, (hlip b' hb'sa).trans ?_⟩
    · rw [← Complex.coe_smul]
      exact SMulMemClass.smul_mem _ ((hk b' hb'sa).2.2.2.2 _ (hP.isClosed _) hb')
    have hsplit' : C - b' = (1 / 2 : ℂ) • ((C - b) + star (C - b)) := by
      rw [star_sub, hC.star_eq, show C - b + (C - star b) = (2 : ℂ) • C - (b + star b) by
        rw [two_smul]; abel, smul_sub, smul_smul]
      norm_num [b']
    calc 2 * ‖C - b'‖ ≤ 2 * ‖C - b‖ := by
          refine mul_le_mul_of_nonneg_left ?_ two_pos.le
          rw [hsplit', norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
          refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)).trans_eq ?_
          rw [norm_star]
          ring
      _ ≤ (2 * K + 1) * Real.exp (-(c * logDampedExponent n)) := by
          nlinarith [Real.exp_pos (-(c * logDampedExponent n))]
  have hCkC : HasDerivAt (fun r => ω r (C * k C * C)) 0 s := by
    have hzero : ω s (C * k C * C) = 0 := by
      have h := norm_apply_conj_le (hω s (Set.Ioo_subset_Icc_self hs)) hC (k C)
      rw [h0, zero_re, mul_zero] at h
      exact norm_le_zero_iff.1 h
    rw [hasDerivAt_iff_isLittleO, hzero]
    have hfo := hasDerivAt_iff_isLittleO.1 hf
    simp only [h0, zero_re, sub_zero, smul_zero] at hfo ⊢
    refine (Asymptotics.IsBigO.of_bound ‖k C‖ ?_).trans_isLittleO hfo
    filter_upwards [hmem] with r hr
    refine (norm_apply_conj_le (hω r hr) hC (k C)).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.le_norm_self _) (norm_nonneg _)
  have hsum := hCkC.add (differentiableAt_apply hη₀ hη hreg hRapid hc hs).hasDerivAt
  rw [zero_add] at hsum
  have heq : (fun r => ω r (C * k C * C)) + (fun r => ω r (ε ^ 2 • k C)) = fun r => ω r C := by
    funext r
    rw [Pi.add_apply, ← map_add, ← hsplit]
  rw [heq] at hsum
  rw [hsum.deriv]
  exact hsmall _ hRapid (hR.trans (min_le_left _ _))

omit hω hη₀ hη hreg

variable [DecidableEq V] {κ : Type*} [DecidableEq κ] {E : VolumeSequence G κ}
  (hP : IsLocalNet P) {M : ℝ} (hM : 0 ≤ M) (hdense : Dense (⋃ S, (P S : Set A)))
  {W : ℝ → ℝ} (hW : Integrable W) (hodd : ∀ t, W (-t) = -W t) {KW ηW : ℝ} (hηW : 0 < ηW)
  (hdec : ∀ t, |W t| ≤ KW * Real.exp (-(ηW * logDampedExponent |t|)))

include hP hM hdense hW hodd hηW hdec

/-- **The averaged evolution changes sides.** In a ground state the commutator of a sum of terms
with an averaged local element and that of the averaged sum with the element cancel as the volume
grows. -/
theorem tendsto_apply_commutator_add_eq_zero {h f : κ → A} (hmem : ∀ i, h i ∈ P (E.supp i))
    (hsa : ∀ i, IsSelfAdjoint (h i)) (hnorm : ∀ i, ‖h i‖ ≤ M) (hfmem : ∀ i, f i ∈ P (E.supp i))
    (hfnorm : ∀ i, ‖f i‖ ≤ M) {φ : A →ₗ[ℂ] ℂ} (hφ : CStarAlgebra.IsState φ)
    (hnn : ∀ S, ∀ x ∈ P S, ∀ᶠ n in atTop,
      0 ≤ φ (star x * (volumeHamiltonian G E h n * x - x * volumeHamiltonian G E h n)))
    (x₀ : V) {S : Finset V} {B : A} (hB : B ∈ P S) :
    Tendsto (fun m =>
      φ (volumeHamiltonian G E f m * smearedEvolution W (volumeHamiltonian G E h m) B -
        smearedEvolution W (volumeHamiltonian G E h m) B * volumeHamiltonian G E f m) +
      φ (smearedEvolution W (volumeHamiltonian G E h m) (volumeHamiltonian G E f m) * B -
        B * smearedEvolution W (volumeHamiltonian G E h m) (volumeHamiltonian G E f m)))
      atTop (𝓝 0) := by
  obtain ⟨τ, hτ, hτc⟩ := exists_limit_dynamics E hP hM hmem hsa hnorm hdense
  set H := volumeHamiltonian G E h with hHdef
  have hH : ∀ n, IsSelfAdjoint (H n) := isSelfAdjoint_volumeHamiltonian E hsa
  set u : ℕ → κ → A := fun m i => f i * smearedEvolution W (H m) B -
    smearedEvolution W (H m) B * f i + (smearedEvolution W (H m) (f i) * B -
    B * smearedEvolution W (H m) (f i))
  have hsum : ∀ m, volumeHamiltonian G E f m * smearedEvolution W (H m) B -
      smearedEvolution W (H m) B * volumeHamiltonian G E f m +
      (smearedEvolution W (H m) (volumeHamiltonian G E f m) * B -
        B * smearedEvolution W (H m) (volumeHamiltonian G E f m)) = ∑ i ∈ E.terms m, u m i := by
    intro m
    rw [commutator_volumeHamiltonian, volumeHamiltonian, Finset.sum_coe_sort (E.terms m) f,
      smearedEvolution_sum _ hW (hH m), Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
  have hint : ∀ x, Integrable fun t => W t • τ t x := fun x =>
    hW.smul_bdd ‖x‖ (hτc x).aestronglyMeasurable (.of_forall fun t =>
      le_of_tendsto (hτ t x).norm (.of_forall fun n => norm_heisenberg_le (hH n) t x))
  let φ' : StrongDual ℂ A := φ.mkContinuous 1 fun x => by
    rw [one_mul]; exact hφ.norm_apply_le x
  have hterm : ∀ i, Tendsto (fun m => φ (u m i)) atTop (𝓝 0) := by
    intro i
    let L₁ : A →L[ℝ] ℂ := (φ'.comp
      (ContinuousLinearMap.mul ℂ A (f i) -
        (ContinuousLinearMap.mul ℂ A).flip (f i))).restrictScalars ℝ
    let L₂ : A →L[ℝ] ℂ := (φ'.comp
      ((ContinuousLinearMap.mul ℂ A).flip B - ContinuousLinearMap.mul ℂ A B)).restrictScalars ℝ
    have hL₁ : ∀ x, L₁ x = φ (f i * x - x * f i) := fun x => rfl
    have hL₂ : ∀ x, L₂ x = φ (x * B - B * x) := fun x => rfl
    have h1 := ((L₁.continuous.tendsto _).comp (tendsto_smearedEvolution hW hH
      (a := B) fun t => hτ t B)).add ((L₂.continuous.tendsto _).comp
      (tendsto_smearedEvolution hW hH (a := f i) fun t => hτ t (f i)))
    suffices hz : L₁ (∫ t, W t • τ t B) + L₂ (∫ t, W t • τ t (f i)) = 0 by
      rw [hz] at h1
      refine h1.congr fun m => ?_
      simp only [Function.comp_apply, hL₁, hL₂, u, map_add]
    rw [← L₁.integral_comp_comm (hint B), ← L₂.integral_comp_comm (hint (f i))]
    simp only [hL₁, hL₂, mul_smul_comm, smul_mul_assoc, ← smul_sub, LinearMap.map_smul_of_tower]
    have hswap : ∀ t, φ (τ t (f i) * B - B * τ t (f i)) =
        φ (f i * τ (-t) B - τ (-t) B * f i) := by
      intro t
      set z := f i * τ (-t) B - τ (-t) B * f i
      have hb : τ t z = τ t (f i) * B - B * τ t (f i) := by
        refine tendsto_nhds_unique (hτ t z) ?_
        have h0 : Tendsto (fun n => heisenberg (H n) t
            (z - (f i * heisenberg (H n) (-t) B - heisenberg (H n) (-t) B * f i))) atTop (𝓝 0) := by
          refine squeeze_zero_norm (fun n => norm_heisenberg_le (hH n) t _) ?_
          have h' := (((hτ (-t) B).const_mul (f i)).sub ((hτ (-t) B).mul_const (f i))).const_sub z
          simpa [z] using h'.norm
        have h2 := h0.add (((hτ t (f i)).mul_const B).sub ((hτ t (f i)).const_mul B))
        rw [zero_add] at h2
        refine h2.congr fun n => ?_
        have hBn : heisenberg (H n) t (heisenberg (H n) (-t) B) = B := by
          rw [← heisenberg_add_time, add_neg_cancel, heisenberg_zero_time]
        conv_lhs =>
          arg 2
          rw [← hBn, ← heisenberg_mul_mul (hH n), ← heisenberg_mul_mul (hH n)]
        simp only [heisenberg, mul_sub, sub_mul]
        abel
      rw [← hb]
      exact apply_limit_dynamics_eq hP hM hmem hsa hnorm hτ hτc hdense hφ hnn t z
    simp only [hswap]
    rw [← integral_neg_eq_self (fun t => W t • φ (f i * τ (-t) B - τ (-t) B * f i))]
    simp only [neg_neg, hodd, neg_smul, integral_neg, add_neg_cancel]
  obtain ⟨R₀, hR₀⟩ := G.exists_subset_ball S x₀
  obtain ⟨C, c, hC, hc, hrap⟩ :=
    exists_hasRapidApprox_smearedEvolution E hP hM hW hηW hdec (max E.range R₀)
  obtain ⟨C', c', hC', hc', hcomm⟩ := HasRapidApprox.exists_sum_commutator G E.range E.mult hc
  obtain ⟨C'', hC'', hanc⟩ := exists_sum_anchor_exp_le G E.mult hc
  have hQ : ∀ (m : ℕ) (p : κ → Prop) [DecidablePred p] (x : V),
      (((E.terms m).filter p).filter fun i => E.anchor i = x).card ≤ E.mult := fun m p _ x =>
    E.card_le x _ fun i hi => (Finset.mem_filter.1 hi).2
  set T₁ := C' * M * (C * ‖B‖)
  set T₂ := 2 * ‖B‖ * (C * M * Real.exp (c * logDampedExponent (R₀ + 1 : ℕ))) * C''
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨ρ, hρ₁, hρ₂, hρR⟩ : ∃ ρ : ℕ, T₁ * Real.exp (-(c' * logDampedExponent ρ)) ≤ ε / 4 ∧
      T₂ * Real.exp (-(c / 2 * logDampedExponent ρ)) ≤ ε / 4 ∧ R₀ + 1 ≤ ρ := by
    have hto : ∀ (T : ℝ) {r : ℝ}, 0 < r →
        ∀ᶠ ρ : ℕ in atTop, T * Real.exp (-(r * logDampedExponent ρ)) ≤ ε / 4 := fun T r hr => by
      have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_logDampedExponent.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop hr)).const_mul T
      rw [mul_zero] at h
      exact h.eventually (eventually_le_nhds (by positivity))
    exact ((hto T₁ hc').and ((hto T₂ (half_pos hc)).and (eventually_ge_atTop (R₀ + 1)))).exists
  obtain ⟨N, hN⟩ := E.exists_forall_anchor_mem_terms (G.ball x₀ ρ)
  set F₀ := (E.terms N).filter fun i => G.dist x₀ (E.anchor i) ≤ ρ
  have hfin : Tendsto (fun m => ∑ i ∈ F₀, φ (u m i)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum F₀ fun i _ => hterm i
  obtain ⟨N', hN'⟩ := Metric.tendsto_atTop.1 hfin (ε / 4) (by positivity)
  refine ⟨max N N', fun m hm => ?_⟩
  have hnear : (E.terms m).filter (fun i => G.dist x₀ (E.anchor i) ≤ ρ) = F₀ := by
    ext i
    simp only [F₀, Finset.mem_filter]
    exact ⟨fun hi => ⟨hN N le_rfl i ((G.mem_ball _ _ _).2 hi.2), hi.2⟩,
      fun hi => ⟨E.terms_mono ((le_max_left _ _).trans hm) hi.1, hi.2⟩⟩
  rw [dist_zero_right, ← map_add, hsum,
    ← Finset.sum_filter_add_sum_filter_not (E.terms m) fun i => G.dist x₀ (E.anchor i) ≤ ρ,
    hnear, map_add, map_sum]
  set F := (E.terms m).filter fun i => ¬ G.dist x₀ (E.anchor i) ≤ ρ with hF
  have hfar : ∀ i ∈ F, ρ ≤ G.dist x₀ (E.anchor i) := fun i hi =>
    (not_le.1 (Finset.mem_filter.1 hi).2).le
  have hBr := hrap h hmem hsa hnorm x₀ S (hR₀.trans (G.ball_mono _ (le_max_right _ _))) B hB m
  have h₁ : ‖∑ i ∈ F, (f i * smearedEvolution W (H m) B - smearedEvolution W (H m) B * f i)‖ ≤
      ε / 4 :=
    ((hcomm hP F E.supp E.anchor f M x₀ _ _ (fun i _ => E.supp_subset i) (hQ m _)
      (fun i _ => hfmem i) (fun i _ => hfnorm i) hM hBr).2 ρ hfar).trans hρ₁
  have h₂ : ‖∑ i ∈ F, (smearedEvolution W (H m) (f i) * B -
      B * smearedEvolution W (H m) (f i))‖ ≤ ε / 4 := by
    refine (norm_sum_le_of_le F (n := fun i => 2 * ‖B‖ * (C * M *
      Real.exp (c * logDampedExponent (R₀ + 1 : ℕ))) *
        Real.exp (-(c * logDampedExponent (G.dist x₀ (E.anchor i))))) fun i hi => ?_).trans ?_
    · have hfi := hrap h hmem hsa hnorm (E.anchor i) (E.supp i)
        ((E.supp_subset i).trans (G.ball_mono _ (le_max_left _ _))) (f i) (hfmem i) m
      set d := G.dist x₀ (E.anchor i)
      have hd : R₀ + 1 ≤ d := hρR.trans (hfar i hi)
      have hdis : Disjoint (G.ball x₀ R₀) (G.ball (E.anchor i) (d - (R₀ + 1))) :=
        Finset.disjoint_left.2 fun z hz hz' => by
          have h1 := (G.mem_ball _ _ _).1 hz
          have h2 := (G.mem_ball _ _ _).1 hz'
          have h3 := G.dist_triangle x₀ (E.anchor i) z
          have h4 := G.dist_comm z (E.anchor i)
          omega
      rw [norm_sub_rev]
      refine (hfi.norm_commutator_le_of_disjoint hP (hP.mono hR₀ hB) hdis).trans ?_
      rw [mul_assoc (2 * ‖B‖)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [mul_assoc (C * M), ← Real.exp_add]
      refine mul_le_mul (mul_le_mul_of_nonneg_left (hfnorm i) hC.le) (Real.exp_le_exp.2 ?_)
        (Real.exp_pos _).le (mul_nonneg hC.le hM)
      have h1 := logDampedExponent_add_le (Nat.cast_nonneg (α := ℝ) (d - (R₀ + 1)))
        (Nat.cast_nonneg (α := ℝ) (R₀ + 1))
      rw [← Nat.cast_add, Nat.sub_add_cancel hd] at h1
      nlinarith [mul_le_mul_of_nonneg_left h1 hc.le]
    · rw [← Finset.mul_sum]
      refine le_trans ?_ hρ₂
      simp only [T₂]
      rw [mul_assoc _ C'']
      exact mul_le_mul_of_nonneg_left (hanc F E.anchor (hQ m _) x₀ ρ hfar) (by positivity)
  have hnear' := hN' m ((le_max_right _ _).trans hm)
  rw [dist_zero_right] at hnear'
  calc _ ≤ ‖∑ i ∈ F₀, φ (u m i)‖ + ‖φ (∑ i ∈ F, u m i)‖ := norm_add_le _ _
    _ < ε := by
      have h3 : ‖φ (∑ i ∈ F, u m i)‖ ≤ ε / 4 + ε / 4 := by
        refine (hφ.norm_apply_le _).trans ?_
        rw [Finset.sum_add_distrib]
        exact (norm_add_le _ _).trans (add_le_add h₁ h₂)
      linarith

variable {h dh : κ → ℝ → A} (hmem : ∀ i r, h i r ∈ P (E.supp i))
  (hsa : ∀ i r, IsSelfAdjoint (h i r)) (hnorm : ∀ i r, ‖h i r‖ ≤ M)
  (hdmem : ∀ i r, dh i r ∈ P (E.supp i)) (hdsa : ∀ i r, IsSelfAdjoint (dh i r))
  (hdnorm : ∀ i r, ‖dh i r‖ ≤ M)
  (hder : ∀ i, ∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (h i) (dh i r) r)
  {γ : ℝ} (hγ : 0 < γ)
  (htr : ∀ x : ℝ, γ ≤ |x| → ∫ t, (W t : ℂ) * Complex.exp (I * x * t) = -I / x)
  (hnn : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ S, ∀ x ∈ P S, ∀ᶠ n in atTop,
    0 ≤ ω r (star x * (volumeHamiltonian G E (fun i => h i r) n * x -
      x * volumeHamiltonian G E (fun i => h i r) n)))
  (hgap : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ S, ∀ x ∈ P S, ∀ᶠ n in atTop,
    γ * ((ω r (star x * x)).re - ‖ω r x‖ ^ 2) ≤ (ω r (star x *
      (volumeHamiltonian G E (fun i => h i r) n * x -
        x * volumeHamiltonian G E (fun i => h i r) n))).re)

include hω hη₀ hη hreg hmem hsa hnorm hdmem hdnorm hder hγ htr hnn hgap

/-- **The derivative of the state** on a self-adjoint local element is `i` times the state at its
commutator with the generators of large volumes. -/
theorem tendsto_deriv_apply {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) {S : Finset V} {B : A}
    (hB : B ∈ P S) (hBsa : IsSelfAdjoint B) :
    Tendsto (fun n => I * ω s (smearedEvolution W (volumeHamiltonian G E (fun i => h i s) n)
        (volumeHamiltonian G E (fun i => dh i s) n) * B -
      B * smearedEvolution W (volumeHamiltonian G E (fun i => h i s) n)
        (volumeHamiltonian G E (fun i => dh i s) n)))
      atTop (𝓝 (deriv (fun r => ω r B) s)) := by
  have hsI := Set.Ioo_subset_Icc_self hs
  obtain ⟨τ, hτ, hτc⟩ := exists_limit_dynamics E hP hM (fun i => hmem i s) (fun i => hsa i s)
    (fun i => hnorm i s) hdense
  set H := volumeHamiltonian G E fun i => h i s with hHdef
  set H' := volumeHamiltonian G E fun i => dh i s with hH'def
  have hH : ∀ n, IsSelfAdjoint (H n) := isSelfAdjoint_volumeHamiltonian E fun i => hsa i s
  obtain ⟨N₀, hN₀⟩ := exists_forall_commutator_eq E hP (X := S)
  set c₀ := H N₀ * B - B * H N₀ with hc₀def
  have hc₀ : ∀ᶠ n in atTop, H n * B - B * H n = c₀ :=
    (eventually_ge_atTop N₀).mono fun n hn => hN₀ _ (fun i => hmem i s) B hB n hn
  set Z := ∫ t, W t • τ t c₀ with hZdef
  obtain ⟨R₀, hR₀⟩ := G.exists_subset_ball S x₀
  obtain ⟨C, c, hC, hc, hrap⟩ := exists_hasRapidApprox_smearedEvolution E hP hM hW hηW hdec R₀
  obtain ⟨C', c', hC', hc', hcomm⟩ := HasRapidApprox.exists_sum_commutator G E.range E.mult hc
  set y := fun m => smearedEvolution W (H m) B
  have hy : ∀ m, HasRapidApprox P G x₀ (y m) (C * ‖B‖) c := fun m =>
    hrap _ (fun i => hmem i s) (fun i => hsa i s) (fun i => hnorm i s) x₀ S hR₀ B hB m
  have hymem : ∀ m, y m ∈ P (E.volume m ∪ S) := fun m =>
    smearedEvolution_mem (hP.isClosed _) hW (hH m) (sum_mem fun (i : E.terms m) _ =>
      hP.mono (((E.mem_terms m i).1 i.2).trans Finset.subset_union_left) (hmem i s))
      (hP.mono Finset.subset_union_right hB)
  choose k hk using fun m => exists_forall_commutator_eq E hP (X := E.volume m ∪ S)
  set n := fun m => max m (k m)
  set w := fun m => H (n m) * y m - y m * H (n m)
  have hfar : ∀ (f : κ → A), (∀ i, f i ∈ P (E.supp i)) → (∀ i, ‖f i‖ ≤ M) →
      Tendsto (fun m => (volumeHamiltonian G E f (n m) - volumeHamiltonian G E f m) * y m -
        y m * (volumeHamiltonian G E f (n m) - volumeHamiltonian G E f m)) atTop (𝓝 0) := by
    intro f hfmem hfnorm
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_forall_norm_commutator_sub_le E hP hM x₀ (C * ‖B‖) hc (half_pos hε)
    refine ⟨N, fun m hm => ?_⟩
    rw [dist_zero_right, norm_norm]
    exact (hN m (n m) hm (le_max_left _ _) f hfmem hfnorm _ (hy m)).trans_lt (half_lt_self hε)
  have hwlim : Tendsto w atTop (𝓝 Z) := by
    have h1 := (hfar _ (fun i => hmem i s) fun i => hnorm i s).add
      (tendsto_smearedEvolution hW hH (a := c₀) fun t => hτ t c₀)
    rw [zero_add] at h1
    refine h1.congr' (hc₀.mono fun m hm => ?_)
    simp only [← hm, smearedEvolution_commutator hW (hH m), w, y]
    noncomm_ring
  have hwr : ∀ m, HasRapidApprox P G x₀ (w m) (C' * M * (C * ‖B‖)) c' := fun m => by
    simp only [w, H, commutator_volumeHamiltonian]
    exact (hcomm hP (E.terms (n m)) E.supp E.anchor _ M x₀ _ _ (fun i _ => E.supp_subset i)
      (fun x => E.card_le x _ fun i hi => (Finset.mem_filter.1 hi).2) (fun i _ => hmem i s)
      (fun i _ => hnorm i s) hM (hy m)).1
  have hZr := HasRapidApprox.of_tendsto hwlim (.of_forall hwr)
  -- the derivative at each averaged commutator
  have hdw : ∀ m, deriv (fun r => ω r (w m)) s = -ω s (H' (n m) * y m - y m * H' (n m)) := by
    intro m
    have hvol : ∀ f : κ → ℝ → A, (∀ i r, f i r ∈ P (E.supp i)) → ∀ r,
        volumeHamiltonian G E (fun i => f i r) (n m) * y m -
          y m * volumeHamiltonian G E (fun i => f i r) (n m) ∈
            P (E.volume (n m) ∪ (E.volume m ∪ S)) := fun f hf r => by
      have h1 : volumeHamiltonian G E (fun i => f i r) (n m) ∈
          P (E.volume (n m) ∪ (E.volume m ∪ S)) := sum_mem fun (i : E.terms (n m)) _ =>
        hP.mono (((E.mem_terms (n m) i).1 i.2).trans Finset.subset_union_left) (hf i r)
      exact sub_mem (mul_mem h1 (hP.mono Finset.subset_union_right (hymem m)))
        (mul_mem (hP.mono Finset.subset_union_right (hymem m)) h1)
    obtain ⟨R, hR⟩ := G.exists_subset_ball (E.volume (n m) ∪ (E.volume m ∪ S)) x₀
    have hyd : HasDerivAt (fun r => volumeHamiltonian G E (fun i => h i r) (n m) * y m -
        y m * volumeHamiltonian G E (fun i => h i r) (n m))
        (H' (n m) * y m - y m * H' (n m)) s := by
      have h1 : HasDerivAt (fun r => volumeHamiltonian G E (fun i => h i r) (n m))
          (H' (n m)) s := by
        simp only [hH'def, volumeHamiltonian]
        exact HasDerivAt.fun_sum fun i _ => hder i s hs
      exact (h1.mul_const (y m)).sub (h1.const_mul (y m))
    have hd := hasDerivAt_apply_family (ω := ω) (hbd := (Filter.eventually_of_mem
        (Icc_mem_nhds hs.1 hs.2) fun r hr => (hω r hr).norm_apply_le)) hyd
      (differentiableAt_apply hη₀ hη hreg
        (HasRapidApprox.of_mem hP (hvol h hmem s) hR hc.le) hc hs).hasDerivAt
      (differentiableAt_apply hη₀ hη hreg
        (HasRapidApprox.of_mem hP (hvol dh hdmem s) hR hc.le) hc hs).continuousAt
    have hzero : (fun r => ω r (volumeHamiltonian G E (fun i => h i r) (n m) * y m -
        y m * volumeHamiltonian G E (fun i => h i r) (n m))) =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [Icc_mem_nhds hs.1 hs.2] with r hr
      obtain ⟨j, hj, hj'⟩ := ((apply_commutator_eq_zero (hnn r hr) (hymem m)).and
        (eventually_ge_atTop (n m))).exists
      rw [← hj]
      congr 1
      exact (hk m _ (fun i => hmem i r) _ (hymem m) _ (le_max_right _ _)).trans
        (hk m _ (fun i => hmem i r) _ (hymem m) _ ((le_max_right _ _).trans hj')).symm
    have h0 := hd.unique ((hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq hzero)
    exact eq_neg_of_add_eq_zero_left h0
  have hB' := HasRapidApprox.of_mem (G := G) (x₀ := x₀) (c := c') hP hB hR₀ hc'.le
  -- the element null in the state
  set Cz := B - I • Z - ω s B • 1 with hCz
  have hreal : (starRingEnd ℂ) (ω s B) = ω s B := by
    obtain ⟨F, _, _, _, π, Ω, -, hπ⟩ := (hω s hsI).exists_gns
    rw [hπ, inner_conj_symm]
    exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (hBsa.map π) Ω Ω
  have hHB : ∀ n, star (H n * B - B * H n) = -(H n * B - B * H n) := fun n => by
    rw [star_sub, star_mul, star_mul, (hH n).star_eq, hBsa.star_eq, neg_sub]
  have hczero : star c₀ = -c₀ := hHB N₀
  have hZskew : star Z = -Z := by
    rw [hZdef, ← starL'_apply ℝ, ← ContinuousLinearEquiv.integral_comp_comm, ← integral_neg]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [starL'_apply, star_smul, star_trivial, ← smul_neg]
    congr 1
    refine tendsto_nhds_unique ((hτ t c₀).star) ((hτ t c₀).neg.congr fun j => ?_)
    simp only [heisenberg_eq_conj (hH j), star_mul, star_star, hczero, mul_assoc, neg_mul, mul_neg]
  have hCzsa : IsSelfAdjoint Cz := by
    rw [isSelfAdjoint_iff, hCz]
    simp [star_sub, star_smul, hBsa.star_eq, hZskew, RCLike.star_def, hreal]
  have hint : (∫ t, (W t : ℂ) • τ t c₀) = Z := by simp only [Complex.coe_smul, hZdef]
  have hnull : ω s (Cz * Cz) = 0 := by
    have h1 := apply_inverse_commutator_eq_zero hP hM (fun i => hmem i s) (fun i => hsa i s)
      (fun i => hnorm i s) hτ hτc hdense (hω s hsI) hγ (hnn s hsI) (hgap s hsI) hW htr hB hc₀
    rw [hint, ← hCz, hCzsa.star_eq] at h1
    exact h1
  have hone := HasRapidApprox.of_mem (G := G) (x₀ := x₀) (c := c') hP (one_mem (P S)) hR₀ hc'.le
  have hCd := hasDerivAt_apply_eq_zero hω hη₀ hη hreg hP hs hCzsa hc'
    ((hB'.sub (hZr.smul I)).sub (hone.smul (ω s B))) hnull
  have hdB : deriv (fun r => ω r B) s = I * deriv (fun r => ω r Z) s := by
    have h2 := (hCd.add
      ((differentiableAt_apply hη₀ hη hreg hZr hc' hs).hasDerivAt.const_mul I)).add
      (hasDerivAt_const s (ω s B))
    rw [zero_add, add_zero] at h2
    refine (h2.congr_of_eventuallyEq ?_).deriv
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with r hr
    simp only [Pi.add_apply, hCz, map_sub, map_smul, (hω r hr).apply_one, smul_eq_mul, mul_one]
    ring
  have hlimw : Tendsto (fun m => -(I * ω s (H' m * y m - y m * H' m))) atTop
      (𝓝 (deriv (fun r => ω r B) s)) := by
    have h1 := (tendsto_deriv_apply_of_tendsto hη₀ hη hreg hc' hs hwr hZr hwlim).const_mul I
    have h2 : Tendsto (fun m => I * ω s ((H' (n m) - H' m) * y m -
        y m * (H' (n m) - H' m))) atTop (𝓝 0) := by
      have h3 := (squeeze_zero_norm (fun m => (hω s hsI).norm_apply_le _)
        (tendsto_zero_iff_norm_tendsto_zero.1
          (hfar _ (fun i => hdmem i s) fun i => hdnorm i s))).const_mul I
      rwa [mul_zero] at h3
    rw [← hdB] at h1
    have h4 := h1.add h2
    rw [add_zero] at h4
    refine h4.congr fun m => ?_
    rw [hdw, mul_neg, ← sub_eq_neg_add, ← mul_sub, ← map_sub, ← mul_neg, ← map_neg]
    congr 2
    noncomm_ring
  have h5 := (tendsto_apply_commutator_add_eq_zero hP hM hdense hW hodd hηW hdec
    (fun i => hmem i s) (fun i => hsa i s) (fun i => hnorm i s) (fun i => hdmem i s)
    (fun i => hdnorm i s) (hω s hsI) (hnn s hsI) x₀ hB).const_mul I
  rw [mul_zero] at h5
  have h6 := hlimw.add h5
  rw [add_zero] at h6
  exact h6.congr fun m => by simp only [y]; ring

include hdsa

/-- **Transport.** The conjugations by the propagators of the generators carry the state at the
start of the path to the state at its end. -/
theorem tendsto_apply_flow (hhc : ∀ i, Continuous (h i)) (hdc : ∀ i, Continuous (dh i))
    {U : ℕ → ℝ → ℝ → A} (hU1 : ∀ j s, U j s s = 1) (hUu : ∀ j s t, U j s t ∈ unitary A)
    (hUmem : ∀ j s t, U j s t ∈ P (E.volume j))
    (hU : ∀ j s t, HasDerivAt (U j s) (generatorField (fun r => smearedEvolution W
      (volumeHamiltonian G E (fun i => h i r) j) (volumeHamiltonian G E (fun i => dh i r) j))
      t (U j s t)) t)
    (hUm : ∀ j r s t, U j r t * U j s r = U j s t)
    {S : Finset V} {b : A} (hb : b ∈ P S) (hbsa : IsSelfAdjoint b) :
    Tendsto (fun m => ω 0 (star (U m 0 1) * b * U m 0 1)) atTop (𝓝 (ω 1 b)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_norm_commutator_flow_sub_le G E hP hM hηW hW hdec S
    (show 0 < ε / 2 / (‖b‖ + 1) by positivity)
  refine ⟨N, fun m hm => ?_⟩
  set D := fun r => smearedEvolution W (volumeHamiltonian G E (fun i => h i r) m)
    (volumeHamiltonian G E (fun i => dh i r) m) with hDdef
  set B := fun r => star (U m r 1) * b * U m r 1 with hBdef
  have hBmem : ∀ r, B r ∈ P (E.volume m ∪ S) := fun r =>
    have h1 := hP.mono Finset.subset_union_left (hUmem m r 1)
    mul_mem (mul_mem (star_mem h1) (hP.mono Finset.subset_union_right hb)) h1
  have hD : ∀ r, IsSelfAdjoint (D r) := fun r => isSelfAdjoint_smearedEvolution W
    (isSelfAdjoint_volumeHamiltonian E (fun i => hsa i r) m)
    (isSelfAdjoint_volumeHamiltonian E (fun i => hdsa i r) m)
  have hBd : ∀ r, HasDerivAt B (-(I • (D r * B r - B r * D r))) r := by
    intro r
    set Y := star (U m 0 1) * b * U m 0 1
    have hUr : ∀ q, U m q 1 = U m 0 1 * star (U m 0 q) := fun q => by
      rw [← hUm m q 0 1, mul_assoc, Unitary.mul_star_self_of_mem (hUu m 0 q), mul_one]
    have hBeq : B = fun q => U m 0 q * Y * star (U m 0 q) := by
      funext q
      simp only [hBdef, Y]
      rw [hUr q]
      simp only [star_mul, star_star, mul_assoc]
    rw [hBeq]
    refine (((hU m 0 r).mul_const Y).mul (hU m 0 r).star).congr_deriv ?_
    have hDs := (hD r).star_eq
    simp only [hDdef] at hDs ⊢
    simp only [generatorField, star_neg, star_smul, star_mul, hDs, RCLike.star_def, conj_I,
      neg_mul, neg_smul, neg_neg, smul_mul_assoc, mul_smul_comm, mul_assoc, smul_sub]
    abel
  obtain ⟨R, hR⟩ := G.exists_subset_ball (E.volume m ∪ S) x₀
  have hloc : ∀ {x : A}, x ∈ P (E.volume m ∪ S) →
      ∀ r ∈ Set.Icc (0 : ℝ) 1, ContinuousWithinAt (fun u => ω u x) (Set.Icc 0 1) r :=
    fun {x} hx r hr => by
      obtain ⟨K', hK'⟩ := (HasRapidApprox.of_mem (G := G) (x₀ := x₀) (c := 1) hP hx hR
        zero_le_one).exists_approx_rpow one_pos hη₀ hη
      exact (hreg r hr x K' hK').1.continuousWithinAt
  set g := fun r => ω r (B r) with hgdef
  have hcont : ContinuousOn g (Set.Icc 0 1) := by
    intro r hr
    have h1 : Tendsto (fun u => ω u (B u - B r)) (𝓝[Set.Icc 0 1] r) (𝓝 0) :=
      squeeze_zero_norm' (eventually_nhdsWithin_of_forall fun u hu => (hω u hu).norm_apply_le _)
        (tendsto_iff_norm_sub_tendsto_zero.1
          (((hBd r).continuousAt.tendsto).mono_left nhdsWithin_le_nhds))
    have h2 := h1.add (hloc (hBmem r) r hr)
    rw [zero_add] at h2
    exact h2.congr fun u => by rw [← map_add, sub_add_cancel]
  have hgd : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∃ d, HasDerivAt g d r ∧ ‖d‖ ≤ ε / 2 := by
    intro r hr
    have hrI := Set.Ioo_subset_Icc_self hr
    have hBsa : IsSelfAdjoint (B r) := hbsa.conjugate' _
    have hDmem : D r ∈ P (E.volume m ∪ S) := hP.mono Finset.subset_union_left
      (smearedEvolution_mem (hP.isClosed _) hW
        (isSelfAdjoint_volumeHamiltonian E (fun i => hsa i r) m)
        (sum_mem fun (i : E.terms m) _ => hP.mono ((E.mem_terms m i).1 i.2) (hmem i r))
        (sum_mem fun (i : E.terms m) _ => hP.mono ((E.mem_terms m i).1 i.2) (hdmem i r)))
    have hd := hasDerivAt_apply_family (ω := ω) (Filter.eventually_of_mem
        (Icc_mem_nhds hr.1 hr.2) fun u hu => (hω u hu).norm_apply_le) (hBd r)
      (differentiableAt_apply hη₀ hη hreg
        (HasRapidApprox.of_mem hP (hBmem r) hR zero_le_one) one_pos hr).hasDerivAt
      ((hloc (neg_mem (SMulMemClass.smul_mem I
        (sub_mem (mul_mem hDmem (hBmem r)) (mul_mem (hBmem r) hDmem)))) r hrI).continuousAt
        (Icc_mem_nhds hr.1 hr.2))
    refine ⟨_, hd, ?_⟩
    have hlim := (tendsto_deriv_apply hω hη₀ hη hreg hP hM hdense hW hodd hηW hdec hmem hsa hnorm
      hdmem hdnorm hder hγ htr hnn hgap hr (hBmem r) hBsa).add_const
        (ω r (-(I • (D r * B r - B r * D r))))
    refine le_of_tendsto hlim.norm ((eventually_ge_atTop m).mono fun j hj => ?_)
    have h3 := hN m j hm hj h dh hmem hsa hnorm hdmem hdsa hdnorm hhc hdc (U m) (hU1 m) (hUu m)
      (hU m) b hb r hrI 1 (Set.right_mem_Icc.2 zero_le_one)
    rw [map_neg, map_smul, smul_eq_mul, ← sub_eq_add_neg, ← mul_sub, ← map_sub, norm_mul, norm_I,
      one_mul]
    refine ((hω r hrI).norm_apply_le _).trans (le_trans (le_of_eq ?_) (h3.trans ?_))
    · congr 1
      simp only [hBdef, hDdef]
      noncomm_ring
    · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg b]
  choose! gd hgd₁ hgd₂ using hgd
  have hmvt : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ‖g 1 - g δ‖ ≤ ε / 2 * (1 - δ) := fun δ hδ =>
    norm_image_sub_le_of_norm_deriv_right_le_segment
      (hcont.mono (Set.Icc_subset_Icc_left hδ.1.le))
      (fun x hx => (hgd₁ x ⟨hδ.1.trans_le hx.1, hx.2⟩).hasDerivWithinAt)
      (fun x hx => hgd₂ x ⟨hδ.1.trans_le hx.1, hx.2⟩) 1 (Set.right_mem_Icc.2 hδ.2.le)
  have hlim : Tendsto (fun δ => ‖g 1 - g δ‖) (𝓝[Set.Ioo 0 1] (0 : ℝ)) (𝓝 ‖g 1 - g 0‖) :=
    (tendsto_const_nhds.sub ((hcont 0 (Set.left_mem_Icc.2 zero_le_one)).mono
      Set.Ioo_subset_Icc_self)).norm
  have : (𝓝[Set.Ioo (0 : ℝ) 1] (0 : ℝ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]
    exact Set.left_mem_Icc.2 zero_le_one
  have hfin : ‖g 1 - g 0‖ ≤ ε / 2 := le_of_tendsto hlim (eventually_nhdsWithin_of_forall
    fun δ hδ => (hmvt δ hδ).trans (mul_le_of_le_one_right (by positivity) (by linarith [hδ.1])))
  rw [dist_comm, dist_eq_norm]
  have h1 : g 1 = ω 1 b := by simp [hgdef, hBdef, hU1]
  rw [← h1]
  exact hfin.trans_lt (half_lt_self hε)

end LatticeDynamics

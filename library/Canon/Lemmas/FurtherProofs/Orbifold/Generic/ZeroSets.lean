/-
Regular combinations of slice terms whose gradients do not see all kernels, over a closed orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.DetectingFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.Nondegenerate
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.TermCombination
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Minimum

/-!
# Regular perturbations in spite of zeros

Let a family of slice terms be invariant under automorphisms of a bundle over a closed orbifold.  At
a connection which such an automorphism keeps, their gradients see only a part of the kernel of the
extended Hessian.  But these connections are the common zeros of other terms, whose squares belong
to the family.  So generic members of the family have finitely many critical connections on the set
of zeros, and small multiples of the squares make them non-degenerate.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.exists_isGaugeEquivalent_of_isDetected`: isolated zeros among
  the critical connections.
* `FurtherProofs.Orbifold.SliceTerm.exists_isDetected_empty_of_sq_le`: squares.
* `FurtherProofs.Orbifold.SliceTerm.exists_isRegular_of_zeros`: **regular combinations**.
-/

open scoped Manifold Quaternion RealInnerProductSpace Topology
open Set Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold.SliceTerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] [CompactSpace N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T} {S : SliceTerm F} {𝒵 : Set (SliceTerm F)}
  {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- The gradient at a connection where the function is least. -/
theorem toFun_eq_zero_of_forall_le (hA : F.IsConnection A)
    (h : ∀ B, F.IsConnection B → S.function A ≤ S.function B) : S.toFun A = 0 := by
  have h1 : S.gradientPair hA = 0 := by
    have h2 := S.hasDerivAt_function_pair hA (S.gradientPair hA)
    refine inner_self_eq_zero.1 (IsLocalMin.hasDerivAt_eq_zero (.of_forall fun s => ?_) h2)
    simpa using h _ ((hA.line (isConnection_snd (S.gradientPair hA))).isConnection s)
  exact funext fun x => congrArg (fun v : SmoothSection F.imaginaryPairs => (v x).1.snd) h1

/-- **The Hessian at a zero** of a function which is at least the square of another one. -/
theorem two_mul_sq_inner_gradientPair_le {Q Z : SliceTerm F} (hA : F.IsConnection A)
    (h : ∀ B, F.IsConnection B → Z.function B ^ 2 ≤ Q.function B) (h0 : Q.function A = 0)
    (u : SmoothSection F.imaginaryPairs) :
    2 * ⟪Z.gradientPair hA, u⟫ ^ 2 ≤ ⟪Q.hessianTerm hA u, u⟫ := by
  have hu := isConnection_snd u
  have hZ : Z.function A = 0 := pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm ((h A hA).trans_eq h0) (sq_nonneg _))
  have h1 : ⟪Q.hessianTerm hA u, u⟫ =
      ∫ x, ⟪Q.deriv A (fun x => (u x).1.snd) x, (u x).1.snd⟫ ∂T.volume := by
    rw [SmoothSection.inner_def]
    exact integral_congr_ae (ae_of_all _ fun x => (WithLp.prod_inner_apply _ _).trans
      ((congrArg (· + _) (inner_zero_left _)).trans (zero_add _)))
  rw [h1]
  refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
  have h2 := two_mul_le_integral_inner_deriv Q hA hu (c := c / 2) ?_
  · linarith
  have h3 := hasDerivAt_iff_tendsto_slope.1 (Z.hasDerivAt_function_pair hA u)
  have h4 := ((h3.pow 2).eventually_const_lt (u := c / 2) (by linarith))
  rw [eventually_nhdsWithin_iff] at h4
  filter_upwards [h4] with s hs
  rw [h0, zero_add]
  refine le_trans ?_ (h _ ((hA.line hu).isConnection s))
  rcases eq_or_ne s 0 with rfl | hs0
  · simp [sq_nonneg]
  · have h5 := hs hs0
    rw [slope_def_field, zero_smul, add_zero, hZ, sub_zero, sub_zero, div_pow,
      lt_div_iff₀ (by positivity)] at h5
    exact h5.le

variable [T2Space N]

/-- **Small multiples of a positive term** make the Hessian non-degenerate if they are positive on
its kernel. -/
theorem exists_forall_eq_zero_of_pos (hA : F.IsConnection A)
    {L : Module.End ℝ (SmoothSection F.imaginaryPairs)} {C : ℝ} (hC : ∀ u, ‖L u‖ ≤ C * ‖u‖)
    (h : ∀ u, S.hessian hA u = 0 → ⟪L u, u⟫ = 0 → u = 0) :
    ∃ ε > 0, ∀ r : ℝ, 0 < r → r ≤ ε → ∀ u, S.hessian hA u + r • L u = 0 → u = 0 := by
  by_contra! hcon
  choose r hr hr' u hu hu0 using fun n : ℕ => hcon (1 / (n + 1)) Nat.one_div_pos_of_nat
  set w := fun n => ‖u n‖⁻¹ • u n
  have hw (n : ℕ) : ‖w n‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) (hu0 n)
  have hwr (n : ℕ) : S.hessian hA (w n) = -r n • L (w n) := by
    rw [map_smul, map_smul, smul_comm, eq_neg_of_add_eq_zero_left (hu n), neg_smul]
  have hr0 : Tendsto r atTop (𝓝 0) :=
    squeeze_zero (fun n => (hr n).le) hr' tendsto_one_div_add_atTop_nhds_zero_nat
  have h0 : Tendsto (fun n => S.hessian hA (w n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => r n * C) (fun n => ?_) (by simpa using hr0.mul_const C)
    rw [hwr, norm_smul, norm_neg, Real.norm_of_nonneg (hr n).le]
    have := hC (w n)
    rw [hw, mul_one] at this
    exact mul_le_mul_of_nonneg_left this (hr n).le
  obtain ⟨θ, hθ, v, hv, hHv⟩ := (S.solvableOperator_hessian hA).exists_subseq_tendsto
    (u := w) (C := 1) (fun n => (hw n).le) h0
  have hL : Tendsto (fun n => L (w (θ n))) atTop (𝓝 (L v)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => (congrArg norm (map_sub L _ _)).symm.trans_le (hC _)) ?_)
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hv).const_mul C
  have h1 : ⟪L v, v⟫ = 0 := by
    refine tendsto_nhds_unique (hL.inner tendsto_const_nhds) (tendsto_const_nhds.congr fun n => ?_)
    have h2 : ⟪S.hessian hA (w (θ n)), v⟫ = 0 := by
      rw [isSymmetric_hessian hA, hHv, inner_zero_right]
    rw [hwr, real_inner_smul_left, mul_eq_zero, neg_eq_zero] at h2
    exact (h2.resolve_left (hr _).ne').symm
  have h3 := hv.norm
  simp only [Function.comp_apply, hw, h v hHv h1, norm_zero] at h3
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h3)

variable [ConnectedSpace N]

/-- **Common zeros among the critical connections** are isolated if the gradients of the terms see
the kernel of the Hessian. -/
theorem exists_isGaugeEquivalent_of_isDetected (hA : S.IsCritical A)
    (hAZ : ∀ Z ∈ 𝒵, Z.function A = 0) (h : S.IsDetected 𝒵 hA.1) :
    ∃ δ > 0, ∀ B, S.IsCritical B → (∀ Z ∈ 𝒵, Z.function B = 0) →
      (∀ x, ‖B x - A x‖ ≤ δ) → F.IsGaugeEquivalent B A := by
  by_contra! hcon
  choose B hB hBZ hBA hne using fun n : ℕ => hcon (1 / (n + 1)) Nat.one_div_pos_of_nat
  obtain ⟨φ, g, δ, K, m, b, hφ, hg, hδ, hδ0, hK, hm, hb, hlim, hmb, hdiv, hlin⟩ :=
    exists_quotient (S := S) (R := fun _ : Fin 0 => S) (P := fun _ => S) (by simp)
      (c := fun _ => 0) tendsto_const_nhds hB hA (fun ε hε =>
        (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const hε).mono fun n hn x =>
          (hBA n x).trans hn) fun n _ => hne n
  have h1 := hessian_formPair_add_sum_eq_zero hA.1 hb hdiv hlin
  rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h1
  refine hmb (Subsingleton.elim _ _) (funext fun x => congrArg
    (fun v : SmoothSection F.imaginaryPairs => (v x).1.snd) (h (formPair hb) h1 fun Z hZ => ?_))
  refine tendsto_nhds_unique (Z.tendsto_function_slope hA.1 hb
    (fun n => (hB (φ n)).1.gaugeTransform (hg n)) hδ hδ0 hK hlim)
      (tendsto_const_nhds.congr fun n => ?_)
  rw [Z.function_gaugeTransform (hB _).1 (hg n), hBZ _ Z hZ, hAZ Z hZ, sub_self, mul_zero]

/-- **Squares make a zero set regular**: if the gradients of the terms in `𝒵` see the kernels of the
Hessians at their common zeros among the critical connections, then small multiples of finitely many
functions which vanish there and are at least the squares make these zeros non-degenerate. -/
theorem exists_isDetected_empty_of_sq_le (h : ∀ A (hA : S.IsCritical A),
      (∀ Z ∈ 𝒵, Z.function A = 0) → S.IsDetected 𝒵 hA.1) {κ : Type*} {R : κ → SliceTerm F}
    (hR : ∀ Z ∈ 𝒵, ∃ t, (∀ A, F.IsConnection A → (∀ Z ∈ 𝒵, Z.function A = 0) →
      (R t).function A = 0) ∧ ∀ A, F.IsConnection A → Z.function A ^ 2 ≤ (R t).function A) :
    ∃ (k : ℕ) (t : Fin k → κ), ∃ ε > 0, ∀ r : ℝ, 0 < r → r ≤ ε → ∀ P : SliceTerm F,
      (∀ A, F.IsConnection A → P.function A = S.function A + ∑ j, r * (R (t j)).function A) →
        ∀ A (hA : P.IsCritical A), (∀ Z ∈ 𝒵, Z.function A = 0) → P.IsDetected ∅ hA.1 := by
  obtain ⟨𝓖, h𝓖, hfin, r₀, hr₀, hdet⟩ := exists_finite_isDetected 𝒵 h
  obtain ⟨k, G, -, rfl⟩ := hfin.fin_param
  choose t ht0 ht using fun j => hR (G j) (h𝓖 (mem_range_self j))
  refine ⟨k, t, ?_⟩
  by_contra! hcon
  choose r hr hr' P hP A hA hAZ hdeg using fun n : ℕ => hcon (1 / (n + 1)) Nat.one_div_pos_of_nat
  have hA' (n : ℕ) : S.IsCritical (A n) := by
    have h1 (j : Fin k) : (R (t j)).toFun (A n) = 0 :=
      toFun_eq_zero_of_forall_le (hA n).1 fun B hB =>
        (ht0 j _ (hA n).1 (hAZ n)).trans_le ((sq_nonneg _).trans (ht j B hB))
    have h2 := toFun_eq_add_sum (hP n) (hA n).1
    simp only [h1, smul_zero, Finset.sum_const_zero, add_zero] at h2
    exact ⟨(hA n).1, fun i x => h2 ▸ (hA n).2 i x⟩
  obtain ⟨X, hX, hlim⟩ := S.exists_isCritical (l := hyperfilter ℕ) (fun n => (hA n).1) fun ε hε =>
    .of_forall fun n x => by
      rw [(S.isCritical_iff.1 (hA' n)).2, norm_zero]
      exact hε.le
  have hXZ (Z : SliceTerm F) (hZ : Z ∈ 𝒵) : Z.function X = 0 := function_eq_zero_of_near hX.1
    fun n => by
      obtain ⟨m, g, hg, hgX⟩ := (hlim (1 / (n + 1)) Nat.one_div_pos_of_nat).exists
      exact ⟨_, (hA m).1, hAZ m Z hZ, g, hg, hgX⟩
  obtain ⟨δ, hδ, hiso⟩ := exists_isGaugeEquivalent_of_isDetected hX hXZ (h X hX hXZ)
  -- the sum of the terms is positive on the kernel
  set L : Module.End ℝ (SmoothSection F.imaginaryPairs) := ∑ j, (R (t j)).hessianTerm hX.1
  have hL (u : SmoothSection F.imaginaryPairs) : ‖L u‖ ≤
      (∑ j, ((R (t j)).majorant.bound : ℝ)) * ‖u‖ := by
    rw [LinearMap.sum_apply, Finset.sum_mul]
    exact norm_sum_le_of_le _ fun j _ => (R (t j)).norm_hessianTerm_le hX.1 u
  obtain ⟨ε, hε, hLε⟩ := exists_forall_eq_zero_of_pos (S := S) hX.1 hL fun u hu hLu => by
    have h1 (j : Fin k) : 2 * ⟪(G j).gradientPair hX.1, u⟫ ^ 2 ≤
        ⟪(R (t j)).hessianTerm hX.1 u, u⟫ :=
      two_mul_sq_inner_gradientPair_le hX.1 (ht j) (ht0 j X hX.1 hXZ) u
    rw [LinearMap.sum_apply, sum_inner, Finset.sum_eq_zero_iff_of_nonneg
      fun j _ => (mul_nonneg zero_le_two (sq_nonneg _)).trans (h1 j)] at hLu
    refine hdet S (fun A hA => ⟨fun x => ?_, fun u => ?_⟩) X hX hXZ u hu (forall_mem_range.2
      fun j => ?_)
    · rw [sub_self, norm_zero]
      exact hr₀.le
    · rw [sub_self, norm_zero]
      positivity
    · have h2 := (h1 j).trans_eq (hLu j (Finset.mem_univ j))
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
  have hr0 : ∀ᶠ n in hyperfilter ℕ, r n ≤ ε := ((tendsto_one_div_add_atTop_nhds_zero_nat
    |>.eventually_le_const hε).mono fun n hn => (hr' n).trans hn).filter_mono
      Nat.hyperfilter_le_atTop
  obtain ⟨n, hn, g, hg, hgX⟩ := (hr0.and (hlim δ hδ)).exists
  obtain ⟨g', hg', rfl⟩ := hiso _ ((hA' n).gaugeTransform hg) (fun Z hZ =>
    (Z.function_gaugeTransform (hA n).1 hg).trans (hAZ n Z hZ)) hgX
  refine hdeg n (.of_gaugeTransform hg (.of_gaugeTransform hg' fun u hu _ =>
    hLε (r n) (hr n) hn u ?_))
  rw [hessian_eq_add_sum (hP n)] at hu
  simpa [L, Finset.smul_sum] using hu

/-- Regularity on a zero set is an open condition. -/
private theorem exists_isNear_isDetected_empty (h : ∀ A (hA : S.IsCritical A),
      (∀ Z ∈ 𝒵, Z.function A = 0) → S.IsDetected ∅ hA.1) :
    ∃ r > 0, ∀ P : SliceTerm F, P.IsNear S r → ∀ A (hA : P.IsCritical A),
      (∀ Z ∈ 𝒵, Z.function A = 0) → P.IsDetected ∅ hA.1 := by
  obtain ⟨𝓖, h𝓖, -, r, hr, hP⟩ := exists_finite_isDetected 𝒵 h
  exact ⟨r, hr, subset_empty_iff.1 h𝓖 ▸ hP⟩

variable {κ : Type*} {R : κ → SliceTerm F} {π : List (ℝ × κ)} {P : SliceTerm F}

/-- The function of the term `P` is the sum of that of `S` and of multiples of those of the terms
`R`. -/
private def IsSum (R : κ → SliceTerm F) (S : SliceTerm F) (π : List (ℝ × κ)) (P : SliceTerm F) :
    Prop :=
  ∀ A, F.IsConnection A →
    P.function A = S.function A + (π.map fun t => t.1 * (R t.2).function A).sum

omit [T2Space N] [ConnectedSpace N] in
private theorem exists_isSum (R : κ → SliceTerm F) (S : SliceTerm F) (π : List (ℝ × κ)) :
    ∃ P, IsSum R S π P := by
  refine ⟨S + combination (fun j : Fin π.length => R π[j].2) fun j => π[j].1, fun A _ => ?_⟩
  refine (congrArg (_ + ·) (combination_function _ _ A)).trans (congrArg (_ + ·) ?_)
  exact Fin.sum_univ_fun_getElem π fun t => t.1 * (R t.2).function A

omit [T2Space N] [ConnectedSpace N] in
private theorem IsSum.isNear (h : IsSum R S π P) {r : ℝ}
    (hr : (π.map fun t => |t.1| * ((R t.2).bound + (R t.2).majorant.bound : ℝ)).sum ≤ r) :
    P.IsNear S r := by
  refine isNear_of_sum_le (R := fun j : Fin π.length => R π[j].2) (c := fun j => π[j].1)
    (fun A hA => (h A hA).trans (congrArg (_ + ·) ?_)) (le_of_eq_of_le ?_ hr)
  · exact (Fin.sum_univ_fun_getElem π fun t => t.1 * (R t.2).function A).symm
  · exact Fin.sum_univ_fun_getElem π fun t => |t.1| * ((R t.2).bound + (R t.2).majorant.bound : ℝ)

/-- **One zero set**: small combinations of terms make the zeros among the critical connections
non-degenerate. -/
private theorem exists_sum_isDetected_empty (h : ∀ A (hA : S.IsCritical A),
      (∀ Z ∈ 𝒵, Z.function A = 0) → S.IsDetected (range R ∪ 𝒵) hA.1)
    (hR : ∀ Z ∈ 𝒵, ∃ t, (∀ A, F.IsConnection A → (∀ Z ∈ 𝒵, Z.function A = 0) →
      (R t).function A = 0) ∧ ∀ A, F.IsConnection A → Z.function A ^ 2 ≤ (R t).function A)
    {ε : ℝ} (hε : 0 < ε) {w : κ → ℝ} (hw : ∀ t, ((R t).bound + (R t).majorant.bound : ℝ) ≤ w t) :
    ∃ π : List (ℝ × κ), (π.map fun t => |t.1| * w t.2).sum ≤ ε ∧ ∀ P, IsSum R S π P →
      ∀ A (hA : P.IsCritical A), (∀ Z ∈ 𝒵, Z.function A = 0) → P.IsDetected ∅ hA.1 := by
  have hw0 (t : κ) : 0 ≤ w t := le_trans (by positivity) (hw t)
  obtain ⟨𝓖, h𝓖, hfin, r, hr, hd⟩ := exists_finite_isDetected 𝒵 h
  obtain ⟨k, G, -, hG⟩ := (hfin.inter_of_left (range R)).fin_param
  choose t ht using fun j => (hG ▸ mem_range_self j : G j ∈ 𝓖 ∩ range R).2
  -- generic coefficients
  have hP (c : Fin k → ℝ) (A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (_ : F.IsConnection A) :
      (S + combination (fun j => R (t j)) c).function A =
        S.function A + ∑ j, c j * (R (t j)).function A :=
    congrArg (_ + ·) (combination_function _ _ A)
  have hK : 0 < 1 + ∑ j, w (t j) := add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun j _ => hw0 _)
  obtain ⟨c, hc, hcr⟩ := (Measure.dense_of_ae (ae_isDetected hP 𝒵)).exists_mem_open
    Metric.isOpen_ball ⟨0, Metric.mem_ball_self (div_pos (lt_min (half_pos hε) hr) hK)⟩
  rw [mem_ball_zero_iff, lt_div_iff₀ hK] at hcr
  have hsum : ∑ j, |c j| * w (t j) ≤ min (ε / 2) r := by
    refine le_trans ?_ hcr.le
    rw [mul_add, Finset.mul_sum]
    exact le_add_of_nonneg_of_le (by positivity) (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (norm_le_pi_norm c j) (hw0 _))
  set Q := S + combination (fun j => R (t j)) c
  have hQ : Q.IsNear S r := isNear_of_sum_le (hP c) ((Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (hw _) (abs_nonneg _)).trans (hsum.trans (min_le_right _ _)))
  obtain ⟨k', t', ε', hε', hQ'⟩ := exists_isDetected_empty_of_sq_le (R := R)
    (fun A hA hAZ => hc A hA hAZ fun u hu hu' => hd Q hQ A hA hAZ u hu fun Z hZ => hu' Z <|
      (h𝓖 hZ).imp (fun hZR => by
        obtain ⟨j, rfl⟩ : Z ∈ range G := hG ▸ ⟨hZ, hZR⟩
        exact ⟨j, ht j⟩) id) hR
  -- squares
  have hK' : 0 < 1 + ∑ j, w (t' j) := add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun j _ => hw0 _)
  obtain ⟨s, hs, hsε, hsK⟩ : ∃ s > 0, s ≤ ε' ∧ s * (1 + ∑ j, w (t' j)) ≤ ε / 2 :=
    ⟨min ε' (ε / 2 / (1 + ∑ j, w (t' j))), lt_min hε' (by positivity), min_le_left _ _,
      (le_div_iff₀ hK').1 (min_le_right _ _)⟩
  refine ⟨(List.ofFn fun j => (c j, t j)) ++ List.ofFn fun j => (s, t' j), ?_,
    fun P hP' => hQ' s hs hsε P fun A hA => ?_⟩
  · simp only [List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
    refine (add_le_add (hsum.trans (min_le_left _ _)) (le_trans ?_ hsK)).trans_eq (add_halves ε)
    rw [mul_add, Finset.mul_sum, abs_of_pos hs]
    exact le_add_of_nonneg_left (by positivity)
  · rw [hP' A hA, hP c A hA, add_assoc]
    simp [List.map_ofFn, List.sum_ofFn]

/-- **Regular combinations, in spite of zeros.**  On finitely many sets of connections, the common
zeros of the terms in `𝒵 χ`, the gradients of the terms `R` need not see the kernels of the
Hessians.  Let them do so together with those of the terms which vanish, and let the squares of the
latter be bounded by functions among the `R` which vanish on the set.  Then some small combination
of the terms `R` makes all critical connections non-degenerate.  The coefficients are small, by any
measure `w` of the terms. -/
theorem exists_isRegular_of_zeros {Χ : Type*} [Finite Χ] {𝒵 : Χ → Set (SliceTerm F)} {r : ℝ}
    (hr : 0 < r) (h1 : ∀ P : SliceTerm F, P.IsNear S r → ∀ A (hA : P.IsCritical A),
      P.IsDetected (range R ∪ {Z | ∃ χ, Z ∈ 𝒵 χ ∧ ∀ Z' ∈ 𝒵 χ, Z'.function A = 0}) hA.1)
    (h2 : ∀ χ, ∀ Z ∈ 𝒵 χ, ∃ t, (∀ A, F.IsConnection A → (∀ Z' ∈ 𝒵 χ, Z'.function A = 0) →
      (R t).function A = 0) ∧ ∀ A, F.IsConnection A → Z.function A ^ 2 ≤ (R t).function A)
    {ε : ℝ} (hε : 0 < ε) (w : κ → ℝ) :
    ∃ π : List (ℝ × κ), (π.map fun t => |t.1| * w t.2).sum ≤ ε ∧ ∀ P : SliceTerm F,
      (∀ A, F.IsConnection A →
        P.function A = S.function A + (π.map fun t => t.1 * (R t.2).function A).sum) →
      P.IsNear S ε ∧ P.IsRegular := by
  classical
  cases nonempty_fintype Χ
  let w' (t : κ) : ℝ := |w t| + ((R t).bound + (R t).majorant.bound)
  have hw' (t : κ) : ((R t).bound + (R t).majorant.bound : ℝ) ≤ w' t :=
    le_add_of_nonneg_left (abs_nonneg _)
  have hsum {f : κ → ℝ} (hf : ∀ t, f t ≤ w' t) (π : List (ℝ × κ)) :
      (π.map fun t => |t.1| * f t.2).sum ≤ (π.map fun t => |t.1| * w' t.2).sum :=
    List.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hf t.2) (abs_nonneg t.1)
  -- the common zeros for a set of indices
  let U (σ : Finset Χ) : Set (SliceTerm F) := {Z | ∃ χ ∈ σ, Z ∈ 𝒵 χ}
  have key (s : Finset (Finset Χ)) : (∀ σ ∈ s, ∀ τ, σ ⊆ τ → τ ∈ s) → ∀ ε > 0,
      ∃ π : List (ℝ × κ), (π.map fun t => |t.1| * w' t.2).sum ≤ ε ∧ ∀ P, IsSum R S π P →
        ∀ σ ∈ s, ∀ A (hA : P.IsCritical A), (∀ Z ∈ U σ, Z.function A = 0) →
          P.IsDetected ∅ hA.1 := by
    induction s using Finset.induction_on_max_value
      (fun σ : Finset Χ => OrderDual.toDual σ.card) with
    | empty => exact fun _ ε hε => ⟨[], by simpa using hε.le, by simp⟩
    | insert σ s hσ hmax ih =>
      intro hs ε hε
      have hs' (τ : Finset Χ) (h : σ ⊆ τ) (hne : σ ≠ τ) : τ ∈ s :=
        Finset.mem_of_mem_insert_of_ne (hs σ (Finset.mem_insert_self _ _) τ h) hne.symm
      obtain ⟨π₁, hπ₁, hP₁⟩ := ih (fun τ hτ υ h => Finset.mem_of_mem_insert_of_ne
        (hs τ (Finset.mem_insert_of_mem hτ) υ h) fun hυ => hσ (by
          subst hυ
          exact Finset.eq_of_subset_of_card_le h (hmax τ hτ) ▸ hτ)) _ (lt_min (half_pos hε) hr)
      obtain ⟨P₁, h₁⟩ := exists_isSum R S π₁
      have hnear := h₁.isNear ((hsum hw' π₁).trans (hπ₁.trans (min_le_right _ _)))
      -- the former zero sets remain regular
      obtain ⟨ρ, hρ, hρ0⟩ : ∃ ρ : ℝ, (∀ τ ∈ s, ∀ P : SliceTerm F, P.IsNear P₁ ρ →
          ∀ A (hA : P.IsCritical A), (∀ Z ∈ U τ, Z.function A = 0) → P.IsDetected ∅ hA.1) ∧
            0 < ρ := by
        refine (((Filter.eventually_all_finset s).2 fun τ hτ => ?_).and
          (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
        obtain ⟨ρ, hρ, h⟩ := exists_isNear_isDetected_empty (hP₁ P₁ h₁ τ hτ)
        filter_upwards [Ioc_mem_nhdsGT hρ] with ρ' hρ' P hP
        exact h P fun A hA => ⟨fun x => ((hP A hA).1 x).trans hρ'.2, fun u =>
          ((hP A hA).2 u).trans (mul_le_mul_of_nonneg_right hρ'.2 (norm_nonneg u))⟩
      obtain ⟨π₂, hπ₂, hP₂⟩ := exists_sum_isDetected_empty (S := P₁) (𝒵 := U σ) (fun A hA hAZ => by
        let τ := Finset.univ.filter fun χ => ∀ Z ∈ 𝒵 χ, Z.function A = 0
        have hστ : σ ⊆ τ := fun χ hχ => Finset.mem_filter.2
          ⟨Finset.mem_univ χ, fun Z hZ => hAZ Z ⟨χ, hχ, hZ⟩⟩
        rcases eq_or_ne σ τ with hτ | hτ
        · refine fun u hu hu' => h1 P₁ hnear A hA u hu fun Z hZ => hu' Z (hZ.imp id ?_)
          rintro ⟨χ, hχ, h0⟩
          exact ⟨χ, hτ ▸ Finset.mem_filter.2 ⟨Finset.mem_univ χ, h0⟩, hχ⟩
        · refine fun u hu _ => hP₁ P₁ h₁ τ (hs' τ hστ hτ) A hA ?_ u hu (by simp)
          rintro Z ⟨χ, hχ, hZ⟩
          exact (Finset.mem_filter.1 hχ).2 Z hZ) (by
        rintro Z ⟨χ, hχ, hZ⟩
        obtain ⟨t, ht0, ht⟩ := h2 χ Z hZ
        exact ⟨t, fun A hA h0 => ht0 A hA fun Z' hZ' => h0 Z' ⟨χ, hχ, hZ'⟩, ht⟩)
          (lt_min (half_pos hε) hρ0) hw'
      refine ⟨π₁ ++ π₂, ?_, fun P hP => ?_⟩
      · rw [List.map_append, List.sum_append]
        exact (add_le_add (hπ₁.trans (min_le_left _ _)) (hπ₂.trans (min_le_left _ _))).trans_eq
          (add_halves ε)
      · have hP' : IsSum R P₁ π₂ P := fun A hA => by
          rw [hP A hA, h₁ A hA, List.map_append, List.sum_append, add_assoc]
        exact (Finset.forall_mem_insert _ _ _).2 ⟨hP₂ P hP', fun τ hτ =>
          hρ τ hτ P (hP'.isNear ((hsum hw' π₂).trans (hπ₂.trans (min_le_right _ _))))⟩
  obtain ⟨π, hπ, hP⟩ := key Finset.univ (by simp) ε hε
  refine ⟨π, (hsum (fun t => (le_abs_self _).trans (le_add_of_nonneg_right (by positivity)))
    π).trans hπ, fun P hP' => ⟨IsSum.isNear hP' ((hsum hw' π).trans hπ), fun A hA u hu =>
      hP P hP' ∅ (Finset.mem_univ _) A hA ?_ u hu ?_⟩⟩
  · rintro Z ⟨χ, hχ, -⟩
    exact absurd hχ (Finset.notMem_empty χ)
  · simp

end FurtherProofs.Orbifold.SliceTerm

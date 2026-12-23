/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.AlmostIdempotent
import Canon.Lemmas.KTheory.Banach.Average
import Canon.Lemmas.KTheory.Frames
import Canon.Lemmas.KTheory.UnitaryLimit
import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-!
# Lifts of continuous families of projective representations near a fixed line

Let a compact group act on the frames of a Hilbert space, continuously in a parameter, by
conjugations.  If at one parameter a line is invariant, then for the nearby parameters there is
an invariant line that depends continuously on them: the idempotent near the average of the
conjugates of the projection onto the given line.  The unitary operators fixing that line give
the family of genuine representations with the given conjugations, strongly continuous in the
group element and the parameter.

## Main results

* `KTheory.continuousOn_spectralIdempotent`: continuity of the idempotent near an element.
* `KTheory.Frame.exists_invariant_line`: the invariant lines.
* `KTheory.Frame.exists_continuousOn_lift`: the lifts.
-/

open Filter InnerProductSpace MeasureTheory Set
open scoped Topology

noncomputable section

namespace KTheory

/-- The idempotent near an element depends continuously on it. -/
theorem continuousOn_spectralIdempotent {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] :
    ContinuousOn (spectralIdempotent : R → R) {q | 4 * ‖q * q - q‖ ≤ 1 / 2} := by
  have hterm : ∀ k, ContinuousOn (fun q : R => correctionTerm q k)
      {q | 4 * ‖q * q - q‖ ≤ 1 / 2} := fun k =>
    ((((continuous_id.mul continuous_id).sub continuous_id).pow k).const_smul _).continuousOn
  refine continuousOn_const.add ((continuousOn_id.sub continuousOn_const).mul
    (continuousOn_tsum hterm
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_right
        (‖(1 : R)‖ + 1)) fun k q hq => ?_))
  rw [norm_correctionTerm]
  rcases k.eq_zero_or_pos with rfl | hk
  · simp
  · refine le_trans (le_trans ?_ (pow_le_pow_left₀ (by positivity) hq k))
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (norm_nonneg _)))
    rw [mul_pow]
    exact mul_le_mul (mod_cast Nat.centralBinom_le_four_pow k) (norm_pow_le' _ hk)
      (norm_nonneg _) (by positivity)

namespace Frame

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A frame is a continuous endomorphism of the algebra of operators. -/
theorem exists_algHom (ψ : Frame H) :
    ∃ f : (H →L[ℂ] H) →ₐ[ℂ] (H →L[ℂ] H), Continuous f ∧ ∀ T, f T = ψ.1 T := by
  obtain ⟨u, hu⟩ := ψ.2
  refine ⟨(Unitary.conjStarAlgAut ℂ (H →L[ℂ] H) (star u)).toAlgEquiv.toAlgHom, ?_, fun T => ?_⟩
  · exact ((continuous_const.mul continuous_id).mul continuous_const)
  · simp [hu]

/-- The scalar operator that turns a unitary operator into one fixing a given eigenvector. -/
theorem exists_act_eq_fix (ψ : Frame H) {w : H} (hw : ‖w‖ = 1)
    (hψ : ψ.1 (rankOne ℂ w w) = rankOne ℂ w w) :
    ∃ u : unitary (H →L[ℂ] H), one.act u = ψ ∧ (u : H →L[ℂ] H) w = w := by
  obtain ⟨u, rfl⟩ := one.exists_act_eq ψ
  rw [act_apply, one_apply] at hψ
  set c := inner ℂ w ((u : H →L[ℂ] H) w)
  have huw : (u : H →L[ℂ] H) w = c • w := by
    have h := congrArg (fun T : H →L[ℂ] H => T w) hψ
    simp only [star_mul_rankOne_mul_apply, rankOne_apply, inner_self_eq_one_of_norm_eq_one hw,
      one_smul] at h
    calc (u : H →L[ℂ] H) w = (u : H →L[ℂ] H) (c • star (u : H →L[ℂ] H) w) := by rw [h]
      _ = c • w := by rw [map_smul, apply_star_apply]
  have hc : ‖c‖ = 1 := by
    have h := congrArg norm huw
    rwa [Unitary.norm_map, norm_smul, hw, mul_one, eq_comm] at h
  have hcc : starRingEnd ℂ c * c = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hc]
    simp
  let s : unitary (H →L[ℂ] H) := ⟨starRingEnd ℂ c • 1, Unitary.mem_iff.2
    ⟨by rw [star_smul, star_one, smul_mul_smul_comm, one_mul, Complex.star_def,
      Complex.conj_conj, mul_comm, hcc, one_smul],
    by rw [star_smul, star_one, smul_mul_smul_comm, one_mul, Complex.star_def,
      Complex.conj_conj, hcc, one_smul]⟩⟩
  refine ⟨s * u, ?_, ?_⟩
  · rw [← act_mul, (one.act_eq_self_iff s).2 ⟨_, rfl⟩]
  · rw [Submonoid.coe_mul, mul_apply_eq_comp, huw]
    simp [s, smul_smul, mul_comm c, hcc]

/-- Two unitary operators with one conjugation that fix a vector other than zero are equal. -/
theorem eq_of_act_eq_of_fix (ψ : Frame H) {u u' : unitary (H →L[ℂ] H)}
    (h : ψ.act u = ψ.act u') {w : H} (hw : w ≠ 0) (hu : (u : H →L[ℂ] H) w = w)
    (hu' : (u' : H →L[ℂ] H) w = w) : u = u' := by
  have hs : ψ.act (u * u'⁻¹) = ψ := by rw [← act_mul, h, act_mul, mul_inv_cancel, act_one]
  obtain ⟨z, hz⟩ := (ψ.act_eq_self_iff _).1 hs
  have hfix : ((u * u'⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) w = w := by
    rw [Submonoid.coe_mul, mul_apply_eq_comp, ← Unitary.star_eq_inv, Unitary.coe_star]
    nth_rw 1 [← hu']
    rw [star_apply_apply, hu]
  rw [hz] at hfix
  have hz1 : z = 1 := smul_left_injective ℂ hw (hfix.trans (one_smul ℂ w).symm)
  rw [hz1, one_smul] at hz
  exact mul_inv_eq_one.1 (Subtype.ext hz)

variable {K Y : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [TopologicalSpace Y]

/-- **Invariant lines near an invariant line.** -/
theorem exists_invariant_line {Ψ : K → Y → Frame H}
    (hΨ : Continuous fun q : K × Y => Ψ q.1 q.2)
    (hmul : ∀ k k' y T, (Ψ (k * k') y).1 T = (Ψ k' y).1 ((Ψ k y).1 T)) {y₀ : Y} {v : H}
    (hv : ‖v‖ = 1) (hfix : ∀ k, (Ψ k y₀).1 (rankOne ℂ v v) = rankOne ℂ v v) :
    ∃ N ∈ 𝓝 y₀, ∃ w : Y → H, ContinuousOn w N ∧ w y₀ = v ∧ ∀ y ∈ N, ‖w y‖ = 1 ∧
      ∀ k, (Ψ k y).1 (rankOne ℂ (w y) (w y)) = rankOne ℂ (w y) (w y) := by
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  set P : H →L[ℂ] H := rankOne ℂ v v with hP
  set μ := AlgAction.probHaar K
  let f : K → Y → (H →L[ℂ] H) := fun k y => (Ψ k⁻¹ y).1 P
  have hf : Continuous fun q : K × Y => f q.1 q.2 :=
    (continuous_apply (isCompactOperator_rankOne_apply v v)).comp
      (hΨ.comp ((continuous_fst.inv).prodMk continuous_snd))
  have hint : ∀ y, Integrable (fun k => f k y) μ := fun y =>
    (hf.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let A : Y → (H →L[ℂ] H) := fun y => ∫ k, f k y ∂μ
  have hA : Continuous A := by
    refine continuous_iff_continuousAt.2 fun y => Metric.tendsto_nhds.2 fun ε hε => ?_
    have hev : ∀ᶠ y' in 𝓝 y, ∀ k ∈ (univ : Set K), ‖f k y' - f k y‖ < ε / 2 := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun k _ => ?_
      have hc : Continuous fun q : Y × K => ‖f q.2 q.1 - f q.2 y‖ :=
        ((hf.comp (continuous_snd.prodMk continuous_fst)).sub
          (hf.comp (continuous_snd.prodMk continuous_const))).norm
      exact (hc.tendsto (y, k)).eventually_lt_const (by simpa using half_pos hε)
    filter_upwards [hev] with y' hy'
    rw [dist_eq_norm, ← integral_sub (hint y') (hint y)]
    refine lt_of_le_of_lt ?_ (half_lt_self hε)
    simpa using norm_integral_le_of_norm_le_const (μ := μ)
      (Eventually.of_forall fun k => (hy' k (mem_univ k)).le)
  have hA₀ : A y₀ = P := by simp [A, f, hfix]
  have hinv : ∀ y k, (Ψ k y).1 (A y) = A y := fun y k => by
    obtain ⟨g, hgc, hg⟩ := (Ψ k y).exists_algHom
    have h := ((⟨g.toLinearMap, hgc⟩ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)).integral_comp_comm
      (hint y)).symm
    change g (∫ j, f j y ∂μ) = ∫ j, g (f j y) ∂μ at h
    rw [hg] at h
    refine h.trans (Eq.trans ?_ (integral_mul_left_eq_self (fun j => f j y) k⁻¹))
    refine integral_congr_ae (Eventually.of_forall fun j => ?_)
    beta_reduce
    rw [hg]
    show _ = (Ψ (k⁻¹ * j)⁻¹ y).1 P
    rw [mul_inv_rev, inv_inv, hmul]
  let N₁ : Set Y := {y | 4 * ‖A y * A y - A y‖ ≤ 1 / 2}
  have hPP : IsIdempotentElem P := isIdempotentElem_rankOne_self hv
  have hN₁ : N₁ ∈ 𝓝 y₀ := by
    have hc : Continuous fun y => 4 * ‖A y * A y - A y‖ :=
      continuous_const.mul ((hA.mul hA).sub hA).norm
    refine (hc.tendsto y₀).eventually_le_const ?_
    rw [hA₀, hPP.eq, sub_self, norm_zero, mul_zero]
    norm_num
  let Q : Y → (H →L[ℂ] H) := fun y => spectralIdempotent (A y)
  have hQ : ContinuousOn Q N₁ :=
    continuousOn_spectralIdempotent.comp hA.continuousOn fun y hy => hy
  have hQ₀ : Q y₀ = P := by
    rw [show Q y₀ = spectralIdempotent (A y₀) from rfl, hA₀,
      spectralIdempotent_of_isIdempotentElem hPP]
  let N : Set Y := N₁ ∩ {y | ‖Q y - P‖ < 1}
  have hN : N ∈ 𝓝 y₀ := inter_mem hN₁
    (((hQ.continuousAt hN₁).sub continuousAt_const).norm.eventually_lt continuousAt_const
      (by simp [hQ₀, hP]))
  have hPv : P v = v := by
    rw [hP, rankOne_apply, inner_self_eq_one_of_norm_eq_one hv, one_smul]
  let x : Y → H := fun y => Q y v
  have hnear : ∀ y ∈ N, ‖x y - v‖ < 1 := fun y hy => by
    have h : x y - v = (Q y - P) v := by rw [sub_apply, hPv]
    rw [h]
    exact lt_of_le_of_lt (((Q y - P).le_opNorm v).trans_eq (by rw [hv, mul_one])) hy.2
  have hx0 : ∀ y ∈ N, x y ≠ 0 := fun y hy h => by simpa [h, hv] using hnear y hy
  refine ⟨N, hN, fun y => ((‖x y‖⁻¹ : ℝ) : ℂ) • x y, ?_, ?_, fun y hy => ⟨?_, fun k => ?_⟩⟩
  · have hxc : ContinuousOn x N :=
      ((ContinuousLinearMap.apply ℂ H v).continuous.comp_continuousOn (hQ.mono inter_subset_left))
    exact (Complex.continuous_ofReal.comp_continuousOn (hxc.norm.inv₀ fun y hy =>
      norm_ne_zero_iff.2 (hx0 y hy))).smul hxc
  · simp [x, hQ₀, hPv, hv]
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hx0 y hy))]
  change (Ψ k y).1 (rankOne ℂ (((‖x y‖⁻¹ : ℝ) : ℂ) • x y) (((‖x y‖⁻¹ : ℝ) : ℂ) • x y)) = _
  set w : H := ((‖x y‖⁻¹ : ℝ) : ℂ) • x y with hw
  have halm : IsAlmostIdempotent (A y) := isAlmostIdempotent_of_norm_pow_lt one_ne_zero (by
    simpa using lt_of_le_of_lt hy.1 (by norm_num))
  have hQQ : ∀ z, Q y (Q y z) = Q y z := fun z =>
    congrArg (fun T : H →L[ℂ] H => T z) halm.isIdempotentElem.eq
  have hline : ∀ z, Q y z = z → inner ℂ v z = 0 → z = 0 := fun z hz hvz => by
    by_contra h
    have h' : z = (Q y - P) z := by simp [hz, hP, hvz]
    have h1 := (congrArg norm h').le.trans ((Q y - P).le_opNorm z)
    exact absurd h1 (not_le.2 (mul_lt_of_lt_one_left (norm_pos_iff.2 h) hy.2))
  obtain ⟨g, hgc, hg⟩ := (Ψ k y).exists_algHom
  have hQk : (Ψ k y).1 (Q y) = Q y := by
    rw [← hg]
    exact map_spectralIdempotent_eq_self halm g hgc ((hg _).trans (hinv y k))
  obtain ⟨u, hu⟩ := (Ψ k y).2
  rw [hu] at hQk
  have hcomm : ∀ z, Q y ((u : H →L[ℂ] H) z) = (u : H →L[ℂ] H) (Q y z) := fun z => by
    conv_rhs => rw [← hQk, mul_apply_eq_comp, mul_apply_eq_comp, apply_star_apply]
  have hQw : Q y w = w := by rw [hw, map_smul, hQQ]
  have hvw : inner ℂ v w ≠ 0 := fun h => by
    have h0 := hline w hQw h
    rw [hw, smul_eq_zero] at h0
    rcases h0 with h0 | h0
    · simp [hx0 y hy] at h0
    · exact hx0 y hy h0
  set c : ℂ := inner ℂ v ((u : H →L[ℂ] H) w) / inner ℂ v w
  have huw : (u : H →L[ℂ] H) w = c • w := by
    refine sub_eq_zero.1 (hline _ ?_ ?_)
    · rw [_root_.map_sub, hcomm, hQw, map_smul (Q y) c w, hQw]
    · rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hvw, sub_self]
  ext z
  rw [hu, star_mul_rankOne_mul_apply, rankOne_apply]
  have hs : inner ℂ w ((u : H →L[ℂ] H) z) = inner ℂ (star (u : H →L[ℂ] H) w) z := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  have hc0 : c ≠ 0 := fun h => by
    have := congrArg norm huw
    rw [Unitary.norm_map, h, zero_smul, norm_zero] at this
    exact hvw (by rw [norm_eq_zero.1 this, inner_zero_right])
  have hsw : star (u : H →L[ℂ] H) w = c⁻¹ • w := by
    conv_rhs => rw [← star_apply_apply u w, huw, map_smul, smul_smul, inv_mul_cancel₀ hc0,
      one_smul]
  have hnorm : ‖c‖ = 1 := by
    have h := congrArg norm huw
    rw [Unitary.norm_map, norm_smul c] at h
    have hw0 : w ≠ 0 := fun h0 => hvw (by rw [h0, inner_zero_right])
    exact mul_right_cancel₀ (norm_ne_zero_iff.2 hw0) (h.symm.trans (one_mul _).symm)
  rw [hs, hsw, inner_smul_left, smul_smul]
  congr 1
  rw [mul_right_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_inv,
    hnorm]
  simp [hw]

/-- **Lifts of a family of conjugations to representations near an invariant line.** -/
theorem exists_continuousOn_lift {Ψ : K → Y → Frame H}
    (hΨ : Continuous fun q : K × Y => Ψ q.1 q.2)
    (hmul : ∀ k k' y T, (Ψ (k * k') y).1 T = (Ψ k' y).1 ((Ψ k y).1 T)) {y₀ : Y} {v : H}
    (hv : ‖v‖ = 1) (hfix : ∀ k, (Ψ k y₀).1 (rankOne ℂ v v) = rankOne ℂ v v) :
    ∃ N ∈ 𝓝 y₀, ∃ U : K → Y → unitary (H →L[ℂ] H),
      (∀ x, ContinuousOn (fun q : K × Y => (U q.1 q.2 : H →L[ℂ] H) x) (univ ×ˢ N)) ∧
      (∀ y ∈ N, ∀ k, one.act (U k y) = Ψ k y) ∧
      (∀ y ∈ N, ∀ k k', U (k * k') y = U k y * U k' y) ∧
      ∀ k, (U k y₀ : H →L[ℂ] H) v = v := by
  obtain ⟨N, hN, w, hwc, hw₀, hw⟩ := exists_invariant_line hΨ hmul hv hfix
  have hex : ∀ k y, ∃ u : unitary (H →L[ℂ] H),
      y ∈ N → one.act u = Ψ k y ∧ (u : H →L[ℂ] H) (w y) = w y := fun k y => by
    by_cases hy : y ∈ N
    · obtain ⟨u, hu⟩ := (Ψ k y).exists_act_eq_fix (hw y hy).1 ((hw y hy).2 k)
      exact ⟨u, fun _ => hu⟩
    · exact ⟨1, fun h => absurd h hy⟩
  choose U hU using hex
  have hne : ∀ y ∈ N, w y ≠ 0 := fun y hy h => by simpa [h] using (hw y hy).1
  have hact : ∀ (u : unitary (H →L[ℂ] H)) T,
      (one.act u).1 T = star (u : H →L[ℂ] H) * T * (u : H →L[ℂ] H) := fun u T => rfl
  have hUmul : ∀ y ∈ N, ∀ k k', U (k * k') y = U k y * U k' y := fun y hy k k' => by
    refine one.eq_of_act_eq_of_fix ?_ (hne y hy) (hU _ y hy).2 ?_
    · refine Subtype.ext (funext fun T => ?_)
      rw [(hU _ y hy).1, hmul, ← (hU k y hy).1, ← (hU k' y hy).1, hact, hact, hact,
        Submonoid.coe_mul, star_mul]
      simp only [mul_assoc]
    · rw [Submonoid.coe_mul, mul_apply_eq_comp, (hU k' y hy).2, (hU k y hy).2]
  refine ⟨N, hN, U, fun x => ?_, fun y hy k => (hU k y hy).1, hUmul,
    fun k => hw₀ ▸ (hU k y₀ (mem_of_mem_nhds hN)).2⟩
  have hU1 : ∀ y ∈ N, U 1 y = 1 := fun y hy => by
    have h := hUmul y hy 1 1
    rw [mul_one] at h
    exact left_eq_mul.1 h
  have hval : ∀ q : K × Y, q.2 ∈ N → (U q.1 q.2 : H →L[ℂ] H) x =
      (Ψ q.1⁻¹ q.2).1 (rankOne ℂ x (w q.2)) (w q.2) := fun q hq => by
    have hinv : U q.1⁻¹ q.2 = (U q.1 q.2)⁻¹ := eq_inv_of_mul_eq_one_left (by
      rw [← hUmul _ hq, inv_mul_cancel, hU1 _ hq])
    rw [← (hU q.1⁻¹ q.2 hq).1, hact, star_mul_rankOne_mul_apply, (hU q.1⁻¹ q.2 hq).2,
      inner_self_eq_one_of_norm_eq_one (hw _ hq).1, one_smul, hinv, ← Unitary.star_eq_inv,
      Unitary.coe_star, star_star]
  refine ContinuousOn.congr ?_ fun q hq => hval q hq.2
  rw [continuousOn_iff_continuous_domRestrict]
  have hwr : Continuous fun q : (univ ×ˢ N : Set (K × Y)) => w q.1.2 :=
    hwc.comp_continuous (continuous_snd.comp continuous_subtype_val) fun q => q.2.2
  refine ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := H) (F := H)).continuous).comp
    ((continuous_apply_comp ?_ ?_ fun q => ?_).prodMk hwr)
  · exact hΨ.comp ((continuous_fst.comp continuous_subtype_val).inv.prodMk
      (continuous_snd.comp continuous_subtype_val))
  · exact ((rankOne ℂ (E := H) (F := H) x).continuous).comp hwr
  · exact isCompactOperator_rankOne_apply x _

end Frame

end KTheory

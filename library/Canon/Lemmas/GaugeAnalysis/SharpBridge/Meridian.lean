/-
Parallel frames that agree all around a singular point contradict the action of its stabiliser.
-/
import Canon.Lemmas.GaugeAnalysis.SharpBridge.Frames

/-!
# A meridian with trivial holonomy

Around a point of the singular set that has a neighbourhood in space whose regular part is covered
by boxes with parallel frames that agree on the overlaps, a flat bifold connection would have
trivial holonomy on a small meridian.  In an orbifold chart at the point the frames then change by
little under the sign change that fixes the axis, so this sign change acts trivially on the fibre
over the axis, against the definition of a bifold bundle.

## Main results

* `GaugeAnalysis.SharpBridge.false_of_matched`: there is no such connection.
-/

open scoped ContDiff Topology Manifold
open Set Filter Metric InstantonWeb InstantonWeb.FlatModel InstantonWeb.SphereModel
open GaugeAnalysis.WebAtlas FarTopology.Excision

noncomputable section

namespace GaugeAnalysis.SharpBridge

attribute [local instance] fact_four

/-- A unitary endomorphism has norm at most one. -/
theorem norm_le_one {T : End3} (h : T ∈ unitary End3) : ‖T‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [(ContinuousLinearMap.norm_map_iff_adjoint_comp_self T).2 (Unitary.mem_iff.1 h).1 v,
      one_mul]

variable {S : Set ThreeSphere} {A : BifoldAtlas 3 (𝓡 3) ThreeSphere S} {P : BifoldBundle A}
  {J : Type} {e : J → A.Index} {lo hi : J → Fin 3 → ℝ}

/-- A point of space seen by a chart. -/
abbrev spaceOf (A : BifoldAtlas 3 (𝓡 3) ThreeSphere S) (i : A.Index) (z : E3) : E3 :=
  coords (standardSigns true) (A.chart i z)

/-- A point of space is read back from the sphere. -/
theorem coords_toSphere (p : E3) : coords (standardSigns true) (toSphere p : Four) = p := by
  rw [← signedPoint_true, coords_signedPoint]

/-- The frames of boxes carried into another chart. -/
def pulledFrame (P : BifoldBundle A) (e : J → A.Index) (lo hi : J → Fin 3 → ℝ)
    (σ : J → E3 → End3) (i : A.Index) (j : J) (z : E3) : End3 :=
  P.transition (e j) i (boxInv (lo j) (hi j) (spaceOf A i z)) z *
    σ j (boxInv (lo j) (hi j) (spaceOf A i z))

variable {σ : J → E3 → End3} {B : FrameOneForm A} {i : A.Index}

/-- The terms of the derivative of a parallel frame carried into a chart cancel. -/
theorem cancel_pulled {R : Type*} [Ring R] (g m b t : R) :
    g * -(m * t) + (-b * g - g * -m) * t = -(b * (g * t)) := by
  noncomm_ring

/-- In a chart the frame of a box is parallel. -/
theorem pderiv_pulledFrame (h : IsBoxCharts e lo hi) (hB : P.IsConnection B)
    (hdiff : ∀ j, Differentiable ℝ (σ j))
    (hpar : ∀ j x μ, pderiv μ (σ j) x = -(B (e j) x μ * σ j x)) {z : E3}
    (hz : A.IsRegularPoint i z) {j : J} (hzN : (A.chart i z : Four) ∈ half (standardSigns true))
    (hj : spaceOf A i z ∈ box (lo j) (hi j)) :
    DifferentiableAt ℝ (pulledFrame P e lo hi σ i j) z ∧
      ∀ μ, pderiv μ (pulledFrame P e lo hi σ i j) z =
        -(B i z μ * pulledFrame P e lo hi σ i j z) := by
  set x₀ := boxInv (lo j) (hi j) (spaceOf A i z)
  have hze : A.chart i z = A.chart (e j) x₀ := by
    rw [h.chart_inv hj]
    show _ = toSphere (coords _ _)
    rw [← signedPoint_true, signedPoint_coords _ hzN]
  obtain ⟨U, ψ, hU, hzU, hUi, hψz, hm, hψ, hc⟩ :=
    A.exists_lift i (e j) z hz.1 x₀ (h.isRegularPoint j x₀).1 hze
  have hl : A.IsLift i (e j) U ψ := ⟨hU, hUi, hm, hψ, hc⟩
  obtain ⟨g, hgd, hge⟩ := P.exists_extension i (e j) U ψ hl
  have hev : ∀ᶠ q in 𝓝 z, q ∈ U ∧ IsFree (A.axes i) q :=
    (hU.eventually_mem hzU).and ((isOpen_setOf_isFree _).eventually_mem hz.2)
  have hinv : ∀ q ∈ U, boxInv (lo j) (hi j) (spaceOf A i q) = ψ q := fun q hq => by
    rw [spaceOf, ← hc q hq, h.chart_eq, coords_toSphere, boxInv_boxMap (h.lt j)]
  have hgeq : (fun q => P.transition i (e j) q (ψ q)) =ᶠ[𝓝 z] g := by
    filter_upwards [hev] with q hq
    exact (hge q hq.1 hq.2).symm
  have hrev : ∀ q ∈ U, IsFree (A.axes i) q →
      P.transition (e j) i (ψ q) q = star (g q) := fun q hq hqf => by
    have hqr : A.IsRegularPoint i q := ⟨hUi hq, hqf⟩
    have hrot := P.isRotation i (e j) q (ψ q) hqr (h.isRegularPoint j _) (hc q hq).symm
    rw [hge q hq hqf]
    calc P.transition (e j) i (ψ q) q = P.transition (e j) i (ψ q) q *
          (P.transition i (e j) q (ψ q) * star (P.transition i (e j) q (ψ q))) := by
            rw [(Unitary.mem_iff.1 (mem_unitary_of_isRotation hrot)).2, mul_one]
      _ = star (P.transition i (e j) q (ψ q)) := by
            rw [← mul_assoc, P.transition_comp i (e j) i q (ψ q) q hqr (h.isRegularPoint j _) hqr
              (hc q hq).symm (hc q hq), P.transition_self i q hqr, one_mul]
  have hF : pulledFrame P e lo hi σ i j =ᶠ[𝓝 z] fun q => star (g q) * σ j (ψ q) := by
    filter_upwards [hev] with q hq
    rw [pulledFrame, hinv q hq.1, hrev q hq.1 hq.2]
  have hψd : DifferentiableAt ℝ ψ z :=
    (hψ.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
  have hgdz : DifferentiableAt ℝ g z :=
    (hgd.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
  have hσc := (hdiff j (ψ z)).hasFDerivAt.comp z hψd.hasFDerivAt
  have hD := (hgdz.hasFDerivAt.star).mul' hσc
  refine ⟨hF.differentiableAt_iff.2 hD.differentiableAt, fun μ => ?_⟩
  have hlaw := hB.2.2.2 i (e j) U ψ hl z hzU hz.2 μ
  rw [← hge z hzU hz.2, show pderiv μ (fun t => P.transition i (e j) t (ψ t)) z = pderiv μ g z by
    rw [pderiv, pderiv, hgeq.fderiv_eq]] at hlaw
  set M := ∑ ν, jacobian ψ z ν μ • B (e j) (ψ z) ν with hM
  have hσμ : fderiv ℝ (σ j ∘ ψ) z (EuclideanSpace.single μ 1) = -(M * σ j (ψ z)) := by
    rw [hσc.fderiv, ContinuousLinearMap.comp_apply]
    have hv : fderiv ℝ ψ z (EuclideanSpace.single μ 1) =
        ∑ ν, jacobian ψ z ν μ • EuclideanSpace.single ν (1 : ℝ) := coord_ext fun k => by
      simp [jacobian, Pi.single_apply]
    simp only [hM, hv, map_sum, map_smul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [show fderiv ℝ (σ j) (ψ z) (EuclideanSpace.single ν 1) = pderiv ν (σ j) (ψ z) from rfl,
      hpar]
    simp only [smul_neg, neg_inj]
    exact ContinuousLinearMap.ext fun _ => rfl
  have hgμ : pderiv μ g z = g z * B i z μ - M * g z := by
    rw [hlaw]
    abel
  have hMs : star M = -M := by
    have h1 := map_sum (starL' ℝ : End3 ≃L[ℝ] End3)
      (fun ν => jacobian ψ z ν μ • B (e j) (ψ z) ν) Finset.univ
    simp only [map_smul, starL'_apply, hB.2.2.1, smul_neg, Finset.sum_neg_distrib] at h1
    exact h1
  rw [hF.self_of_nhds, pderiv, hF.fderiv_eq, show (fun q => star (g q) * σ j (ψ q)) =
    (fun q => star (g q)) * (σ j ∘ ψ) from rfl, hD.fderiv]
  rw [hσc.fderiv] at hσμ
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, starL'_apply, smul_eq_mul, Function.comp_apply] at hσμ ⊢
  rw [hσμ, show fderiv ℝ g z (EuclideanSpace.single μ 1) = pderiv μ g z from rfl, hgμ, star_sub,
    star_mul, star_mul, hMs, hB.2.2.1]
  simp only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  exact cancel_pulled (star (g z)) M (B i z μ) (σ j (ψ z))

/-- **Parallel frames that agree around a singular point do not exist.** -/
theorem false_of_matched (h : IsBoxCharts e lo hi) (hB : P.IsConnection B)
    (hdiff : ∀ j, Differentiable ℝ (σ j)) (hunit : ∀ j x, σ j x ∈ unitary End3)
    (hpar : ∀ j x μ, pderiv μ (σ j) x = -(B (e j) x μ * σ j x))
    (hmatch : ∀ j k, ∀ p ∈ box (lo j) (hi j) ∩ box (lo k) (hi k),
      P.transition (e j) (e k) (boxInv (lo j) (hi j) p) (boxInv (lo k) (hi k) p) *
        σ j (boxInv (lo j) (hi j) p) = σ k (boxInv (lo k) (hi k) p))
    {N : Set E3} (hN : IsOpen N) {p₀ : E3} (hp₀ : p₀ ∈ N) (hS : toSphere p₀ ∈ S)
    (hcover : ∀ p ∈ N, toSphere p ∉ S → ∃ j, p ∈ box (lo j) (hi j)) : False := by
  classical
  set ε := standardSigns true
  obtain ⟨i, y, hy, hyp⟩ := A.exists_chart (toSphere p₀)
  have hnf : ¬ IsFree (A.axes i) y := (A.chart_mem_iff i y hy).1 (hyp ▸ hS)
  simp only [isFree_iff, not_forall, exists_prop] at hnf
  obtain ⟨a, ha, b, hb, hya, hyb, hab⟩ := hnf
  obtain ⟨k, hka, hkb, huniq⟩ : ∃ k, k ≠ a ∧ k ≠ b ∧ ∀ l, l ≠ a → l ≠ b → l = k := by
    clear ha hb hya hyb
    revert hab; revert a b; decide
  set s : Fin 3 → ℤˣ := Pi.mulSingle a (-1) * Pi.mulSingle b (-1)
  have hs : s ∈ signGroup (A.axes i) := by
    refine ⟨fun l hl => ?_, by simp [s, Finset.prod_mul_distrib]⟩
    have hla : l ≠ a := fun c => hl (c ▸ ha)
    have hlb : l ≠ b := fun c => hl (c ▸ hb)
    simp [s, hla, hlb]
  have hsa : s a = -1 := by simp [s, hab]
  have hsb : s b = -1 := by simp [s, Ne.symm hab]
  have hsk : s k = 1 := by simp [s, hka, hkb]
  -- the region of the chart over the neighbourhood
  set W := A.domain i ∩ A.chart i ⁻¹' (Subtype.val ⁻¹' (half ε ∩ coords ε ⁻¹' N))
  have hW : IsOpen W := (A.continuousOn_chart i).isOpen_inter_preimage (A.isOpen_domain i)
    (((contDiffOn_coords ε).continuousOn.isOpen_inter_preimage (isOpen_half ε) hN).preimage
      continuous_subtype_val)
  have hyW : y ∈ W := ⟨hy, by
    rw [mem_preimage, hyp]
    exact ⟨signedPoint_true ▸ signedPoint_mem_half ε p₀, by
      rw [mem_preimage, coords_toSphere]; exact hp₀⟩⟩
  -- a point with stabiliser of order two
  obtain ⟨y', hy'W, hy'a, hy'b, hy'k⟩ : ∃ y', y' ∈ W ∧ y' a = 0 ∧ y' b = 0 ∧ y' k ≠ 0 := by
    by_cases hk : y k = 0
    · obtain ⟨η, hη, hsub⟩ := Metric.isOpen_iff.1 hW y hyW
      refine ⟨y + (η / 2) • EuclideanSpace.single k 1, hsub ?_, ?_, ?_, ?_⟩
      · rw [mem_ball, dist_self_add_left, norm_smul, PiLp.norm_single, norm_one, mul_one,
          Real.norm_of_nonneg (by positivity)]
        linarith
      · simp [hya, Ne.symm hka]
      · simp [hyb, Ne.symm hkb]
      · simp [hk]; linarith
    · exact ⟨y, hyW, hya, hyb, hk⟩
  obtain ⟨ρ₀, hρ₀, hsub⟩ := Metric.isOpen_iff.1
    (hW.inter (isOpen_ne_fun (PiLp.continuous_apply 2 _ k) continuous_const)) y' ⟨hy'W, hy'k⟩
  set ρ := ρ₀ / 2
  have hρ : 0 < ρ := half_pos hρ₀
  have hcl : closedBall y' ρ ⊆ W ∩ {z | z k ≠ 0} :=
    (closedBall_subset_ball (half_lt_self hρ₀)).trans hsub
  set D := ball y' ρ
  have hDW : D ⊆ W := fun z hz => (hcl (ball_subset_closedBall hz)).1
  have hDdom : D ⊆ A.domain i := fun z hz => (hDW hz).1
  set V := {z | z ∈ D ∧ (z a ≠ 0 ∨ z b ≠ 0)}
  have hVo : IsOpen V := isOpen_ball.inter
    ((isOpen_ne_fun (PiLp.continuous_apply 2 _ a) continuous_const).union
      (isOpen_ne_fun (PiLp.continuous_apply 2 _ b) continuous_const))
  have hfree : ∀ z ∈ V, A.IsRegularPoint i z := by
    rintro z ⟨hz, hne⟩
    refine ⟨hDdom hz, isFree_iff.2 fun l _ m _ hl hm => ?_⟩
    by_contra hlm
    have hk0 := (hcl (ball_subset_closedBall hz)).2
    have hcase : ∀ n, z n = 0 → n = a ∨ n = b := fun n hn => by
      by_contra hc
      push Not at hc
      exact hk0 (huniq n hc.1 hc.2 ▸ hn)
    rcases hcase l hl with rfl | rfl <;> rcases hcase m hm with rfl | rfl
    · exact hlm rfl
    · exact hne.elim (· hl) (· hm)
    · exact hne.elim (· hm) (· hl)
    · exact hlm rfl
  have hbox : ∀ z ∈ V, (A.chart i z : Four) ∈ half ε ∧
      ∃ j, spaceOf A i z ∈ box (lo j) (hi j) := by
    intro z hz
    obtain ⟨hh, hzN⟩ := (hDW hz.1).2
    refine ⟨hh, hcover _ hzN ?_⟩
    rw [← signedPoint_true, spaceOf, signedPoint_coords _ hh]
    exact fun hc => (A.chart_mem_iff i z (hfree z hz).1).1 hc (hfree z hz).2
  let Φ : E3 → End3 := fun z => if hj : ∃ j, spaceOf A i z ∈ box (lo j) (hi j) then
    pulledFrame P e lo hi σ i hj.choose z else 0
  have hΦ : ∀ z ∈ V, ∀ j, spaceOf A i z ∈ box (lo j) (hi j) →
      Φ z = pulledFrame P e lo hi σ i j z := by
    intro z hz j hj
    simp only [Φ, dif_pos (⟨j, hj⟩ : ∃ j, spaceOf A i z ∈ box (lo j) (hi j))]
    generalize_proofs hex
    have hl := hex.choose_spec
    have hz' : A.chart i z = toSphere (spaceOf A i z) := by
      rw [← signedPoint_true, spaceOf, signedPoint_coords _ (hbox z hz).1]
    rw [pulledFrame, pulledFrame, ← hmatch j hex.choose _ ⟨hj, hl⟩, ← mul_assoc,
      P.transition_comp _ _ _ _ _ _ (h.isRegularPoint _ _) (h.isRegularPoint _ _) (hfree z hz)
        ((h.chart_inv hj).trans (h.chart_inv hl).symm) ((h.chart_inv hl).trans hz'.symm)]
  have hΦd : ∀ z ∈ V, DifferentiableAt ℝ Φ z ∧ ∀ μ, pderiv μ Φ z = -(B i z μ * Φ z) := by
    intro z hz
    obtain ⟨hh, j, hj⟩ := hbox z hz
    obtain ⟨hd, hp⟩ := pderiv_pulledFrame h hB hdiff hpar (hfree z hz) hh hj
    have hev : Φ =ᶠ[𝓝 z] pulledFrame P e lo hi σ i j := by
      have hc : ContinuousAt (fun q => spaceOf A i q) z :=
        (isDiffeoAt_coords A ε (hfree z hz).1 (hfree z hz).2 hh).smooth.contDiffAt.continuousAt
      filter_upwards [hVo.mem_nhds hz, hc.preimage_mem_nhds ((isOpen_box _ _).mem_nhds hj)]
        with q hq hqj
      exact hΦ q hq j hqj
    refine ⟨hev.differentiableAt_iff.2 hd, fun μ => ?_⟩
    rw [pderiv, hev.fderiv_eq, hev.self_of_nhds]
    exact hp μ
  have hΦu : ∀ z ∈ V, Φ z ∈ unitary End3 := by
    intro z hz
    obtain ⟨hh, j, hj⟩ := hbox z hz
    rw [hΦ z hz j hj]
    refine mul_mem (mem_unitary_of_isRotation (P.isRotation _ _ _ _ (h.isRegularPoint _ _)
      (hfree z hz) ((h.chart_inv hj).trans ?_))) (hunit _ _)
    rw [← signedPoint_true, spaceOf, signedPoint_coords _ hh]
  -- bounds
  obtain ⟨C, hC⟩ : ∃ C, ∀ z ∈ closedBall y' ρ, ∀ μ, ‖B i z μ‖ ≤ C := by
    choose C hC using fun μ => (isCompact_closedBall y' ρ).exists_bound_of_continuousOn
      ((hB.1 i μ).continuousOn.mono fun z hz => (hcl hz).1.1)
    exact ⟨Finset.univ.sup' Finset.univ_nonempty C, fun z hz μ =>
      (hC μ z hz).trans (Finset.le_sup' C (Finset.mem_univ μ))⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC y' (mem_closedBall_self hρ.le) 0)
  have hbd : ∀ z ∈ V, ‖fderiv ℝ Φ z‖ ≤ 3 * C := by
    intro z hz
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hv : v = ∑ μ, v μ • EuclideanSpace.single μ (1 : ℝ) := coord_ext fun l => by
      simp [Pi.single_apply]
    calc ‖fderiv ℝ Φ z v‖ = ‖∑ μ, v μ • pderiv μ Φ z‖ := by
          conv_lhs => rw [hv]
          simp [map_sum, map_smul, pderiv]
      _ ≤ ∑ _μ : Fin 3, ‖v‖ * C := norm_sum_le_of_le _ fun μ _ => by
          rw [(hΦd z hz).2 μ]
          refine (ContinuousLinearMap.opNorm_smul_le (v μ) _).trans ?_
          refine mul_le_mul (PiLp.norm_apply_le v μ) ?_ (norm_nonneg _) (norm_nonneg _)
          rw [norm_neg]
          exact (norm_mul_le _ _).trans ((mul_le_mul (hC z (ball_subset_closedBall hz.1) μ)
            (norm_le_one (hΦu z hz)) (norm_nonneg _) hC0).trans_eq (mul_one C))
      _ = 3 * C * ‖v‖ := by simp; ring
  have hseg : ∀ u v, segment ℝ u v ⊆ V → ‖Φ v - Φ u‖ ≤ 3 * C * ‖v - u‖ := fun u v huv =>
    (convex_segment u v).norm_image_sub_le_of_norm_fderiv_le (fun z hz => (hΦd z (huv hz)).1)
      (fun z hz => hbd z (huv hz)) (left_mem_segment ℝ u v) (right_mem_segment ℝ u v)
  -- the action of the stabiliser
  have hlift : A.IsLift i i D (signAct s) :=
    ⟨isOpen_ball, hDdom, fun z hz => A.stable_domain i s hs (hDdom hz),
      (contDiff_signAct s).contDiffOn, fun z hz =>
        ((A.chart_eq_iff i z (hDdom hz) _ (A.stable_domain i s hs (hDdom hz))).2
          ⟨s, hs, rfl⟩).symm⟩
  obtain ⟨g, hgd, hge⟩ := P.exists_extension i i D (signAct s) hlift
  have hfix : signAct s y' = y' := coord_ext fun l => by
    by_cases hla : l = a
    · subst hla; simp [hy'a]
    by_cases hlb : l = b
    · subst hlb; simp [hy'b]
    simp [huniq l hla hlb, hsk]
  have hstab : ∀ s' ∈ signGroup (A.axes i), signAct s' y' = y' → s' = 1 ∨ s' = s := by
    intro s' hs' hf'
    have hk1 : s' k = 1 := by
      rcases Int.units_eq_one_or (s' k) with c | c
      · exact c
      · have := congrArg (fun q : E3 => q k) hf'
        simp [c] at this
        exact absurd (by linarith) hy'k
    have hsub2 : s' * s ∈ signGroup (A.axes i) := signGroup_mul hs' hs
    have hprod : s' a * s' b = 1 := by
      have hp := hs'.2
      have huniv : (Finset.univ : Finset (Fin 3)) = {a, b, k} := by
        refine (Finset.eq_univ_iff_forall.2 fun l => ?_).symm
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
      rw [huniv, Finset.prod_insert (by simp [hab, Ne.symm hka]),
        Finset.prod_insert (by simp [Ne.symm hkb]), Finset.prod_singleton, hk1, mul_one] at hp
      exact hp
    rcases Int.units_eq_one_or (s' a) with c | c
    · left
      funext l
      by_cases hla : l = a
      · subst hla; exact c
      by_cases hlb : l = b
      · subst hlb; simpa [c] using hprod
      rw [huniq l hla hlb]; exact hk1
    · right
      funext l
      by_cases hla : l = a
      · subst hla; rw [c, hsa]
      by_cases hlb : l = b
      · subst hlb
        rw [c, neg_one_mul, neg_eq_iff_eq_neg] at hprod
        rw [hsb, hprod]
      rw [huniq l hla hlb, hk1, hsk]
  have hs1 : s ≠ 1 := fun c => by simp [c] at hsa
  refine P.nontrivial_action i y' (hDdom (mem_ball_self hρ)) s hs hs1 hfix hstab D g isOpen_ball
    (mem_ball_self hρ) hgd.continuousOn (fun r hr hrr => hge r hr hrr.2) ?_
  -- the meridian
  set ua : E3 := EuclideanSpace.single a 1
  set ub : E3 := EuclideanSpace.single b 1
  have hbound : ∀ t ∈ Ioo (0 : ℝ) ρ, ‖g (y' + t • ua) - 1‖ ≤ 12 * C * t := by
    rintro t ⟨ht, htρ⟩
    set z₁ := y' + t • ua
    set z₂ := y' + t • ub
    set z₃ := y' + (-t) • ua
    have hua : ‖ua‖ = 1 := by simp [ua]
    have hub : ‖ub‖ = 1 := by simp [ub]
    have hmemD : ∀ (c : ℝ) (w : E3), |c| ≤ t → ‖w‖ = 1 → y' + c • w ∈ D := fun c w hc hw => by
      rw [mem_ball, dist_self_add_left, norm_smul, hw, mul_one, Real.norm_eq_abs]
      exact hc.trans_lt htρ
    have h1 : z₁ ∈ D := hmemD t ua (abs_of_pos ht).le hua
    have h2 : z₂ ∈ D := hmemD t ub (abs_of_pos ht).le hub
    have h3 : z₃ ∈ D := hmemD (-t) ua (by rw [abs_neg, abs_of_pos ht]) hua
    have hsegV : ∀ c : ℝ, c ≠ 0 → y' + c • ua ∈ D →
        segment ℝ (y' + c • ua) z₂ ⊆ V := by
      intro c hc hcD q hq
      refine ⟨(convex_ball y' ρ).segment_subset hcD h2 hq, ?_⟩
      obtain ⟨θ, η, -, -, hsum, rfl⟩ := hq
      by_contra hcon
      push Not at hcon
      obtain ⟨hqa, hqb⟩ := hcon
      simp [z₂, ua, ub, hy'a, hy'b, hab, Ne.symm hab, hc, ht.ne'] at hqa hqb
      simp [hqa, hqb] at hsum
    have hs12 := hsegV t ht.ne' h1
    have hs32 := hsegV (-t) (neg_ne_zero.2 ht.ne') h3
    have hz1 : z₁ ∈ V := hs12 (left_mem_segment ℝ _ _)
    have hz3 : z₃ ∈ V := hs32 (left_mem_segment ℝ _ _)
    have hsz : signAct s z₁ = z₃ := coord_ext fun l => by
      by_cases hla : l = a
      · subst hla; simp [z₁, z₃, ua, hy'a, hsa]
      by_cases hlb : l = b
      · subst hlb; simp [z₁, z₃, ua, hy'b, hla]
      rw [huniq l hla hlb]; simp [z₁, z₃, ua, hsk, hka]
    have heq : Φ z₃ = g z₁ * Φ z₁ := by
      obtain ⟨hh, j, hj⟩ := hbox z₁ hz1
      have hch : A.chart i z₁ = A.chart i z₃ := hsz ▸ (hlift.2.2.2.2 z₁ h1).symm
      have hsp : spaceOf A i z₃ = spaceOf A i z₁ := by rw [spaceOf, spaceOf, hch]
      have hz1' : A.chart i z₁ = toSphere (spaceOf A i z₁) := by
        rw [← signedPoint_true, spaceOf, signedPoint_coords _ hh]
      rw [hΦ z₁ hz1 j hj, hΦ z₃ hz3 j (hsp ▸ hj), hge z₁ h1 (hfree z₁ hz1).2, hsz, pulledFrame,
        pulledFrame, hsp, ← mul_assoc, P.transition_comp _ _ _ _ _ _ (h.isRegularPoint _ _)
          (hfree z₁ hz1) (hfree z₃ hz3) ((h.chart_inv hj).trans hz1'.symm) hch]
    have hdiff12 := hseg z₁ z₂ hs12
    have hdiff32 := hseg z₃ z₂ hs32
    have hn12 : ‖z₂ - z₁‖ ≤ 2 * t := by
      rw [add_sub_add_left_eq_sub]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, hua, hub, Real.norm_of_nonneg ht.le]; linarith
    have hn32 : ‖z₂ - z₃‖ ≤ 2 * t := by
      rw [add_sub_add_left_eq_sub]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, hua, hub, norm_neg, Real.norm_of_nonneg ht.le]; linarith
    have hid : g z₁ - 1 = (Φ z₃ - Φ z₁) * star (Φ z₁) := by
      rw [sub_mul, heq, mul_assoc, (Unitary.mem_iff.1 (hΦu z₁ hz1)).2, mul_one]
    have hΔ : ‖Φ z₃ - Φ z₁‖ ≤ 12 * C * t := by
      have htri := norm_sub_le_norm_sub_add_norm_sub (Φ z₃) (Φ z₂) (Φ z₁)
      rw [norm_sub_rev (Φ z₃) (Φ z₂)] at htri
      nlinarith [mul_le_mul_of_nonneg_left hn12 (mul_nonneg three_pos.le hC0),
        mul_le_mul_of_nonneg_left hn32 (mul_nonneg three_pos.le hC0)]
    rw [hid]
    exact (norm_mul_le _ _).trans ((mul_le_mul hΔ
      (norm_le_one (Unitary.star_mem (hΦu z₁ hz1))) (norm_nonneg _)
      (by positivity)).trans_eq (mul_one _))
  have hlim : Tendsto (fun t : ℝ => ‖g (y' + t • ua) - 1‖) (𝓝[>] 0) (𝓝 ‖g y' - 1‖) := by
    have hc1 : ContinuousAt (fun t : ℝ => y' + t • ua) 0 := by fun_prop
    have hc2 : ContinuousAt g (y' + (0 : ℝ) • ua) := by
      rw [zero_smul, add_zero]
      exact hgd.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hρ))
    have hc3 : ContinuousAt (fun t : ℝ => g (y' + t • ua)) 0 :=
      ContinuousAt.comp (g := g) (f := fun t : ℝ => y' + t • ua) hc2 hc1
    have := (hc3.sub (continuousAt_const (y := (1 : End3)))).norm
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  have hzero : Tendsto (fun t : ℝ => 12 * C * t) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => 12 * C * t) (𝓝 0) (𝓝 0) := by
      simpa using ((continuous_id (X := ℝ)).const_mul (12 * C)).tendsto 0
    exact this.mono_left nhdsWithin_le_nhds
  have := le_of_tendsto_of_tendsto hlim hzero
    (eventually_of_mem (Ioo_mem_nhdsGT hρ) hbound)
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

end GaugeAnalysis.SharpBridge

end

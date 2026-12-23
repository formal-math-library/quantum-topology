/-
Round shells in the odd neck.
-/
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.Point
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Round shells in the odd neck

In the product of the circle with the 2-sphere there are coordinates near one point: a height and
two angles.  The points between two round spheres in these coordinates form a simply connected set,
which separates the inner ball from the rest.

## Main definition

* `FurtherProofs.SingularCube.neckCoord`: the coordinates.

## Main results

* `FurtherProofs.SingularCube.isLocalDiffeomorphAt_neckCoord`
* `FurtherProofs.SingularCube.exists_shell`
-/

open Filter Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

/-- The unit sphere of 3-space. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The height and the two angles of a point. -/
def neckCoord (u : Circle × S2) : EuclideanSpace ℝ (Fin 3) :=
  !₂[u.2.1 0, (u.1 : ℂ).arg, (-⟨u.2.1 1, u.2.1 2⟩ : ℂ).arg]

private theorem isNeckPoint_one_iff {ε : ℝ} {x : EuclideanSpace ℝ (Fin 3)} {u : Circle × S2} :
    IsNeckPoint 1 (ε • x) u ↔ IsNeckPoint ε x u := by
  simp [IsNeckPoint]

private theorem neckCoord_eq_self {x : EuclideanSpace ℝ (Fin 3)} {u : Circle × S2}
    (h : IsNeckPoint 1 x u) (hx : ‖x‖ < Real.pi) : neckCoord u = x := by
  have h1 (i) : |1 * x i| < Real.pi := by
    rw [one_mul]
    exact (PiLp.norm_apply_le x i).trans_lt hx
  obtain ⟨h2, h3⟩ := h.arg_eq h1
  ext i
  fin_cases i
  · exact h.2.1.trans (one_mul _)
  · exact h2.trans (one_mul _)
  · exact h3.trans (one_mul _)

theorem IsNeckPoint.neckCoord_eq {ε : ℝ} {x : EuclideanSpace ℝ (Fin 3)} {u : Circle × S2}
    (h : IsNeckPoint ε x u) (hx : ‖ε • x‖ < 3) : neckCoord u = ε • x :=
  neckCoord_eq_self (isNeckPoint_one_iff.2 h) (hx.trans Real.pi_gt_three)

/-- Points near the centre have coordinates. -/
theorem isNeckPoint_neckCoord {u : Circle × S2} (hu : ‖neckCoord u‖ < 1) :
    IsNeckPoint 1 (neckCoord u) u := by
  have h1 := EuclideanSpace.real_norm_sq_eq u.2.1
  rw [norm_eq_of_mem_sphere, Fin.sum_univ_three] at h1
  have h0 : (⟨u.2.1 1, u.2.1 2⟩ : ℂ) ≠ 0 := fun h => by
    have h2 : u.2.1 1 = 0 := congrArg Complex.re h
    have h3 : u.2.1 2 = 0 := congrArg Complex.im h
    have h4 : |u.2.1 0| < 1 := (PiLp.norm_apply_le (neckCoord u) 0).trans_lt hu
    rw [← sq_lt_one_iff_abs_lt_one] at h4
    rw [h2, h3] at h1
    linarith
  refine ⟨?_, (one_mul _).symm, ‖(⟨u.2.1 1, u.2.1 2⟩ : ℂ)‖, norm_pos_iff.2 h0, ?_⟩
  · rw [one_mul]
    exact (Circle.exp_arg u.1).symm
  · have h2 := Complex.norm_mul_exp_arg_mul_I (-⟨u.2.1 1, u.2.1 2⟩ : ℂ)
    rw [norm_neg] at h2
    rw [Complex.ofReal_one, one_mul]
    exact (neg_eq_iff_eq_neg.2 h2).symm

/-- The argument is smooth at a point or large near it. -/
private theorem mem_slitPlane_or {v : ℂ} (hv : v ≠ 0) :
    v ∈ Complex.slitPlane ∨ ∀ᶠ w in 𝓝 v, 1 < |w.arg| := by
  rcases le_or_gt 0 v.re with h | h
  · refine .inl (Complex.mem_slitPlane_iff.2 ?_)
    rcases h.eq_or_lt with h' | h'
    · exact .inr fun h1 => hv (Complex.ext h'.symm h1)
    · exact .inl h'
  · refine .inr ((Complex.continuous_re.continuousAt.eventually_lt continuousAt_const h).mono
      fun w hw => ?_)
    have h1 := mt Complex.abs_arg_le_pi_div_two_iff.1 hw.not_ge
    linarith [Real.one_le_pi_div_two]

/-- The coordinates are smooth near the centre. -/
private theorem contMDiffAt_neckCoord (u : Circle × S2) :
    ContMDiffAt ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ neckCoord u ∨
      ∀ᶠ v in 𝓝 u, 3 / 4 < ‖neckCoord v‖ := by
  have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
  have hc : ContMDiff ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞ fun v : Circle × S2 => (v.1 : ℂ) :=
    Manifold.contMDiff_circle_coe.comp contMDiff_fst
  have hp : ContMDiff ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
      fun v : Circle × S2 => (-⟨v.2.1 1, v.2.1 2⟩ : ℂ) :=
    (Complex.equivRealProdCLM.symm.contDiff.neg.comp (f := fun n : EuclideanSpace ℝ (Fin 3) =>
      (n 1, n 2)) (by fun_prop)).contMDiff.comp (contMDiff_coe_sphere.comp contMDiff_snd)
  have harg {f : Circle × S2 → ℂ} (hf : ContMDiff ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞ f)
      (h0 : f u ∈ Complex.slitPlane) :
      ContMDiffAt ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ (fun v => (f v).arg) u := by
    have h1 : ContDiffAt ℝ ∞ Complex.arg (f u) :=
      (Complex.imCLM.contDiff.contDiffAt.comp (f u)
        ((Complex.contDiffAt_log h0).restrict_scalars ℝ)).congr_of_eventuallyEq
          (.of_forall fun w => (Complex.log_im w).symm)
    exact h1.contMDiffAt.comp u (hf u)
  by_cases h0 : (-⟨u.2.1 1, u.2.1 2⟩ : ℂ) = 0
  · right
    have h1 := EuclideanSpace.real_norm_sq_eq u.2.1
    have h2 : u.2.1 1 = 0 := congrArg Complex.re (neg_eq_zero.1 h0)
    have h3 : u.2.1 2 = 0 := congrArg Complex.im (neg_eq_zero.1 h0)
    rw [norm_eq_of_mem_sphere, Fin.sum_univ_three, h2, h3] at h1
    have h4 : Continuous fun v : Circle × S2 => |v.2.1 0| := by fun_prop
    filter_upwards [h4.continuousAt.eventually_const_lt (u := 3 / 4) (by
      show 3 / 4 < |u.2.1 0|
      have h5 : |u.2.1 0| = 1 := by
        rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs]
        linarith
      rw [h5]
      norm_num)] with v hv using hv.trans_le (PiLp.norm_apply_le (neckCoord v) 0)
  rcases mem_slitPlane_or h0 with h1 | h1
  · rcases mem_slitPlane_or u.1.coe_ne_zero with h2 | h2
    · left
      have h3 : ContMDiff ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ fun v : Circle × S2 => v.2.1 0 :=
        (by fun_prop : ContDiff ℝ ∞ fun n : EuclideanSpace ℝ (Fin 3) => n 0).contMDiff.comp
          (contMDiff_coe_sphere.comp contMDiff_snd)
      have h4 := ((h3 u).prodMk_space (harg hc h2)).prodMk_space (harg hp h1)
      refine ContMDiffAt.comp u (g := fun p : (ℝ × ℝ) × ℝ =>
        (!₂[p.1.1, p.1.2, p.2] : EuclideanSpace ℝ (Fin 3))) (ContDiffAt.contMDiffAt ?_) h4
      refine contDiffAt_euclidean.2 fun i => ?_
      fin_cases i
      exacts [contDiffAt_fst.fst, contDiffAt_fst.snd, contDiffAt_snd]
    · right
      filter_upwards [hc.continuous.continuousAt.eventually h2] with v hv
      exact (by norm_num : (3 / 4 : ℝ) < 1).trans (hv.trans_le (PiLp.norm_apply_le (neckCoord v) 1))
  · right
    filter_upwards [hp.continuous.continuousAt.eventually h1] with v hv
    exact (by norm_num : (3 / 4 : ℝ) < 1).trans (hv.trans_le (PiLp.norm_apply_le (neckCoord v) 2))

/-- **The height and the two angles are coordinates** near the centre. -/
theorem isLocalDiffeomorphAt_neckCoord {u : Circle × S2} (hu : ‖neckCoord u‖ < 3 / 4) :
    IsLocalDiffeomorphAt ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ neckCoord u := by
  obtain ⟨h0, h1⟩ := (isNeckPoint_neckCoord (u := u) (by linarith)).eq_neckPoint
  have h3 : Continuous fun x : EuclideanSpace ℝ (Fin 3) => |1 * x 0| := by fun_prop
  have h4 : ‖neckCoord u‖ < Real.pi := by linarith [Real.two_le_pi]
  have h2 : ∀ᶠ x in 𝓝 (neckCoord u), |1 * x 0| < 1 ∧ ‖x‖ < Real.pi :=
    (h3.continuousAt.eventually_lt continuousAt_const h0).and
      (continuous_norm.continuousAt.eventually_lt continuousAt_const h4)
  have h5 := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
    (isLocalDiffeomorphAt_neckPoint one_ne_zero h0)
    ((Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) _ ∞).isLocalDiffeomorph _)
    (h2.mono fun x hx => neckCoord_eq_self (isNeckPoint_neckPoint hx.1) hx.2)
  rwa [← h1] at h5

/-- A smooth function which is affine near zero and constant after one half. -/
private theorem exists_profile {a b : ℝ} (hab : a < b) (hb : b ≤ 1 / 4) : ∃ H : ℝ → ℝ,
    ContDiff ℝ ∞ H ∧ (∀ s, H s ≤ 1 → s ≤ b) ∧ (∀ s, 0 ≤ H s → a ≤ s) ∧
      (∀ s, 0 < H s ∧ H s < 1 ↔ a < s ∧ s < b) ∧ ∀ s, 1 / 2 < s → H s = 2 := by
  have h0 := sub_pos.2 hab
  let t (s : ℝ) := (s - a) / (b - a)
  let T (s : ℝ) := Real.smoothTransition (4 * s - 1)
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℝ, ∀ s, H s = (1 - T s) * t s + T s * 2 := ⟨_, fun _ => rfl⟩
  have hT (s) : 0 ≤ T s ∧ T s ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have h1 (s) (hs : s ≤ b) : H s = t s := by
    have : T s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [hH, this]
    ring
  have h2 (s) (hs : b ≤ s) : 1 ≤ H s := by
    have : 1 ≤ t s := (one_le_div h0).2 (by linarith)
    rw [hH]
    nlinarith [hT s]
  refine ⟨H, ?_, fun s hs => ?_, fun s hs => ?_, fun s => ?_, fun s hs => ?_⟩
  · have h4 : ContDiff ℝ ∞ t := (contDiff_id.sub contDiff_const).div_const _
    have h5 : ContDiff ℝ ∞ T := Real.smoothTransition.contDiff.comp (by fun_prop)
    rw [funext hH]
    exact ((contDiff_const.sub h5).mul h4).add (h5.mul contDiff_const)
  · by_contra! h4
    have h5 : 1 < t s := (one_lt_div h0).2 (by linarith)
    rw [hH] at hs
    rcases (hT s).2.eq_or_lt with h6 | h6
    · rw [h6] at hs
      linarith
    · nlinarith [hT s]
  · by_contra! h4
    rw [h1 s (by linarith)] at hs
    exact hs.not_gt (div_neg_of_neg_of_pos (by linarith) h0)
  · rcases lt_or_ge s b with h4 | h4
    · rw [h1 s h4.le]
      show 0 < (s - a) / (b - a) ∧ (s - a) / (b - a) < 1 ↔ _
      rw [div_pos_iff_of_pos_right h0, sub_pos, div_lt_one h0, sub_lt_sub_iff_right]
    · exact iff_of_false (fun h => h.2.not_ge (h2 s h4)) fun h => h.2.not_ge h4
  · have : T s = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    rw [hH, this]
    ring

/-- The points between two spheres are the product of a sphere and an interval. -/
private theorem simplyConnectedSpace_shell {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 3 / 4) :
    SimplyConnectedSpace {u | a < ‖neckCoord u‖ ∧ ‖neckCoord u‖ < b} := by
  have h1 : SimplyConnectedSpace S2 := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have h2 : ContractibleSpace (Ioo a b) := (convex_Ioo a b).contractibleSpace (nonempty_Ioo.2 hab)
  have h3 : SimplyConnectedSpace (S2 × Ioo a b) := SimplyConnectedSpace.prod
  have h4 (p : S2 × Ioo a b) : ‖(p.2 : ℝ) • p.1.1‖ = p.2 := by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (ha.trans p.2.2.1).le]
  have h7 (p : S2 × Ioo a b) : |1 * ((p.2 : ℝ) • p.1.1) 0| < 1 := by
    rw [one_mul]
    refine (PiLp.norm_apply_le ((p.2 : ℝ) • p.1.1) 0).trans_lt ((h4 p).trans_lt ?_)
    linarith [p.2.2.2]
  have h5 (p : S2 × Ioo a b) :
      neckCoord (neckPoint 1 ((p.2 : ℝ) • p.1.1)) = (p.2 : ℝ) • p.1.1 := by
    refine neckCoord_eq_self (isNeckPoint_neckPoint (h7 p)) ?_
    rw [h4]
    linarith [p.2.2.2, Real.two_le_pi]
  have h6 (u : {u | a < ‖neckCoord u‖ ∧ ‖neckCoord u‖ < b}) : 0 < ‖neckCoord u‖ := ha.trans u.2.1
  let e : {u | a < ‖neckCoord u‖ ∧ ‖neckCoord u‖ < b} ≃ₜ S2 × Ioo a b :=
    { toFun u := (⟨‖neckCoord u‖⁻¹ • neckCoord u, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (h6 u).ne']⟩,
          ⟨‖neckCoord u‖, u.2⟩)
      invFun p := ⟨neckPoint 1 ((p.2 : ℝ) • p.1.1), by
        rw [mem_ofPred_eq, h5, h4]
        exact p.2.2⟩
      left_inv u := Subtype.ext (by
        show neckPoint 1 (‖neckCoord u‖ • ‖neckCoord u‖⁻¹ • neckCoord u) = u
        rw [smul_inv_smul₀ (h6 u).ne']
        exact (isNeckPoint_neckCoord (by linarith [u.2.2])).eq_neckPoint.2.symm)
      right_inv p := by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · show ‖neckCoord (neckPoint 1 _)‖⁻¹ • neckCoord (neckPoint 1 _) = _
          rw [h5, h4, inv_smul_smul₀ (ha.trans p.2.2.1).ne']
        · show ‖neckCoord (neckPoint 1 _)‖ = _
          rw [h5, h4]
      continuous_toFun := by
        have h7 : Continuous fun u : {u | a < ‖neckCoord u‖ ∧ ‖neckCoord u‖ < b} =>
            neckCoord u := by
          refine continuous_iff_continuousAt.2 fun u => ?_
          rcases contMDiffAt_neckCoord u.1 with h7 | h7
          · exact h7.continuousAt.comp continuous_subtype_val.continuousAt
          · exact absurd h7.self_of_nhds (u.2.2.trans hb).not_gt
        exact (((h7.norm.inv₀ fun u => (h6 u).ne').smul h7).subtype_mk _).prodMk
          (h7.norm.subtype_mk _)
      continuous_invFun := by
        refine .subtype_mk (continuous_iff_continuousAt.2 fun p => ?_) _
        have h8 : Continuous fun p : S2 × Ioo a b => (p.2 : ℝ) • p.1.1 := by fun_prop
        exact (contMDiffAt_neckPoint (h7 p)).continuousAt.comp (x := p) h8.continuousAt }
  exact e.toHomotopyEquiv.simplyConnectedSpace

/-- **A round shell** in the odd neck. -/
theorem exists_shell {ε : ℝ} (hε : 0 < ε) {ρ σ : ℝ} (hρ : 0 < ρ) (hρσ : ρ < σ)
    (hσ : ε * σ ≤ 1 / 2) :
    ∃ χ : Circle × S2 → ℝ, ContMDiff ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ χ ∧
      SimplyConnectedSpace {u | 0 < χ u ∧ χ u < 1} ∧
      (∀ u, χ u ≤ 1 → ∃ x, IsNeckPoint ε x u ∧ ‖x‖ ≤ σ) ∧
      ∀ u, 0 ≤ χ u → ∀ x, IsNeckPoint ε x u → ρ ≤ ‖x‖ := by
  have h0 : 0 < ε * ρ := mul_pos hε hρ
  have h1 : ε * ρ < ε * σ := mul_lt_mul_of_pos_left hρσ hε
  obtain ⟨H, hH, hH1, hH0, hH', hH2⟩ := exists_profile (a := (ε * ρ) ^ 2) (b := (ε * σ) ^ 2)
    (by gcongr) (by nlinarith)
  refine ⟨fun u => H (‖neckCoord u‖ ^ 2), fun u => ?_, ?_, fun u hu => ?_, fun u hu x hx => ?_⟩
  · rcases contMDiffAt_neckCoord u with h3 | h3
    · exact (hH.comp (contDiff_norm_sq ℝ)).contMDiff.contMDiffAt.comp u h3
    · refine contMDiffAt_const.congr_of_eventuallyEq (h3.mono fun v hv => hH2 _ ?_)
      nlinarith
  · have h3 : {u | 0 < H (‖neckCoord u‖ ^ 2) ∧ H (‖neckCoord u‖ ^ 2) < 1} =
        {u | ε * ρ < ‖neckCoord u‖ ∧ ‖neckCoord u‖ < ε * σ} := ext fun u => (hH' _).trans
      (and_congr (sq_lt_sq₀ h0.le (norm_nonneg _)) (sq_lt_sq₀ (norm_nonneg _) (h0.trans h1).le))
    rw [h3]
    exact simplyConnectedSpace_shell h0 h1 (by linarith)
  · have h3 : ‖neckCoord u‖ ≤ ε * σ :=
      (sq_le_sq₀ (norm_nonneg _) (h0.trans h1).le).1 (hH1 _ hu)
    refine ⟨ε⁻¹ • neckCoord u, isNeckPoint_one_iff.1 ?_, ?_⟩
    · rw [smul_inv_smul₀ hε.ne']
      exact isNeckPoint_neckCoord (by linarith)
    · rwa [norm_smul, norm_inv, Real.norm_of_nonneg hε.le, inv_mul_le_iff₀ hε]
  · by_contra! h3
    have h4 : ‖ε • x‖ < ε * ρ := by
      rw [norm_smul, Real.norm_of_nonneg hε.le]
      exact mul_lt_mul_of_pos_left h3 hε
    have h5 := hx.neckCoord_eq (by linarith)
    have h6 := hH0 _ hu
    rw [h5] at h6
    exact ((sq_le_sq₀ h0.le (norm_nonneg _)).1 h6).not_gt h4

end FurtherProofs.SingularCube

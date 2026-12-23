/-
Families of smooth maps which depend linearly on a parameter in a Banach space.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Operator.Banach
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Linear families of smooth maps

Let `F x ε` depend linearly and continuously on `ε` in a Banach space for each `x`, and smoothly on
`x` for each `ε`.  Then `x ↦ F x` is smooth for the operator norm, so `F x ε` is smooth in `x` and
`ε` together: by the principle of uniform boundedness all bounds are uniform in `ε`.

## Main results

* `FurtherProofs.MonopoleKnot.exists_forall_seminorm_le`: uniform boundedness of seminorms.
* `FurtherProofs.MonopoleKnot.contDiffOn_of_forall_apply`: the smooth family.
* `FurtherProofs.MonopoleKnot.contDiffOn_apply_prod`: smooth in both variables.
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace FurtherProofs.MonopoleKnot

universe u v

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {X : Type u} [NormedAddCommGroup X]

/-- **Uniform boundedness** of continuous seminorms: bounds for each parameter are uniform. -/
theorem exists_forall_seminorm_le {ι : Type*} (p : ι → Seminorm ℝ E) (hp : ∀ i, Continuous (p i))
    (h : ∀ ε, ∃ C : ℝ, ∀ i, p i ε ≤ C) : ∃ C : ℝ, ∀ i ε, p i ε ≤ C * ‖ε‖ := by
  have hb : BddAbove (range p) := Seminorm.bddAbove_range_iff.2 fun ε =>
    (h ε).imp fun C hC => by rintro _ ⟨i, rfl⟩; exact hC i
  obtain ⟨C, -, hC⟩ := Seminorm.bound_of_continuous_normedSpace (⨆ i, p i)
    (Seminorm.coe_iSup_eq hb ▸ Seminorm.continuous_iSup p hp hb)
  exact ⟨C, fun i ε => (le_ciSup hb i ε).trans (hC ε)⟩

/-- A map to operators which is continuous at a point on each vector is bounded near the point. -/
theorem exists_eventually_norm_le {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F : X → E →L[ℝ] Z} {x : X} (h : ∀ ε, ContinuousAt (fun y => F y ε) x) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 x, ‖F y‖ ≤ C := by
  by_contra! hC
  choose y hy using fun n : ℕ => ((hC n).and_eventually (ball_mem_nhds x
    (Nat.one_div_pos_of_nat (α := ℝ) (n := n)))).exists
  have hlim : Tendsto y atTop (𝓝 x) := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (hy n).2.le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨C, hb⟩ := banach_steinhaus (g := fun n => F (y n)) fun ε =>
    (((h ε).tendsto.comp hlim).norm.bddAbove_range).imp fun C hC n => hC ⟨n, rfl⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  exact absurd (hb n) (not_le.2 (hn.trans (hy n).1))

variable [NormedSpace ℝ X]

/-- The derivative in the point of a family which is linear in the parameter, as an operator on
the parameters. -/
theorem exists_fderiv_operator {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] {F : X → E →L[ℝ] Z} {x : X}
    (h : ∀ ε, DifferentiableAt ℝ (fun y => F y ε) x) :
    ∃ G : E →L[ℝ] X →L[ℝ] Z, ∀ ε, G ε = fderiv ℝ (fun y => F y ε) x := by
  let D : E →ₗ[ℝ] X →L[ℝ] Z :=
    { toFun := fun ε => fderiv ℝ (fun y => F y ε) x
      map_add' := fun ε δ => by
        simp only [map_add]
        exact fderiv_fun_add (h ε) (h δ)
      map_smul' := fun r ε => by
        simp only [map_smul, RingHom.id_apply]
        exact fderiv_fun_const_smul (h ε) r }
  have hD : ∀ v, Continuous fun ε => D ε v := fun v => by
    have hlim : Tendsto (fun (n : ℕ) (ε : E) =>
        ((n : ℝ) • (F (x + (n : ℝ)⁻¹ • v) - F x)) ε) atTop (𝓝 fun ε => D ε v) :=
      tendsto_pi_nhds.2 fun ε => (h ε).hasFDerivAt.lim v (by
        simpa using tendsto_natCast_atTop_atTop (R := ℝ))
    exact (continuousLinearMapOfTendsto _ hlim).continuous
  refine ⟨⟨D, D.continuous_of_isClosed_graph (isClosed_of_closure_subset fun p hp => ?_)⟩,
    fun ε => rfl⟩
  obtain ⟨s, hs, hsp⟩ := mem_closure_iff_seq_limit.1 hp
  have h1 : Tendsto (fun n => (s n).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hsp
  have h2 : Tendsto (fun n => (s n).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hsp
  refine ContinuousLinearMap.ext fun v => tendsto_nhds_unique
    (((ContinuousLinearMap.apply ℝ Z v).continuous.tendsto _).comp h2)
    ((((hD v).tendsto p.1).comp h1).congr fun n => ?_)
  exact (congrArg (fun A : X →L[ℝ] Z => A v) (hs n)).symm

/-- Where the derivatives are continuous on each vector, the family is continuous for the operator
norm. -/
theorem continuousOn_of_forall_apply {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] {F : X → E →L[ℝ] Z} {U : Set X} (hU : IsOpen U)
    (h : ∀ ε, ContDiffOn ℝ 1 (fun x => F x ε) U) : ContinuousOn F U := by
  have hd : ∀ x ∈ U, ∀ ε, DifferentiableAt ℝ (fun y => F y ε) x := fun x hx ε =>
    ((h ε).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  choose! G hG using fun x (hx : x ∈ U) => exists_fderiv_operator (hd x hx)
  refine fun x hx => (ContinuousAt.continuousWithinAt ?_)
  obtain ⟨C, hC⟩ := exists_eventually_norm_le (F := G) (x := x) fun ε =>
    (((h ε).continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt (hU.mem_nhds hx)).congr
      (Filter.mem_of_superset (hU.mem_nhds hx) fun y hy => (hG y hy ε).symm)
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hC.and (hU.mem_nhds hx))
  have hle : ∀ y ∈ ball x r, ‖F y - F x‖ ≤ C * ‖y - x‖ := fun y hy =>
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg
      ((norm_nonneg _).trans (hb x (mem_ball_self hr)).1) (norm_nonneg _)) fun ε => by
        have := (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le (f := fun y => F y ε)
          (C := C * ‖ε‖) (fun z hz => hd z (hb z hz).2 ε) (fun z hz => by
            rw [← hG z (hb z hz).2]
            exact (G z).le_of_opNorm_le (hb z hz).1 ε) (mem_ball_self hr) hy
        exact this.trans_eq (mul_right_comm _ _ _)
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
    norm_nonneg _) (Filter.mem_of_superset (ball_mem_nhds x hr) hle) ?_)
  have : Tendsto (fun y => C * ‖y - x‖) (𝓝 x) (𝓝 (C * ‖x - x‖)) :=
    (continuous_const.mul (continuous_id.sub continuous_const).norm).tendsto x
  simpa using this

/-- **A linear family of smooth maps is smooth in the operator norm.** -/
theorem contDiffOn_of_forall_apply {Z : Type (max u v)} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] {F : X → E →L[ℝ] Z} {U : Set X} (hU : IsOpen U) (n : ℕ)
    (h : ∀ ε, ContDiffOn ℝ (n + 1) (fun x => F x ε) U) : ContDiffOn ℝ n F U := by
  induction n generalizing Z with
  | zero => exact contDiffOn_zero.2 (continuousOn_of_forall_apply hU (by simpa using h))
  | succ n ih =>
    have hd : ∀ x ∈ U, ∀ ε, DifferentiableAt ℝ (fun y => F y ε) x := fun x hx ε =>
      ((h ε).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    choose! G hG using fun x (hx : x ∈ U) => exists_fderiv_operator (hd x hx)
    have hGs : ContDiffOn ℝ n G U := ih fun ε =>
      (((contDiffOn_succ_iff_fderiv_of_isOpen hU).1 (h ε)).2.2).congr fun x hx => hG x hx ε
    have hF : ∀ x ∈ U, HasFDerivAt F (G x).flip x := fun x hx => by
      refine .of_isLittleO (Asymptotics.isLittleO_iff.2 fun c hc => ?_)
      have hnear : ∀ᶠ y in 𝓝 x, ‖G y - G x‖ ≤ c := by
        have := (hGs.continuousOn.continuousAt (hU.mem_nhds hx)).tendsto
        exact ((tendsto_iff_norm_sub_tendsto_zero.1 this).eventually_lt_const hc).mono
          fun _ => le_of_lt
      obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hnear.and (hU.mem_nhds hx))
      filter_upwards [ball_mem_nhds x hr] with y hy
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hc.le (norm_nonneg _)) fun ε => ?_
      have := (convex_ball x r).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := fun y => F y ε - G x ε y) (f' := fun y => G y ε - G x ε) (C := c * ‖ε‖)
        (fun z hz => ((hG z (hb z hz).2 ε ▸ (hd z (hb z hz).2 ε).hasFDerivAt).sub
          (G x ε).hasFDerivAt).hasFDerivWithinAt)
        (fun z hz => (G z - G x).le_of_opNorm_le (hb z hz).1 ε) (mem_ball_self hr) hy
      refine le_trans (le_of_eq (congrArg norm ?_)) (this.trans_eq (mul_right_comm _ _ _))
      simp only [_root_.sub_apply, ContinuousLinearMap.flip_apply, map_sub]
      abel
    rw [Nat.cast_succ]
    refine (contDiffOn_succ_iff_fderiv_of_isOpen hU).2 ⟨fun x hx =>
      (hF x hx).differentiableAt.differentiableWithinAt, fun h => by simp at h, ?_⟩
    have hflip : ContDiffOn ℝ n (fun x => (G x).flip) U :=
      (IsBoundedLinearMap.contDiff (f := fun A : E →L[ℝ] X →L[ℝ] Z => A.flip)
        ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, 1, one_pos, fun A => by
          rw [A.opNorm_flip, one_mul]⟩).comp_contDiffOn hGs
    exact hflip.congr fun x hx => (hF x hx).fderiv

/-- **Smooth in the point and the parameter together.** -/
theorem contDiffOn_apply_prod {Z : Type (max u v)} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] {F : X → E →L[ℝ] Z} {U : Set X} (hU : IsOpen U)
    (h : ∀ ε, ContDiffOn ℝ ∞ (fun x => F x ε) U) :
    ContDiffOn ℝ ∞ (fun p : E × X => F p.2 p.1) (univ ×ˢ U) :=
  (contDiffOn_infty.2 fun n => contDiffOn_of_forall_apply hU n fun ε =>
    (h ε).of_le (by exact_mod_cast le_top)).comp contDiff_snd.contDiffOn (fun _ hp => hp.2)
    |>.clm_apply contDiff_fst.contDiffOn

end FurtherProofs.MonopoleKnot

/-
Moving space along an isotopy of a knot.
-/
import Canon.Lemmas.Jacobi.Convergence.Form
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Moving space along an isotopy

Let `γ u` be a smooth family of embedded closed curves.  Near a parameter `u₀` there are maps of
space `x ↦ x + g (u, x)`, with `g` smooth, compactly supported in `x`, zero at `u₀` and short in
the derivative, which carry the point `γ u₀ θ` to `γ u θ`.  They are bijective and keep the
orientation.

## Main definitions

* `Jacobi.Invariance.CurveFamily`: smooth families of embedded closed curves.
* `Jacobi.Invariance.Variation`: the maps.

## Main results

* `Jacobi.Invariance.nonempty_variation`
* `Jacobi.Invariance.Variation.bijective`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Metric
open scoped ContDiff Topology RealInnerProductSpace Manifold

noncomputable section

namespace Jacobi.Invariance

open Convergence (Space)

/-- A smooth family of embedded closed curves of period `2π`. -/
structure CurveFamily where
  /-- The curves. -/
  curve : ℝ → ℝ → Space
  smooth : ContDiff ℝ ∞ fun q : ℝ × ℝ => curve q.1 q.2
  periodic : ∀ u, Function.Periodic (curve u) (2 * Real.pi)
  immersion : ∀ u θ, deriv (curve u) θ ≠ 0
  embedded : ∀ u θ θ', curve u θ = curve u θ' → ∃ k : ℤ, θ - θ' = k * (2 * Real.pi)

namespace CurveFamily

variable (Γ : CurveFamily)

theorem contDiff_curve (u : ℝ) : ContDiff ℝ ∞ (Γ.curve u) :=
  Γ.smooth.comp (contDiff_const.prodMk contDiff_id)

/-- A smooth function inverts the curve near a point. -/
theorem exists_leftInverse (u θ₀ : ℝ) : ∃ (ψ : Space → ℝ) (W : Set Space), IsOpen W ∧
    Γ.curve u θ₀ ∈ W ∧ Bornology.IsBounded W ∧ ContDiffOn ℝ ∞ ψ W ∧
    ∀ θ, Γ.curve u θ ∈ W → Γ.curve u (ψ (Γ.curve u θ)) = Γ.curve u θ := by
  set γ := Γ.curve u with hγdef
  have hγ := Γ.contDiff_curve u
  set T := deriv γ θ₀ with hT
  set f : ℝ → ℝ := fun θ => ⟪γ θ, T⟫ with hf
  have hfs : ContDiff ℝ ∞ f := hγ.inner ℝ contDiff_const
  have hfd : ∀ θ, HasDerivAt f ⟪deriv γ θ, T⟫ θ := fun θ => by
    simpa using (hγ.differentiable (by simp) θ).hasDerivAt.inner ℝ (hasDerivAt_const θ T)
  have hne : ⟪deriv γ θ₀, T⟫ ≠ 0 := by
    simpa [← hT] using Γ.immersion u θ₀
  set A : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hne)
  have hA : HasFDerivAt f (A : ℝ →L[ℝ] ℝ) θ₀ := by
    refine (hfd θ₀).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext_ring ?_)
    simp [A]
  set P := hfs.contDiffAt.toOpenPartialHomeomorph f hA (by simp) with hP
  have hPc : (P : ℝ → ℝ) = f := rfl
  have hcont : Continuous fun θ => ⟪deriv γ θ, T⟫ :=
    ((hγ.continuous_deriv (by simp))).inner continuous_const
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.1
    (((P.open_source.inter (isOpen_ne_fun hcont continuous_const)).mem_nhds
      ⟨hfs.contDiffAt.mem_toOpenPartialHomeomorph_source hA (by simp), hne⟩))
  set d := min δ Real.pi with hd
  have hdpos : 0 < d := lt_min hδ Real.pi_pos
  set good : Set ℝ := P.target ∩ P.symm ⁻¹' ball θ₀ δ with hgood
  have hgoodo : IsOpen good := P.isOpen_inter_preimage_symm isOpen_ball
  have hmem : ∀ θ ∈ ball θ₀ δ, f θ ∈ good ∧ P.symm (f θ) = θ := fun θ hθ => by
    have hs := (hδsub hθ).1
    exact ⟨⟨P.map_source hs, by rw [mem_preimage, ← hPc, P.left_inv hs]; exact hθ⟩,
      by rw [← hPc, P.left_inv hs]⟩
  set far : Set Space := γ '' Icc (θ₀ + d) (θ₀ + 2 * Real.pi - d)
  refine ⟨fun p => P.symm ⟪p, T⟫, {p | ⟪p, T⟫ ∈ good} ∩ farᶜ ∩ ball (γ θ₀) 1,
    ((hgoodo.preimage (continuous_id.inner continuous_const)).inter
      (isCompact_Icc.image hγ.continuous).isClosed.isOpen_compl).inter isOpen_ball,
    ⟨⟨(hmem θ₀ (mem_ball_self hδ)).1, ?_⟩, mem_ball_self one_pos⟩,
    isBounded_ball.subset inter_subset_right, ?_, ?_⟩
  · rintro ⟨θ, hθ, he⟩
    obtain ⟨k, hk⟩ := Γ.embedded u θ θ₀ he
    have hπ := Real.pi_pos
    have h1 : (0 : ℝ) < k := by
      by_contra! h
      nlinarith [hθ.1]
    have h2 : (k : ℝ) < 1 := by
      by_contra! h
      nlinarith [hθ.2]
    have h1' : 0 < k := by exact_mod_cast h1
    have h2' : k < 1 := by exact_mod_cast h2
    omega
  · intro p hp
    obtain ⟨⟨⟨hpt, hps⟩, -⟩, -⟩ := hp
    refine ContDiffAt.contDiffWithinAt (ContDiffAt.comp p ?_
      ((contDiff_id.inner ℝ contDiff_const).contDiffAt (x := p)))
    exact P.contDiffAt_symm_deriv (hδsub hps).2 hpt (hfd _) hfs.contDiffAt
  · rintro θ ⟨⟨-, hfar⟩, -⟩
    set θ' := toIcoMod Real.two_pi_pos (θ₀ - d) θ with hθ'
    have he : γ θ' = γ θ := by
      rw [hθ', ← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
      exact (Γ.periodic u).sub_int_mul_eq _
    have hIco := toIcoMod_mem_Ico Real.two_pi_pos (θ₀ - d) θ
    rw [← hθ'] at hIco
    have hlt : θ' < θ₀ + d := by
      by_contra! h
      exact hfar ⟨θ', ⟨h, by linarith [hIco.2]⟩, he⟩
    have hgt : θ₀ - d < θ' := by
      refine hIco.1.lt_of_ne fun h => hfar ⟨θ₀ - d + 2 * Real.pi, ⟨?_, le_of_eq (by ring)⟩, ?_⟩
      · linarith [min_le_right δ Real.pi]
      · exact ((Γ.periodic u) (θ₀ - d)).trans (h ▸ he)
    have hball : θ' ∈ ball θ₀ δ := by
      rw [Real.ball_eq_Ioo]
      constructor <;> linarith [min_le_left δ Real.pi]
    change γ (P.symm ⟪γ θ, T⟫) = γ θ
    rw [← he, show ⟪γ θ', T⟫ = f θ' from rfl, (hmem θ' hball).2]

/-- Some smooth field moves the points of one curve to those of the others. -/
theorem exists_field (u₀ : ℝ) : ∃ g : ℝ × Space → Space, ContDiff ℝ ∞ g ∧
    (∃ R, ∀ q : ℝ × Space, R < ‖q.2‖ → g q = 0) ∧ (∀ x, g (u₀, x) = 0) ∧
    ∀ u θ, g (u, Γ.curve u₀ θ) = Γ.curve u θ - Γ.curve u₀ θ := by
  choose ψ W hW hmem hbdd hψ hinv using Γ.exists_leftInverse u₀
  have hK : IsCompact (range (Γ.curve u₀)) :=
    (Γ.periodic u₀).compact_of_continuous Real.two_pi_pos.ne' (Γ.contDiff_curve u₀).continuous
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover W hW fun p ⟨θ, hθ⟩ =>
    mem_iUnion.2 ⟨θ, hθ ▸ hmem θ⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Space) hK.isClosed
    (fun i : {θ // θ ∈ F} => W i) (fun i => hW i) fun p hp => by
      obtain ⟨θ, hθ, hpθ⟩ := mem_iUnion₂.1 (hF hp)
      exact mem_iUnion.2 ⟨⟨θ, hθ⟩, hpθ⟩
  have hρs : ∀ i, ContDiff ℝ ∞ (ρ i) := fun i => contMDiff_iff_contDiff.1 (ρ i).contMDiff
  obtain ⟨R, hR⟩ := ((Bornology.isBounded_biUnion F.finite_toSet).2 fun θ _ =>
    hbdd θ).subset_closedBall 0
  have hout : ∀ (i : {θ // θ ∈ F}) (x : Space), x ∉ W i → ρ i x = 0 := fun i x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hρ i h)
  refine ⟨fun q => ∑ i, ρ i q.2 • (Γ.curve q.1 (ψ i q.2) - Γ.curve u₀ (ψ i q.2)),
    ContDiff.sum fun i _ => ?_, ⟨R, fun q hq => ?_⟩, fun x => ?_, fun u θ => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun q => ?_
    by_cases hq : q.2 ∈ W i
    · have h2 : ContDiffAt ℝ ∞ (fun q : ℝ × Space => ψ i q.2) q :=
        ((hψ i).contDiffAt ((hW i).mem_nhds hq)).comp q contDiffAt_snd
      exact ((hρs i).contDiffAt.comp q contDiffAt_snd).smul
        ((Γ.smooth.contDiffAt.comp q (contDiffAt_fst.prodMk h2)).sub
          ((Γ.contDiff_curve u₀).contDiffAt.comp q h2))
    · refine (contDiffAt_const (c := (0 : Space))).congr_of_eventuallyEq ?_
      have hx : q.2 ∉ tsupport (ρ i) := fun h => hq (hρ i h)
      filter_upwards [((isClosed_tsupport (ρ i)).isOpen_compl.preimage continuous_snd).mem_nhds
        hx] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [hout i q.2 fun h => hq.not_ge (mem_closedBall_zero_iff.1
      (hR (mem_biUnion (Finset.mem_coe.2 i.2) h))), zero_smul]
  · simp
  · dsimp only
    rw [Finset.sum_congr rfl fun i _ => (?_ : _ = ρ i (Γ.curve u₀ θ) •
        (Γ.curve u θ - Γ.curve u₀ θ)), ← Finset.sum_smul, ← finsum_eq_sum_of_fintype,
      ρ.sum_eq_one (mem_range_self θ), one_smul]
    by_cases hi : Γ.curve u₀ θ ∈ W i
    · have h := hinv i θ hi
      obtain ⟨k, hk⟩ := Γ.embedded u₀ _ _ h
      have hu : Γ.curve u (ψ i (Γ.curve u₀ θ)) = Γ.curve u θ := by
        rw [show ψ i (Γ.curve u₀ θ) = θ + k * (2 * Real.pi) by linarith]
        exact ((Γ.periodic u).int_mul k) θ
      rw [h, hu]
    · rw [hout i _ hi, zero_smul, zero_smul]

end CurveFamily

/-- Maps of space that follow the family near one of its parameters. -/
structure Variation (Γ : CurveFamily) (u₀ : ℝ) where
  /-- The displacement. -/
  g : ℝ × Space → Space
  /-- The parameters for which it is short. -/
  J : Set ℝ
  /-- Outside this radius nothing moves. -/
  R : ℝ
  smooth : ContDiff ℝ ∞ g
  isOpen_J : IsOpen J
  mem_J : u₀ ∈ J
  preconnected_J : IsPreconnected J
  support : ∀ q : ℝ × Space, R < ‖q.2‖ → g q = 0
  center : ∀ x, g (u₀, x) = 0
  on_curve : ∀ u θ, g (u, Γ.curve u₀ θ) = Γ.curve u θ - Γ.curve u₀ θ
  short : ∀ u ∈ J, ∀ x y, ‖g (u, x) - g (u, y)‖ ≤ (1 / 2) * ‖x - y‖
  short_deriv : ∀ u ∈ J, ∀ x v, ‖fderiv ℝ (fun x => g (u, x)) x v‖ ≤ (1 / 2) * ‖v‖

/-- Such maps exist. -/
theorem nonempty_variation (Γ : CurveFamily) (u₀ : ℝ) : Nonempty (Variation Γ u₀) := by
  obtain ⟨g, hg, ⟨R, hR⟩, hc, hon⟩ := Γ.exists_field u₀
  set D : ℝ × Space → Space →L[ℝ] Space := fun q => fderiv ℝ (fun x => g (q.1, x)) q.2 with hD
  have hDc : Continuous D :=
    (ContDiff.fderiv (f := fun (q : ℝ × Space) x => g (q.1, x)) (n := 0) (m := ∞)
      (hg.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd (by simp)).continuous
  have hD0 : ∀ x, D (u₀, x) = 0 := fun x => by
    simp only [hD, hc]
    exact fderiv_const_apply _
  have hev : ∀ x ∈ closedBall (0 : Space) R, ∀ᶠ q in 𝓝 (u₀, x), ‖D q‖ < 1 / 2 := fun x _ =>
    (isOpen_lt hDc.norm continuous_const).mem_nhds (by rw [mem_ofPred_eq, hD0]; norm_num)
  obtain ⟨δ, hδ, hδball⟩ := Metric.eventually_nhds_iff_ball.1
    ((isCompact_closedBall (0 : Space) R).eventually_forall_of_forall_eventually
      (P := fun u x => ‖D (u, x)‖ < 1 / 2) (x₀ := u₀) hev)
  have hshort : ∀ u ∈ ball u₀ δ, ∀ x, ‖D (u, x)‖ ≤ 1 / 2 := fun u hu x => by
    by_cases hx : x ∈ closedBall (0 : Space) R
    · exact (hδball u hu x hx).le
    · have h0 : (fun y => g (u, y)) =ᶠ[𝓝 x] fun _ => 0 :=
        eventually_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds hx) fun y hy =>
          hR (u, y) (by simpa using hy)
      simp only [hD, h0.fderiv_eq, fderiv_const_apply, norm_zero]
      norm_num
  refine ⟨⟨g, ball u₀ δ, R, hg, isOpen_ball, mem_ball_self hδ,
    (convex_ball u₀ δ).isPreconnected, hR, hc, hon, fun u hu x y => ?_, fun u hu x v => ?_⟩⟩
  · exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (f := fun x => g (u, x)) (fun x _ => (hg.differentiable (by simp)).comp
        ((differentiable_const u).prodMk differentiable_id) x) (fun x _ => hshort u hu x)
      (mem_univ y) (mem_univ x)
  · exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hshort u hu x) (norm_nonneg _))

namespace Variation

variable {Γ : CurveFamily} {u₀ : ℝ} (V : Variation Γ u₀)

/-- The map of space at a parameter. -/
def move (u : ℝ) (x : Space) : Space := x + V.g (u, x)

theorem contDiff_move : ContDiff ℝ ∞ fun q : ℝ × Space => V.move q.1 q.2 :=
  contDiff_snd.add V.smooth

theorem contDiff_move_apply (u : ℝ) : ContDiff ℝ ∞ (V.move u) :=
  contDiff_id.add (V.smooth.comp (contDiff_const.prodMk contDiff_id))

theorem move_center (x : Space) : V.move u₀ x = x := by simp [move, V.center]

theorem move_curve (u θ : ℝ) : V.move u (Γ.curve u₀ θ) = Γ.curve u θ := by
  simp [move, V.on_curve]

theorem injective_move {u : ℝ} (hu : u ∈ V.J) : Function.Injective (V.move u) := by
  intro x y h
  have he : x - y = V.g (u, y) - V.g (u, x) := by
    simp only [move] at h
    rw [sub_eq_sub_iff_add_eq_add, h, add_comm]
  have h1 := V.short u hu y x
  rw [← he, norm_sub_rev y x] at h1
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith [norm_nonneg (x - y)]))

theorem surjective_move {u : ℝ} (hu : u ∈ V.J) : Function.Surjective (V.move u) := by
  intro y
  have hC : ContractingWith (1 / 2 : NNReal) fun x => y - V.g (u, x) := by
    refine ⟨by norm_num, lipschitzWith_iff_norm_sub_le.2 fun a b => ?_⟩
    rw [sub_sub_sub_cancel_left]
    refine (V.short u hu b a).trans_eq ?_
    simp [norm_sub_rev a b]
  obtain ⟨x, hx, -⟩ := hC.exists_fixedPoint y (edist_ne_top _ _)
  exact ⟨x, eq_sub_iff_add_eq.1 (Eq.symm hx)⟩

theorem bijective {u : ℝ} (hu : u ∈ V.J) : Function.Bijective (V.move u) :=
  ⟨V.injective_move hu, V.surjective_move hu⟩

theorem fderiv_move_injective {u : ℝ} (hu : u ∈ V.J) (x : Space) :
    Function.Injective (fderiv ℝ (V.move u) x) := by
  have hd : DifferentiableAt ℝ (fun x => V.g (u, x)) x :=
    (V.smooth.differentiable (by simp)).comp ((differentiable_const u).prodMk differentiable_id) x
  have he : fderiv ℝ (V.move u) x =
      ContinuousLinearMap.id ℝ Space + fderiv ℝ (fun x => V.g (u, x)) x :=
    ((hasFDerivAt_id x).add hd.hasFDerivAt).fderiv
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [he] at hv
  simp only [_root_.add_apply, ContinuousLinearMap.id_apply] at hv
  have h1 := V.short_deriv u hu x v
  rw [eq_neg_of_add_eq_zero_right hv, norm_neg] at h1
  exact norm_le_zero_iff.1 (by linarith [norm_nonneg v])

theorem move_eq_self {u : ℝ} {x : Space} (hx : V.R < ‖x‖) : V.move u x = x := by
  simp [move, V.support (u, x) hx]

end Variation

end Jacobi.Invariance

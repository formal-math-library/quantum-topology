/-
Curves in the kernel of a Lipschitz form can be replaced by chains of straight steps.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.LipschitzFoliation
import Canon.Lemmas.FurtherProofs.TautFoliation.Source.KernelField

/-!
# Curves in the kernel of a form and chains of steps

The closure of a set that no step leaves is left by no step, and by no curve in the kernel of the
form.  So the open sets that are reached by such a curve are reached by chains of steps.

## Main results

* `exists_reflTransGen_of_contMDiff`: if a chain of steps leads from the end of a curve in the
  kernel to an open set, then so does one from its start.
-/

open Set Filter Manifold Metric
open scoped ContDiff Topology NNReal
open GaugeAnalysis.ContactExistence (Space3)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.TautFoliation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- A form that is Lipschitz near every point, each time in the chart at this point, is so in every
chart. -/
theorem exists_lipschitzOnWith_formInChartB (hα : ∀ x, IsLipschitzAt α x) (c : M) {z : Space3}
    (hz : z ∈ (extChartAt (𝓡 3) c).target) :
    ∃ K, ∃ U ∈ 𝓝 z, LipschitzOnWith K (formInChartB (𝓡 3) c α) U := by
  obtain ⟨K, U, hU, h⟩ := IsLipschitzAt.of_pullback (β := α) (x := z)
    ((contMDiffOn_extChartAt_symm c).contMDiffAt ((isOpen_extChartAt_target c).mem_nhds hz)) (hα _)
    (Eventually.of_forall fun _ => rfl)
  have he : ∀ y ∈ (extChartAt (𝓡 3) c).target, formInChartB (𝓡 3) z
      (pullback (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) c).symm α) y = formInChartB (𝓡 3) c α y := by
    intro y hy
    have h1 := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 3) (x₀ := c)
      (x := (extChartAt (𝓡 3) c).symm y)
      (by rw [← extChartAt_source (𝓡 3)]; exact (extChartAt (𝓡 3) c).map_target hy)
    rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ, (extChartAt (𝓡 3) c).right_inv hy] at h1
    refine (congrFun (formInChart_modelSpace (𝓡 3) z _) y).trans
      (ContinuousAlternatingMap.ext fun v => ?_)
    exact congrArg (α _) (funext fun i => DFunLike.congr_fun h1 (v i))
  exact ⟨K, U ∩ (extChartAt (𝓡 3) c).target, inter_mem hU
    ((isOpen_extChartAt_target c).mem_nhds hz), fun y hy w hw => by
      rw [← he y hy.2, ← he w hw.2]; exact h hy.1 hw.1⟩

/-- From the points near `p` start steps in a given direction, for a short time. -/
theorem exists_isLegendrianStep (hα : ∀ x, IsLipschitzAt α x) {c : M} {p n : Space3}
    (hp : p ∈ (extChartAt (𝓡 3) c).target) (hn : formInChartB (𝓡 3) c α p (fun _ => n) ≠ 0)
    (e : Space3) : ∃ φ : Space3 × ℝ → Space3, φ (p, 0) = p ∧
      HasDerivWithinAt (fun t => φ (p, t)) (projAlong n (formInChartB (𝓡 3) c α p) e) (Ici 0) 0 ∧
      ∀ᶠ s in 𝓝[>] 0, φ (p, s) ∈ (extChartAt (𝓡 3) c).target ∧ ContinuousAt (fun x => φ (x, s)) p ∧
        ∀ᶠ x in 𝓝 p, IsLegendrianStep α ((extChartAt (𝓡 3) c).symm x)
          ((extChartAt (𝓡 3) c).symm (φ (x, s))) := by
  set A := formInChartB (𝓡 3) c α
  obtain ⟨L, U, hU, hL⟩ :=
    exists_norm_projAlong_sub_le (exists_lipschitzOnWith_formInChartB hα c hp) hn
  have hf : LipschitzOnWith (L * ‖e‖₊) (fun z => projAlong n (A z) e) U :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_mul, coe_nnnorm, mul_right_comm]
      exact (hL x hx).2 y hy e
  obtain ⟨φ, r, hr, τ, hτ, hφ, hφc⟩ := exists_flow_of_lipschitzOnWith ⟨_, U, hU, hf⟩
    (inter_mem hU ((isOpen_extChartAt_target c).mem_nhds hp))
  have hpr : p ∈ closedBall p r := mem_closedBall_self hr.le
  refine ⟨φ, (hφ p hpr).1, ?_, ?_⟩
  · have h1 := ((hφ p hpr).2 0 (left_mem_Icc.2 hτ.le)).2
    rw [(hφ p hpr).1] at h1
    exact h1.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hτ)
  filter_upwards [Ioo_mem_nhdsGT hτ] with s hs
  have hs' : ∀ t ∈ Icc (0 : ℝ) 1, s * t ∈ Icc 0 τ := fun t ht =>
    ⟨mul_nonneg hs.1.le ht.1, (mul_le_of_le_one_right hs.1.le ht.2).trans hs.2.le⟩
  refine ⟨((hφ p hpr).2 s (Ioo_subset_Icc_self hs)).1.2, ?_, ?_⟩
  · exact (hφc.comp (Continuous.prodMk_left s).continuousOn
      fun x hx => ⟨hx, Ioo_subset_Icc_self hs⟩).continuousAt (closedBall_mem_nhds p hr)
  filter_upwards [closedBall_mem_nhds p hr] with x hx
  obtain ⟨h0, h⟩ := hφ x hx
  have hxt : x ∈ U ∩ (extChartAt (𝓡 3) c).target := h0 ▸ (h 0 (left_mem_Icc.2 hτ.le)).1
  obtain ⟨ζ, ζ', hζ, hζ'⟩ := exists_eq_add_smul (n := n) (e := s • e)
    (B := fun t => A (φ (x, s * t))) (g := fun t => φ (x, s * t))
    (by rw [mul_zero, h0]; exact (hL x hxt.1).1) fun t ht => by
      have h1 := (h _ (hs' t ht)).2.scomp t
        (((hasDerivWithinAt_id t (Icc 0 1)).const_mul s)) fun u hu => hs' u hu
      rw [mul_one] at h1
      rwa [map_smul]
  simp only [mul_zero, h0] at hζ'
  have h1 := (h _ (hs' 1 (right_mem_Icc.2 zero_le_one))).1.2
  refine ⟨c, n, s • e, ζ, ζ', (extChartAt (𝓡 3) c).map_target hxt.2,
    (extChartAt (𝓡 3) c).map_target (by rwa [mul_one] at h1), hζ, ?_, fun t ht => ?_⟩
  · rw [mul_one] at h1
    rw [(extChartAt (𝓡 3) c).right_inv hxt.2, (extChartAt (𝓡 3) c).right_inv h1]
    simpa using (hζ' 1 (right_mem_Icc.2 zero_le_one)).2.1
  · obtain ⟨h2, h3, h4⟩ := hζ' t ht
    have h5 := (h _ (hs' t ht)).1
    rw [(extChartAt (𝓡 3) c).right_inv hxt.2, ← h3, ← h4]
    exact ⟨h2, h5.2, (hL _ h5.1).1, apply_projAlong (hL _ h5.1).1 _⟩

/-- A curve in the kernel of the form, read in a chart, stays for a while in the closure of a set
that no step leaves. -/
theorem eventually_mem_closure (hα : ∀ x, IsLipschitzAt α x) {N : Set M}
    (hN : ∀ x ∈ N, ∀ y, IsLegendrianStep α x y → y ∈ N) {c : M} {z z' : ℝ → Space3} {a b R : ℝ}
    (hab : a < b) (hz : ContinuousOn z (Icc a b)) (hza : z a ∈ (extChartAt (𝓡 3) c).target)
    (hn : ∃ n, formInChartB (𝓡 3) c α (z a) (fun _ => n) ≠ 0)
    (hz' : ∀ᶠ t in 𝓝[≥] a, HasDerivWithinAt z (z' t) (Ici t) t ∧ ‖z' t‖ ≤ R ∧
      formInChartB (𝓡 3) c α (z t) (fun _ => z' t) = 0)
    (ha : (extChartAt (𝓡 3) c).symm (z a) ∈ closure N) :
    ∀ᶠ t in 𝓝[>] a, (extChartAt (𝓡 3) c).symm (z t) ∈ closure N := by
  obtain ⟨n, hn⟩ := hn
  obtain ⟨L, U, hU, hL⟩ :=
    exists_norm_projAlong_sub_le (exists_lipschitzOnWith_formInChartB hα c hza) hn
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1
    (inter_mem hU ((isOpen_extChartAt_target c).mem_nhds hza))
  have hK : IsClosed {p ∈ closedBall (z a) r | (extChartAt (𝓡 3) c).symm p ∈ closure N} :=
    ((continuousOn_extChartAt_symm c).mono fun p hp => (hrU hp).2).preimage_isClosed_of_isClosed
      isClosed_closedBall isClosed_closure
  have h1 := (hz a (left_mem_Icc.2 hab.le)).preimage_mem_nhdsWithin
    (ball_mem_nhds (z a) (by positivity : 0 < r / 3))
  rw [nhdsWithin_Icc_eq_nhdsGE hab] at h1
  obtain ⟨d, hd, had⟩ := mem_nhdsGE_iff_exists_Icc_subset.1
    (inter_mem (Icc_mem_nhdsGE hab) (inter_mem h1 hz'))
  refine eventually_of_mem (Icc_mem_nhdsGT hd) fun t ht => And.right
    (mem_of_exists_hasDerivWithinAt hK ht.1 (L := L * R) (z' := z')
      (hz.mono fun s hs => (had ⟨hs.1, hs.2.trans ht.2⟩).1)
      (fun s hs => (had ⟨hs.1, hs.2.le.trans ht.2⟩).2.2.1)
      ⟨mem_closedBall_self hr.le, ha⟩ fun s hs p hp hsp => ?_)
  obtain ⟨-, h3, -, h1, h2⟩ := had ⟨hs.1, hs.2.le.trans ht.2⟩
  replace h3 : dist (z s) (z a) < r / 3 := h3
  have h4 : p ∈ ball (z a) r := by
    have := dist_triangle_left p (z a) (z s)
    exact mem_ball.2 (by linarith)
  obtain ⟨φ, hφ0, hφ', hφ⟩ := exists_isLegendrianStep hα (hrU hp.1).2 (hL p (hrU hp.1).1).1 (z' s)
  refine ⟨fun u => φ (p, u), _, hφ0, hφ', ?_, ?_⟩
  · have h5 := (hφ'.continuousWithinAt.mono Ioi_subset_Ici_self).preimage_mem_nhdsWithin
      (by rw [hφ0]; exact isOpen_ball.mem_nhds h4)
    filter_upwards [hφ, h5] with u ⟨hu1, hu2, hu3⟩ hu4
    refine ⟨ball_subset_closedBall hu4, mem_closure_iff_frequently.2 ?_⟩
    have h6 := (mem_closure_iff_frequently.1 hp.2).and_eventually ((isOpen_extChartAt_source c
      ).mem_nhds ((extChartAt (𝓡 3) c).map_target (hrU hp.1).2))
    have h7 := continuousAt_extChartAt' ((extChartAt (𝓡 3) c).map_target (hrU hp.1).2)
    rw [ContinuousAt, (extChartAt (𝓡 3) c).right_inv (hrU hp.1).2] at h7
    have h8 : ∃ᶠ x in 𝓝 p, (extChartAt (𝓡 3) c).symm x ∈ N :=
      h7.frequently (h6.mono fun y hy => by rw [(extChartAt (𝓡 3) c).left_inv hy.2]; exact hy.1)
    exact ((continuousAt_extChartAt_symm'' hu1).comp_of_eq hu2 rfl).frequently
      ((h8.and_eventually hu3).mono fun x hx => hN _ hx.1 _ hx.2)
  · have h5 := (hL (z s) (hrU (mem_closedBall.2 (by linarith))).1).2 p (hrU hp.1).1 (z' s)
    rw [projAlong_eq_self h2] at h5
    rw [dist_eq_norm, mul_right_comm]
    exact h5.trans (mul_le_mul_of_nonneg_left h1 (by positivity))

omit [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M] in
/-- A continuous curve stays in a closed set if it does so for a while from each of its points in
the set. -/
theorem mem_of_forall_eventually {γ : ℝ → M} (hγ : ContinuousOn γ (Icc 0 1)) {K : Set M}
    (hK : IsClosed K) (h0 : γ 0 ∈ K) (h : ∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ K → ∀ᶠ s in 𝓝[>] t, γ s ∈ K) :
    γ 1 ∈ K := by
  refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin (s := γ ⁻¹' K) ?_ h0
    (fun t ht => h t ht.2 ht.1) (right_mem_Icc.2 zero_le_one)
  rw [inter_comm]
  exact hγ.preimage_isClosed_of_isClosed isClosed_Icc hK

/-- No step leaves the closure of a set that no step leaves. -/
theorem mem_closure_of_isLegendrianStep (hα : ∀ x, IsLipschitzAt α x) {N : Set M}
    (hN : ∀ x ∈ N, ∀ y, IsLegendrianStep α x y → y ∈ N) {x y : M} (h : IsLegendrianStep α x y)
    (hx : x ∈ closure N) : y ∈ closure N := by
  obtain ⟨c, n, e, ζ, ζ', hxc, hyc, hζ0, hy, hζ⟩ := h
  set A := formInChartB (𝓡 3) c α
  set z : ℝ → Space3 := fun t => extChartAt (𝓡 3) c x + t • e + ζ t • n
  have h0 : (extChartAt (𝓡 3) c).symm (z 0) = x := by
    simp only [z, hζ0, zero_smul, add_zero, (extChartAt (𝓡 3) c).left_inv hxc]
  have h1 : (extChartAt (𝓡 3) c).symm (z 1) = y := by
    simp only [z, one_smul, ← hy, (extChartAt (𝓡 3) c).left_inv hyc]
  have hz : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt z (e + ζ' t • n) (Icc 0 1) t := fun t ht => by
    have := (((hasDerivWithinAt_id t (Icc 0 1)).smul_const e).const_add
      (extChartAt (𝓡 3) c x)).add ((hζ t ht).1.smul_const n)
    rwa [one_smul] at this
  have hzc : ContinuousOn z (Icc 0 1) := fun t ht => (hz t ht).continuousWithinAt
  rw [← h1]
  refine mem_of_forall_eventually
    ((continuousOn_extChartAt_symm c).comp hzc fun t ht => (hζ t ht).2.1) isClosed_closure
    (by rwa [Function.comp_apply, h0]) fun t ht htN => ?_
  have ht' := Ico_subset_Icc_self ht
  obtain ⟨-, h2, h3, h4⟩ := hζ t ht'
  obtain ⟨L, U, hU, hL⟩ :=
    exists_norm_projAlong_sub_le (exists_lipschitzOnWith_formInChartB hα c h2) h3
  have h5 := (hzc t ht').preimage_mem_nhdsWithin (inter_mem hU (ball_mem_nhds (z t) one_pos))
  have h6 : ∀ s ∈ Icc (0 : ℝ) 1, projAlong n (A (z s)) e = e + ζ' s • n := fun s hs => by
    obtain ⟨-, -, h7, h8⟩ := hζ s hs
    have h9 := projAlong_eq_self (n := n) h8
    rwa [map_add, map_smul, projAlong_apply n _ n, div_self h7, one_smul, sub_self, smul_zero,
      add_zero] at h9
  refine eventually_mem_closure hα hN ht.2 (hzc.mono (Icc_subset_Icc_left ht.1)) h2 ⟨n, h3⟩
    (R := ‖e + ζ' t • n‖ + L * 1 * ‖e‖) (z' := fun s => e + ζ' s • n) ?_ htN
  filter_upwards [Ico_mem_nhdsGE ht.2, nhdsWithin_le_of_mem
    (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)) h5] with s hs h7
  have hs' : s ∈ Ico (0 : ℝ) 1 := ⟨ht.1.trans hs.1, hs.2⟩
  refine ⟨(hz s (Ico_subset_Icc_self hs')).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs'),
    ?_, (hζ s (Ico_subset_Icc_self hs')).2.2.2⟩
  have h8 := (hL (z s) h7.1).2 (z t) (mem_of_mem_nhds hU) e
  rw [h6 s (Ico_subset_Icc_self hs'), h6 t ht'] at h8
  refine (norm_le_norm_add_norm_sub' _ _).trans (add_le_add_right (h8.trans ?_) _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (dist_eq_norm (z s) (z t) ▸ (mem_ball.1 h7.2).le) L.coe_nonneg) (norm_nonneg e)

/-- Curves in the kernel of the form do not leave the closure of a set that no step leaves. -/
theorem mem_closure_of_contMDiff (hα : ∀ x, IsLipschitzAt α x) (h0 : ∀ x, α x ≠ 0) {N : Set M}
    (hN : ∀ x ∈ N, ∀ y, IsLegendrianStep α x y → y ∈ N) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 γ)
    (hγα : ∀ t ∈ Icc (0 : ℝ) 1, α (γ t) (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ)) = 0)
    (h : γ 0 ∈ closure N) : γ 1 ∈ closure N := by
  refine mem_of_forall_eventually hγ.continuous.continuousOn isClosed_closure h fun t ht htN => ?_
  set e := extChartAt (𝓡 3) (γ t)
  have h1 : ∀ᶠ s in 𝓝 t, γ s ∈ e.source :=
    hγ.continuous.continuousAt.eventually (extChartAt_source_mem_nhds (γ t))
  have h2 : ∀ s, γ s ∈ e.source → ContDiffAt ℝ 1 (e ∘ γ) s := fun s hs => by
    rw [extChartAt_source] at hs
    exact ((contMDiffAt_extChartAt' hs).comp s hγ.contMDiffAt).contDiffAt
  have h3 : ContDiffAt ℝ 1 (e ∘ γ) t := h2 t (mem_extChartAt_source (γ t))
  obtain ⟨b, hb, htb⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 (nhdsWithin_le_nhds h1)
  have h4 := eventually_mem_closure hα hN (z := e ∘ γ) (z' := deriv (e ∘ γ)) (c := γ t)
    (R := ‖deriv (e ∘ γ) t‖ + 1) hb (fun s hs => (h2 s (htb hs)).continuousAt.continuousWithinAt)
    (mem_extChartAt_target (γ t)) ?_ ?_ ?_
  · filter_upwards [h4, nhdsWithin_le_nhds h1] with s hs hs'
    rwa [Function.comp_apply, e.left_inv hs'] at hs
  · by_contra! h5
    refine h0 (γ t) (ContinuousAlternatingMap.ext fun v => ?_)
    refine Eq.trans ?_ ((formInChart_self (I := 𝓡 3) (γ t) α fun _ => v 0).symm.trans (h5 (v 0)))
    exact congrArg (α (γ t)) (funext fun i => by rw [Subsingleton.elim i 0])
  · have h5 : ContinuousAt (deriv (e ∘ γ)) t :=
      (h3.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const
    filter_upwards [Ico_mem_nhdsGE ht.2, nhdsWithin_le_nhds h1,
      nhdsWithin_le_nhds (h5.norm.eventually (ge_mem_nhds (lt_add_one _)))] with s hs hs' h6
    refine ⟨((h2 s hs').differentiableAt one_ne_zero).hasDerivAt.hasDerivWithinAt, h6, ?_⟩
    have h7 : deriv (e ∘ γ) s = tangentCoordChange (𝓡 3) (γ s) (γ t) (γ s)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ s (1 : ℝ)) := by
      have hs2 := hs'
      rw [extChartAt_source] at hs2
      rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv,
        ← Manifold.mfderiv_extChartAt_eq_tangentCoordChange hs2]
      exact DFunLike.congr_fun (mfderiv_comp s ((contMDiffAt_extChartAt' hs2).mdifferentiableAt
        one_ne_zero) (hγ.contMDiffAt.mdifferentiableAt one_ne_zero)) 1
    rw [h7, ← hγα s ⟨ht.1.trans hs.1, hs.2.le⟩]
    exact DFunLike.congr_fun
      (Manifold.LocalCohomology.chartForm_formInChartB (I := 𝓡 3) (γ t) α hs') _
  · rwa [Function.comp_apply, e.left_inv (mem_extChartAt_source (γ t))]

/-- **Curves in the kernel of a Lipschitz form can be replaced by chains of steps**, up to a small
motion of the end. -/
theorem exists_reflTransGen_of_contMDiff (hα : ∀ x, IsLipschitzAt α x) (h0 : ∀ x, α x ≠ 0)
    {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 c)
    (hcα : ∀ t ∈ Icc (0 : ℝ) 1, α (c t) (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c t (1 : ℝ)) = 0)
    {P : Set M} (hP : IsOpen P) (h1 : ∃ y ∈ P, Relation.ReflTransGen (IsLegendrianStep α) (c 1) y) :
    ∃ y ∈ P, Relation.ReflTransGen (IsLegendrianStep α) (c 0) y := by
  by_contra h
  let N : Set M := {x | ¬ ∃ y ∈ P, Relation.ReflTransGen (IsLegendrianStep α) x y}
  have hN : ∀ x ∈ N, ∀ y, IsLegendrianStep α x y → y ∈ N := fun x hx y hxy ⟨p, hp, hyp⟩ =>
    hx ⟨p, hp, hyp.head hxy⟩
  have h2 : ∀ y, Relation.ReflTransGen (IsLegendrianStep α) (c 1) y → y ∈ closure N := by
    intro y hy
    induction hy with
    | refl => exact mem_closure_of_contMDiff hα h0 hN hc hcα (subset_closure h)
    | tail _ hxy ih => exact mem_closure_of_isLegendrianStep hα hN hxy ih
  obtain ⟨y, hy, hcy⟩ := h1
  obtain ⟨p, hp, hpN⟩ := mem_closure_iff.1 (h2 y hcy) P hP hy
  exact hpN ⟨p, hp, .refl⟩

end FurtherProofs.TautFoliation

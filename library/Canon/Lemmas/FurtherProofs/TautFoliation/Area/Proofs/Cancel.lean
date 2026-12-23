/-
One-forms cancelled near points.
-/
import Canon.Lemmas.Manifold.DifferentialForm.FunctionWedge
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.PrimitiveAtPoint
import Canon.Lemmas.FurtherProofs.TautFoliation.Flatten.Proofs.Step

/-!
# One-forms cancelled near points

Where a one-form is closed, it is the differential of a function.  So the differential of a function
can be taken away from the form such that it vanishes near given points, and is nowhere much larger
than before.

## Main results

* `FurtherProofs.TautFoliation.exists_differential_eq_near`
-/

open Canon Filter Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.TautFoliation

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M]

theorem differential_congr {F F' : M → ℝ} {x : M} (h : F =ᶠ[𝓝 x] F') :
    Manifold.differential (𝓡 3) F x = Manifold.differential (𝓡 3) F' x :=
  Manifold.extDeriv_congr_of_eventuallyEq (h.mono fun y hy => by
    rw [Manifold.functionForm, Manifold.functionForm, hy])

theorem differential_eq_zero {F : M → ℝ} {x : M} (h : x ∉ tsupport F) :
    Manifold.differential (𝓡 3) F x = 0 := by
  rw [differential_congr (notMem_tsupport_iff_eventuallyEq.1 h)]
  refine ContinuousAlternatingMap.ext_fin_one fun v => ?_
  exact (Manifold.differential_apply mdifferentiableAt_const v).trans
    (DFunLike.congr_fun (mfderiv_const (c := (0 : ℝ))) v)

variable [T2Space M]
  {l : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hl : Manifold.IsSmoothForm (𝓡 3) l)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {e : M → E}
  (he : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ e)
  (hei : ∀ x, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, E) e x))
include hl he hei

/-- A one-form cancelled near one point. -/
theorem exists_differential_eq_at_point {p : M} {W : Set M} (hW : W ∈ 𝓝 p)
    (hd : ∀ x ∈ W, Manifold.extDeriv (𝓡 3) l x = 0) {η : ℝ} (hη : 0 < η) :
    ∃ F : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ F ∧ tsupport F ⊆ W ∧
      (∀ᶠ x in 𝓝 p, Manifold.differential (𝓡 3) F x = l x) ∧
      ∀ x (v : Space), |l x ![v] - Manifold.differential (𝓡 3) F x ![v]| ≤
        |l x ![v]| + η * ‖differential (𝓡 3) 𝓘(ℝ, E) e x v‖ := by
  set φ := chartAt Space p with hφdef
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M := IsManifold.chart_mem_maximalAtlas p
  set c := φ p
  obtain ⟨R, hR, hRW⟩ : ∃ R > 0, Metric.closedBall c R ⊆ φ.target ∩ φ.symm ⁻¹' W := by
    refine Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem
      (φ.open_target.mem_nhds (mem_chart_target Space p)) ?_)
    exact (φ.continuousAt_symm (mem_chart_target Space p)).preimage_mem_nhds
      (by rwa [φ.left_inv (mem_chart_source Space p)])
  -- a map of space that is the inverse of the chart near the point
  let b : ContDiffBump c := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  set ret : Space → Space := fun y => c + b y • (y - c)
  have hret : ContDiff ℝ ∞ ret :=
    contDiff_const.add (b.contDiff.smul (contDiff_id.sub contDiff_const))
  have hretR : ∀ y, ret y ∈ Metric.closedBall c R := fun y => by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg b.nonneg]
    by_cases hy : y ∈ Metric.ball c R
    · exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans
        (mem_ball_iff_norm.1 hy).le
    · rw [b.zero_of_le_dist (not_lt.1 hy), zero_mul]
      exact hR.le
  set ψ : Space → M := fun y => φ.symm (ret y)
  have hψ : ContMDiff (𝓡 3) (𝓡 3) ∞ ψ := fun y =>
    ((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
      (φ.open_target.mem_nhds (hRW (hretR y)).1)).comp y hret.contMDiff.contMDiffAt
  have hψφ : ∀ y ∈ Metric.closedBall c (R / 2), ψ y = φ.symm y := fun y hy => by
    simp only [ψ, ret]
    rw [b.one_of_mem_closedBall hy, one_smul, add_sub_cancel]
  -- the form in the chart
  set a : Space → Space →L[ℝ] ℝ := fun y =>
    (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).symm (reading ψ l y)
  have ha : ContDiff ℝ ∞ a := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Space)
    (F := ℝ) (0 : Fin 1)).symm.contDiff.comp (contDiff_reading hψ hl)
  have hav : ∀ y (v : Space), a y v = reading ψ l y ![v] := fun y v => by
    refine congrArg (reading ψ l y) (funext fun j => ?_)
    fin_cases j
    rfl
  have had : ∀ y ∈ Metric.ball c (R / 2), ∀ v w, fderiv ℝ a y v w = fderiv ℝ a y w v :=
    fun y hy v w => by
      have h1 := Manifold.extDeriv_oneForm_apply
        ((contDiff_reading hψ hl).differentiable (by simp) y) v w
      have h2 : Manifold.extDeriv (𝓡 3) (reading ψ l) y ![v, w] = 0 := by
        rw [show Manifold.extDeriv (𝓡 3) (reading ψ l) = _ from Manifold.extDeriv_pullback hl hψ,
          Manifold.pullback_apply, hd _ (hψφ y (Metric.ball_subset_closedBall hy) ▸ (hRW
            (Metric.closedBall_subset_closedBall (half_le_self hR.le)
              (Metric.ball_subset_closedBall hy))).2)]
        rfl
      have h3 v w : fderiv ℝ (fun y => reading ψ l y ![w]) y v = fderiv ℝ a y v w := by
        simp only [← hav]
        rw [fderiv_clm_apply (ha.differentiable (by simp) y) (differentiableAt_const w)]
        simp
      rw [h3, h3] at h1
      exact (sub_eq_zero.1 (h1.symm.trans h2))
  have hφd : ∀ x ∈ φ.source, MDifferentiableAt (𝓡 3) (𝓡 3) φ x := fun x hx =>
    (contMDiffAt_of_mem_maximalAtlas hφ hx).mdifferentiableAt (by simp)
  have hψd : ∀ y, MDifferentiableAt (𝓡 3) (𝓡 3) ψ y := fun y => hψ.mdifferentiableAt (by simp)
  have hinv : ∀ y ∈ Metric.ball c (R / 2), ψ y ∈ φ.source ∧ φ (ψ y) = y := fun y hy => by
    have h1 := (hRW (Metric.closedBall_subset_closedBall (half_le_self hR.le)
      (Metric.ball_subset_closedBall hy))).1
    rw [hψφ y (Metric.ball_subset_closedBall hy)]
    exact ⟨φ.map_target h1, φ.right_inv h1⟩
  have hφψ : ∀ y ∈ Metric.ball c (R / 2), ∀ v : Space,
      differential (𝓡 3) (𝓡 3) φ (ψ y) (differential (𝓡 3) (𝓡 3) ψ y v) = v := fun y hy v => by
    have h1 := mfderiv_comp y (hφd _ (hinv y hy).1) (hψd y)
    have h2 : φ ∘ ψ =ᶠ[𝓝 y] id := eventually_of_mem (Metric.isOpen_ball.mem_nhds hy)
      fun z hz => (hinv z hz).2
    rw [h2.mfderiv_eq, mfderiv_id] at h1
    exact (DFunLike.congr_fun h1 v).symm
  have heψ : ∀ y (v : Space), fderiv ℝ (e ∘ ψ) y v =
      differential (𝓡 3) 𝓘(ℝ, E) e (ψ y) (differential (𝓡 3) (𝓡 3) ψ y v) := fun y v => by
    rw [← mfderiv_eq_fderiv, mfderiv_comp y (he.mdifferentiableAt (by simp)) (hψd y)]
    rfl
  have hRR : Metric.closedBall c (R / 2 / 2) ⊆ Metric.ball c (R / 2) :=
    Metric.closedBall_subset_ball (half_lt_self (half_pos hR))
  obtain ⟨C, hC, hCe⟩ := exists_forall_norm_le (he.comp hψ).contDiff
    (isCompact_closedBall c (R / 2 / 2)) fun y hy v w h => by
      rw [heψ, heψ] at h
      rw [← hφψ y (hRR hy) v, ← hφψ y (hRR hy) w]
      exact congrArg _ (hei _ h)
  obtain ⟨G, hG, hGs, hGa, hGη⟩ :=
    exists_primitive_at_point (half_pos hR) ha had (show 0 < η / C by positivity)
  -- the function
  set K : Set M := φ.symm '' Metric.closedBall c (R / 2 / 2)
  have hKt : Metric.closedBall c (R / 2 / 2) ⊆ φ.target := fun y hy =>
    (hRW (Metric.closedBall_subset_closedBall (by linarith) hy)).1
  have hK : IsClosed K := ((isCompact_closedBall c _).image_of_continuousOn
    (φ.continuousOn_symm.mono hKt)).isClosed
  set F : M → ℝ := φ.source.indicator fun x => G (φ x)
  have hF : ∀ x ∈ φ.source, F =ᶠ[𝓝 x] G ∘ φ := fun x hx =>
    eventually_of_mem (φ.open_source.mem_nhds hx) fun z hz => indicator_of_mem hz _
  have hFK : tsupport F ⊆ K := closure_minimal (fun x hx => by
    have h1 : x ∈ φ.source := mem_of_indicator_ne_zero hx
    rw [Function.mem_support, (hF x h1).self_of_nhds] at hx
    exact ⟨φ x, hGs (subset_tsupport _ hx), φ.left_inv h1⟩) hK
  have hFs : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ F := contMDiff_of_tsupport fun x hx => by
    obtain ⟨y, hy, rfl⟩ := hFK hx
    have h1 := φ.map_target (hKt hy)
    exact (hG.contMDiff.contMDiffAt.comp _ (contMDiffAt_of_mem_maximalAtlas hφ h1))
      |>.congr_of_eventuallyEq (hF _ h1)
  have hFd : ∀ x ∈ φ.source, ∀ v : Space, Manifold.differential (𝓡 3) F x ![v] =
      fderiv ℝ G (φ x) (differential (𝓡 3) (𝓡 3) φ x v) := fun x hx v => by
    refine (Manifold.differential_apply (hFs.mdifferentiableAt (by simp)) v).trans ?_
    rw [(hF x hx).mfderiv_eq, mfderiv_comp x (hG.contMDiff.mdifferentiableAt (by simp)) (hφd x hx),
      mfderiv_eq_fderiv]
    rfl
  have hψx : ∀ x ∈ φ.source, φ x ∈ Metric.ball c (R / 2) → ψ (φ x) = x ∧ ∀ v : Space,
      differential (𝓡 3) (𝓡 3) ψ (φ x) (differential (𝓡 3) (𝓡 3) φ x v) = v := fun x hx hxR => by
    have h1 : ψ ∘ φ =ᶠ[𝓝 x] id := by
      filter_upwards [φ.open_source.mem_nhds hx, (φ.continuousAt hx).eventually
        (Metric.isOpen_ball.mem_nhds hxR)] with z hz hzR
      exact (hψφ _ (Metric.ball_subset_closedBall hzR)).trans (φ.left_inv hz)
    have h2 := mfderiv_comp x (hψd (φ x)) (hφd x hx)
    rw [h1.mfderiv_eq, mfderiv_id] at h2
    exact ⟨h1.self_of_nhds, fun v => (DFunLike.congr_fun h2 v).symm⟩
  have hla : ∀ x ∈ φ.source, φ x ∈ Metric.ball c (R / 2) → ∀ v : Space,
      l x ![v] = a (φ x) (differential (𝓡 3) (𝓡 3) φ x v) := fun x hx hxR v => by
    have h1 : ∀ {x x' : M} {v v' : Space}, x = x' → v = v' → l x ![v] = l x' ![v'] := by
      rintro x _ v _ rfl rfl
      rfl
    rw [hav, reading_apply]
    refine (h1 (hψx x hx hxR).1.symm ((hψx x hx hxR).2 v).symm).trans (congrArg (l _) ?_)
    funext j
    fin_cases j
    rfl
  refine ⟨F, hFs, fun x hx => ?_, ?_, fun x v => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := hFK hx
    exact (hRW (Metric.closedBall_subset_closedBall (by linarith) hy)).2
  · have h1 := (φ.continuousAt (mem_chart_source Space p)).eventually
      (hGa.and (Metric.ball_mem_nhds c (half_pos hR)))
    filter_upwards [h1, φ.open_source.mem_nhds (mem_chart_source Space p)] with x hx hxs
    refine ContinuousAlternatingMap.ext_fin_one fun v => ?_
    exact (hFd x hxs v).trans ((DFunLike.congr_fun hx.1 _).trans (hla x hxs hx.2 v).symm)
  · by_cases hx : x ∈ tsupport F
    · obtain ⟨y, hy, rfl⟩ := hFK hx
      have h1 := φ.map_target (hKt hy)
      have h2 := φ.right_inv (hKt hy)
      have h3 := h2.symm ▸ hRR hy
      have h4 := hCe y hy (differential (𝓡 3) (𝓡 3) φ (φ.symm y) v)
      have h5 := (hψx _ h1 h3).2 v
      rw [h2] at h5
      rw [heψ, h5, hψφ y (Metric.ball_subset_closedBall (hRR hy))] at h4
      rw [hla _ h1 h3, hFd _ h1]
      refine (hGη _ _).trans (add_le_add_right ?_ _)
      rw [div_mul_eq_mul_div, div_le_iff₀ hC]
      nlinarith
    · have h1 : 0 ≤ η * ‖differential (𝓡 3) 𝓘(ℝ, E) e x v‖ := by positivity
      simpa [differential_eq_zero hx] using h1

/-- **A one-form cancelled near finitely many points** near which it is closed. -/
theorem exists_differential_eq_near {Z : Set M} (hZ : Z.Finite) {W : Set M} (hW : IsOpen W)
    (hZW : Z ⊆ W) (hd : ∀ x ∈ W, Manifold.extDeriv (𝓡 3) l x = 0) {η : ℝ} (hη : 0 < η) :
    ∃ F : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ F ∧ tsupport F ⊆ W ∧
      (∀ p ∈ Z, ∀ᶠ x in 𝓝 p, Manifold.differential (𝓡 3) F x = l x) ∧
      ∀ x (v : Space), |l x ![v] - Manifold.differential (𝓡 3) F x ![v]| ≤
        |l x ![v]| + η * ‖differential (𝓡 3) 𝓘(ℝ, E) e x v‖ := by
  induction Z, hZ using Set.Finite.induction_on generalizing W with
  | empty =>
    refine ⟨0, contMDiff_const, by simp, by simp, fun x v => ?_⟩
    have h1 : 0 ≤ η * ‖differential (𝓡 3) 𝓘(ℝ, E) e x v‖ := by positivity
    simpa [differential_eq_zero (F := (0 : M → ℝ)) (x := x) (by simp)] using h1
  | @insert p Z hp hZ ih =>
    obtain ⟨U, V, hU, hV, hpU, hZV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
      (isCompact_singleton (x := p)) hZ.isCompact (disjoint_singleton_left.2 hp)
    obtain ⟨F₁, h1, h2, h3, h4⟩ := ih (hW.inter hV)
      (subset_inter ((subset_insert p Z).trans hZW) hZV) fun x hx => hd x hx.1
    obtain ⟨F₂, h5, h6, h7, h8⟩ := exists_differential_eq_at_point hl he hei (p := p)
      ((hW.inter hU).mem_nhds ⟨hZW (mem_insert p Z), hpU rfl⟩) (fun x hx => hd x hx.1) hη
    have h9 : ∀ x ∉ tsupport F₁, Manifold.differential (𝓡 3) (F₁ + F₂) x =
        Manifold.differential (𝓡 3) F₂ x := fun x hx => differential_congr (by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
      simp [hy])
    have h10 : ∀ x ∉ tsupport F₂, Manifold.differential (𝓡 3) (F₁ + F₂) x =
        Manifold.differential (𝓡 3) F₁ x := fun x hx => differential_congr (by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
      simp [hy])
    refine ⟨F₁ + F₂, h1.add h5, (tsupport_add F₁ F₂).trans (union_subset
      (h2.trans inter_subset_left) (h6.trans inter_subset_left)), ?_, fun x v => ?_⟩
    · rintro q (rfl | hq)
      · filter_upwards [h7, hU.mem_nhds (hpU rfl)] with x hx hxU
        rw [h9 x fun h => disjoint_left.1 hUV hxU (h2 h).2, hx]
      · filter_upwards [h3 q hq, hV.mem_nhds (hZV hq)] with x hx hxV
        rw [h10 x fun h => disjoint_left.1 hUV (h6 h).2 hxV, hx]
    · by_cases hx : x ∈ tsupport F₁
      · rw [h10 x fun h => disjoint_left.1 hUV (h6 h).2 (h2 hx).2]
        exact h4 x v
      · rw [h9 x hx]
        exact h8 x v

end FurtherProofs.TautFoliation

end

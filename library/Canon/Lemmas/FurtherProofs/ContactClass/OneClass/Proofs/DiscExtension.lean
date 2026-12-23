/-
Embeddings of surfaces extend over discs.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Baer.Proofs.DiscExtension
import Canon.Lemmas.Jordan.AnnulusFilling
import Canon.Lemmas.Jordan.CutCompletion
import Canon.Lemmas.Manifold.CutSurgeryModel
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.Manifold.PartialDiffeomorphInjOn
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph

/-!
# Extension of an embedding over a disc

An embedding of a connected part of a surface extends over a disc that the part surrounds, if it
carries the collar of the disc into a disc of the target and leaves this disc somewhere.

## Main results

* `FurtherProofs.exists_extension_of_annulus`: the extension over a round disc of the plane.
* `FurtherProofs.exists_extension_over_disc`: the extension on a surface.
-/

open Set Function Filter Complex Metric Jordan
open scoped Topology ContDiff Manifold Real

noncomputable section

namespace FurtherProofs

/-- The round circle is a smooth curve. -/
theorem isCurveAt_sphere {ρ : ℝ} (hρ : 0 < ρ) {p : ℂ} (hp : p ∈ sphere (0 : ℂ) ρ) :
    PlaneCurve.IsCurveAt (sphere 0 ρ) p := by
  have h : HasFDerivAt (fun z : ℂ => ‖z‖ ^ 2 - ρ ^ 2) (2 • innerSL ℝ p) p :=
    ((hasStrictFDerivAt_norm_sq p).hasFDerivAt).sub_const _
  refine ⟨univ, fun z => ‖z‖ ^ 2 - ρ ^ 2, isOpen_univ, mem_univ p,
    ((contDiff_norm_sq ℝ).sub contDiff_const).contDiffOn, fun h0 => ?_, ?_⟩
  · rw [h.fderiv] at h0
    have := DFunLike.congr_fun h0 p
    simp [mem_sphere_zero_iff_norm.1 hp, hρ.ne'] at this
  · ext z
    simp [sub_eq_zero, sq_eq_sq₀ (norm_nonneg z) hρ.le]

/-- Injective local diffeomorphisms carry smooth curves to smooth curves. -/
theorem isCurveAt_image {g : ℂ → ℂ} {W J : Set ℂ} (hW : IsOpen W)
    (hg : ∀ z ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g z) (hgi : InjOn g W) (hJ : J ⊆ W)
    {p : ℂ} (hp : p ∈ J) (h : PlaneCurve.IsCurveAt J p) : PlaneCurve.IsCurveAt (g '' J) (g p) := by
  obtain ⟨Φ, hs, ht, he⟩ := Manifold.exists_partialDiffeomorph_of_injOn hg hgi hW
  obtain ⟨U, f, hU, hpU, hf, hd, hJU⟩ := h
  have hsy : ∀ z ∈ W, Φ.symm (g z) = z := fun z hz => he ▸ Φ.left_inv (hs ▸ hz)
  have hsm : ContDiffOn ℝ ∞ Φ.symm (g '' W) := ht ▸ Φ.contMDiffOn_invFun.contDiffOn
  have hO : IsOpen (g '' (U ∩ W)) := by
    have := Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source (hU.inter hW)
      (inter_subset_right.trans hs.ge)
    exact he ▸ this
  have hf' : ContDiffOn ℝ ∞ (fun w => f (Φ.symm w)) (g '' (U ∩ W)) :=
    hf.comp (hsm.mono (image_mono inter_subset_right)) (by
      rintro _ ⟨z, hz, rfl⟩
      exact (hsy z hz.2).symm ▸ hz.1)
  refine ⟨_, fun w => f (Φ.symm w), hO, mem_image_of_mem g ⟨hpU, hJ hp⟩, hf', fun h0 => hd ?_, ?_⟩
  · have h1 := ((hf'.contDiffAt (hO.mem_nhds (mem_image_of_mem g ⟨hpU, hJ hp⟩))).differentiableAt
      (by simp)).hasFDerivAt
    have h2 := ((hg p (hJ hp)).contMDiffAt.contDiffAt.differentiableAt (by simp)).hasFDerivAt
    rw [h0] at h1
    have h3 := (h1.comp p h2).congr_of_eventuallyEq (f₁ := f) (by
      filter_upwards [hW.mem_nhds (hJ hp)] with z hz
      rw [comp_apply, hsy z hz])
    rw [h3.fderiv, ContinuousLinearMap.zero_comp]
  · ext w
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, y, hy, hyz⟩
      obtain rfl := hgi hy.2 (hJ hz) hyz
      refine ⟨?_, y, hy, rfl⟩
      have : y ∈ {z | f z = 0} ∩ U := hJU ▸ ⟨hz, hy.1⟩
      exact (congrArg f (hsy y hy.2)).trans this.1
    · rintro ⟨h, y, hy, rfl⟩
      have : y ∈ J ∩ U := hJU ▸ ⟨(congrArg f (hsy y hy.2)).symm.trans h, hy.1⟩
      exact ⟨mem_image_of_mem g this.1, mem_image_of_mem g hy⟩

/-- An injective local diffeomorphism of an annulus whose outer side goes to the outside extends
over the disc. -/
theorem exists_extension_of_annulus {g : ℂ → ℂ} {r ρ : ℝ} (hr : 0 ≤ r) (hρ : ρ ∈ Ioo r 1)
    (hg : ∀ z : ℂ, r < ‖z‖ → ‖z‖ < 1 → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g z)
    (hgi : InjOn g {z | r < ‖z‖ ∧ ‖z‖ < 1})
    (hout : ∀ z : ℂ, ρ < ‖z‖ → ‖z‖ < 1 → g z ∈ outside (g '' sphere 0 ρ)) :
    ∃ H : ℂ → ℂ, ContinuousOn H (closedBall 0 ρ) ∧
      H '' closedBall 0 ρ = cell (g '' sphere 0 ρ) ∧ InjOn H (closedBall 0 ρ) ∧
        (∀ z ∈ ball (0 : ℂ) ρ, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ H z) ∧
          ∀ᶠ z in 𝓝ˢ (sphere 0 ρ), H z = g z := by
  have hρ0 : 0 < ρ := hr.trans_lt hρ.1
  set W : Set ℂ := {z | r < ‖z‖ ∧ ‖z‖ < 1} with hW
  have hWo : IsOpen W := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hJW : sphere (0 : ℂ) ρ ⊆ W := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨hz ▸ hρ.1, hz ▸ hρ.2⟩
  let γ : Circle → ℂ := fun u => ρ * u
  have hγ : Continuous γ := by fun_prop
  have hγi : Injective γ := fun u v h => Subtype.ext (mul_left_cancel₀ (by simpa using hρ0.ne') h)
  have hγn : ∀ u, ‖γ u‖ = ρ := fun u => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hρ0.le]
  have hγr : range γ = sphere 0 ρ := by
    refine Subset.antisymm (range_subset_iff.2 fun u => mem_sphere_zero_iff_norm.2 (hγn u))
      fun z hz => ?_
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨⟨z / ρ, mem_sphere_zero_iff_norm.2 (by simp [hz, abs_of_pos hρ0, hρ0.ne'])⟩,
      mul_div_cancel₀ _ (by simpa using hρ0.ne')⟩
  have hgc : ContinuousOn g W := fun z hz =>
    (hg z hz.1 hz.2).contMDiffAt.continuousAt.continuousWithinAt
  have hγr' : range (g ∘ γ) = g '' sphere 0 ρ := by rw [range_comp, hγr]
  have hγm : ∀ u, γ u ∈ W := fun u => hJW (hγr ▸ mem_range_self u)
  have hinj : ∀ z ∈ W, Injective (fderiv ℝ g z) := fun z hz =>
    mfderiv_eq_fderiv (𝕜 := ℝ) (f := g) (x := z) ▸ ((hg z hz.1 hz.2).bijective_mfderiv (by simp)).1
  have hz₀ : (ρ : ℂ) ∈ sphere (0 : ℂ) ρ := by simp [abs_of_pos hρ0]
  have hfr : ∃ᶠ z in 𝓝 (ρ : ℂ), z ∈ outside (sphere 0 ρ) ∧ g z ∈ outside (g '' sphere 0 ρ) := by
    have h : (ρ : ℂ) ∈ closure (closedBall (0 : ℂ) ρ)ᶜ := by
      rw [← frontier_closedBall _ hρ0.ne', frontier_eq_closure_inter_closure] at hz₀
      exact hz₀.2
    refine ((mem_closure_iff_frequently.1 h).and_eventually
      (hWo.mem_nhds (hJW hz₀))).mono fun z ⟨h₁, h₂⟩ => ⟨?_, hout z ?_ h₂.2⟩
    · rwa [← compl_cell, cell_sphere hρ0]
    · simpa using h₁
  obtain ⟨H, h₁, h₂, h₃, h₄⟩ := FloerTheory.BorderedUniqueness.Baer.exists_disc_extension hγ hγi
    (hgc.comp_continuous hγ hγm) (fun u v h => hγi (hgi (hγm u) (hγm v) h))
    (fun p hp => hγr ▸ isCurveAt_sphere hρ0 (hγr ▸ hp)) (by
      rw [hγr']
      rintro _ ⟨z, hz, rfl⟩
      exact isCurveAt_image hWo (fun z hz => hg z hz.1 hz.2) hgi hJW hz (isCurveAt_sphere hρ0 hz))
    (F := g) hWo (hγr ▸ hJW) (fun z hz => ⟨(hg z hz.1 hz.2).contMDiffAt.contDiffAt, hinj z hz⟩)
    (hγr ▸ hgi.mono hJW) (by rw [hγr, hγr']) (hγr ▸ hz₀) (by rwa [hγr, hγr'])
  rw [hγr, inside_sphere hρ0] at h₂ h₃
  rw [hγr, cell_sphere hρ0] at h₁
  rw [hγr] at h₄
  rw [hγr'] at h₂
  have hHg : EqOn H g (sphere 0 ρ) := fun z hz => h₄.self_of_nhdsSet z hz
  refine ⟨H, h₁, ?_, ?_, fun z hz => ?_, h₄⟩
  · rw [← ball_union_sphere, image_union, h₂.image_eq, hHg.image_eq, cell]
  · rw [← ball_union_sphere, injOn_union sphere_disjoint_ball.symm]
    exact ⟨h₂.injOn, hHg.injOn_iff.2 (hgi.mono hJW), fun x hx y hy h =>
      (h₂.mapsTo hx).1 ⟨y, hy, (hHg hy).symm.trans h.symm⟩⟩
  · obtain ⟨h₅, h₆⟩ := h₃ z hz
    exact Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      (eventually_of_mem (isOpen_ball.mem_nhds hz) fun y hy => (h₃ y hy).1)
      (h₅.differentiableAt (by simp)).hasFDerivAt
      ⟨h₆, (LinearMap.injective_iff_surjective (f := (fderiv ℝ H z).toLinearMap)).1 h₆⟩


/-- What holds near the unit circle holds on a collar. -/
theorem exists_radius_of_eventually {P : ℂ → Prop} (h : ∀ᶠ z in 𝓝ˢ (sphere (0 : ℂ) 1), P z) :
    ∃ r ∈ Ico (0 : ℝ) 1, ∀ z, r < ‖z‖ → ‖z‖ ≤ 1 → P z := by
  obtain ⟨δ, hδ, h⟩ := (hasBasis_nhdsSet_thickening (isCompact_sphere (0 : ℂ) 1)).eventually_iff.1 h
  refine ⟨max 0 (1 - δ), ⟨le_max_left _ _, max_lt one_pos (sub_lt_self _ hδ)⟩, fun z hz hz1 =>
    h (mem_thickening_iff.2 ⟨z / ‖z‖, ?_, ?_⟩)⟩
  · have : ‖z‖ ≠ 0 := ((le_max_left _ _).trans_lt hz).ne'
    simp [this]
  · have h0 : 0 < ‖z‖ := (le_max_left _ _).trans_lt hz
    have h1 : 1 - δ < ‖z‖ := (le_max_right _ _).trans_lt hz
    have h2 : z - z / ‖z‖ = (z / ‖z‖) * ((‖z‖ - 1 : ℝ) : ℂ) := by
      have : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
      push_cast
      field_simp
    rw [dist_eq_norm, h2, norm_mul, norm_div, norm_real, norm_norm, div_self h0.ne', one_mul,
      norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith

/-- A half-open round annulus is connected. -/
theorem isPreconnected_annulus {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsPreconnected {z : ℂ | ρ < ‖z‖ ∧ ‖z‖ ≤ 1} := by
  have h : IsPreconnected (sphere (0 : ℂ) 1) :=
    isPreconnected_sphere (by simp [rank_real_complex]) 0 1
  convert ((isPreconnected_Ioc (a := ρ) (b := (1 : ℝ))).prod h).image (fun p => (p.1 : ℂ) * p.2)
    (by fun_prop) using 1
  ext z
  constructor
  · intro hz
    have h0 : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (hρ.trans_lt hz.1).ne'
    exact ⟨(‖z‖, z / ‖z‖), ⟨hz, by simpa using h0⟩, mul_div_cancel₀ _ h0⟩
  · rintro ⟨⟨t, w⟩, ⟨ht, hw⟩, rfl⟩
    have : ‖(t : ℂ) * w‖ = t := by
      rw [norm_mul, mem_sphere_zero_iff_norm.1 hw, mul_one,
        Complex.norm_of_nonneg (hρ.trans ht.1.le)]
    rwa [mem_ofPred, this]

/-- A connected set whose image misses the boundary of a closed set and is not inside it misses the
closed set. -/
theorem disjoint_image_of_isPreconnected {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {S : Set X} (hS : IsPreconnected S) (hf : ContinuousOn f S) {K I J : Set Y}
    (hK : IsClosed K) (hI : IsOpen I) (hKI : K = I ∪ J) (hJ : Disjoint (f '' S) J)
    (hn : ¬ f '' S ⊆ K) : Disjoint (f '' S) K := by
  rw [← subset_compl_iff_disjoint_right]
  obtain ⟨y, hy, hyK⟩ := not_subset.1 hn
  refine (hS.image f hf).subset_left_of_subset_union hK.isOpen_compl hI ?_ (fun x hx => ?_)
    ⟨y, hy, hyK⟩
  · exact disjoint_compl_left.mono_right (hKI ▸ subset_union_left)
  · by_cases h : x ∈ K
    · exact Or.inr ((hKI ▸ h).resolve_right fun h => hJ.le_bot ⟨hx, h⟩)
    · exact Or.inl h

/-- **An embedding of a connected part of a surface extends over a disc** `G` that the part
surrounds, if it carries the collar of the disc into a disc `D` of the target and leaves `D`
somewhere. -/
theorem exists_extension_over_disc {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] {f : X → Y} {O N : Set X} (hO : IsOpen O)
    (hf : ∀ x ∈ O, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f x) (hfi : InjOn f O)
    (hN : IsConnected N) (hNO : N ⊆ O) {G : ℂ → X}
    (hG : ContinuousOn G (closedBall 0 1)) (hGi : InjOn G (closedBall 0 1))
    (hGs : ∀ z ∈ ball (0 : ℂ) 1, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ G z)
    (hNG : Disjoint N (G '' ball 0 1)) (hGN : G '' sphere 0 1 ⊆ N) {D : ℂ → Y} {R : ℝ}
    (hD : ∀ z ∈ ball (0 : ℂ) R, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ D z)
    (hDi : InjOn D (ball 0 R))
    (hin : ∀ᶠ z in 𝓝ˢ (sphere (0 : ℂ) 1), z ∈ ball 0 1 → f (G z) ∈ D '' ball 0 R)
    (hout : ¬ f '' N ⊆ D '' ball 0 R) :
    ∃ φ : X → Y, (∀ x ∈ N ∪ G '' ball 0 1, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ φ x) ∧
      InjOn φ (N ∪ G '' ball 0 1) ∧ ∀ᶠ x in 𝓝ˢ N, φ x = f x := by
  classical
  -- a collar
  obtain ⟨r, hr, hrO⟩ : ∃ r ∈ Ico (0 : ℝ) 1, ∀ z : ℂ, r < ‖z‖ → ‖z‖ ≤ 1 →
      G z ∈ O ∧ (‖z‖ < 1 → f (G z) ∈ D '' ball 0 R) := by
    obtain ⟨U, hU, hUO⟩ := (continuousOn_iff'.1 hG) O hO
    have h1 : ∀ᶠ z in 𝓝ˢ (sphere (0 : ℂ) 1), z ∈ U := hU.mem_nhdsSet.2 fun z hz =>
      (hUO ▸ ⟨hNO (hGN (mem_image_of_mem G hz)), sphere_subset_closedBall hz⟩ :
        z ∈ U ∩ closedBall 0 1).1
    obtain ⟨r, hr, h⟩ := exists_radius_of_eventually (h1.and hin)
    refine ⟨r, hr, fun z hz hz1 => ⟨?_, fun h2 => (h z hz hz1).2 (mem_ball_zero_iff.2 h2)⟩⟩
    exact (hUO.symm ▸ ⟨(h z hz hz1).1, mem_closedBall_zero_iff.2 hz1⟩ :
      z ∈ G ⁻¹' O ∩ closedBall 0 1).1
  obtain ⟨ρ, hρ⟩ := exists_between hr.2
  have hρ0 : 0 < ρ := hr.1.trans_lt hρ.1
  obtain ⟨ΦG, hGs', hGt, hGe⟩ := Manifold.exists_partialDiffeomorph_of_injOn hGs
    (hGi.mono ball_subset_closedBall) isOpen_ball
  obtain ⟨ΦD, hDs, hDt, hDe⟩ := Manifold.exists_partialDiffeomorph_of_injOn hD hDi isOpen_ball
  have hGsy : ∀ z ∈ ball (0 : ℂ) 1, ΦG.symm (G z) = z := fun z hz => hGe ▸ ΦG.left_inv (hGs' ▸ hz)
  have hDsy : ∀ y ∈ D '' ball 0 R, D (ΦD.symm y) = y := fun y hy =>
    (congrFun hDe _).symm.trans (ΦD.right_inv (hDt ▸ hy))
  have hDsm : ∀ y ∈ D '' ball 0 R, ΦD.symm y ∈ ball (0 : ℂ) R := fun y hy =>
    hDs ▸ ΦD.map_target (hDt ▸ hy)
  -- the collar in the target's disc
  set g : ℂ → ℂ := fun z => ΦD.symm (f (G z)) with hg
  have hgD : ∀ z : ℂ, r < ‖z‖ → ‖z‖ < 1 → D (g z) = f (G z) := fun z h1 h2 =>
    hDsy _ ((hrO z h1 h2.le).2 h2)
  have hgm : ∀ z : ℂ, r < ‖z‖ → ‖z‖ < 1 → g z ∈ ball (0 : ℂ) R := fun z h1 h2 =>
    hDsm _ ((hrO z h1 h2.le).2 h2)
  have hgl : ∀ z : ℂ, r < ‖z‖ → ‖z‖ < 1 → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g z :=
    fun z h1 h2 => IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _
      (hGs z (mem_ball_zero_iff.2 h2)) (hf _ (hrO z h1 h2.le).1))
      (ΦD.symm.isLocalDiffeomorphAt _ _ _
        (show f (G z) ∈ ΦD.target from hDt ▸ (hrO z h1 h2.le).2 h2))
  have hgi : InjOn g {z | r < ‖z‖ ∧ ‖z‖ < 1} := fun z hz w hw h =>
    hGi (mem_closedBall_zero_iff.2 hz.2.le) (mem_closedBall_zero_iff.2 hw.2.le)
      (hfi (hrO z hz.1 hz.2.le).1 (hrO w hw.1 hw.2.le).1
        (by rw [← hgD z hz.1 hz.2, ← hgD w hw.1 hw.2, h]))
  have hsph : ∀ z ∈ sphere (0 : ℂ) ρ, r < ‖z‖ ∧ ‖z‖ < 1 := fun z hz =>
    mem_sphere_zero_iff_norm.1 hz ▸ hρ
  set J := g '' sphere 0 ρ with hJ'
  have hJ : IsJordanCurve J := by
    obtain ⟨γ, hγ, hγi, hγr⟩ := isJordanCurve_sphere hρ0
    have hγm : ∀ u, γ u ∈ sphere (0 : ℂ) ρ := fun u => hγr ▸ mem_range_self u
    refine ⟨g ∘ γ, continuous_iff_continuousAt.2 fun u => ?_, fun u v h =>
      hγi (hgi (hsph _ (hγm u)) (hsph _ (hγm v)) h), by rw [range_comp, hγr]⟩
    exact ((hgl _ (hsph _ (hγm u)).1 (hsph _ (hγm u)).2).contMDiffAt.continuousAt).comp
      hγ.continuousAt
  have hJR : J ⊆ ball 0 R := by
    rintro _ ⟨z, hz, rfl⟩
    exact hgm z (hsph z hz).1 (hsph z hz).2
  have hcR : cell J ⊆ ball 0 R := by
    rw [← compl_subset_compl, compl_cell]
    exact compl_ball_subset_outside hJ.isCompact hJR
  have hDc : ContinuousOn D (ball 0 R) := fun z hz =>
    (hD z hz).contMDiffAt.continuousAt.continuousWithinAt
  -- the outer part
  set S : Set X := N ∪ G '' {z | ρ < ‖z‖ ∧ ‖z‖ ≤ 1} with hS
  have hSO : S ⊆ O := by
    rintro x (hx | ⟨z, hz, rfl⟩)
    · exact hNO hx
    · exact (hrO z (hρ.1.trans hz.1) hz.2).1
  have hSp : IsPreconnected S := by
    refine hN.isPreconnected.union' ⟨G 1, hGN ⟨1, by simp, rfl⟩, 1, by simp [hρ.2], rfl⟩
      ((isPreconnected_annulus hρ0.le).image G (hG.mono fun z hz => mem_closedBall_zero_iff.2 hz.2))
  have hSG : ∀ z : ℂ, ‖z‖ ≤ ρ → G z ∉ S := by
    rintro z hz (h | ⟨w, hw, h⟩)
    · exact hNG.le_bot ⟨h, z, mem_ball_zero_iff.2 (hz.trans_lt hρ.2), rfl⟩
    · obtain rfl := hGi (mem_closedBall_zero_iff.2 hw.2)
        (mem_closedBall_zero_iff.2 (hz.trans hρ.2.le)) h
      exact hw.1.not_ge hz
  have hSK : Disjoint (f '' S) (D '' cell J) := by
    refine disjoint_image_of_isPreconnected hSp
      (fun x hx => (hf x (hSO hx)).contMDiffAt.continuousAt.continuousWithinAt)
      (hJ.isCompact_cell.image_of_continuousOn (hDc.mono hcR)).isClosed (I := D '' inside J)
      (J := D '' J) ?_ (by rw [← image_union, cell]) ?_ fun h => hout
        ((image_mono subset_union_left).trans (h.trans (image_mono hcR)))
    · exact hDe ▸ ΦD.toOpenPartialHomeomorph.isOpen_image_of_subset_source hJ.isOpen_inside
        (hDs ▸ (inside_subset_cell J).trans hcR)
    · rw [disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨_, ⟨z, hz, rfl⟩, h⟩
      rw [hgD z (hsph z hz).1 (hsph z hz).2] at h
      exact hSG z (mem_sphere_zero_iff_norm.1 hz).le
        (hfi (hrO z (hsph z hz).1 (hsph z hz).2.le).1 (hSO hx) h ▸ hx)
  obtain ⟨H, hHc, hHi, hHj, hHl, hHg⟩ := exists_extension_of_annulus hr.1 hρ hgl hgi
    fun z h1 h2 => by
      rw [← compl_cell]
      exact fun h => hSK.le_bot ⟨mem_image_of_mem f (Or.inr ⟨z, ⟨h1, h2.le⟩, rfl⟩), g z, h,
        hgD z (hρ.1.trans h1) h2⟩
  -- the extension
  set K : Set X := G '' closedBall 0 ρ with hK
  have hKb : closedBall (0 : ℂ) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ.2
  have hKc : IsClosed K := ((isCompact_closedBall (0 : ℂ) ρ).image_of_continuousOn
    (hG.mono (hKb.trans ball_subset_closedBall))).isClosed
  have hHR : ∀ z ∈ closedBall (0 : ℂ) ρ, H z ∈ cell J := fun z hz => hHi ▸ mem_image_of_mem H hz
  let φ : X → Y := fun x => if x ∈ K then D (H (ΦG.symm x)) else f x
  have hφK : ∀ z ∈ closedBall (0 : ℂ) ρ, φ (G z) = D (H z) := fun z hz =>
    (if_pos (mem_image_of_mem G hz)).trans (by rw [hGsy z (hKb hz)])
  have hφf : ∀ x ∉ K, φ x = f x := fun x hx => if_neg hx
  have hNK : N ⊆ Kᶜ := fun x hx h => hNG.le_bot ⟨hx, image_mono hKb h⟩
  refine ⟨φ, ?_, ?_, eventually_of_mem (hKc.isOpen_compl.mem_nhdsSet.2 hNK) hφf⟩
  · rintro _ (hx | ⟨z, hz, rfl⟩)
    · exact (hf _ (hNO hx)).congr_of_eventuallyEq
        (eventually_of_mem (hKc.isOpen_compl.mem_nhds (hNK hx)) hφf)
    rcases lt_or_ge ‖z‖ ρ with h | h
    · refine (IsLocalDiffeomorphAt.comp _ _ (ΦG.symm.isLocalDiffeomorphAt _ _ _
        (show G z ∈ ΦG.target from hGt ▸ mem_image_of_mem G hz)) (g := D ∘ H)
        ?_).congr_of_eventuallyEq ?_
      · rw [hGsy z hz]
        exact IsLocalDiffeomorphAt.comp _ _ (hHl z (mem_ball_zero_iff.2 h))
          (hD _ (hcR (hHR z (mem_closedBall_zero_iff.2 h.le))))
      · rw [EventuallyEq, ← (hGs z hz).map_nhds_eq', eventually_map]
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h)] with w hw
        rw [hφK w (ball_subset_closedBall hw), comp_apply, comp_apply,
          hGsy w (hKb (ball_subset_closedBall hw))]
    · have h1 := mem_ball_zero_iff.1 hz
      refine (hf _ (hrO z (hρ.1.trans_le h) h1.le).1).congr_of_eventuallyEq ?_
      rw [EventuallyEq, ← (hGs z hz).map_nhds_eq', eventually_map]
      have h2 : ∀ᶠ w in 𝓝 z, ‖w‖ ≤ ρ → H w = g w := by
        rcases h.eq_or_lt with h | h
        · exact ((eventually_nhdsSet_iff_forall.1 hHg) z (mem_sphere_zero_iff_norm.2 h.symm)).mono
            fun w hw _ => hw
        · exact (continuous_norm.continuousAt.eventually (lt_mem_nhds h)).mono
            fun w hw hw' => absurd hw' hw.not_ge
      filter_upwards [h2, isOpen_ball.mem_nhds hz,
        continuous_norm.continuousAt.eventually (lt_mem_nhds (hρ.1.trans_le h))] with w hw hw1 hw2
      by_cases h3 : ‖w‖ ≤ ρ
      · rw [hφK w (mem_closedBall_zero_iff.2 h3), hw h3, hgD w hw2 (mem_ball_zero_iff.1 hw1)]
      · refine hφf _ fun ⟨v, hv, hvw⟩ => h3 ?_
        rw [← hGi (ball_subset_closedBall (hKb hv)) (ball_subset_closedBall hw1) hvw]
        exact mem_closedBall_zero_iff.1 hv
  · have hKS : N ∪ G '' ball 0 1 ⊆ K ∪ S := by
      rintro _ (hx | ⟨z, hz, rfl⟩)
      · exact Or.inr (Or.inl hx)
      · rcases le_or_gt ‖z‖ ρ with h | h
        · exact Or.inl ⟨z, mem_closedBall_zero_iff.2 h, rfl⟩
        · exact Or.inr (Or.inr ⟨z, ⟨h, (mem_ball_zero_iff.1 hz).le⟩, rfl⟩)
    have hd : Disjoint K S := disjoint_left.2 fun _ ⟨z, hz, h⟩ =>
      h ▸ hSG z (mem_closedBall_zero_iff.1 hz)
    refine ((injOn_union hd).2 ⟨?_, ?_, ?_⟩).mono hKS
    · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
      rw [hφK z hz, hφK w hw] at h
      rw [hHj hz hw (hDi (hcR (hHR z hz)) (hcR (hHR w hw)) h)]
    · intro x hx y hy h
      rw [hφf x (disjoint_right.1 hd hx), hφf y (disjoint_right.1 hd hy)] at h
      exact hfi (hSO hx) (hSO hy) h
    · rintro _ ⟨z, hz, rfl⟩ y hy h
      rw [hφK z hz, hφf y (disjoint_right.1 hd hy)] at h
      exact hSK.le_bot ⟨mem_image_of_mem f hy, h ▸ mem_image_of_mem D (hHR z hz)⟩

end FurtherProofs

/-
A compact Stein domain has an atlas with potentials.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.Atlas
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.Potential
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.SeveralVariables

/-!
# Existence of atlases with potentials

Finitely many of the complex charts in which a strictly plurisubharmonic function is the sum of a
strictly convex function and the real part of a holomorphic function cover a compact Stein domain.
By compactness one constant bounds the functions, their derivatives and the changes of charts.

## Main results

* `FurtherProofs.ContactClass.eventually_transition`: changes of complex charts are uniformly
  Lipschitz on balls of a fixed size, with their derivatives.
* `FurtherProofs.ContactClass.nonempty_potentialAtlas`: a compact Stein domain has an atlas with
  potentials.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Manifold3

namespace FurtherProofs.ContactClass

/-- The first two derivatives of a function are bounded on a compact subset of an open set on which
the function is twice continuously differentiable. -/
theorem exists_norm_fderiv_le {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {U K : Set E}
    (hU : IsOpen U) (hf : ContDiffOn 𝕜 2 f U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C, ∀ b ∈ K, ‖fderiv 𝕜 f b‖ ≤ C ∧ ‖fderiv 𝕜 (fderiv 𝕜 f) b‖ ≤ C := by
  have h1 : ContDiffOn 𝕜 1 (fderiv 𝕜 f) U := hf.fderiv_of_isOpen hU le_rfl
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn (h1.continuousOn.mono hKU)
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn
    ((h1.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU)
  exact ⟨max C₁ C₂, fun b hb => ⟨(hC₁ b hb).trans (le_max_left _ _),
    (hC₂ b hb).trans (le_max_right _ _)⟩⟩

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {V : Type*} [TopologicalSpace V]
  [ChartedSpace E V] {φ ψ : OpenPartialHomeomorph V E} {ρ : V → ℝ}

/-- A complex chart is a chart of the underlying smooth real manifold. -/
theorem mem_maximalAtlas_real (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ω V) :
    φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ V := by
  have key {e : OpenPartialHomeomorph E E} (he : e ∈ contDiffGroupoid ω 𝓘(ℂ, E)) :
      e ∈ contDiffGroupoid ∞ 𝓘(ℝ, E) := by
    have h1 : ContDiffOn ℂ ω _ _ := he.1
    have h2 : ContDiffOn ℂ ω _ _ := he.2
    exact ⟨(h1.restrict_scalars ℝ).of_le le_top, (h2.restrict_scalars ℝ).of_le le_top⟩
  exact fun e he => ⟨key (hφ e he).1, key (hφ e he).2⟩

/-- A smooth real function is smooth in every complex chart. -/
theorem contDiffOn_comp_symm (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ω V)
    (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ) : ContDiffOn ℝ ∞ (ρ ∘ φ.symm) φ.target :=
  (hρ.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas
    (mem_maximalAtlas_real hφ))).contDiffOn

/-- The derivative of a smooth function in a complex chart vanishes only at its critical points. -/
theorem mfderiv_eq_zero_of_fderiv (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ω V)
    (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ) {b : E} (hb : b ∈ φ.target)
    (h : fderiv ℝ (ρ ∘ φ.symm) b = 0) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ (φ.symm b) = 0 := by
  have hx : φ.symm b ∈ φ.source := φ.map_target hb
  have h1 : ρ =ᶠ[𝓝 (φ.symm b)] (ρ ∘ φ.symm) ∘ φ := by
    filter_upwards [φ.open_source.mem_nhds hx] with y hy
    simp [φ.left_inv hy]
  have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ (φ.symm b) :=
    ((contMDiffOn_of_mem_maximalAtlas (mem_maximalAtlas_real hφ)).contMDiffAt
      (φ.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have h3 : DifferentiableAt ℝ (ρ ∘ φ.symm) (φ (φ.symm b)) := by
    rw [φ.right_inv hb]
    exact ((contDiffOn_comp_symm hφ hρ).contDiffAt (φ.open_target.mem_nhds hb)).differentiableAt
      (by simp)
  rw [h1.mfderiv_eq, mfderiv_comp _ h3.mdifferentiableAt h2, mfderiv_eq_fderiv, φ.right_inv hb, h]
  exact ContinuousLinearMap.zero_comp _

/-- The change of complex charts is holomorphic. -/
theorem contDiffOn_comp_symm_complex (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ω V)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ω V) :
    ContDiffOn ℂ ω (ψ ∘ φ.symm) (φ.target ∩ φ.symm ⁻¹' ψ.source) := by
  have h1 : ContDiffOn ℂ ω _ _ := (IsManifold.compatible_of_mem_maximalAtlas hφ hψ).1
  simpa [mfld_simps] using h1

/-- The change of complex charts that are onto a ball is, about the points that lie in the ball in
both charts, defined on balls of a fixed size and Lipschitz there, with its derivative. -/
theorem eventually_transition [T2Space V] [ProperSpace E]
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ω V) (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ω V)
    {r : ℝ} (hφr : closedBall 0 r ⊆ φ.target) (hψr : closedBall 0 r ⊆ ψ.target) :
    ∀ᶠ B : ℝ in atTop, ∀ x ∈ φ.source, x ∈ ψ.source → ‖φ x‖ ≤ r → ‖ψ x‖ ≤ r →
      ∀ b ∈ closedBall (φ x) B⁻¹, φ.symm b ∈ ψ.source ∧
        ‖ψ (φ.symm b) - ψ x‖ ≤ B * ‖b - φ x‖ ∧
          ‖fderiv ℂ (ψ ∘ φ.symm) b - fderiv ℂ (ψ ∘ φ.symm) (φ x)‖ ≤ B * ‖b - φ x‖ := by
  set W := φ.target ∩ φ.symm ⁻¹' ψ.source
  have hW : IsOpen W := φ.isOpen_inter_preimage_symm ψ.open_source
  have hT : ContDiffOn ℂ 2 (ψ ∘ φ.symm) W := (contDiffOn_comp_symm_complex hφ hψ).of_le le_top
  have hcomp {χ : OpenPartialHomeomorph V E} (hχ : closedBall 0 r ⊆ χ.target) :
      IsCompact (χ.symm '' closedBall 0 r) :=
    (isCompact_closedBall 0 r).image_of_continuousOn (χ.continuousOn_symm.mono hχ)
  have hK := (hcomp hφr).inter_right (hcomp hψr).isClosed
  obtain ⟨S, hS⟩ : ∃ S, S = φ '' (φ.symm '' closedBall 0 r ∩ ψ.symm '' closedBall 0 r) := ⟨_, rfl⟩
  have hSc : IsCompact S := by
    refine hS ▸ hK.image_of_continuousOn (φ.continuousOn.mono ?_)
    rintro _ ⟨⟨b, hb, rfl⟩, -⟩
    exact φ.map_target (hφr hb)
  have hSW : S ⊆ W := by
    rintro _ hx
    obtain ⟨_, ⟨⟨b, hb, rfl⟩, ⟨b', hb', h⟩⟩, rfl⟩ := hS ▸ hx
    refine ⟨φ.map_source (φ.map_target (hφr hb)), ?_⟩
    rw [mem_preimage, φ.left_inv (φ.map_target (hφr hb)), ← h]
    exact ψ.map_target (hψr hb')
  obtain ⟨δ, hδ, hδW⟩ := hSc.exists_cthickening_subset_open hW hSW
  obtain ⟨C, hC⟩ := exists_norm_fderiv_le hW hT hSc.cthickening hδW
  filter_upwards [eventually_ge_atTop C, tendsto_inv_atTop_zero.eventually_le_const hδ]
    with B hB hBδ x hx hx' hxr hxr' b hb
  have hp : φ x ∈ S := hS ▸ mem_image_of_mem φ
    ⟨⟨φ x, mem_closedBall_zero_iff.2 hxr, φ.left_inv hx⟩,
      ⟨ψ x, mem_closedBall_zero_iff.2 hxr', ψ.left_inv hx'⟩⟩
  have hsub : closedBall (φ x) δ ⊆ cthickening δ S := closedBall_subset_cthickening hp δ
  have hbδ : b ∈ closedBall (φ x) δ := closedBall_subset_closedBall hBδ hb
  have hpδ : φ x ∈ closedBall (φ x) δ := mem_closedBall_self hδ.le
  have hd (y) (hy : y ∈ closedBall (φ x) δ) : ContDiffAt ℂ 2 (ψ ∘ φ.symm) y :=
    hT.contDiffAt (hW.mem_nhds (hδW (hsub hy)))
  have h1 := (convex_closedBall (φ x) δ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ)
    (fun y hy => (hd y hy).differentiableAt two_ne_zero) (fun y hy => (hC y (hsub hy)).1) hpδ hbδ
  have h2 := (convex_closedBall (φ x) δ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ)
    (fun y hy => ((hd y hy).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
    (fun y hy => (hC y (hsub hy)).2) hpδ hbδ
  have h3 : C * ‖b - φ x‖ ≤ B * ‖b - φ x‖ := by gcongr
  refine ⟨(hδW (hsub hbδ)).2, ?_, h2.trans h3⟩
  simpa [φ.left_inv hx] using h1.trans h3

/-- On a compact set in a complex chart the derivatives of a smooth function at a regular level are
bounded away from zero. -/
theorem eventually_le_norm_fderiv (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ω V)
    (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ) {c : ℝ}
    (hc : ∀ x, ρ x = c → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ x ≠ 0) {K : Set E} (hK : IsCompact K)
    (hKφ : K ⊆ φ.target) :
    ∀ᶠ B : ℝ in atTop, ∀ b ∈ K, ρ (φ.symm b) = c → B⁻¹ ≤ ‖fderiv ℝ (ρ ∘ φ.symm) b‖ := by
  have hsm := contDiffOn_comp_symm hφ hρ
  have hL : IsCompact (K ∩ (ρ ∘ φ.symm) ⁻¹' {c}) := by
    obtain ⟨Z, hZ, hZK⟩ := continuousOn_iff_isClosed.1 (hsm.continuousOn.mono hKφ) {c}
      isClosed_singleton
    rw [inter_comm, hZK, inter_comm]
    exact hK.inter_right hZ
  obtain ⟨l, hl, hle⟩ := hL.exists_forall_le' (a := 0) (f := fun b => ‖fderiv ℝ (ρ ∘ φ.symm) b‖)
    ((hsm.continuousOn_fderiv_of_isOpen φ.open_target (by simp)).norm.mono
      (inter_subset_left.trans hKφ))
    fun b hb => norm_pos_iff.2 fun h => hc _ hb.2 (mfderiv_eq_zero_of_fderiv hφ hρ (hKφ hb.1) h)
  filter_upwards [tendsto_inv_atTop_zero.eventually_le_const hl] with B hB b hb hbc
  exact hB.trans (hle b ⟨hb, hbc⟩)

end Chart

/-- A compact Stein domain has an atlas with potentials. -/
theorem nonempty_potentialAtlas {V : Type*} [TopologicalSpace V] [T2Space V]
    [ChartedSpace (ℂ × ℂ) V] [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V] {ρ : V → ℝ} {c : ℝ}
    (hρ : IsSteinFillable.IsSteinDomain ρ c) : Nonempty (PotentialAtlas ρ c) := by
  obtain ⟨hsm, hcomp, hpsh, hreg⟩ := hρ
  have key (x : {x | ρ x ≤ c}) := exists_potentialChart hsm (hpsh x x.2)
  choose φ hφ hxφ hφ0 hφ4 h hh l hl hle using key
  obtain ⟨t, ht⟩ := hcomp.elim_nhds_subcover'
    (fun x hx => (φ ⟨x, hx⟩).source ∩ φ ⟨x, hx⟩ ⁻¹' ball 0 1) fun x hx =>
      (φ ⟨x, hx⟩).isOpen_inter_preimage isOpen_ball |>.mem_nhds
        ⟨hxφ ⟨x, hx⟩, by simp [hφ0 ⟨x, hx⟩]⟩
  let p : Fin t.card → {x | ρ x ≤ c} := fun i => t.equivFin.symm i
  have hK := isCompact_closedBall (0 : ℂ × ℂ) 4
  have h3 (x) : closedBall (0 : ℂ × ℂ) 3 ⊆ (φ x).target :=
    (closedBall_subset_closedBall (by norm_num)).trans (hφ4 x)
  have h1 (x) : ∀ᶠ B : ℝ in atTop, ∀ b ∈ closedBall (0 : ℂ × ℂ) 4,
      ‖fderiv ℝ (ρ ∘ (φ x).symm) b‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ (ρ ∘ (φ x).symm)) b‖ ≤ B := by
    obtain ⟨C, hC⟩ := exists_norm_fderiv_le (φ x).open_target
      ((contDiffOn_comp_symm (hφ x) hsm).of_le ENat.LEInfty.out) hK (hφ4 x)
    filter_upwards [eventually_ge_atTop C] with B hB b hb
    exact ⟨(hC b hb).1.trans hB, (hC b hb).2.trans hB⟩
  have h2 (x) : ∀ᶠ B : ℝ in atTop, ∀ b ∈ closedBall (0 : ℂ × ℂ) 4,
      ‖fderiv ℝ (fderiv ℝ fun b => ρ ((φ x).symm b) - 2 * (h x b).re) b‖ ≤ B := by
    have hre : ContDiff ℝ ∞ fun b => (h x b).re :=
      Complex.reCLM.contDiff.comp ((contDiffOn_univ.1
        (StableMappingClass.Moduli.contDiffOn_of_differentiableOn isOpen_univ
          (hh x).differentiableOn)).restrict_scalars ℝ)
    obtain ⟨C, hC⟩ := exists_norm_fderiv_le (φ x).open_target
      (((contDiffOn_comp_symm (hφ x) hsm).sub (contDiff_const.mul hre).contDiffOn).of_le
        ENat.LEInfty.out) hK (hφ4 x)
    filter_upwards [eventually_ge_atTop C] with B hB b hb
    exact (hC b hb).2.trans hB
  have h4 (x) : ∀ᶠ B : ℝ in atTop, B⁻¹ ≤ l x :=
    tendsto_inv_atTop_zero.eventually_le_const (hl x)
  have h5 (x) := eventually_le_norm_fderiv (hφ x) hsm hreg hK (hφ4 x)
  have h6 (x y) := eventually_transition (hφ x) (hφ y) (h3 x) (h3 y)
  obtain ⟨B, hB, hall⟩ := ((eventually_ge_atTop 1).and (eventually_all.2 fun i : Fin t.card =>
    (h1 (p i)).and ((h2 (p i)).and ((h4 (p i)).and ((h5 (p i)).and
      (eventually_all.2 fun j : Fin t.card => h6 (p i) (p j))))))).exists
  exact ⟨{
    card := t.card
    chart i := φ (p i)
    pot i := h (p i)
    bound := B
    one_le_bound := hB
    mem_maximalAtlas i := hφ (p i)
    subset_target i := hφ4 (p i)
    exists_mem x hx := by
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
      refine ⟨t.equivFin ⟨y, hy⟩, ?_⟩
      simp only [p, Equiv.symm_apply_apply]
      exact ⟨hxy.1, (mem_ball_zero_iff.1 hxy.2).le⟩
    differentiable_pot i := hh (p i)
    le_hessian i b hb v := le_trans (by gcongr; exact (hall i).2.2.1) (hle (p i) b hb v)
    norm_hessian_le i := (hall i).2.1
    norm_fderiv_le i := (hall i).1
    le_norm_fderiv i := (hall i).2.2.2.1
    transition i j := (hall i).2.2.2.2 j }⟩

end FurtherProofs.ContactClass

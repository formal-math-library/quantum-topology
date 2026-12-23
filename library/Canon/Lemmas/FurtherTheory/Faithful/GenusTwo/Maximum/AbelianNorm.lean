/-
The norm of a homogeneous coordinate near the reducible representations that are not central.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Maximum.AbelianCoordinates
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Maximum.FormFamily
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Maximum.FrameNorm
import Canon.Lemmas.FurtherTheory.Faithful.Sections.LogNorm
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# The norm of a homogeneous coordinate near the reducible representations

The logarithm of the norm of a homogeneous coordinate of the moduli space is differentiable along
smooth families of representations, also at the reducible ones, because its connection form extends
to them.  In genus two it is stationary in the directions transversal to the reducible locus.

## Main results

* `FurtherTheory.Faithful.hasFDerivAt_of_continuousAt`: derivatives with a limit.
* `FurtherTheory.Faithful.differentiableAt_log_norm`: the differentiability.
* `FurtherTheory.Faithful.exists_hasFDerivAt_log_norm`: the derivative in genus two.
-/

open Complex FlatConnection QuantumRep.SUn Filter Function Set Topology
open scoped ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

/-- A continuous function that is differentiable off a hyperplane is differentiable at the points
where the derivative has a limit. -/
theorem hasFDerivAt_of_continuousAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : E → ℝ} {a : E → E →L[ℝ] ℝ} {l : E →L[ℝ] ℝ} (hl : l ≠ 0)
    (hc : ∀ᶠ y in 𝓝 0, ContinuousAt ψ y) (hd : ∀ᶠ y in 𝓝 0, l y ≠ 0 → HasFDerivAt ψ (a y) y)
    (ha : ContinuousAt a 0) : HasFDerivAt ψ (a 0) 0 := by
  obtain ⟨r, hr, hB⟩ := Metric.eventually_nhds_iff_ball.1 (hc.and hd)
  let S : ℝ → Set E := fun σ => Metric.ball 0 (r / 2) ∩ {y | 0 < σ * l y}
  have hS : ∀ σ, σ ≠ 0 → HasFDerivWithinAt ψ (a 0) (closure (S σ)) 0 := fun σ hσ => by
    have hSB : ∀ y ∈ closure (S σ), y ∈ Metric.ball 0 r := fun y hy =>
      Metric.closedBall_subset_ball (half_lt_self hr)
        (Metric.closure_ball_subset_closedBall (closure_mono inter_subset_left hy))
    have hSo : IsOpen (S σ) := Metric.isOpen_ball.inter
      (isOpen_lt continuous_const (continuous_const.mul l.continuous))
    have hSd : ∀ y ∈ S σ, HasFDerivAt ψ (a y) y := fun y hy =>
      (hB y (hSB y (subset_closure hy))).2 fun h0 => by simpa [h0] using hy.2
    refine hasFDerivWithinAt_closure_of_tendsto_fderiv
      (fun y hy => (hSd y hy).differentiableAt.differentiableWithinAt) ?_ hSo
      (fun y hy => (hB y (hSB y hy)).1.continuousWithinAt) ?_
    · exact (convex_ball 0 _).inter (convex_halfSpace_gt (σ • l).toLinearMap.isLinear 0)
    · exact (ha.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (eventually_mem_nhdsWithin.mono fun y hy => (hSd y hy).fderiv.symm)
  refine ((hS 1 one_ne_zero).union (hS (-1) (by simp))).hasFDerivAt ?_
  rw [← closure_union]
  have h1 : Dense {y | l y ≠ 0} :=
    (dense_compl_singleton (0 : ℝ)).preimage (l.isOpenMap_of_ne_zero hl)
  refine mem_of_superset (Metric.ball_mem_nhds 0 (half_pos hr))
    ((h1.open_subset_closure_inter Metric.isOpen_ball).trans (closure_mono fun y hy => ?_))
  rcases lt_or_gt_of_ne hy.2 with h2 | h2
  · exact Or.inr ⟨hy.1, by simpa using h2⟩
  · exact Or.inl ⟨hy.1, by simpa using h2⟩

/-- The logarithm of the norm of a frame is a continuous function on the moduli space. -/
theorem IsPotentialFrame.exists_log_norm {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}
    {O : Set (SpecialUnitaryModuli g n d)}
    {β : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) → ℂ} {s : Q.Total → ℂ}
    (hs : IsPotentialFrame Q O β s) (hO : IsOpen O) : ∃ N : SpecialUnitaryModuli g n d → ℝ,
      (∀ p, Q.proj p ∈ O → N (Q.proj p) = Real.log ‖s p‖) ∧ ∀ x ∈ O, ContinuousAt N x := by
  have ho := isOpenQuotientMap_proj Q
  have h1 : ∀ p, Q.proj p ∈ O → Real.log ‖s (surjInv ho.surjective (Q.proj p))‖ =
      Real.log ‖s p‖ := fun p hp => by
    obtain ⟨u, hu⟩ := (Q.proj_eq_iff _ _).1 (surjInv_eq ho.surjective (Q.proj p)).symm
    rw [← hu, ← hs.smul_mul u p hp, norm_mul, Circle.norm_coe, mul_one]
  refine ⟨fun x => Real.log ‖s (surjInv ho.surjective x)‖, h1, fun x hx => ?_⟩
  obtain ⟨p, rfl⟩ := ho.surjective x
  have h2 := hO.preimage ho.continuous
  refine ho.continuousAt_comp_iff.1 (((hs.continuousOn.continuousAt (h2.mem_nhds hx)).norm.log
    (norm_ne_zero_iff.2 (hs.ne_zero p hx))).congr ?_)
  filter_upwards [h2.mem_nhds hx] with q hq using (h1 q hq).symm

/-- **The norm of a homogeneous coordinate is differentiable along families of representations**,
also at the reducible ones, if these are on a hyperplane of the parameters. -/
theorem differentiableAt_log_norm {g : ℕ} {Q : QuantumModuli g 2 0}
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)
    {β : irreducibleModuli g 2 0 → EuclideanSpace ℝ (Fin (moduliDim g 2)) →L[ℝ] ℂ}
    (hβ : IsHiggsForm Q h (Subtype.val ⁻¹' (spinorLocus h)ᶜ)
      (fun ρ => szegoDiagonal (szegoKernel (markingHom h) (surfaceHom ρ.1))) β) {s : Q.Total → ℂ}
    (hs : IsPotentialFrame Q (spinorLocus h)ᶜ (fun m => β m) s)
    {N : SpecialUnitaryModuli g 2 0 → ℝ}
    (hN : ∀ p, Q.proj p ∉ spinorLocus h → N (Q.proj p) = Real.log ‖s p‖)
    (hNc : ∀ x ∉ spinorLocus h, ContinuousAt N x) {X : Type} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {G : X → centralHolonomyVariety g _ (specialUnitaryCentre 2 0)}
    (hG : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ (fun x => entries (G x)) x)
    (hD : Quotient.mk'' (G 0) ∉ spinorLocus h) {l : X →L[ℝ] ℝ} (hl : l ≠ 0)
    (hI : ∀ᶠ x in 𝓝 0, l x ≠ 0 → Quotient.mk'' (G x) ∈ irreducibleModuli g 2 0) :
    DifferentiableAt ℝ (fun x => N (Quotient.mk'' (G x))) 0 := by
  have hg := Q.two_le_genus
  have hGc : ∀ {x}, ContDiffAt ℝ ∞ (fun x => entries (G x)) x →
      ContinuousAt (fun x => (Quotient.mk'' (G x) : SpecialUnitaryModuli g 2 0)) x := fun hx =>
    isOpenQuotientMap_mk.continuous.continuousAt.comp
      (isInducing_entries.continuousAt_iff.2 hx.continuousAt)
  obtain ⟨U, hU, hUo, h0U⟩ := eventually_nhds_iff.1 ((hG.and hI).and
    ((hGc hG.self_of_nhds).eventually ((isClosed_spinorLocus hg hh).isOpen_compl.mem_nhds hD)))
  have hB := isFormField_szegoDiagonal hg hh
  obtain ⟨a, ha, haβ⟩ := IsHiggsForm.exists_contDiffOn hh
    (b := fun ρ => szegoDiagonal (szegoKernel (markingHom h) (surfaceHom ρ))) hβ
    (fun ρ hρ => hB.isVarietyForm 0 (mem_univ _) ρ hρ) (fun ρ hρ x hx => by
      obtain ⟨F, hF, hFS⟩ := hB.isEntrySmoothAt 0 (mem_univ _) ρ hρ x hx
      exact ⟨fun y => F ((0, y.1), y.2), ContDiffAt.comp (g := F)
        (f := fun y : ℂ × (Fin g × Fin 2 → Fin 2 → Fin 2 → ℂ) => (((0 : ℝ), y.1), y.2)) _ hF
          (by fun_prop), ((((continuous_const (y := (0 : ℝ))).prodMk continuous_fst).prodMk
            continuous_snd).tendsto (x, ρ)).eventually hFS⟩)
    hUo (fun x hx => (hU x hx).1.1) fun x hx => (hU x hx).2
  have h1 : ∀ᶠ x in 𝓝 0, l x ≠ 0 → HasFDerivAt (fun x => N (Quotient.mk'' (G x)))
      (reCLM.comp (a x)) x := by
    classical
    filter_upwards [hUo.mem_nhds h0U] with x hx hlx
    have h2 : ∀ᶠ y in 𝓝 x, Quotient.mk'' (G y) ∈ irreducibleModuli g 2 0 := by
      filter_upwards [hUo.mem_nhds hx, l.continuous.continuousAt.eventually_ne hlx] with y hy hly
      exact (hU y hy).1.2 hly
    let F : X → IrreducibleRep g 2 0 := fun y =>
      if hy : Quotient.mk'' (G y) ∈ irreducibleModuli g 2 0 then ⟨G y, isIrreducible_of_mk_mem hy⟩
      else ⟨G x, isIrreducible_of_mk_mem h2.self_of_nhds⟩
    have hF : ∀ᶠ y in 𝓝 x, (F y).1 = G y := h2.mono fun y hy => by simp only [F, dif_pos hy]
    have hFm : ∀ᶠ y in 𝓝 x, (F y).toModuli.1 = Quotient.mk'' (G y) :=
      hF.mono fun y hy => congrArg Quotient.mk'' hy
    have hFD : ∀ᶠ y in 𝓝 x, (F y).toModuli.1 ∉ spinorLocus h := by
      filter_upwards [hFm, hUo.mem_nhds hx] with y hy hyU using hy ▸ (hU y hyU).2
    have hFs : IsSmoothFamilyAt 𝓘(ℝ, X) F x := fun a i j =>
      ((contDiffAt_pi.1 (contDiffAt_pi.1 (contDiffAt_pi.1 (hU x hx).1.1 a) i)
        j).congr_of_eventuallyEq (hF.mono fun y hy => by
          simp [IrreducibleRep.holonomy, entries, hy])).contMDiffAt
    rw [← haβ x hx F hF]
    refine hasFDerivAt_log_norm_section (k := 1) (s := fun p : IrrTotal Q => s p.1) hFs
      (fun p hp => ?_) ?_
    · have h3 : Q.proj p.1 ∉ spinorLocus h := by
        have h4 := hFD.self_of_nhds
        rwa [← hp] at h4
      exact ⟨(hs.contMDiffAt p h3).mdifferentiableAt (by simp), hs.ne_zero _ h3,
        fun u v hu => (hs.cov_eq p h3 u).trans (by rw [hu, hp]; rfl)⟩
    · filter_upwards [hFm, hFD] with y hy hyD p hp
      have h3 : Q.proj p.1 = (F y).toModuli.1 := congrArg Subtype.val hp
      rw [← hy, ← h3]
      exact hN p.1 (h3 ▸ hyD)
  exact (hasFDerivAt_of_continuousAt hl (eventually_of_mem (hUo.mem_nhds h0U) fun x hx =>
    ContinuousAt.comp (g := N) (hNc _ (hU x hx).2) (hGc (hU x hx).1.1)) h1
      ((ContinuousLinearMap.compL ℝ X ℂ ℝ reCLM).continuous.continuousAt.comp
        (ha.continuousOn.continuousAt (hUo.mem_nhds h0U)))).differentiableAt

namespace Tip

variable {ε c s : Fin 2 × Fin 2 → ℝ} {hε : ∀ x, ε x * ε x = 1} {x₀ : Fin 2 × Fin 2} {r : ℝ}
  {G : AbelianCoord → Rep} (hG : ∀ y ∈ Metric.ball (0 : AbelianCoord) r, IsRegularCoord c s y ∧
    IsSlit (abelianFamily c s y) ∧ quad (G y) = shift hε x₀ (toRep (abelianFamily c s y)))
include hG

/-- The class is irreducible if the last two parameters do not vanish. -/
theorem mk_abelianRep_mem_irreducibleModuli {y : AbelianCoord}
    (hy : y ∈ Metric.ball (0 : AbelianCoord) r) (h0 : y.2 ≠ 0) :
    Quotient.mk'' (G y) ∈ irreducibleModuli 2 2 0 := by
  obtain ⟨h1, h2, h3⟩ := hG y hy
  rwa [mk_mem_irreducibleModuli, h3, (isSymmetry_shift hε x₀).isCommuting_iff,
    isCommuting_toRep_iff h2, isCommuting_abelianFamily_iff h1]

end Tip

open Tip in
/-- **The norm of a homogeneous coordinate near the reducible classes** of genus two that are not
central: the logarithm is differentiable along the family, and stationary in the directions
transversal to the reducible classes. -/
theorem exists_hasFDerivAt_log_norm {Q : QuantumModuli 2 2 0}
    {h : SurfaceGroupExtension 2 →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)
    {β : irreducibleModuli 2 2 0 → EuclideanSpace ℝ (Fin (moduliDim 2 2)) →L[ℝ] ℂ}
    (hβ : IsHiggsForm Q h (Subtype.val ⁻¹' (spinorLocus h)ᶜ)
      (fun ρ => szegoDiagonal (szegoKernel (markingHom h) (surfaceHom ρ.1))) β) {F : Q.Total → ℂ}
    (hF : IsPotentialFrame Q (spinorLocus h)ᶜ (fun m => β m) F) {ε c s : Fin 2 × Fin 2 → ℝ}
    {hε : ∀ x, ε x * ε x = 1} {x₀ : Fin 2 × Fin 2} {r : ℝ} (hr : 0 < r) {G : AbelianCoord → Rep}
    (hG : ∀ y ∈ Metric.ball (0 : AbelianCoord) r, IsRegularCoord c s y ∧
      IsSlit (abelianFamily c s y) ∧ quad (G y) = shift hε x₀ (toRep (abelianFamily c s y)))
    (hD : Quotient.mk'' (G 0) ∉ spinorLocus h) :
    ∃ (ψ : AbelianCoord → ℝ) (ψ' : AbelianCoord →L[ℝ] ℝ), HasFDerivAt ψ ψ' 0 ∧
      (∀ η, ψ' (0, η) = 0) ∧ ∀ᶠ y in 𝓝 0, ∀ p, Q.proj p = Quotient.mk'' (G y) →
        ψ y = Real.log ‖F p‖ := by
  have hB := Metric.ball_mem_nhds (0 : AbelianCoord) hr
  obtain ⟨N, hN, hNc⟩ := hF.exists_log_norm (isClosed_spinorLocus le_rfl hh).isOpen_compl
  let l : AbelianCoord →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ (Fin 2 × Fin 2 → ℝ) (Fin 2 → ℝ))
  have hl : ∀ y, l y = y.2 0 := fun y => rfl
  have hd := differentiableAt_log_norm hh hβ hF hN hNc
    (eventually_of_mem hB fun y hy => contDiffAt_entries (contDiffAt_quad_abelianRep hG hy)) hD
    (l := l)
    (fun h0 => by simpa [hl] using DFunLike.congr_fun h0 (0, fun _ => 1))
    (eventually_of_mem hB fun y hy hly => mk_abelianRep_mem_irreducibleModuli hG hy fun h0 =>
      hly (by rw [hl, h0]; rfl))
  have hc : ContinuousAt (fun y => (Quotient.mk'' (G y) : SpecialUnitaryModuli 2 2 0)) 0 :=
    isOpenQuotientMap_mk.continuous.continuousAt.comp (isInducing_entries.continuousAt_iff.2
      (contDiffAt_entries (contDiffAt_quad_abelianRep hG (Metric.mem_ball_self hr))).continuousAt)
  refine ⟨_, _, hd.hasFDerivAt, fun η => apply_eq_zero_of_even hd.hasFDerivAt ?_, ?_⟩
  · have h1 : ∀ η : Fin 2 → ℝ, ∀ᶠ u : ℝ in 𝓝 0, (0, u • η) ∈ Metric.ball (0 : AbelianCoord) r :=
      fun η => by
        have h2 : Continuous fun u : ℝ => ((0, u • η) : AbelianCoord) := by fun_prop
        exact h2.continuousAt.preimage_mem_nhds (by rw [zero_smul]; exact hB)
    filter_upwards [h1 η, h1 (-η)] with u hu hu'
    simpa using congrArg N (mk_abelianRep_neg hG hu (by simpa using hu'))
  filter_upwards [hc.eventually ((isClosed_spinorLocus le_rfl hh).isOpen_compl.mem_nhds hD)]
    with y hy p hp
  rw [← hp]
  exact hN p (hp ▸ hy)

end FurtherTheory.Faithful

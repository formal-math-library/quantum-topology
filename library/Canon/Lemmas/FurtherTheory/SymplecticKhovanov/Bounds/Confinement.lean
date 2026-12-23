/-
Holomorphic discs of an almost complex structure that is standard near infinity stay bounded.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Floer
import Canon.Lemmas.HeegaardFloer.MultiplicityPositive
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Conformal

/-!
# Confinement of holomorphic discs

Let `ι` be a holomorphic map of a complex manifold `M` into a complex normed space.  A disc in `M`
that is holomorphic where `‖ι ∘ u‖ > R`, and whose boundary lies where `‖ι‖ ≤ R`, lies there as a
whole, by the maximum principle.  The structures may depend on the point of the disc and the
boundary condition may move, so this serves for the strips of a differential and for those of
continuation maps alike.

## Main results

* `FurtherTheory.SymplecticKhovanov.norm_le_of_holomorphic_outside`: the maximum principle.
* `FurtherTheory.SymplecticKhovanov.norm_disc_le`: discs in `M`.
* `FurtherTheory.SymplecticKhovanov.exists_norm_holomorphicDisk_le`: the discs of a path of
  structures, with boundary in a bounded set.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

namespace FurtherTheory.SymplecticKhovanov

/-- **Maximum principle.**  A continuous map that is holomorphic where its norm exceeds `R`, and
whose norm is at most `R` on the frontier, has norm at most `R`. -/
theorem norm_le_of_holomorphic_outside {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Set ℂ} (hU : Bornology.IsBounded U) (hUo : IsOpen U) {g : ℂ → F} {R : ℝ}
    (hc : ContinuousOn g (closure U)) (hb : ∀ z ∈ frontier U, ‖g z‖ ≤ R)
    (hd : ∀ z ∈ U, R < ‖g z‖ → DifferentiableAt ℂ g z) : ∀ z ∈ closure U, ‖g z‖ ≤ R := by
  set V : Set ℂ := U ∩ g ⁻¹' {x | R < ‖x‖} with hV
  have hVU : closure V ⊆ closure U := closure_mono inter_subset_left
  have hVo : IsOpen V := (hc.mono subset_closure).isOpen_inter_preimage hUo
    (isOpen_lt continuous_const continuous_norm)
  have hf : ∀ z ∈ closure U, z ∉ V → ‖g z‖ ≤ R := fun z hz hzV => by
    by_cases hzU : z ∈ U
    · exact not_lt.1 fun h => hzV ⟨hzU, h⟩
    · exact hb z ⟨hz, fun h => hzU (interior_subset h)⟩
  intro z hz
  by_contra h
  exact h (Complex.norm_le_of_forall_mem_frontier_norm_le (hU.subset inter_subset_left)
    ⟨fun z hz => (hd z hz.1 hz.2).differentiableWithinAt, hc.mono hVU⟩
    (fun w hw => hf w (hVU hw.1) fun hwV => hw.2 (hVo.interior_eq.symm ▸ hwV))
    (subset_closure (by_contra fun hzV => h (hf z hz hzV))))

variable {E : Type*} [NormedAddCommGroup E] {d : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (Fin d → ℂ) M]

/-- **Confinement.**  Let the map `ι` of `M` have the complex linear derivatives `D`.  A disc that
is holomorphic where `‖ι ∘ u‖ > R` and has its boundary where `‖ι‖ ≤ R` lies where `‖ι‖ ≤ R`. -/
theorem norm_disc_le [NormedSpace ℂ E] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {ι : M → E}
    {D : M → (Fin d → ℂ) →L[ℝ] E}
    (hD : ∀ p, HasMFDerivAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ι p (D p))
    (hI : ∀ (p : M) (v : Fin d → ℂ), D p (Complex.I • v) = Complex.I • D p v) {R : ℝ}
    {u : C(Metric.closedBall (0 : ℂ) 1, M)}
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (Metric.ball 0 1))
    (hol : ∀ z ∈ Metric.ball (0 : ℂ) 1, R < ‖ι (diskExtension u z)‖ →
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z Complex.I =
        complexStructure M (diskExtension u z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z (1 : ℂ)))
    (hb : ∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → ‖ι (u z)‖ ≤ R)
    (z : Metric.closedBall (0 : ℂ) 1) : ‖ι (u z)‖ ≤ R := by
  have he : ∀ z : Metric.closedBall (0 : ℂ) 1, diskExtension u z = u z := fun z =>
    dif_pos z.2
  have hcl : closure (Metric.ball (0 : ℂ) 1) = Metric.closedBall 0 1 :=
    closure_ball _ one_ne_zero
  have hg := norm_le_of_holomorphic_outside (R := R) (g := ι ∘ diskExtension u)
    Metric.isBounded_ball Metric.isOpen_ball ?_ ?_ ?_ z (by rw [hcl]; exact z.2)
  · rwa [Function.comp_apply, he] at hg
  · rw [hcl]
    refine (continuous_iff_continuousAt.2 fun p => (hD p).continuousAt).comp_continuousOn
      (continuousOn_iff_continuous_domRestrict.2 ?_)
    exact u.continuous.congr fun z => (he z).symm
  · intro z hz
    rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hz
    have := hb ⟨z, mem_closedBall_zero_iff.2 hz.le⟩ hz
    rwa [← he] at this
  · intro z hz hR
    have hd := ((hu.contMDiffAt (Metric.isOpen_ball.mem_nhds hz)).mdifferentiableAt
      (by simp)).hasMFDerivAt
    refine (((hD _).comp z hd).hasFDerivAt.complexOfReal_hasFDerivAt ?_).differentiableAt
    exact (congrArg (D (diskExtension u z)) (hol z hz hR)).trans (hI _ _)

/-- **Confinement for a path of structures.**  If all structures of `J` are the complex one off a
compact set, the discs with boundary in a set that `ι` maps into a bounded one are bounded
together. -/
theorem exists_norm_holomorphicDisk_le [InnerProductSpace ℂ E] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]
    {ι : M → E} (hι : EmbeddedKahler.IsKahlerEmbedding (d := d) ι)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
    {K : Set M} (hK : IsCompact K)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∉ K, J s p = complexStructure M p) {L : Set E}
    (hL : Bornology.IsBounded L) :
    ∃ R : ℝ, ∀ u : C(Metric.closedBall (0 : ℂ) 1, M), IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u →
      (∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → ι (u z) ∈ L) → ∀ z, ‖ι (u z)‖ ≤ R := by
  have hs := hι.1.contMDiff
  obtain ⟨R, hR⟩ := ((hK.image hs.continuous).isBounded.union hL).exists_norm_le
  refine ⟨R, fun u hu hb => norm_disc_le
    (fun p => ((hs p).mdifferentiableAt (by simp)).hasMFDerivAt) hι.2.2 hu.1
    (fun z hz hRz => (hu.2 z hz).trans ?_) fun z hz => hR _ (Or.inr (hb z hz))⟩
  rw [hJ _ (MultiplicityPositive.stripCoordinate_mem_Icc hz) _ fun hp =>
    hRz.not_ge (hR _ (Or.inl (mem_image_of_mem ι hp)))]

end FurtherTheory.SymplecticKhovanov

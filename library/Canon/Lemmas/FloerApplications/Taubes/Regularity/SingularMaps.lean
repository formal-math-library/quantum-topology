/-
Topologies with a countable basis on sets of maps of a closed surface with singularities of given
types.
-/
import Canon.Lemmas.FloerApplications.Taubes.Regularity.SingularGerms
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Maps of a closed surface with singularities of given types

The maps of a closed surface that are immersions off finitely many points and have singularities of
given types there have a topology with a countable basis, in which the maps near a given one are
near it with exponential weights in the height.

## Main definitions

* `FarFloer.Taubes.germAt U x₀`: the map `U` in the chart at `x₀`.

## Main results

* `FarFloer.Taubes.exists_mapTopology`: the topology.
-/

open Filter Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

/-- The map `U` in the chart at `x₀`, moved so that zero stands for `x₀`. -/
def germAt {S E : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] (U : S → E) (x₀ : S) (ζ : ℂ) : E :=
  U ((chartAt ℂ x₀).symm (chartAt ℂ x₀ x₀ + ζ))

variable {S E F : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A map in a chart is smooth where the map is. -/
theorem contDiffAt_germAt {U : S → E} {x₀ : S} {ζ : ℂ} {n : ℕ∞ω}
    (hζ : chartAt ℂ x₀ x₀ + ζ ∈ (chartAt ℂ x₀).target) (hn : n ≤ ∞)
    (h : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) n U ((chartAt ℂ x₀).symm (chartAt ℂ x₀ x₀ + ζ))) :
    ContDiffAt ℝ n (germAt U x₀) ζ := by
  have h1 := ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := x₀)).contMDiffAt
    ((chartAt ℂ x₀).open_target.mem_nhds hζ)).of_le hn
  have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n (fun ζ => chartAt ℂ x₀ x₀ + ζ) ζ :=
    (contDiffAt_const.add contDiffAt_id).contMDiffAt
  exact (h.comp ζ (h1.comp ζ h2)).contDiffAt

/-- The derivative of a map in a chart. -/
theorem mfderiv_eq_fderiv_germAt {U : S → E} {x₀ x : S} (hx : x ∈ (chartAt ℂ x₀).source)
    (h : DifferentiableAt ℝ (germAt U x₀) (chartAt ℂ x₀ x - chartAt ℂ x₀ x₀)) (a : ℂ) :
    (show ℂ →L[ℝ] E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U x) a =
      fderiv ℝ (germAt U x₀) (chartAt ℂ x₀ x - chartAt ℂ x₀ x₀)
        ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ x₀) x) a) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ x₀) x _ :=
    (mdifferentiableAt_atlas (chart_mem_atlas ℂ x₀) hx).hasMFDerivAt
  have h2 := (h.hasFDerivAt.hasMFDerivAt.comp x
    ((hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id (𝕜 := ℝ) _).sub_const
      (chartAt ℂ x₀ x₀))).comp x h1)).congr_of_eventuallyEq (f₁ := U) (by
      filter_upwards [(chartAt ℂ x₀).open_source.mem_nhds hx] with y hy
      simp [germAt, (chartAt ℂ x₀).left_inv hy])
  exact congrArg (fun L : ℂ →L[ℝ] E => L a) h2.mfderiv

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- Small discs in a chart do not meet finitely many points. -/
theorem exists_closedBall_germAt [T1Space S] {P : Set S} (hP : P.Finite) (x₀ : S) :
    ∃ ρ > 0, ∀ ζ ∈ closedBall (0 : ℂ) ρ, chartAt ℂ x₀ x₀ + ζ ∈ (chartAt ℂ x₀).target ∧
      (ζ ≠ 0 → (chartAt ℂ x₀).symm (chartAt ℂ x₀ x₀ + ζ) ∉ P) := by
  have h1 : ContinuousAt (fun ζ : ℂ => chartAt ℂ x₀ x₀ + ζ) 0 := by fun_prop
  have h2 : ∀ᶠ ζ : ℂ in 𝓝 0, chartAt ℂ x₀ x₀ + ζ ∈ (chartAt ℂ x₀).target :=
    h1.eventually_mem ((chartAt ℂ x₀).open_target.mem_nhds (by simp))
  have h3 : ∀ᶠ ζ : ℂ in 𝓝 0, (chartAt ℂ x₀).symm (chartAt ℂ x₀ x₀ + ζ) ∉ P \ {x₀} := by
    have h4 : ContinuousAt (fun ζ : ℂ => (chartAt ℂ x₀).symm (chartAt ℂ x₀ x₀ + ζ)) 0 :=
      ContinuousAt.comp (g := (chartAt ℂ x₀).symm)
        ((chartAt ℂ x₀).continuousAt_symm (by simp)) h1
    refine h4.eventually_mem ((hP.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds ?_)
    simp
  obtain ⟨ρ, hρ, h⟩ := nhds_basis_closedBall.eventually_iff.1 (h2.and h3)
  refine ⟨ρ, hρ, fun ζ hζ => ⟨(h hζ).1, fun h0 hP => (h hζ).2 ⟨hP, fun h4 => h0 ?_⟩⟩⟩
  have h5 := congrArg (chartAt ℂ x₀) (show (chartAt ℂ x₀).symm (chartAt ℂ x₀ x₀ + ζ) = x₀ from h4)
  rw [(chartAt ℂ x₀).right_inv (h hζ).1] at h5
  simpa using h5

/-- **A topology with a countable basis** on a set of maps of a closed surface with singularities of
given types, in which the maps near a given one are near it with exponential weights. -/
theorem exists_mapTopology [CompactSpace S] [T1Space S] [FiniteDimensional ℝ F] {X : Type*}
    {U : X → S → ℝ × F} {P : Set S} (hP : P.Finite)
    (hU : ∀ v, ∀ x ∉ P, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × F) 1 (U v) x ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × F) (U v) x))
    (hg : ∀ p ∈ P, ∃ μ m r, ContDiffOn ℝ 1 μ {0}ᶜ ∧ ∀ v, HasGermType μ m r (germAt (U v) p)) :
    ∃ t : TopologicalSpace X, @SecondCountableTopology _ t ∧ ∀ v, ∀ᶠ δ in 𝓝[>] 0, ∀ ε > 0,
      {v' | ∀ x, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × F) 1 (U v) x →
        ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × F) 1 (U v') x →
          ‖U v' x - U v x‖ ≤ ε * Real.exp (-δ * |(U v x).1|) ∧ ∀ a : ℂ,
            ‖(show ℂ →L[ℝ] ℝ × F from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × F)
              (fun x => U v' x - U v x) x) a‖ ≤ ε * Real.exp (-δ * |(U v x).1|) *
                ‖(show ℂ →L[ℝ] ℝ × F from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × F) (U v) x) a‖} ∈
        @nhds _ t v := by
  have hs (v) (x₀ x : S) (hx : x ∈ (chartAt ℂ x₀).source)
      (h : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × F) 1 (U v) x) :
      ContDiffAt ℝ 1 (germAt (U v) x₀) (chartAt ℂ x₀ x - chartAt ℂ x₀ x₀) := by
    refine contDiffAt_germAt ?_ (by simp) ?_
    · rw [add_sub_cancel]
      exact (chartAt ℂ x₀).map_source hx
    · rwa [add_sub_cancel, (chartAt ℂ x₀).left_inv hx]
  have hi (v) (x₀ x : S) (hx : x ∈ (chartAt ℂ x₀).source) (hxP : x ∉ P) : Function.Injective
      (fderiv ℝ (germAt (U v) x₀) (chartAt ℂ x₀ x - chartAt ℂ x₀ x₀)) := by
    intro b b' hbb
    obtain ⟨a, rfl⟩ := (mdifferentiable_chart (I := 𝓘(ℝ, ℂ)) x₀).mfderiv_surjective hx b
    obtain ⟨a', rfl⟩ := (mdifferentiable_chart (I := 𝓘(ℝ, ℂ)) x₀).mfderiv_surjective hx b'
    have h1 := mfderiv_eq_fderiv_germAt hx
      ((hs v x₀ x hx (hU v x hxP).1).differentiableAt (by simp))
    exact congrArg _ ((hU v x hxP).2 ((h1 a).trans (hbb.trans (h1 a').symm)))
  have hg' (x₀ : S) : ∃ μ m r, ContDiffOn ℝ 1 μ {0}ᶜ ∧
      ∀ v, HasGermType μ m r (germAt (U v) x₀) := by
    by_cases hx : x₀ ∈ P
    · exact hg x₀ hx
    refine ⟨0, (0 : ℕ), 0, contDiffOn_const, fun v => ?_⟩
    have h1 := hs v x₀ x₀ (mem_chart_source ℂ x₀) (hU v x₀ hx).1
    have h2 := hi v x₀ x₀ (mem_chart_source ℂ x₀) hx
    rw [sub_self] at h1 h2
    exact hasGermType_of_fderiv_eq h1.continuousAt
      (h1.fderiv_right (m := 0) (by simp)).continuousAt h2 (.of_forall fun ζ b => by simp)
  choose μ m r hμ hgv using hg'
  choose ρ hρ hb using exists_closedBall_germAt hP
  choose T hT hTv using fun x₀ => exists_germTopology (hρ x₀) (hμ x₀) (hgv x₀) fun v ζ hζ h0 => by
    obtain ⟨h1, h2⟩ := hb x₀ ζ hζ
    have h3 := hs v x₀ _ ((chartAt ℂ x₀).map_target h1) (hU v _ (h2 h0)).1
    have h4 := hi v x₀ _ ((chartAt ℂ x₀).map_target h1) (h2 h0)
    rw [(chartAt ℂ x₀).right_inv h1, add_sub_cancel_left] at h3 h4
    exact ⟨h3, h4⟩
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun x₀ : S => (chartAt ℂ x₀).source ∩
    chartAt ℂ x₀ ⁻¹' closedBall (chartAt ℂ x₀ x₀) (ρ x₀)) fun x₀ => inter_mem
      ((chartAt ℂ x₀).open_source.mem_nhds (mem_chart_source ℂ x₀))
      (((chartAt ℂ x₀).continuousAt (mem_chart_source ℂ x₀)).preimage_mem_nhds
        (closedBall_mem_nhds _ (hρ x₀)))
  refine ⟨⨅ x₀ : t, T x₀, TopologicalSpace.secondCountableTopology_iInf fun x₀ => hT x₀,
    fun v => ?_⟩
  filter_upwards [(eventually_all_finset t).2 fun x₀ _ => hTv x₀ v] with δ hδ ε hε
  have h1 := fun x₀ (hx₀ : x₀ ∈ t) =>
    nhds_mono (iInf_le (fun x₀ : t => T x₀) ⟨x₀, hx₀⟩) (hδ x₀ hx₀ ε hε)
  filter_upwards [(biInter_finset_mem t).2 h1] with v' hv' x hx hx'
  obtain ⟨x₀, hx₀, hxs, hxb⟩ := mem_iUnion₂.1 (ht.ge (mem_univ x))
  have h2 := hs v x₀ x hxs hx
  have h3 := hs v' x₀ x hxs hx'
  have h4 := mem_iInter₂.1 hv' x₀ hx₀ (chartAt ℂ x₀ x - chartAt ℂ x₀ x₀) (by
    rwa [mem_closedBall_zero_iff, ← dist_eq_norm]) h2 h3
  have h5 (U : S → ℝ × F) : germAt U x₀ (chartAt ℂ x₀ x - chartAt ℂ x₀ x₀) = U x := by
    rw [germAt, add_sub_cancel, (chartAt ℂ x₀).left_inv hxs]
  rw [IsWeightedNear, h5, h5] at h4
  refine ⟨h4.1, fun a => ?_⟩
  rw [mfderiv_eq_fderiv_germAt hxs (h2.differentiableAt (by simp)), mfderiv_eq_fderiv_germAt hxs
    ((h3.sub h2).differentiableAt (by simp))]
  exact h4.2 _

end FarFloer.Taubes

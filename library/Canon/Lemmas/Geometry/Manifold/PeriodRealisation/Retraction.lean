/-
Smooth retractions near compact subsets of manifolds.
-/
import Canon.Geometry.Manifold.Bordism.CobordismCategory.Construction.Retract
import Canon.Lemmas.Manifold.BumpEmbedding
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# Smooth retractions near compact subsets

A compact subset of a Hausdorff manifold without boundary has an open neighbourhood on which a
smooth map of the manifold to a Euclidean space has a left inverse that is smooth on an open set:
a bump embedding followed by the nearest point of the image of a compact neighbourhood.  The
manifold need not be compact.

## Main results

* `Manifold.exists_smooth_retraction_near_isCompact`: the map and its left inverse.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- **A compact subset of a manifold without boundary has a neighbourhood that is a smooth
retract of an open set of a Euclidean space.** -/
theorem exists_smooth_retraction_near_isCompact [Nonempty M] {K : Set M} (hK : IsCompact K) :
    ∃ (d : ℕ) (ι : M → EuclideanSpace ℝ (Fin d)) (U : Set (EuclideanSpace ℝ (Fin d)))
      (r : EuclideanSpace ℝ (Fin d) → M) (W : Set M), ContMDiff I (𝓡 d) ∞ ι ∧ IsOpen U ∧
        ContMDiffOn (𝓡 d) I ∞ r U ∧ IsOpen W ∧ K ⊆ W ∧
        ∀ x ∈ W, ι x ∈ U ∧ r (ι x) = x := by
  obtain ⟨N, j, O, hj, hO, hKO, hsep, hd, -⟩ := exists_bumpMap_of_isCompact (I := I) hK
    fun x _ => BoundarylessManifold.isInteriorPoint
  let L : (Fin N → E × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ (Fin N → E × ℝ))) :=
    toEuclidean
  set ι := L ∘ j
  have hι : ContMDiff I 𝓘(ℝ, _) ∞ ι := L.contDiff.contMDiff.comp hj
  have hdι : ∀ x ∈ O, Function.Injective (mfderiv I 𝓘(ℝ, _) ι x) := fun x hx => by
    rw [mfderiv_comp x (((L.contDiff (n := ∞)).contMDiff (j x)).mdifferentiableAt (by simp))
      ((hj x).mdifferentiableAt (by simp)), mfderiv_eq_fderiv, L.fderiv]
    exact L.injective.comp (hd x hx)
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨K', hK', hKK', hK'O⟩ := exists_compact_between hK hO hKO
  by_cases hne : K' = ∅
  · exact ⟨_, ι, ∅, fun _ => Classical.arbitrary M, ∅, hι, isOpen_empty, contMDiffOn_const,
      isOpen_empty, fun x hx => by simpa [hne] using hKK' hx, fun x hx => hx.elim⟩
  obtain ⟨x₀, hx₀⟩ := nonempty_iff_ne_empty.2 hne
  have hinj : InjOn ι K' := fun a ha b _ h => (hsep a (hK'O ha) b (L.injective h.symm)).symm
  have : CompactSpace K' := isCompact_iff_compactSpace.1 hK'
  have hmin : ∀ w, ∃ y ∈ K', ∀ y' ∈ K', ‖w - ι y‖ ≤ ‖w - ι y'‖ := fun w => by
    obtain ⟨y, hyK, hy⟩ := hK'.exists_isMinOn ⟨x₀, hx₀⟩
      (f := fun y => ‖w - ι y‖) (continuous_const.sub hι.continuous).norm.continuousOn
    exact ⟨y, hyK, fun y' hy' => hy hy'⟩
  choose r hrK hr using hmin
  have hloc : ∀ y₀ ∈ interior K', ∀ᶠ w in 𝓝 (ι y₀),
      ContMDiffAt (𝓡 Module.finrank ℝ (Fin N → E × ℝ)) I ∞ r w := by
    intro y₀ hy₀
    let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := toEuclidean
    set c := extChartAt I y₀
    set φ := ι ∘ c.symm ∘ e.symm
    set T := e.symm ⁻¹' (c.target ∩ c.symm ⁻¹' interior K')
    have hT : IsOpen T := ((continuousOn_extChartAt_symm y₀).isOpen_inter_preimage
      (isOpen_extChartAt_target y₀) isOpen_interior).preimage e.symm.continuous
    have hu₀ : e (c y₀) ∈ T := by
      simp [T, c, hy₀]
    have hcs : ContDiffOn ℝ ∞ (ι ∘ c.symm) c.target :=
      contMDiffOn_iff_contDiffOn.1 (hι.comp_contMDiffOn (contMDiffOn_extChartAt_symm y₀))
    have hφ : ContDiffOn ℝ ∞ φ T :=
      hcs.comp e.symm.contDiff.contDiffOn fun _ hu => hu.1
    have hA : Function.Injective (fderiv ℝ φ (e (c y₀))) := by
      have h := hdι y₀ (hK'O (interior_subset hy₀))
      rw [(hι.mdifferentiableAt (by simp)).mfderiv] at h
      simp [writtenInExtChartAt, chartAt_self_eq, I.range_eq_univ] at h
      rw [show φ = (ι ∘ c.symm) ∘ e.symm from rfl,
        fderiv_comp (e (c y₀)) (by
          rw [e.symm_apply_apply]
          exact (hcs.contDiffAt ((isOpen_extChartAt_target y₀).mem_nhds
            (mem_extChartAt_target y₀))).differentiableAt (by simp))
          e.symm.differentiableAt, e.symm.fderiv, e.symm_apply_apply]
      exact h.comp e.symm.injective
    obtain ⟨V, B, hV, hB, hy₀V, hy₀B, hBT, σ, hσ⟩ :=
      BordismConstruction.NearestPoint.analytic φ T hT _ hu₀ hφ hA
    set O' : Set M := interior K' ∩ (c.source ∩ c ⁻¹' (e ⁻¹' B))
    have hO' : IsOpen O' := isOpen_interior.inter
      ((continuousOn_extChartAt y₀).isOpen_inter_preimage (isOpen_extChartAt_source y₀)
        (hB.preimage e.continuous))
    obtain ⟨δ, hδ, hnear⟩ := BordismConstruction.NearestPoint.near (fun y : K' => ι y)
      (hι.continuous.comp continuous_subtype_val) hinj.injective
      ⟨y₀, interior_subset hy₀⟩ (Subtype.val ⁻¹' O') (hO'.preimage continuous_subtype_val)
      ⟨hy₀, mem_extChartAt_source y₀, hy₀B⟩
    have hgood : ∀ w ∈ V ∩ Metric.ball (ι y₀) δ,
        r w = c.symm (e.symm (σ w)) ∧ ContDiffAt ℝ ∞ σ w ∧ e.symm (σ w) ∈ c.target := by
      intro w hw
      obtain ⟨-, hs, hB'⟩ := hnear w hw.2 ⟨r w, hrK w⟩ fun y' => hr w y' y'.2
      obtain ⟨h1, h2⟩ := hσ w hw.1 _ hB'
        (BordismConstruction.NearestPoint.grad_eq_zero φ T hT w _ (hBT hB')
          ((hφ.contDiffAt (hT.mem_nhds (hBT hB'))).differentiableAt (by simp)) fun v hv => by
            simp only [φ, Function.comp_apply, e.symm_apply_apply, c.left_inv hs]
            exact hr w _ (interior_subset hv.2))
      rw [h1, e.symm_apply_apply, c.left_inv hs]
      exact ⟨rfl, h2, c.map_source hs⟩
    have hnhds : V ∩ Metric.ball (ι y₀) δ ∈ 𝓝 (ι y₀) := by
      refine (hV.inter Metric.isOpen_ball).mem_nhds ⟨?_, Metric.mem_ball_self hδ⟩
      simpa [φ, c] using hy₀V
    filter_upwards [hnhds] with w hw
    obtain ⟨-, hσw, hσT⟩ := hgood w hw
    refine (((contMDiffOn_extChartAt_symm y₀).contMDiffAt
      ((isOpen_extChartAt_target y₀).mem_nhds hσT)).comp w
        (e.symm.contDiff.contDiffAt.comp w hσw).contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [(hV.inter Metric.isOpen_ball).mem_nhds hw] with z hz
    exact (hgood z hz).1
  refine ⟨_, ι, interior {w | ContMDiffAt (𝓡 Module.finrank ℝ (Fin N → E × ℝ)) I ∞ r w},
    r, interior K',
    hι, isOpen_interior,
    fun w hw => (interior_subset hw : _).contMDiffWithinAt, isOpen_interior, hKK',
    fun x hx => ⟨mem_interior_iff_mem_nhds.2 (hloc x hx), ?_⟩⟩
  refine hinj (hrK _) (interior_subset hx) ?_
  have h := hr (ι x) x (interior_subset hx)
  rwa [sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero, eq_comm] at h

end Manifold

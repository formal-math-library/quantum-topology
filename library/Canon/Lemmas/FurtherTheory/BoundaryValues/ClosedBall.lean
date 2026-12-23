/-
The closed ball as a manifold with boundary, and integrals over it.
-/
import Canon.Lemmas.Manifold.Integral.PullbackInterior
import Canon.Lemmas.Manifold.RegularSuperlevelSubdomain
import Canon.Manifold.Orientation.Euclidean

/-!
# Integrals over the closed ball

The closed unit ball of `ℝᵐ⁺¹` is a compact connected manifold with boundary, and the integral over
it of the restriction of a form of top degree is the Lebesgue integral over the open ball of the
coefficient of the form.

## Main statement

* `FurtherTheory.BoundaryValues.exists_closedBall`
-/

open Set Filter Topology Module MeasureTheory Manifold
open scoped ContDiff

noncomputable section

namespace FurtherTheory.BoundaryValues

/-- **The closed ball**, with the integrals of the forms that extend to the space. -/
theorem exists_closedBall (m : ℕ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace (m + 1)) M)
      (_ : IsManifold (𝓡∂ (m + 1)) ∞ M) (_ : T2Space M) (_ : CompactSpace M) (_ : ConnectedSpace M)
      (o : Manifold.Orientation (𝓡∂ (m + 1)) M) (f : M → EuclideanSpace ℝ (Fin (m + 1))),
      ContMDiff (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ f ∧
      ∀ φ : (x : EuclideanSpace ℝ (Fin (m + 1))) →
          TangentSpace (𝓡 (m + 1)) x [⋀^Fin (m + 1)]→L[ℝ] F,
        Manifold.IsSmoothForm (𝓡 (m + 1)) φ →
        Manifold.integral (𝓡∂ (m + 1)) o (Manifold.pullback (𝓡∂ (m + 1)) (𝓡 (m + 1)) f φ) =
          ∫ z in Metric.ball 0 1, φ z (fun i => EuclideanSpace.single i (1 : ℝ)) := by
  set V := EuclideanSpace ℝ (Fin (m + 1))
  let H : V → ℝ := fun x => 1 - ‖x‖ ^ 2
  have hH : ContDiff ℝ ∞ H := contDiff_const.sub (contDiff_norm_sq ℝ)
  have hHm : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ H := hH.contMDiff
  let K : Set V := Metric.closedBall 0 1
  have hK : ∀ x, x ∈ K ↔ 0 ≤ H x := fun x => by
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg x), sub_nonneg]
  have hreg : ∀ x, H x = 0 → Function.Surjective (mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ) H x) := by
    intro x hx (r : ℝ)
    have hd : ∀ v : V, fderiv ℝ H x v = -(2 * inner ℝ x v) := fun v => by
      have h1 : HasFDerivAt H _ x := ((hasFDerivAt_id x).norm_sq).const_sub 1
      simp [h1.fderiv]
    refine ⟨(-(r / 2) : ℝ) • x, ?_⟩
    rw [mfderiv_eq_fderiv]
    refine (hd _).trans ?_
    have hx1 : ‖x‖ ^ 2 = 1 := (sub_eq_zero.1 hx).symm
    rw [inner_smul_right, real_inner_self_eq_norm_sq, hx1]
    ring
  have hi : ∀ x : V, 0 < H x → x ∈ interior K := fun x hx =>
    mem_interior.2 ⟨{y | 0 < H y}, fun y hy => (hK y).2 (le_of_lt hy),
      isOpen_lt continuous_const hH.continuous, hx⟩
  have hc : ∀ x : K, ∃ c : SubdomainChart (m + 1) K, (x : V) ∈ c.toFlat.source := fun x => by
    rcases ((hK x).1 x.2).lt_or_eq with h | h
    · exact SubdomainChart.exists_of_mem_interior (hi x h)
    · exact (exists_subdomainChart_superlevel hHm hK hreg h.symm).imp fun c hc => hc.1
  let cs : ChartedSpace (EuclideanHalfSpace (m + 1)) K := SubdomainChart.chartedSpace hc
  have hm : IsManifold (𝓡∂ (m + 1)) ∞ K := SubdomainChart.isManifold hc
  have hm1 : IsManifold (𝓡∂ (m + 1)) 1 K := .of_le (m := 1) (n := ∞) (by simp)
  have hval : ContMDiff (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ (Subtype.val : K → V) :=
    SubdomainChart.contMDiff_val hc
  have hbij := SubdomainChart.bijective_mfderiv_val hc
  have hcK : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hconn : ConnectedSpace K := isConnected_iff_connectedSpace.1
    ((convex_closedBall 0 1).isConnected ⟨0, by simp⟩)
  let o : Manifold.Orientation (𝓡∂ (m + 1)) K :=
    (Orientation.euclidean (m + 1)).comap Subtype.val (hval.of_le (by simp)) hbij
  refine ⟨K, inferInstance, cs, hm, inferInstance, hcK, hconn, o, Subtype.val, hval,
    fun φ hφ => ?_⟩
  classical
  let b : Basis (Fin (finrank ℝ V)) ℝ V := (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis.reindex
    (finCongr finrank_euclideanSpace_fin.symm)
  let g : V → K := fun z => if hz : z ∈ K then ⟨z, hz⟩ else ⟨0, by simp [K]⟩
  have hgval : ∀ z ∈ K, (g z : V) = z := fun z hz => by simp [g, hz]
  have hball : Metric.ball (0 : V) 1 ⊆ K := Metric.ball_subset_closedBall
  have hg : ∀ z ∈ Metric.ball (0 : V) 1, MDifferentiableAt (𝓡 (m + 1)) (𝓡∂ (m + 1)) g z :=
    fun z hz => by
      have h1 : ContMDiffWithinAt (𝓡 (m + 1)) (𝓡∂ (m + 1)) ∞ g univ z :=
        SubdomainChart.contMDiffWithinAt_of_comp_val hc
          ((contMDiffWithinAt_id (s := univ) (x := z)).congr_of_eventuallyEq
            (Filter.mem_of_superset (mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hz))
              fun w hw => hgval w (hball hw)) (hgval z (hball hz)))
      exact h1.contMDiffAt univ_mem |>.mdifferentiableAt (by simp)
  have hinj : InjOn g (Metric.ball 0 1) := fun z hz w hw h => by
    rw [← hgval z (hball hz), ← hgval w (hball hw), h]
  have hm' : m + 1 = finrank ℝ V := finrank_euclideanSpace_fin.symm
  have hvol : b.addHaar = volume := by
    rw [Basis.addHaar_reindex]
    exact (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).addHaar_eq_volume
  -- the differential of the parametrisation is inverse to that of the inclusion
  have hdiff : ∀ z ∈ Metric.ball (0 : V) 1, ∀ v : V,
      mfderiv (𝓡∂ (m + 1)) (𝓡 (m + 1)) (Subtype.val : K → V) (g z)
        (mfderiv (𝓡 (m + 1)) (𝓡∂ (m + 1)) g z v) = v := fun z hz v => by
    have h1 := mfderiv_comp z (hval.mdifferentiableAt (by simp)) (hg z hz)
    have h2 : (Subtype.val ∘ g : V → V) =ᶠ[𝓝 z] id :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz) fun w hw => hgval w (hball hw)
    rw [h2.mfderiv_eq, mfderiv_id] at h1
    exact (congrArg (fun L => L v) h1).symm
  rw [integral_eq_setIntegral_of_null (𝓡∂ (m + 1)) o (hφ.pullback hval).continuousInCharts hm' b
    measurableSet_ball hg hinj ?_, hvol]
  · refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    have hsign : frameSign (o.toFun (g z))
        (fun i => mfderiv (𝓡 (m + 1)) (𝓡∂ (m + 1)) g z (b i)) = 1 := by
      obtain ⟨A, hA, hAo⟩ := Orientation.preserves_comap (Orientation.euclidean (m + 1))
        (Subtype.val : K → V) (hval.of_le (by simp)) hbij (g z)
      have h1 := frameSign_map A (o.toFun (g z))
        (fun i => mfderiv (𝓡 (m + 1)) (𝓡∂ (m + 1)) g z (b i))
      have h2 : (A ∘ fun i => mfderiv (𝓡 (m + 1)) (𝓡∂ (m + 1)) g z (b i)) = b :=
        funext fun i => (hA _).trans (hdiff z hz (b i))
      have h3 : b.orientation = _root_.Orientation.map (Fin (finrank ℝ V)) A (o.toFun (g z)) := by
        refine Eq.trans ?_ (hAo.symm.trans ?_)
        · rw [Basis.orientation_reindex]
          rfl
        · exact DFunLike.congr_fun (_root_.Orientation.reindex_refl (R := ℝ) (M := V)
            (ι := Fin (finrank ℝ V))) _
      rw [← h1, h2]
      exact frameSign_basis_of_eq h3
    have hpt : ∀ w : V, w = z → ∀ v : Fin (m + 1) → V,
        (show V [⋀^Fin (m + 1)]→L[ℝ] F from φ w) v =
          (show V [⋀^Fin (m + 1)]→L[ℝ] F from φ z) v := by
      rintro w rfl v
      rfl
    rw [hsign, one_smul]
    refine (hpt _ (hgval z (hball hz)) _).trans (congrArg (φ z) (funext fun i => ?_))
    refine (hdiff z hz _).trans ?_
    simp [b]
    rfl
  · intro x
    refine measure_mono_null (fun y hy => ?_) (addHaar_wall b.addHaar)
    have hsrc := (extChartAt (𝓡∂ (m + 1)) x).map_target hy.1
    set q := (extChartAt (𝓡∂ (m + 1)) x).symm y with hq
    have hq0 : H q = 0 := by
      refine le_antisymm (le_of_not_gt fun hpos => hy.2.2 ⟨q, ?_, ?_⟩) ((hK q).1 q.2)
      · rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _)]
        exact sub_pos.1 hpos
      · exact Subtype.ext (hgval q q.2)
    obtain ⟨c, hcq, hc0⟩ := exists_subdomainChart_superlevel hHm hK hreg hq0
    have hb := (SubdomainChart.isBoundaryPoint_iff hc c q hcq).2 ((hc0 _ hcq).trans hq0)
    rw [isBoundaryPoint_iff_extChartAt_apply_zero hsrc, hq,
      (extChartAt (𝓡∂ (m + 1)) x).right_inv hy.1] at hb
    exact hb

end FurtherTheory.BoundaryValues

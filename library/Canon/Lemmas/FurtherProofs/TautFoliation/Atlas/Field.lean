/-
Smooth fields across a co-oriented foliation.
-/
import Canon.Lemmas.GaugeAnalysis.ContactExistence.Perturbation
import Canon.Lemmas.FurtherProofs.TautFoliation.Atlas.Leafwise
import Canon.Lemmas.FurtherProofs.TautFoliation.Atlas.Rising
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowAtlas
import Canon.Lemmas.Topology.Pseudogroup.CoorientableSmooth

/-!
# Fields across a foliation

A co-oriented foliation of a three-manifold with a continuous field of tangent planes has a smooth
vector field along which the transverse coordinates increase.

## Main results

* `FurtherProofs.TautFoliation.exists_rising_field`
-/

open Set Filter Topology.Pseudogroup
open scoped Manifold ContDiff Topology
open GaugeAnalysis.ContactExistence (Space3)

noncomputable section

namespace FurtherProofs.TautFoliation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {F : CodimensionFoliation 3 1 M} {S : Set (OpenPartialHomeomorph M (Plane × Line))}
  {φ ψ : OpenPartialHomeomorph M (Plane × Line)} {x : M}

/-- The transverse coordinate of the chart `φ`, in the chart of the manifold at `x`. -/
def heightInChart (φ : OpenPartialHomeomorph M (Plane × Line)) (x : M) (a : Space3) : ℝ :=
  (φ ((extChartAt (𝓡 3) x).symm a)).2 0

omit [IsManifold (𝓡 3) ∞ M] in
/-- Near a point where the plaques are uniformly close to their tangent plane, the range of `D`, the
transverse coordinate changes along the short segments in each direction across this plane. -/
theorem eventually_ne {D : Plane →L[ℝ] Space3} (hD : Function.Injective D)
    (happ : ∀ η > 0, ∀ᶠ p : M × M in 𝓝 (x, x), (φ p.1).2 = (φ p.2).2 →
      ‖extChartAt (𝓡 3) x p.2 - extChartAt (𝓡 3) x p.1 - D ((φ p.2).1 - (φ p.1).1)‖ ≤
        η * ‖(φ p.2).1 - (φ p.1).1‖) {n : Space3} (hn : n ∉ range D) :
    ∀ᶠ p in shortSegments (extChartAt (𝓡 3) x x) n,
      (φ ((extChartAt (𝓡 3) x).symm p.1)).2 ≠
        (φ ((extChartAt (𝓡 3) x).symm (p.1 + p.2.1 • p.2.2))).2 := by
  let L : ℝ × Plane →ₗ[ℝ] Space3 :=
    (LinearMap.toSpanSingleton ℝ Space3 n).coprod (D : Plane →ₗ[ℝ] Space3)
  have hinj : LinearMap.ker L = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun ⟨k, u⟩ h => ?_
    change k • n + D u = 0 at h
    by_cases hk : k = 0
    · rw [hk, zero_smul, zero_add] at h
      exact Prod.ext hk (hD (h.trans (map_zero D).symm))
    · refine absurd ⟨-(k⁻¹ • u), ?_⟩ hn
      rw [map_neg, map_smul, neg_eq_iff_eq_neg, inv_smul_eq_iff₀ hk, smul_neg]
      exact eq_neg_of_add_eq_zero_right h
  obtain ⟨K, hK, hanti⟩ := L.exists_antilipschitzWith hinj
  have hK' : (0 : ℝ) < K := NNReal.coe_pos.2 hK
  have hη : 0 < 1 / (4 * (K : ℝ)) := by positivity
  have hsymm := continuousAt_extChartAt_symm (I := 𝓡 3) x
  rw [ContinuousAt, extChartAt_to_inv] at hsymm
  have htgt := extChartAt_target_mem_nhds (I := 𝓡 3) x
  have he := tendsto_end (extChartAt (𝓡 3) x x) n
  have hs := tendsto_start (extChartAt (𝓡 3) x x) n
  filter_upwards [((hsymm.comp hs).prodMk_nhds (hsymm.comp he)).eventually (happ _ hη), hs htgt,
    he htgt, tendsto_direction _ n (Metric.ball_mem_nhds n hη),
    tendsto_length _ n self_mem_nhdsWithin] with ⟨a, t, w⟩ h1 h2 h3 h4 h5 h6
  replace h1 := h1 h6
  replace h4 : ‖w - n‖ < 1 / (4 * (K : ℝ)) := mem_ball_iff_norm.1 h4
  replace h5 : 0 < t := h5
  simp only [Function.comp_apply] at h1
  rw [(extChartAt (𝓡 3) x).right_inv h2, (extChartAt (𝓡 3) x).right_inv h3,
    add_sub_cancel_left] at h1
  set u := (φ ((extChartAt (𝓡 3) x).symm (a + t • w))).1 - (φ ((extChartAt (𝓡 3) x).symm a)).1
  have h7 := hanti.le_mul_dist (t, -u) 0
  rw [dist_zero_right, map_zero, dist_zero_right] at h7
  have h8 : L (t, -u) = -(t • (w - n)) + (t • w - D u) := by
    change t • n + D (-u) = _
    rw [map_neg]
    module
  have h9 : ‖L (t, -u)‖ ≤ 1 / (4 * K) * t + 1 / (4 * K) * ‖u‖ := by
    rw [h8]
    refine (norm_add_le _ _).trans (add_le_add ?_ h1)
    rw [norm_neg, norm_smul, Real.norm_of_nonneg h5.le, mul_comm]
    exact mul_le_mul_of_nonneg_right h4.le h5.le
  have h10 : t ≤ ‖(t, -u)‖ := (le_abs_self t).trans (le_max_left _ _)
  have h11 : ‖u‖ ≤ ‖(t, -u)‖ := (norm_neg u).symm.trans_le (le_max_right _ _)
  have h12 : ‖(t, -u)‖ ≤ ‖(t, -u)‖ / 2 := by
    refine (h7.trans (mul_le_mul_of_nonneg_left (h9.trans (add_le_add
      (mul_le_mul_of_nonneg_left h10 hη.le) (mul_le_mul_of_nonneg_left h11 hη.le)))
        hK'.le)).trans ?_
    field_simp
    linarith
  linarith

omit [IsManifold (𝓡 3) ∞ M] in
/-- The transverse coordinates of two charts of a co-orientation rise in the same directions. -/
theorem rises_of_preservesTransverseDirection (h : PreservesTransverseDirection φ ψ)
    (hφ : x ∈ φ.source) (hψ : x ∈ ψ.source) {v : Space3}
    (hv : Rises (heightInChart φ x) (extChartAt (𝓡 3) x x) v) :
    Rises (heightInChart ψ x) (extChartAt (𝓡 3) x x) v := by
  obtain ⟨U, hU, hm⟩ := h (φ x)
    ⟨φ.map_source hφ, show φ.symm (φ x) ∈ ψ.source by rwa [φ.left_inv hφ]⟩
  have hsymm := continuousAt_extChartAt_symm (I := 𝓡 3) x
  rw [ContinuousAt, extChartAt_to_inv] at hsymm
  have hn : ∀ᶠ a in 𝓝 (extChartAt (𝓡 3) x x), (extChartAt (𝓡 3) x).symm a ∈ φ.source ∧
      φ ((extChartAt (𝓡 3) x).symm a) ∈ U :=
    hsymm.eventually ((φ.open_source.eventually_mem hφ).and ((φ.continuousAt hφ).eventually hU))
  filter_upwards [hv, tendsto_start _ v hn, tendsto_end _ v hn] with p h0 h1 h2
  have h3 := hm _ h1.2 _ h2.2 h0
  simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply, φ.left_inv h1.1,
    φ.left_inv h2.1] at h3
  exact h3

omit [IsManifold (𝓡 3) ∞ M] in
/-- The transverse coordinate of a chart rises or falls in each direction across the leaves. -/
theorem rises_or_rises_neg_of_notMem (hφ : φ ∈ F.charts) (hxφ : x ∈ φ.source) (hψ : ψ ∈ F.charts)
    (hx : x ∈ ψ.source) {D : Plane →L[ℝ] Space3} (hD : Function.Injective D)
    (happ : ∀ η > 0, ∀ᶠ p : M × M in 𝓝 (x, x), (φ p.1).2 = (φ p.2).2 →
      ‖extChartAt (𝓡 3) x p.2 - extChartAt (𝓡 3) x p.1 - D ((φ p.2).1 - (φ p.1).1)‖ ≤
        η * ‖(φ p.2).1 - (φ p.1).1‖) {n : Space3} (hn : n ∉ range D) :
    Rises (heightInChart ψ x) (extChartAt (𝓡 3) x x) n ∨
      Rises (heightInChart ψ x) (extChartAt (𝓡 3) x x) (-n) := by
  obtain ⟨g, hg, he⟩ := eventually_snd_transition hφ hψ hxφ hx
  have hsymm := continuousAt_extChartAt_symm (I := 𝓡 3) x
  rw [ContinuousAt, extChartAt_to_inv] at hsymm
  have hnear : ∀ᶠ a in 𝓝 (extChartAt (𝓡 3) x x),
      (φ ((extChartAt (𝓡 3) x).symm a)).2 ∈ g.source ∧ (ψ ((extChartAt (𝓡 3) x).symm a)).2 =
        g (φ ((extChartAt (𝓡 3) x).symm a)).2 :=
    hsymm.eventually (((continuous_snd.continuousAt.comp (φ.continuousAt hxφ)).eventually
      (g.open_source.mem_nhds hg)).and he)
  have hc : ∀ᶠ a in 𝓝 (extChartAt (𝓡 3) x x), ContinuousAt (heightInChart ψ x) a := by
    filter_upwards [hsymm.eventually (ψ.open_source.eventually_mem hx),
      (isOpen_extChartAt_target (I := 𝓡 3) x).eventually_mem (mem_extChartAt_target x)] with a h1 h2
    exact (PiLp.continuous_apply 2 _ 0).continuousAt.comp (continuous_snd.continuousAt.comp
      ((ψ.continuousAt h1).comp (continuousAt_extChartAt_symm'' h2)))
  refine rises_or_rises_neg hc ?_
  filter_upwards [eventually_ne hD happ hn, tendsto_start _ n hnear, tendsto_end _ n hnear]
    with p h0 h1 h2 h3
  refine h0 (g.injOn h1.1 h2.1 ?_)
  rw [← h1.2, ← h2.2]
  ext i
  fin_cases i
  exact h3

/-- The transverse coordinate of a chart rises in some direction at each point. -/
theorem exists_rises (hF : HasContinuousTangentField (𝓡 3) F) (hψ : ψ ∈ F.charts)
    (hx : x ∈ ψ.source) : ∃ v, Rises (heightInChart ψ x) (extChartAt (𝓡 3) x x) v := by
  obtain ⟨φ, hφ, hxφ, hL⟩ := hF x
  obtain ⟨D, -, hD, happ⟩ := hL.exists_approx hxφ
  obtain ⟨n, hn⟩ : ∃ n, n ∉ range D := by
    by_contra! h
    have := LinearMap.finrank_le_finrank_of_surjective (f := (D : Plane →ₗ[ℝ] Space3)) h
    simp at this
  exact (rises_or_rises_neg_of_notMem hφ hxφ hψ hx hD happ hn).elim (fun h => ⟨n, h⟩)
    fun h => ⟨-n, h⟩

/-- The direction in which a function rises does not depend on the chart of the manifold. -/
theorem rises_tangentCoordChange {x₀ : M} (hx : x ∈ (extChartAt (𝓡 3) x₀).source) {v : Space3}
    (h : Rises (heightInChart φ x₀) (extChartAt (𝓡 3) x₀ x) v) :
    Rises (heightInChart φ x) (extChartAt (𝓡 3) x x) (tangentCoordChange (𝓡 3) x₀ x x v) := by
  have hxx := mem_extChartAt_source (I := 𝓡 3) x
  have hd := hasFDerivWithinAt_tangentCoordChange (I := 𝓡 3) ⟨hxx, hx⟩
  have hc := contDiffWithinAt_ext_coord_change (I := 𝓡 3) (n := ∞) x₀ x
    (y := extChartAt (𝓡 3) x x) (by
      rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
      exact ⟨mem_extChartAt_target x, by rwa [mem_preimage, extChartAt_to_inv]⟩)
  rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at hd
  rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at hc
  have h1 : (extChartAt (𝓡 3) x₀ ∘ (extChartAt (𝓡 3) x).symm) (extChartAt (𝓡 3) x x) =
      extChartAt (𝓡 3) x₀ x := by rw [Function.comp_apply, extChartAt_to_inv]
  refine (Rises.comp (c := heightInChart φ x₀) (hc.hasStrictFDerivAt' hd (by simp)) ?_).congr ?_
  · rw [h1, tangentCoordChange_comp ⟨⟨hx, hxx⟩, hx⟩, tangentCoordChange_self hx]
    exact h
  · have hsymm := continuousAt_extChartAt_symm (I := 𝓡 3) x
    rw [ContinuousAt, extChartAt_to_inv] at hsymm
    filter_upwards [hsymm.eventually ((isOpen_extChartAt_source (I := 𝓡 3) x₀).eventually_mem hx)]
      with a ha
    rw [Function.comp_apply, heightInChart, Function.comp_apply, (extChartAt (𝓡 3) x₀).left_inv ha]
    rfl

/-- A co-oriented foliation with a continuous field of tangent planes has a smooth vector field
along which the transverse coordinates increase. -/
theorem exists_rising_field (hF : HasContinuousTangentField (𝓡 3) F) (hS : S ⊆ F.charts)
    (hcov : ∀ x, ∃ φ ∈ S, x ∈ φ.source)
    (hpres : ∀ φ ∈ S, ∀ ψ ∈ S, PreservesTransverseDirection φ ψ) :
    ∃ X : (x : M) → TangentSpace (𝓡 3) x,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M)) ∧
      ∀ ψ ∈ S, ∀ x ∈ ψ.source, Rises (heightInChart ψ x) (extChartAt (𝓡 3) x x) (X x) := by
  have := F.t2Space
  have := F.secondCountableTopology
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Space3 M
  let t : ∀ x : M, Set (TangentSpace (𝓡 3) x) := fun x => {v | ∀ ψ ∈ S, x ∈ ψ.source →
    Rises (heightInChart ψ x) (extChartAt (𝓡 3) x x) v}
  have hconv : ∀ x, Convex ℝ (t x) := fun x v hv w hw r s hr hs hrs ψ hψ hx => by
    rcases hr.eq_or_lt with rfl | hr
    · rw [zero_add] at hrs
      simpa [hrs] using hw ψ hψ hx
    rcases hs.eq_or_lt with rfl | hs
    · rw [add_zero] at hrs
      simpa [hrs] using hv ψ hψ hx
    exact (hv ψ hψ hx).add (hw ψ hψ hx) hr hs
  have hloc : ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∃ X : (x : M) → TangentSpace (𝓡 3) x,
      ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M)) U ∧
      ∀ x ∈ U, X x ∈ t x := fun x₀ => by
    obtain ⟨φ, hφ, hx₀⟩ := hcov x₀
    obtain ⟨v, hv⟩ := exists_rises hF (hS hφ) hx₀
    refine ⟨{x | x ∈ (extChartAt (𝓡 3) x₀).source ∧ x ∈ φ.source ∧
      Rises (heightInChart φ x₀) (extChartAt (𝓡 3) x₀ x) v}, ?_,
      fun x => tangentCoordChange (𝓡 3) x₀ x x v, ?_, fun x hx ψ hψ hxψ => ?_⟩
    · exact ((isOpen_extChartAt_source (I := 𝓡 3) x₀).eventually_mem (mem_extChartAt_source x₀)).and
        ((φ.open_source.eventually_mem hx₀).and
          ((continuousAt_extChartAt (I := 𝓡 3) x₀).eventually hv.eventually))
    · refine (((trivializationAt Space3 (TangentSpace (𝓡 3)) x₀).contMDiffOn_section_baseSet_iff.2
        ((contMDiffOn_const (c := v)).congr fun x hx => ?_)).mono fun x hx => ?_)
      · have hx' : x ∈ (extChartAt (𝓡 3) x₀).source := by rwa [extChartAt_source]
        exact (tangentCoordChange_comp ⟨⟨hx', mem_extChartAt_source x⟩, hx'⟩).trans
          (tangentCoordChange_self hx')
      · exact (extChartAt_source (𝓡 3) x₀ ▸ hx.1 : x ∈ (chartAt Space3 x₀).source)
    · exact rises_of_preservesTransverseDirection (hpres φ hφ ψ hψ) hx.2.1 hxψ
        (rises_tangentCoordChange hx.1 hx.2.2)
  obtain ⟨X, hX⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡 3) (n := (⊤ : ℕ∞))
    (F_fiber := Space3) (TangentSpace (𝓡 3) : M → Type _) t hconv hloc
  exact ⟨X, X.contMDiff, fun ψ hψ x hx => hX x ψ hψ hx⟩

end FurtherProofs.TautFoliation

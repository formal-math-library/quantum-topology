/-
Dense open parts of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Connection
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Dense

/-!
# Dense open parts of an orbifold

If the complement of a dense open part does not separate the manifold over a connected orbifold, the
part is connected.  Sections over the part extend over the orbifold if they extend over the
manifold.  A smooth section which is a gauge transformation between two connections over the part is
one over the orbifold.

## Main results

* `FurtherProofs.Orbifold.isPreconnected_of_dense`: connectedness.
* `FurtherProofs.Orbifold.MetricBundle.exists_isSmooth_eqOn`: sections.
* `FurtherProofs.Orbifold.QuaternionBundle.mem_gaugeGroup_of_dense`: gauge transformations.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {D : Set X} (hD : IsOpen D) (hd : Dense (proj ⁻¹' D : Set (Cover I X)))
include hD hd

/-- **Dense open parts** are connected if their complement does not separate the manifold over the
orbifold. -/
theorem isPreconnected_of_dense [LocallyConnectedSpace H] [PreconnectedSpace X]
    (h : ∀ O : Set (Cover I X), IsOpen O → IsPreconnected O → IsPreconnected (O ∩ proj ⁻¹' D)) :
    IsPreconnected D := by
  have := ChartedSpace.locallyConnectedSpace H (Cover I X)
  rintro U V hU hV hUV ⟨a, haD, haU⟩ ⟨b, hbD, hbV⟩
  by_contra! h0
  have h1 (x : X) : x ∈ interior (D ∩ U ∪ Dᶜ) ∪ interior (D ∩ V ∪ Dᶜ) := by
    obtain ⟨O, ⟨hO, hxO, hOc⟩, -⟩ := (locallyConnectedSpace_iff_hasBasis_isOpen_isConnected.1 this
      (lift x : Cover I X)).mem_iff.1 Filter.univ_mem
    have h2 {W : Set X} (hW : O ∩ proj ⁻¹' D ⊆ proj ⁻¹' (D ∩ W)) : x ∈ interior (D ∩ W ∪ Dᶜ) := by
      have h3 := isOpenMap_proj.image_mem_nhds (hO.mem_nhds hxO)
      rw [proj_lift] at h3
      refine mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset h3 ?_)
      rintro _ ⟨z, hz, rfl⟩
      by_cases hzD : proj z ∈ D
      exacts [.inl (hW ⟨hz, hzD⟩), .inr hzD]
    refine ((h O hO hOc.isPreconnected).subset_or_subset
      ((hD.inter hU).preimage continuous_proj) ((hD.inter hV).preimage continuous_proj)
      (disjoint_left.2 fun z hz hz' => h0.subset ⟨hz.1, hz.2, hz'.2⟩) fun z hz => ?_).imp h2 h2
    exact (hUV hz.2).imp (.intro hz.2) (.intro hz.2)
  obtain ⟨x, -, hx⟩ := isPreconnected_univ (interior (D ∩ U ∪ Dᶜ)) (interior (D ∩ V ∪ Dᶜ))
    isOpen_interior isOpen_interior (fun x _ => h1 x)
    ⟨a, mem_univ a, interior_maximal subset_union_left (hD.inter hU) ⟨haD, haU⟩⟩
    ⟨b, mem_univ b, interior_maximal subset_union_left (hD.inter hV) ⟨hbD, hbV⟩⟩
  obtain ⟨y, hy, hyD⟩ := hd.inter_open_nonempty _
    ((isOpen_interior.inter isOpen_interior).preimage continuous_proj)
    ⟨lift x, by rwa [mem_preimage, proj_lift]⟩
  exact h0.subset ⟨hyD, ((interior_subset hy.1).resolve_right (not_not.2 hyD)).2,
    ((interior_subset hy.2).resolve_right (not_not.2 hyD)).2⟩

omit hD in
/-- **Sections over a dense part** which extend over the manifold extend over the orbifold. -/
theorem MetricBundle.exists_isSmooth_eqOn [I.Boundaryless] {n : ℕ} {T : MetricFrame I X n}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {F : MetricBundle T W} {v : X → W}
    {g : Cover I X → W} (hg : F.cover.IsSmooth g) (hgv : EqOn g (v ∘ proj) (proj ⁻¹' D)) :
    ∃ u, F.IsSmooth u ∧ EqOn u v D := by
  obtain ⟨u, hu, hug⟩ := F.exists_isSmooth_of_dense hd hg fun w hw z hz => by
    rw [hgv hw, hgv (show proj z ∈ D from hz ▸ hw), Function.comp_apply, hz, Function.comp_apply]
  refine ⟨u, hu, fun x hx => ?_⟩
  rw [← proj_lift (I := I) x] at hx ⊢
  exact (congrFun hug _).trans (hgv hx)

omit hD in
/-- **Gauge transformations over a dense open part** are gauge transformations. -/
theorem QuaternionBundle.mem_gaugeGroup_of_dense [I.Boundaryless] {n : ℕ} {T : MetricFrame I X n}
    {F : QuaternionBundle T} {A B : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F.IsConnection A)
    (hB : F.IsConnection B) {u : X → ℍ[ℝ]} (hu : F.IsSmooth u) (h1 : ∀ x ∈ D, ‖u x‖ = 1)
    (h : ∀ i, ∀ x ∈ D, F.deriv i u x = u x * B x i - A x i * u x) :
    u ∈ F.gaugeGroup ∧ F.gaugeTransform u A = B := by
  have h4 : u ∈ F.gaugeGroup := by
    refine ⟨hu, (isOpenQuotientMap_proj I X).surjective.forall.2 fun y => ?_⟩
    have h5 : IsClosed {y : Cover I X | ‖u (proj y)‖ = 1} :=
      isClosed_eq hu.continuous_norm continuous_const
    exact h5.closure_subset_iff.2 (fun y hy => h1 _ hy) (hd y)
  refine ⟨h4, (isOpenQuotientMap_proj I X).surjective.injective_comp_right ?_⟩
  refine InstantonKnot.MetricBundle.IsSmooth.eq_of_dense (hA.gaugeTransform h4).1 hB.1 hd
    fun y hy => PiLp.ext fun i => ?_
  show F.gaugeTransform u A (proj y) i = B (proj y) i
  rw [gaugeTransform_apply, h i _ hy, mul_sub, ← mul_assoc, ← mul_assoc, add_sub_cancel,
    inv_mul_cancel₀ (ne_zero_of_mem_gaugeGroup h4 _), one_mul]

end FurtherProofs.Orbifold

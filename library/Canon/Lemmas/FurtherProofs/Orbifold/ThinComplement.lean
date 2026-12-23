/-
Open parts of an orbifold with thin complement.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Connected
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Jets
import Canon.Lemmas.FurtherProofs.Orbifold.DensePart
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Below
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CovariantDivergence
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Recentre
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.ThinCoclosed
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothCongr

/-!
# Parts of an orbifold with thin complement

Let the complement of a part of an orbifold be thin.  The part is connected if the orbifold is, and
gauge transformations over the part between connections over the orbifold extend to the orbifold.
If the orbifold is closed, then coclosed one-forms which are exact over the part vanish.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.isThin_of_finite`: finitely many points are thin.
* `FurtherProofs.Orbifold.isPreconnected_of_isThin`: connectedness.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_mem_gaugeGroup_of_isThin`: gauge
  transformations.
* `FurtherProofs.Orbifold.QuaternionBundle.eq_zero_of_isThin`: coclosed forms.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open InstantonKnot (IsThin)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ}
  {T : MetricFrame I X n} {D : Set X}

/-- **Finitely many points** of an orbifold are thin in dimension at least two. -/
theorem MetricFrame.isThin_of_finite [T2Space X] (T : MetricFrame I X n) (hn : 2 ≤ n) {S : Set X}
    (hS : S.Finite) : IsThin T.cover (proj ⁻¹' S) := by
  have := hS.countable.to_subtype
  refine InstantonKnot.isThin_of_countable (ι := S × Move I X)
    (A := fun z => {move z.2 (lift z.1.1)}) (fun z => ?_) (hS.isClosed.preimage continuous_proj)
      fun y hy => mem_iUnion.2 ⟨(⟨proj y, hy⟩, base y), (move_base y).symm⟩
  have : Nonempty (Cover I X) := ⟨lift z.1.1⟩
  exact InstantonKnot.isThin_of_finite (hn.trans_eq T.cover.finrank_eq.symm) (finite_singleton _)

omit [I.Boundaryless] in
/-- Parts with thin complement are open. -/
theorem isOpen_of_isThin (hD : IsThin T.cover (proj ⁻¹' D)ᶜ) : IsOpen D :=
  (isOpenQuotientMap_proj I X).isQuotientMap.isOpen_preimage.1 (isClosed_compl_iff.1 hD.isClosed)

private theorem dense_of_isThin (hD : IsThin T.cover (proj ⁻¹' D)ᶜ) :
    Dense (proj ⁻¹' D : Set (Cover I X)) :=
  compl_compl (proj ⁻¹' D : Set (Cover I X)) ▸ hD.dense_compl

/-- **Thin sets do not separate** a connected orbifold. -/
theorem isPreconnected_of_isThin [LocallyConnectedSpace H] [PreconnectedSpace X]
    (hD : IsThin T.cover (proj ⁻¹' D)ᶜ) : IsPreconnected D := by
  have := ChartedSpace.locallyConnectedSpace H (Cover I X)
  have hDo := isOpen_of_isThin hD
  rintro U V hU hV hUV ⟨a, haD, haU⟩ ⟨b, hbD, hbV⟩
  by_contra! h
  have h1 (x : X) : x ∈ interior (D ∩ U ∪ Dᶜ) ∪ interior (D ∩ V ∪ Dᶜ) := by
    obtain ⟨O, ⟨hO, hxO, hOc⟩, -⟩ := (locallyConnectedSpace_iff_hasBasis_isOpen_isConnected.1 this
      (lift x : Cover I X)).mem_iff.1 Filter.univ_mem
    have h2 {W : Set X} (hW : O \ (proj ⁻¹' D)ᶜ ⊆ proj ⁻¹' (D ∩ W)) :
        x ∈ interior (D ∩ W ∪ Dᶜ) := by
      have h3 := isOpenMap_proj.image_mem_nhds (hO.mem_nhds hxO)
      rw [proj_lift] at h3
      refine mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset h3 ?_)
      rintro _ ⟨z, hz, rfl⟩
      by_cases hzD : proj z ∈ D
      exacts [.inl (hW ⟨hz, not_not.2 hzD⟩), .inr hzD]
    refine ((hD.isPreconnected_diff hO hOc.isPreconnected).subset_or_subset
      ((hDo.inter hU).preimage continuous_proj) ((hDo.inter hV).preimage continuous_proj)
      (disjoint_left.2 fun z hz hz' => h.subset ⟨hz.1, hz.2, hz'.2⟩) fun z hz => ?_).imp h2 h2
    have hzD : proj z ∈ D := not_not.1 hz.2
    exact (hUV hzD).imp (.intro hzD) (.intro hzD)
  obtain ⟨x, -, hx⟩ := isPreconnected_univ (interior (D ∩ U ∪ Dᶜ)) (interior (D ∩ V ∪ Dᶜ))
    isOpen_interior isOpen_interior (fun x _ => h1 x)
    ⟨a, mem_univ a, interior_maximal subset_union_left (hDo.inter hU) ⟨haD, haU⟩⟩
    ⟨b, mem_univ b, interior_maximal subset_union_left (hDo.inter hV) ⟨hbD, hbV⟩⟩
  obtain ⟨y, hy, hyD⟩ := hD.dense_compl.inter_open_nonempty _
    ((isOpen_interior.inter isOpen_interior).preimage continuous_proj)
    ⟨lift x, by rwa [mem_preimage, proj_lift]⟩
  have hyD' : proj y ∈ D := not_not.1 hyD
  exact h.subset ⟨hyD', ((interior_subset hy.1).resolve_right (not_not.2 hyD')).2,
    ((interior_subset hy.2).resolve_right (not_not.2 hyD')).2⟩

namespace QuaternionBundle

variable {F : QuaternionBundle T} {A B : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- **Gauge transformations over a part with thin complement** between connections over the orbifold
extend to the orbifold. -/
theorem exists_mem_gaugeGroup_of_isThin (hD : IsThin T.cover (proj ⁻¹' D)ᶜ) (hA : F.IsConnection A)
    (hB : F.IsConnection B) {v : X → ℍ[ℝ]} (hv : ∀ x ∈ D, F.IsSmoothAt v x)
    (h1 : ∀ x ∈ D, ‖v x‖ = 1)
    (h : ∀ i, ∀ x ∈ D, F.deriv i v x = v x * B x i - A x i * v x) :
    ∃ u ∈ F.gaugeGroup, EqOn u v D ∧ F.gaugeTransform u A = B := by
  have hd := dense_of_isThin hD
  have hm {y : Cover I X} (hy : y ∉ (proj ⁻¹' D)ᶜ) : proj y ∈ D := not_not.1 hy
  -- the section extends over the manifold, and so over the orbifold
  obtain ⟨g, hg, hgv⟩ := hD.exists_isSmooth_of_deriv_eq (F := F.onCover) (b := A ∘ proj)
    (c := B ∘ proj) (g := v ∘ proj) hA.1 hB.1
    (fun y hy => MetricBundle.isSmoothAt_proj.1 (hv _ (hm hy))) (fun y hy => h1 _ (hm hy))
    fun i y hy => ((hv _ (hm hy)).isDiffAt.deriv_proj i).trans (h i _ (hm hy))
  obtain ⟨u, hu, huv⟩ := MetricBundle.exists_isSmooth_eqOn (F := F.toMetricBundle) hd hg
    fun y hy => hgv y (not_not.2 hy)
  have hDo := isOpen_of_isThin hD
  obtain ⟨h2, h3⟩ := mem_gaugeGroup_of_dense hd hA hB hu (fun x hx => huv hx ▸ h1 x hx)
    fun i x hx => by
      rw [MetricBundle.deriv_congr_of_eventuallyEq (huv.eventuallyEq_of_mem (hDo.mem_nhds hx)),
        huv hx]
      exact h i x hx
  exact ⟨u, h2, huv, h3⟩

/-- **Coclosed forms which are exact over a part with thin complement** vanish. -/
theorem eq_zero_of_isThin [T2Space X] [CompactSpace X] (hD : IsThin T.cover (proj ⁻¹' D)ᶜ)
    (hA : F.forms.IsSmooth A) (hB : F.forms.IsSmooth B) (h0 : F.covDivergence A B = 0)
    {f : X → ℍ[ℝ]} (hf : ∀ x ∈ D, F.IsSmoothAt f x) (hd : EqOn (F.covForm A f) B D) : B = 0 :=
  MetricBundle.eq_zero_of_isThin (F := (F.recentre hA).toMetricBundle) (S := Dᶜ) hD
    ((isSmooth_forms_recentre hA).2 hB)
    (fun x => (divergence_recentre hA B x).trans (congrFun h0 x))
    (fun x hx => hf x (not_not.1 hx))
    fun x hx => (congrFun (gradient_recentre hA f) x).trans (hd (not_not.1 hx))

end QuaternionBundle

end FurtherProofs.Orbifold

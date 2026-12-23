/-
Models of isomorphic bordisms are equivalent.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Agree
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Datum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Paste

/-!
# Models of isomorphic bordisms

Let two bordisms be isomorphic, and let them have metrics and connections which are products on the
ends.  Then the isomorphism is an equivalence of the bundles: far out it keeps the metrics and the
connections.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsIdentification.of_forall`: a map is an
  identification if it is one near each point.
* `FurtherProofs.InstantonKnot.Bordism.IsIsomorphism.exists_isEquivalence`: **models of isomorphic
  bordisms are equivalent**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A map is an identification if it is one near each point. -/
theorem MetricBundle.IsIdentification.of_forall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] {n : ℕ}
    {T : MetricFrame I M n} {T' : MetricFrame I' N n} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {F : MetricBundle T V} {F' : MetricBundle T' V}
    {j : OpenPartialHomeomorph N M} (h : ∀ x ∈ j.source, ∃ i : OpenPartialHomeomorph N M,
      x ∈ i.source ∧ i =ᶠ[𝓝 x] j ∧ F'.IsIdentification F i) : F'.IsIdentification F j where
  contMDiffOn x hx := by
    obtain ⟨i, hi, hij, h1⟩ := h x hx
    exact ((h1.contMDiffAt hi).congr_of_eventuallyEq hij.symm).contMDiffWithinAt
  contMDiffOn_symm y hy := by
    obtain ⟨i, hi, hij, h1⟩ := h _ (j.map_target hy)
    have h2 := h1.contMDiffAt_symm hi
    rw [hij.eq_of_nhds, j.right_inv hy] at h2
    refine (h2.congr_of_eventuallyEq ?_).contMDiffWithinAt
    have h3 := (j.symm.continuousAt hy).eventually (hij.and (i.open_source.mem_nhds hi))
    filter_upwards [h3, j.open_target.mem_nhds hy] with z hz hz'
    rw [← i.left_inv hz.2, hz.1, j.right_inv hz']
  mfderiv_frame k x hx := by
    obtain ⟨i, hi, hij, h1⟩ := h x hx
    have h2 := h1.mfderiv_frame k x hi
    rw [hij.mfderiv_eq] at h2
    exact h2.trans (congrArg (fun y => (T.frame k y : E)) hij.eq_of_nhds)
  contMDiffAt_transition {k l x} hx hk hl := by
    obtain ⟨i, hi, hij, h1⟩ := h x hx
    refine (h1.contMDiffAt_transition hi (hij.eq_of_nhds ▸ hk) hl).congr_of_eventuallyEq ?_
    filter_upwards [hij] with y hy
    rw [transition, transition, hy]
  transition_form {k l x} a p hx hk hl := by
    obtain ⟨i, hi, hij, h1⟩ := h x hx
    have h2 : F'.transition F i k l =ᶠ[𝓝 x] F'.transition F j k l := by
      filter_upwards [hij] with y hy
      rw [transition, transition, hy]
    have h3 := h1.transition_form a p hi (hij.eq_of_nhds ▸ hk) hl
    rw [h2.eq_of_nhds, hij.eq_of_nhds] at h3
    exact h3.trans (congrArg (fun L : TangentSpace I' x →L[ℝ] V →L[ℝ] V =>
      L (T'.frame a x) p + F.form k a (j x) (F'.transition F j k l x p)) h2.mfderiv_eq)

namespace Bordism

variable {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice} {X X' : Bordism N N'}
  {j : OpenPartialHomeomorph X.Space X'.Space} {U : X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- Far out the isomorphism is the identity. -/
private theorem IsIsomorphism.exists_forall_map_eq [Finite ι] [Finite κ]
    (h : X.IsIsomorphism X' j U) (m : X.Model) (m' : X'.Model) :
    ∃ r, 0 ≤ r ∧ ∀ k (p : ℝ × (slice N N' k).Slice), r < endSign ι κ k * p.1 →
      j ((m.ends.endAt k).map p) = (m'.ends.endAt k).map p ∧
        U ((m.ends.endAt k).map p) = .refl ℝ ℍ[ℝ] := by
  have h1 (k : ι ⊕ κ) : ∃ r, ∀ p : ℝ × (slice N N' k).Slice, r < endSign ι κ k * p.1 →
      j ((m.ends.endAt k).map p) = (m'.ends.endAt k).map p ∧
        U ((m.ends.endAt k).map p) = .refl ℝ ℍ[ℝ] := by
    rcases k with i | k
    · obtain ⟨r, hr⟩ := m.exists_incoming i
      obtain ⟨r', hr'⟩ := m'.exists_incoming i
      obtain ⟨s, hs⟩ := h.exists_incoming i
      refine ⟨max s (max r r'), fun p hp => ?_⟩
      obtain ⟨h2, h3, h4⟩ := (max_lt_iff.1 hp).imp id max_lt_iff.1
      have h5 : endSign ι κ (.inl i) * p.1 = -p.1 := neg_one_mul _
      rw [h5, lt_neg] at h2 h3 h4
      rw [hr p h3, hr' p h4]
      exact hs p h2
    · obtain ⟨r, hr⟩ := m.exists_outgoing k
      obtain ⟨r', hr'⟩ := m'.exists_outgoing k
      obtain ⟨s, hs⟩ := h.exists_outgoing k
      refine ⟨max s (max r r'), fun p hp => ?_⟩
      obtain ⟨h2, h3, h4⟩ := (max_lt_iff.1 hp).imp id max_lt_iff.1
      have h5 : endSign ι κ (.inr k) * p.1 = p.1 := one_mul _
      rw [h5] at h2 h3 h4
      rw [hr p h3, hr' p h4]
      exact hs p h2
  choose r hr using h1
  obtain ⟨R, hR⟩ := (finite_range r).bddAbove
  exact ⟨max R 0, le_max_right _ _, fun k p hp =>
    hr k p ((hR (mem_range_self k)).trans_lt ((le_max_left _ _).trans_lt hp))⟩

/-- **Models of isomorphic bordisms are equivalent.**  After the time `r` the isomorphism is the
identity of the ends. -/
theorem IsIsomorphism.exists_isEquivalence [Finite ι] [Finite κ] (h : X.IsIsomorphism X' j U)
    (m : X.Model) (m' : X'.Model) : ∃ r, 0 ≤ r ∧
      (∀ k t y, r < endSign ι κ k * t →
        j ((m.ends.endAt k).map (t, y)) = (m'.ends.endAt k).map (t, y)) ∧
      m.bundle.IsEquivalence m'.bundle j U {x | m.ends.time x ≤ r} := by
  obtain ⟨r, hr, h1⟩ := h.exists_forall_map_eq m m'
  have h2 {x : X.Space} (hx : r < m.ends.time x) : ∃ k p, p ∈ (m.ends.endAt k).map.source ∧
      r < endSign ι κ k * p.1 ∧ (m.ends.endAt k).map p = x := by
    obtain ⟨k, p, hp, rfl⟩ := m.ends.isEndSystem.exists_map_eq (hr.trans_lt hx)
    exact ⟨k, p, hp, hx.trans_eq (m.ends.isEndSystem.apply_map k p hp), rfl⟩
  have hK := m.ends.isEndSystem.isCompact_le r
  refine ⟨r, hr, fun k t y ht => (h1 k (t, y) ht).1, ⟨h.source_eq, h.target_eq, ?_, ?_, hK,
    .of_forall fun x hx => ?_, fun {x} hx => ?_⟩, h.map_mul⟩
  · simpa using (m.agreesAlong.symm.isPositive.trans h.isPositive).trans m'.agreesAlong.isPositive
  · have h3 := (m.agreesAlong.symm.isCovered.trans h.isCovered
      m.agreesAlong.symm.isPositive.contMDiffOn).trans m'.agreesAlong.isCovered
        (m.agreesAlong.symm.isPositive.trans h.isPositive).contMDiffOn
    simpa using h3
  · have hx' : r < m.ends.time x := not_le.1 (interior_subset hx.2)
    obtain ⟨k, p, hp, hpr, rfl⟩ := h2 hx'
    refine ⟨(m.ends.endAt k).map.symm.trans (m'.ends.endAt k).map,
      ⟨(m.ends.endAt k).map.map_source hp, ?_⟩, ?_,
      (m.ends.endAt k).isIdentification.symm.trans (m'.ends.endAt k).isIdentification⟩
    · refine ((m'.ends.endAt k).mem_source_map _).2 ((hr.trans_lt hpr).trans_eq ?_)
      exact congrArg (fun q => endSign ι κ k * q.1) ((m.ends.endAt k).map.left_inv hp).symm
    · filter_upwards [(m.ends.endAt k).map.open_target.mem_nhds
        ((m.ends.endAt k).map.map_source hp),
        m.ends.isEndSystem.contMDiff.continuous.continuousAt.eventually (lt_mem_nhds hx')]
        with z hz hz'
      obtain ⟨q, hq, rfl⟩ := (m.ends.endAt k).map.image_source_eq_target.superset hz
      refine (congrArg _ ((m.ends.endAt k).map.left_inv hq)).trans (h1 k q ?_).1.symm
      exact hz'.trans_eq (m.ends.isEndSystem.apply_map k q hq)
  · obtain ⟨k, p, hp, hpr, rfl⟩ := h2 (not_le.1 hx)
    exact (h1 k p hpr).2

end Bordism

end FurtherProofs.InstantonKnot

/-
Models of isomorphic bordisms over orbifolds are equivalent.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Datum
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Basic

/-!
# Models of isomorphic bordisms over orbifolds

Let two bordisms be isomorphic, and let them have metrics and connections which are products on the
ends.  Then the isomorphism is an equivalence of the bundles: far out it keeps the metrics and the
connections.

## Main results

* `FurtherProofs.Orbifold.Bordism.isIsomorphism_refl`: bordisms are isomorphic to themselves.
* `FurtherProofs.Orbifold.Bordism.IsIsomorphism.exists_isEquivalence`: **models of isomorphic
  bordisms are equivalent**.
-/

open scoped Manifold Quaternion Topology
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold.Bordism

open SliceType

variable {𝒮 : Type*} [SliceType 𝒮] {ι κ : Type} {N : ι → 𝒮} {N' : κ → 𝒮}

/-- **Bordisms are isomorphic to themselves.** -/
theorem isIsomorphism_refl (X : Bordism N N') :
    X.IsIsomorphism X (.refl X.Space) fun _ => .refl ℝ ℍ[ℝ] where
  source_eq := rfl
  target_eq := rfl
  isPositive := (MetricBundle.AgreesAlong.refl X.bundle.toMetricBundle).isPositive
  map_mul _ _ _ := rfl
  isCovered := (MetricBundle.AgreesAlong.refl X.bundle.toMetricBundle).isCovered
  exists_incoming _ := ⟨0, fun _ _ => ⟨rfl, rfl⟩⟩
  exists_outgoing _ := ⟨0, fun _ _ => ⟨rfl, rfl⟩⟩

variable [Finite ι] [Finite κ] {X X' : Bordism N N'}
  {j : OpenPartialHomeomorph X.Space X'.Space} {U : X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- Far out the isomorphism is the identity. -/
private theorem IsIsomorphism.exists_forall_map_eq (h : X.IsIsomorphism X' j U) (m : X.Model)
    (m' : X'.Model) :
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
theorem IsIsomorphism.exists_isEquivalence (h : X.IsIsomorphism X' j U) (m : X.Model)
    (m' : X'.Model) : ∃ r, 0 ≤ r ∧
      (∀ k t y, r < endSign ι κ k * t →
        j ((m.ends.endAt k).map (t, y)) = (m'.ends.endAt k).map (t, y)) ∧
      m.bundle.IsEquivalence m'.bundle j U {x | m.ends.time x ≤ r} := by
  obtain ⟨r, hr, h1⟩ := h.exists_forall_map_eq m m'
  have h2 {x : X.Space} (hx : r < m.ends.time x) : ∃ k p, p ∈ (m.ends.endAt k).map.source ∧
      r < endSign ι κ k * p.1 ∧ (m.ends.endAt k).map p = x := by
    obtain ⟨k, p, hp, rfl⟩ := m.ends.isEndSystem.exists_map_eq (hr.trans_lt hx)
    exact ⟨k, p, hp, hx.trans_eq (m.ends.isEndSystem.apply_map k p hp), rfl⟩
  have hK := m.ends.isEndSystem.isCompact_le r
  refine ⟨r, hr, fun k t y ht => (h1 k (t, y) ht).1, ⟨h.source_eq, h.target_eq, ?_, ?_, h.map_mul,
    hK, .of_forall_exists fun x hx => ?_, fun {x} hx => ?_⟩⟩
  · simpa using (m.agreesAlong.symm.isPositive.trans h.isPositive).trans m'.agreesAlong.isPositive
  · simpa using (m.agreesAlong.symm.isCovered.trans h.isCovered).trans m'.agreesAlong.isCovered
  · have hx' : r < m.ends.time x := not_le.1 (interior_subset hx.2)
    obtain ⟨k, p, hp, hpr, rfl⟩ := h2 hx'
    refine ⟨(m.ends.endAt k).map.symm.trans (m'.ends.endAt k).map,
      (m.ends.endAt k).isIdentification.symm.trans (m'.ends.endAt k).isIdentification,
      ⟨(m.ends.endAt k).map.map_source hp, ?_⟩, ?_⟩
    · refine ((m'.ends.endAt k).mem_source_map _).2 ((hr.trans_lt hpr).trans_eq ?_)
      exact congrArg (fun q => endSign ι κ k * q.1) ((m.ends.endAt k).map.left_inv hp).symm
    · filter_upwards [(m.ends.endAt k).map.open_target.mem_nhds
        ((m.ends.endAt k).map.map_source hp),
        m.ends.isEndSystem.contMDiff.continuous.continuousAt.eventually (lt_mem_nhds hx')]
        with z hz hz'
      obtain ⟨q, hq, rfl⟩ := (m.ends.endAt k).map.image_source_eq_target.superset hz
      refine (h1 k q ?_).1.trans (congrArg _ ((m.ends.endAt k).map.left_inv hq)).symm
      exact hz'.trans_eq (m.ends.isEndSystem.apply_map k q hq)
  · obtain ⟨k, p, hp, hpr, rfl⟩ := h2 (not_le.1 hx)
    exact (h1 k p hpr).2

end FurtherProofs.Orbifold.Bordism

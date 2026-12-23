/-
Models of two bordisms over the same metric, if an isomorphism turns the ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.KeptMetric
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Model
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.TurnedIsomorphism
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationRefl
import Canon.Lemmas.FurtherProofs.InstantonKnot.TurnedEnds.Limits

/-!
# Models of bordisms with turned ends

Let an isomorphism of bordisms be far out on each end conjugation by a gauge transformation of the
closed three-manifold.  Then both bordisms have metrics and connections which are products on the
ends, such that the metrics are the same on one four-manifold, and only the bundles differ.

## Main result

* `FurtherProofs.InstantonKnot.Bordism.IsTurnedIsomorphism.exists_ends`: **two bundles over the
  same metric**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.Bordism

variable {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice} {X X' : Bordism N N'}
  {j : OpenPartialHomeomorph X.Space X'.Space} {U : X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- Far out the isomorphism is a gauge transformation of the slices. -/
private theorem exists_gauge [Finite ι] [Finite κ] (h : X.IsTurnedIsomorphism X' j U) (m : X.Model)
    (m' : X'.Model) : ∃ (g : ∀ k, (slice N N' k).Slice → ℍ[ℝ]) (r : ℝ), 0 ≤ r ∧
      (∀ k, g k ∈ (slice N N' k).bundle.gaugeGroup) ∧
      ∀ k (p : ℝ × (slice N N' k).Slice), r < endSign ι κ k * p.1 →
        j ((m.ends.endAt k).map p) = (m'.ends.endAt k).map p ∧
          ∀ q, U ((m.ends.endAt k).map p) q = g k p.2 * q * (g k p.2)⁻¹ := by
  have h1 (k : ι ⊕ κ) : ∃ g ∈ (slice N N' k).bundle.gaugeGroup, ∃ r,
      ∀ p : ℝ × (slice N N' k).Slice, r < endSign ι κ k * p.1 →
        j ((m.ends.endAt k).map p) = (m'.ends.endAt k).map p ∧
          ∀ q, U ((m.ends.endAt k).map p) q = g p.2 * q * (g p.2)⁻¹ := by
    rcases k with i | k
    · obtain ⟨r, hr⟩ := m.exists_incoming i
      obtain ⟨r', hr'⟩ := m'.exists_incoming i
      obtain ⟨g, hg, s, hs⟩ := h.exists_incoming i
      refine ⟨g, hg, max s (max r r'), fun p hp => ?_⟩
      obtain ⟨h2, h3, h4⟩ := (max_lt_iff.1 hp).imp id max_lt_iff.1
      have h5 : endSign ι κ (.inl i) * p.1 = -p.1 := neg_one_mul _
      rw [h5, lt_neg] at h2 h3 h4
      rw [hr p h3, hr' p h4]
      exact hs p h2
    · obtain ⟨r, hr⟩ := m.exists_outgoing k
      obtain ⟨r', hr'⟩ := m'.exists_outgoing k
      obtain ⟨g, hg, s, hs⟩ := h.exists_outgoing k
      refine ⟨g, hg, max s (max r r'), fun p hp => ?_⟩
      obtain ⟨h2, h3, h4⟩ := (max_lt_iff.1 hp).imp id max_lt_iff.1
      have h5 : endSign ι κ (.inr k) * p.1 = p.1 := one_mul _
      rw [h5] at h2 h3 h4
      rw [hr p h3, hr' p h4]
      exact hs p h2
  choose g hg r hr using h1
  obtain ⟨R, hR⟩ := (finite_range r).bddAbove
  exact ⟨g, max R 0, le_max_right _ _, hg, fun k p hp =>
    hr k p ((hR (mem_range_self k)).trans_lt ((le_max_left _ _).trans_lt hp))⟩

/-- There are models whose ends begin late. -/
private theorem exists_lateModel [Finite ι] [Finite κ] (m : X.Model) (a : ℝ) :
    ∃ m' : X.Model, ∀ x, 0 < m'.ends.time x → a < m.ends.time x := by
  choose r hr using m.exists_incoming
  choose r' hr' using m.exists_outgoing
  obtain ⟨R, hR⟩ := (finite_range r).bddAbove
  obtain ⟨R', hR'⟩ := (finite_range r').bddAbove
  obtain ⟨m', h1, h2⟩ := X.exists_model (max (max a 0) (max R R'))
  refine ⟨m', fun x hx => ?_⟩
  obtain ⟨k, p, hp, rfl⟩ := m'.ends.isEndSystem.exists_map_eq hx
  have h3 {k : ι ⊕ κ} {q : ℝ × (slice N N' k).Slice} (hq : max a 0 < endSign ι κ k * q.1) :
      a < m.ends.time ((m.ends.endAt k).map q) :=
    (le_max_left a 0).trans_lt (hq.trans_eq (m.ends.isEndSystem.apply_map k q
      (((m.ends.endAt k).mem_source_map q).2 ((le_max_right a 0).trans_lt hq))).symm)
  rcases k with i | k
  · obtain ⟨q, (hq : q.1 < -_), hq'⟩ := h1 i ((m'.ends.endAt (.inl i)).map.map_source hp)
    obtain ⟨h4, h5, -⟩ := (max_lt_iff.1 (lt_neg.1 hq)).imp id max_lt_iff.1
    refine (h3 (k := .inl i) (h4.trans_eq (neg_one_mul _).symm)).trans_eq (congrArg m.ends.time ?_)
    exact (hr i q (lt_neg.1 ((hR (mem_range_self i)).trans_lt h5))).trans hq'
  · obtain ⟨q, (hq : _ < q.1), hq'⟩ := h2 k ((m'.ends.endAt (.inr k)).map.map_source hp)
    obtain ⟨h4, -, h5⟩ := (max_lt_iff.1 hq).imp id max_lt_iff.1
    refine (h3 (k := .inr k) (h4.trans_eq (one_mul _).symm)).trans_eq (congrArg m.ends.time ?_)
    exact (hr' k q ((hR' (mem_range_self k)).trans_lt h5)).trans hq'

/-- **Two bundles over the same metric.**  The first one belongs to the second bordism, the other
one to the first bordism, and both connections are products on the same ends. -/
theorem IsTurnedIsomorphism.exists_ends [Finite ι] [Finite κ] (h : X.IsTurnedIsomorphism X' j U) :
    ∃ (m : X'.Model) (G : QuaternionBundle m.frame) (W : G.Ends (slice N N') (endSign ι κ))
      (V : X'.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (b : X'.Space → PiLp 2 fun _ : Fin 4 => ℍ[ℝ])
      (u : ∀ k, (slice N N' k).Slice → ℍ[ℝ]) (R : ℝ), m.bundle.IsTurn G V b ∧
        m.ends.IsTurned W V u R ∧ X.bundle.AgreesAlong G.toMetricBundle j := by
  obtain ⟨m₀⟩ := X.nonempty_model
  obtain ⟨m₁⟩ := X'.nonempty_model
  obtain ⟨_, r, hr, -, h1⟩ := exists_gauge h m₀ m₁
  obtain ⟨m, hm⟩ := exists_lateModel m₁ (r + 1)
  obtain ⟨g, R, hR, hg, h2⟩ := exists_gauge h m₀ m
  obtain ⟨F₂, V, hV, hVmul, hV', -, hF₂⟩ := QuaternionBundle.exists_agreesAlong
    (F' := X.bundle) (F := m.bundle) (j := j) (U := U)
    (by simpa using h.isPositive.trans m.agreesAlong.isPositive) h.map_mul
    (by simpa using h.isCovered.trans m.agreesAlong.isCovered h.isPositive.contMDiffOn)
  have hΩ : IsOpen {x | r < m₁.ends.time x} :=
    isOpen_lt continuous_const m₁.ends.isEndSystem.contMDiff.continuous
  have h3 : m.bundle.AgreesAlong F₂.toMetricBundle
      ((OpenPartialHomeomorph.refl X'.Space).restrOpen _ hΩ) := by
    refine ⟨((MetricBundle.AgreesAlong.refl m.bundle.toMetricBundle).restrOpen hΩ).isPositive,
      .of_forall fun x hx => ?_⟩
    have hx : r < m₁.ends.time x := hx.2
    obtain ⟨k, p, hp, rfl⟩ := m₁.ends.isEndSystem.exists_map_eq (hr.trans_lt hx)
    have h4 : (slice N N' k).bundle.cylinder.AgreesAlong m₁.bundle.toMetricBundle
        (m₁.ends.endAt k).map := ⟨(m₁.ends.endAt k).isIdentification.toIsIdentification.isPositive,
      (m₁.ends.endAt k).isIdentification.isCovered⟩
    have h5 : (slice N N' k).bundle.cylinder.AgreesAlong m₀.bundle.toMetricBundle
        (m₀.ends.endAt k).map := ⟨(m₀.ends.endAt k).isIdentification.toIsIdentification.isPositive,
      (m₀.ends.endAt k).isIdentification.isCovered⟩
    have h6 := (m.agreesAlong.symm.trans (m₁.agreesAlong.trans h4.symm)).trans
      (h5.trans (m₀.agreesAlong.symm.trans hF₂))
    simp only [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans] at h6
    refine ⟨_, .rfl, _, ?_, ?_, h6.isCovered⟩
    · have h7 : p ∈ ((m₀.ends.endAt k).map.trans j).source :=
        ⟨((m₀.ends.endAt k).mem_source_map p).2 (((m₁.ends.endAt k).mem_source_map p).1 hp),
          h.source_eq.symm ▸ mem_univ _⟩
      exact ⟨(m₁.ends.endAt k).map.map_source hp, (congrArg
        (· ∈ ((m₀.ends.endAt k).map.trans j).source) ((m₁.ends.endAt k).map.left_inv hp)).mpr h7⟩
    · filter_upwards [(m₁.ends.endAt k).map.open_target.mem_nhds
        ((m₁.ends.endAt k).map.map_source hp), hΩ.mem_nhds hx] with y hy hy'
      obtain ⟨q, hq, rfl⟩ := (m₁.ends.endAt k).map.image_source_eq_target.superset hy
      refine (congrArg (fun q => j ((m₀.ends.endAt k).map q))
        ((m₁.ends.endAt k).map.left_inv hq)).trans (h1 k q ?_).1
      exact hy'.trans_eq (m₁.ends.isEndSystem.apply_map k q hq)
  -- the connection is changed far out
  have hcut {x : X'.Space} (hx : Real.smoothTransition (2 * (m₁.ends.time x - r) - 1) ≠ 0) :
      r + 1 / 2 ≤ m₁.ends.time x := by
    by_contra! h
    exact hx (Real.smoothTransition.zero_of_nonpos (by linarith))
  obtain ⟨G, hG, hid⟩ := QuaternionBundle.exists_connection_of_agreesAlong (κ := Unit)
    (N := fun _ => X'.Space) (T' := fun _ => m.frame) (F' := fun _ => m.bundle) (F := F₂)
    (e := fun _ => (OpenPartialHomeomorph.refl X'.Space).restrOpen _ hΩ)
    (fun _ => (m.bundle.toMetricBundle.isIdentification_refl.restrOpen hΩ).toIsIdentification)
    (fun _ => h3) (fun _ _ h => absurd rfl h)
    (φ := fun _ x => Real.smoothTransition (2 * (m₁.ends.time x - r) - 1))
    (fun _ => (Real.smoothTransition.contDiff.comp ((contDiff_const.mul
      (contDiff_id.sub contDiff_const)).sub contDiff_const)).contMDiff.comp
        m₁.ends.isEndSystem.contMDiff)
    (fun _ => (closure_minimal (fun x hx => hcut hx) (isClosed_le continuous_const
      m₁.ends.isEndSystem.contMDiff.continuous)).trans fun x (hx : r + 1 / 2 ≤ _) =>
        ⟨trivial, show r < m₁.ends.time x by linarith⟩)
    (s := fun _ => {x | r + 1 < m₁.ends.time x})
    (fun _ => isOpen_lt continuous_const m₁.ends.isEndSystem.contMDiff.continuous)
    fun _ x (hx : r + 1 < m₁.ends.time x) =>
      Real.smoothTransition.one_of_one_le (show 1 ≤ 2 * (m₁.ends.time x - r) - 1 by linarith)
  have hmem {k : ι ⊕ κ} {p : ℝ × (slice N N' k).Slice} (hp : p ∈ (m.ends.endAt k).map.source) :
      r + 1 < m₁.ends.time ((m.ends.endAt k).map p) :=
    hm _ (m.ends.isEndSystem.iUnion_target.subset
      (mem_iUnion.2 ⟨k, (m.ends.endAt k).map.map_source hp⟩))
  let W : G.Ends (slice N N') (endSign ι κ) :=
    { endAt := fun k =>
        { map := (m.ends.endAt k).map
          mem_source_map := (m.ends.endAt k).mem_source_map
          isIdentification := ((m.ends.endAt k).isIdentification.trans (hid ())).of_eqOnSource
            ⟨Set.ext fun p => ⟨fun hp => ⟨hp, ⟨trivial, (lt_add_one r).trans (hmem hp)⟩, hmem hp⟩,
              fun hp => hp.1⟩, fun _ _ => rfl⟩ }
      sign_mul_self := m.ends.sign_mul_self
      time := m.ends.time
      isEndSystem := m.ends.isEndSystem }
  have hW : m.ends.IsTurned W V (fun k y => (g k y)⁻¹) R := by
    refine ⟨rfl, fun _ _ _ => rfl, fun k => QuaternionBundle.inv_mem_gaugeGroup (hg k), hR,
      fun k p q hp => ?_⟩
    have h4 := h2 k p hp
    have h5 : V ((m.ends.endAt k).map p) = (U ((m₀.ends.endAt k).map p)).symm :=
      h4.1 ▸ hV' _ (h.source_eq.symm ▸ mem_univ _)
    show (V ((m.ends.endAt k).map p)).symm q = _
    rw [h5, LinearIsometryEquiv.symm_symm, h4.2, inv_inv]
  have hcov {M : Type} [TopologicalSpace M]
      [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M]
      [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
      {F : QuaternionBundle T} {i : OpenPartialHomeomorph M X'.Space} {Y : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
      (h : F.IsCovered F₂.toMetricBundle i Y) : F.IsCovered G.toMetricBundle i Y := by
    intro k l x hx hk hl
    unfold MetricBundle.readMap
    rw [hG]
    exact h k l x hx hk hl
  obtain ⟨b, hb⟩ := hW.exists_isTurn hVmul (hcov hV)
  exact ⟨m, G, W, V, b, _, R, hb, hW, hF₂.isPositive, hcov hF₂.isCovered⟩

end FurtherProofs.InstantonKnot.Bordism

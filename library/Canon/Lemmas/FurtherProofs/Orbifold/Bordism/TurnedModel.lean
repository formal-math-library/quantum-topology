/-
Models of two bordisms over orbifolds with the same metric, if an isomorphism turns the ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.KeptMetric
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Model
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.TurnedIsomorphism
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Unique
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ExtendSection
import Canon.Lemmas.FurtherProofs.Orbifold.TurnedEnds.Limits

/-!
# Models of bordisms over orbifolds with turned ends

Let an isomorphism of bordisms be far out on each end conjugation by a gauge transformation of the
closed three-orbifold.  Then both bordisms have metrics and connections which are products on the
ends, such that the metrics are the same on one four-orbifold, and only the bundles differ.

## Main result

* `FurtherProofs.Orbifold.Bordism.IsTurnedIsomorphism.exists_ends`: **two bundles over the same
  metric**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open FurtherProofs.InstantonKnot (pushFun pushFun_apply)

noncomputable section

namespace FurtherProofs.Orbifold.Bordism

open OrbifoldSpace SliceType

variable {𝒮 : Type*} [SliceType 𝒮] {ι κ : Type} {N : ι → 𝒮} {N' : κ → 𝒮} {X X' : Bordism N N'}
  {j : OpenPartialHomeomorph X.Space X'.Space} {U : X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- Far out the isomorphism is a gauge transformation of the slices. -/
private theorem exists_gauge [Finite ι] [Finite κ] (h : X.IsTurnedIsomorphism X' j U) (m : X.Model)
    (m' : X'.Model) : ∃ (g : ∀ k, (slice N N' k).Slice → ℍ[ℝ]) (r : ℝ), 0 ≤ r ∧
      (∀ k, g k ∈ (slice N N' k).bundle.gaugeGroup) ∧
      ∀ k (p : ℝ × (slice N N' k).Slice), r < endSign ι κ k * p.1 →
        j ((m.ends.endAt k).map p) = (m'.ends.endAt k).map p ∧
          (lift ((m.ends.endAt k).map p) ∈
            (regular : Set (Cover (𝓘(ℝ, ℝ).prod (𝓡 3)) X.Space)) →
              ∀ q, U ((m.ends.endAt k).map p) q = g k p.2 * q * (g k p.2)⁻¹) := by
  have h1 (k : ι ⊕ κ) : ∃ g ∈ (slice N N' k).bundle.gaugeGroup, ∃ r,
      ∀ p : ℝ × (slice N N' k).Slice, r < endSign ι κ k * p.1 →
        j ((m.ends.endAt k).map p) = (m'.ends.endAt k).map p ∧
          (lift ((m.ends.endAt k).map p) ∈
            (regular : Set (Cover (𝓘(ℝ, ℝ).prod (𝓡 3)) X.Space)) →
              ∀ q, U ((m.ends.endAt k).map p) q = g p.2 * q * (g p.2)⁻¹) := by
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
  · have hp' : 0 < -1 * p.1 := ((m'.ends.endAt (.inl i)).mem_source_map p).1 hp
    obtain ⟨t, ht, hq⟩ := h1 i p (by linarith)
    obtain ⟨h4, h5, -⟩ := (max_lt_iff.1 (lt_neg.1 ht)).imp id max_lt_iff.1
    refine (h3 (k := .inl i) (q := (t, p.2)) (h4.trans_eq (neg_one_mul _).symm)).trans_eq
      (congrArg m.ends.time ?_)
    exact (hr i (t, p.2) (lt_neg.1 ((hR (mem_range_self i)).trans_lt h5))).trans hq.symm
  · have hp' : 0 < 1 * p.1 := ((m'.ends.endAt (.inr k)).mem_source_map p).1 hp
    obtain ⟨t, ht, hq⟩ := h2 k p (by linarith)
    obtain ⟨h4, -, h5⟩ := (max_lt_iff.1 ht).imp id max_lt_iff.1
    refine (h3 (k := .inr k) (q := (t, p.2)) (h4.trans_eq (one_mul _).symm)).trans_eq
      (congrArg m.ends.time ?_)
    exact (hr' k (t, p.2) ((hR' (mem_range_self k)).trans_lt h5)).trans hq.symm

/-- The ends of a model are half cylinders for all bundles with the sections of the bordism. -/
private theorem agreesAlong_map (m : X.Model) {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) X.Space 4}
    {F : QuaternionBundle T} (h : X.bundle.AgreesAlong F.toMetricBundle (.refl X.Space))
    (k : ι ⊕ κ) : (slice N N' k).bundle.cylinder.AgreesAlong F.toMetricBundle
      (m.ends.endAt k).map := by
  have h1 : (slice N N' k).bundle.cylinder.AgreesAlong m.bundle.toMetricBundle
      (m.ends.endAt k).map := ⟨(m.ends.endAt k).isIdentification.toIsIdentification.isPositive,
    (m.ends.endAt k).isIdentification.isCovered⟩
  simpa using h1.trans (m.agreesAlong.symm.trans h)

/-- Gauge transformations of the slices are far out a section of the bundle. -/
private theorem exists_section [Finite ι] [Finite κ] (m m' : X.Model)
    {g : ∀ k, (slice N N' k).Slice → ℍ[ℝ]} (hg : ∀ k, g k ∈ (slice N N' k).bundle.gaugeGroup)
    {a : ℝ} (ha : 0 < a) : ∃ w, m'.bundle.IsSmooth w ∧
      ∀ k, ∀ p ∈ (m.ends.endAt k).map.source, a ≤ endSign ι κ k * p.1 →
        w ((m.ends.endAt k).map p) = g k p.2 := by
  classical
  have := Fintype.ofFinite (ι ⊕ κ)
  let v (x : X.Space) : ℍ[ℝ] := ∑ k, pushFun (m.ends.endAt k).map 0 (fun p => g k p.2) x
  have hv {k : ι ⊕ κ} {p : ℝ × (slice N N' k).Slice} (hp : p ∈ (m.ends.endAt k).map.source) :
      v ((m.ends.endAt k).map p) = g k p.2 := by
    refine (Finset.sum_eq_single k (fun l _ hlk => if_neg fun h => ?_)
      fun h => absurd (Finset.mem_univ k) h).trans
        (pushFun_apply 0 (fun p : ℝ × (slice N N' k).Slice => g k p.2) hp)
    exact disjoint_left.1 (m.ends.isEndSystem.disjoint hlk) h ((m.ends.endAt k).map.map_source hp)
  have ht := m.ends.isEndSystem.contMDiff.continuous
  obtain ⟨w, hw, hwv⟩ := MetricBundle.exists_isSmooth_eventuallyEq (F := m'.bundle.toMetricBundle)
    (w := v) (isClosed_le continuous_const ht : IsClosed {x | a ≤ m.ends.time x})
    (isOpen_lt continuous_const ht : IsOpen {x | 0 < m.ends.time x}) (fun x hx => ha.trans_le hx)
    fun x hx => by
      obtain ⟨k, p, hp, rfl⟩ := m.ends.isEndSystem.exists_map_eq hx
      refine ((agreesAlong_map m m'.agreesAlong k).isCovered.isSmoothAt_comp_iff hp).1
        (((QuaternionBundle.static_mem_gaugeGroup (hg k)).1.isSmoothAt p).congr_of_eventuallyEq ?_)
      filter_upwards [(m.ends.endAt k).map.open_source.mem_nhds hp] with q hq using hv hq
  exact ⟨w, hw, fun k p hp hpa => (hwv _ (hpa.trans_eq
    (m.ends.isEndSystem.apply_map k p hp).symm)).eq_of_nhds.trans (hv hp)⟩

/-- **Two bundles over the same metric.**  The first one belongs to the second bordism, the other
one to the first bordism, and both connections are products on the same ends. -/
theorem IsTurnedIsomorphism.exists_ends [Finite ι] [Finite κ] (h : X.IsTurnedIsomorphism X' j U) :
    ∃ (m : X'.Model) (G : QuaternionBundle m.frame) (W : G.Ends (slice N N') (endSign ι κ))
      (V : X'.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (b : X'.Space → PiLp 2 fun _ : Fin 4 => ℍ[ℝ])
      (u : ∀ k, (slice N N' k).Slice → ℍ[ℝ]) (R : ℝ), m.bundle.IsTurn G V b ∧
        m.ends.IsTurned W V u R ∧ X.bundle.AgreesAlong G.toMetricBundle j := by
  obtain ⟨m₀⟩ := X.nonempty_model
  obtain ⟨m₁⟩ := X'.nonempty_model
  obtain ⟨g₁, r, hr, hg₁, h1⟩ := exists_gauge h m₀ m₁
  obtain ⟨m, hm⟩ := exists_lateModel m₁ (r + 2)
  obtain ⟨g, R, hR, hg, h2⟩ := exists_gauge h m₀ m
  obtain ⟨w, hw, hwg⟩ := exists_section m₁ m hg₁ (a := r + 1) (by positivity)
  have ht := m₁.ends.isEndSystem.contMDiff.continuous
  have hinj := j.injOn
  rw [h.source_eq, injOn_univ] at hinj
  -- the points far out on the ends
  have hO {x : X.Space} (hx : r + 1 < m₁.ends.time (j x)) : ∃ k,
      ∃ p ∈ (m₁.ends.endAt k).map.source, r + 1 < endSign ι κ k * p.1 ∧
        (m₀.ends.endAt k).map p = x := by
    obtain ⟨k, p, hp, hpx⟩ := m₁.ends.isEndSystem.exists_map_eq
      ((by positivity : 0 < r + 1).trans hx)
    have h3 := hx.trans_eq ((congrArg m₁.ends.time hpx).symm.trans
      (m₁.ends.isEndSystem.apply_map k p hp))
    exact ⟨k, p, hp, h3, hinj ((h1 k p ((lt_add_one r).trans h3)).1.trans hpx)⟩
  have hw1 (x) (hx : x ∈ {x | r + 1 < m₁.ends.time x}) : ‖w x‖ = 1 := by
    obtain ⟨k, p, hp, rfl⟩ := m₁.ends.isEndSystem.exists_map_eq
      ((by positivity : 0 < r + 1).trans hx)
    exact (congrArg norm (hwg k p hp ((le_of_lt hx).trans_eq
      (m₁.ends.isEndSystem.apply_map k p hp)))).trans ((hg₁ k).2 p.2)
  have hF (x) (_ : x ∈ j.source) (hx : r + 1 < m₁.ends.time (j x)) :
      X.bundle.AgreesAt m.bundle.toMetricBundle j x := by
    obtain ⟨k, p, hp, hpr, rfl⟩ := hO hx
    refine ((agreesAlong_map m₀ (.refl _) k).agreesAt ?_).of_comp_eq
      ((agreesAlong_map m₁ m.agreesAlong k).agreesAt hp) ?_
    · exact ((m₀.ends.endAt k).mem_source_map p).2 (((m₁.ends.endAt k).mem_source_map p).1 hp)
    · filter_upwards [(isOpen_lt continuous_const (continuous_const.mul continuous_fst)).mem_nhds
        hpr] with q hq
      exact (h1 k q ((lt_add_one r).trans hq)).1
  obtain ⟨G, V, hVmul, hV, hVU, hG, hid⟩ := QuaternionBundle.exists_agreesAlong_of_conj
    (F' := X.bundle) (F := m.bundle) (j := j) (U := U)
    (by simpa using h.isPositive.trans m.agreesAlong.isPositive) h.target_eq h.map_mul
    (by simpa using h.isCovered.trans m.agreesAlong.isCovered) (isOpen_lt continuous_const ht)
    (isClosed_le continuous_const ht : IsClosed {x | r + 2 ≤ m₁.ends.time x})
    (fun x (hx : r + 2 ≤ _) => show r + 1 < _ by linarith) hw hw1 hF fun x _ hx hr q => by
      obtain ⟨k, p, hp, hpr, rfl⟩ := hO hx
      obtain ⟨h3, h4⟩ := h1 k p ((lt_add_one r).trans hpr)
      rw [h4 hr, h3, hwg k p hp hpr.le]
  have hs : IsOpen {x | r + 2 < m₁.ends.time x} := isOpen_lt continuous_const ht
  let W : G.Ends (slice N N') (endSign ι κ) :=
    { endAt := fun k =>
        { map := (m.ends.endAt k).map
          mem_source_map := (m.ends.endAt k).mem_source_map
          isIdentification := ((m.ends.endAt k).isIdentification.trans
            (hid _ hs fun x (hx : r + 2 < _) => show r + 2 ≤ _ from hx.le)).of_eqOnSource
              ⟨Set.ext fun p => ⟨fun hp => ⟨hp, hm _ (m.ends.isEndSystem.iUnion_target.subset
                (mem_iUnion.2 ⟨k, (m.ends.endAt k).map.map_source hp⟩))⟩, fun hp => hp.1⟩,
                  fun _ _ => rfl⟩ }
      sign_mul_self := m.ends.sign_mul_self
      time := m.ends.time
      isEndSystem := m.ends.isEndSystem }
  have hW : m.ends.IsTurned W V (fun k y => (g k y)⁻¹) R := by
    refine ⟨rfl, fun _ _ _ => rfl, fun k => QuaternionBundle.inv_mem_gaugeGroup (hg k), hR,
      fun k p q hp hr => ?_⟩
    obtain ⟨h4, h5⟩ := h2 k p hp
    show (V ((m.ends.endAt k).map p)).symm q = _
    replace hr : lift (j ((m₀.ends.endAt k).map p)) ∈
        (regular : Set (Cover (𝓘(ℝ, ℝ).prod (𝓡 3)) X'.Space)) := h4 ▸ hr
    rw [h.isPositive.lift_mem_regular_iff (h.source_eq ▸ mem_univ _)] at hr
    have h6 := hVU _ hr (h.source_eq ▸ mem_univ _)
    simp only [proj_lift] at h6
    rw [← h4, h6, LinearIsometryEquiv.symm_symm, h5 hr, inv_inv]
  obtain ⟨b, hb⟩ := hW.exists_isTurn hVmul hV
  exact ⟨m, G, W, V, b, _, R, hb, hW, hG⟩

end FurtherProofs.Orbifold.Bordism

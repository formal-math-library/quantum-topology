/-
One end of an orbifold exchanged for that of another one.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Fibres
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Model
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.EndTerm
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.LateEnds

/-!
# Exchanged ends

Half-cylinders in an orbifold over which a bundle is isomorphic to the bundles of the slices are the
ends for some metric and some connection.  So an end can be exchanged for that of another orbifold
with an isomorphic bundle.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_ends_of_isCovered`: ends with isomorphisms.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_exchanged`: one end is exchanged.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_lateEnd`: one end begins later.
-/

open scoped Manifold ContDiff Quaternion
open Set Function

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {κ : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- **Half-cylinders with isomorphisms of the bundles** are the ends for some metric and some
connection. -/
theorem QuaternionBundle.exists_ends_of_isCovered [I.Boundaryless] [T2Space M] [J.Boundaryless]
    [Finite κ] (hε : ∀ k, ε k * ε k = 1) {e : ∀ k, OpenPartialHomeomorph (ℝ × (N k).Slice) M}
    {m : ∀ k, ℝ × (N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hs : ∀ k p, p ∈ (e k).source ↔ 0 < ε k * p.1)
    (hp : ∀ k, (N k).frame.cylinder.IsPositive T (e k))
    (hm : ∀ k x p q, m k x (p * q) = m k x p * m k x q)
    (he : ∀ k, (N k).bundle.cylinder.IsCovered F.toMetricBundle (e k) (m k))
    (hC : ∀ k, IsClosed (e k '' {p | 1 ≤ ε k * p.1}))
    (hd : Pairwise (onFun Disjoint fun k => (e k).target))
    (hK : ∀ r, 0 ≤ r → IsCompact (⋃ k, e k '' {p | r < ε k * p.1})ᶜ) :
    ∃ (T₁ : MetricFrame I M 4) (F₁ : QuaternionBundle T₁) (W : F₁.Ends N ε)
      (V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), T₁.IsPositive T (.refl M) ∧
        F₁.toMetricBundle.IsCovered F.toMetricBundle (.refl M) V ∧
        (∀ x p q, V x (p * q) = V x p * V x q) ∧
        ∀ k p, 4 ≤ ε k * p.1 → (W.endAt k).map p = e k p ∧ V (e k p) = m k p := by
  classical
  obtain ⟨n, ⟨q⟩⟩ := Finite.exists_equiv_fin κ
  obtain ⟨F₂, R, hR, hRF, h1⟩ := F.exists_withFibres (fun a => (N (q.symm a)).bundle.cylinder)
    (c := fun a => e (q.symm a)) (m := fun a => m (q.symm a)) (fun a => hp _) (fun a => hm _)
    (fun a => he _) (hd.comp_of_injective q.symm.injective)
  replace h1 (k : κ) : (N k).bundle.cylinder.AgreesAlong F₂.toMetricBundle (e k) ∧
      EqOnRegular (𝓘(ℝ, ℝ).prod J) (fun p => R (e k p)) (m k) (e k).source := by
    obtain ⟨a, rfl⟩ := q.symm.surjective k
    exact h1 a
  obtain ⟨T₁, F₁, W, h2, h3, -⟩ := QuaternionBundle.exists_lateEnds_of_agreesAlong le_rfl hε hs
    (fun k => (h1 k).1) hC hd hK
  let V (x : M) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
    if h : ∃ k, x ∈ (e k).target then m h.choose ((e h.choose).symm x) else R x
  have hV {k : κ} {x : M} (hx : x ∈ (e k).target) : V x = m k ((e k).symm x) := by
    have h : ∃ k, x ∈ (e k).target := ⟨k, hx⟩
    have h4 : h.choose = k := by
      by_contra h4
      exact disjoint_left.1 (hd h4) h.choose_spec hx
    simp only [V, dif_pos h]
    rw [h4]
  refine ⟨T₁, F₁, W, V, h2.isPositive.symm, fun x _ => ?_, fun x p q => ?_, fun k p hp => ?_⟩
  · by_cases hx : ∃ k, x ∈ (e k).target
    · obtain ⟨k, hk⟩ := hx
      obtain ⟨d, S, hd'⟩ := (h2.symm.trans (h1 k).1.symm).isCovered.trans (he k) x
        ⟨⟨trivial, hk⟩, (e k).map_target hk⟩
      refine ⟨d, S, hd'.congr fun y hy => ?_⟩
      have h4 : proj y ∈ (e k).target := (hd'.proj_mem_source hy).1.2
      exact ⟨trivial, ((e k).right_inv h4).symm, hV h4⟩
    · obtain ⟨d, S, hd'⟩ := h2.symm.isCovered.trans hRF x ⟨trivial, trivial⟩
      replace hd' : F₁.IsCoveredLift F.toMetricBundle (.refl M) R x d S :=
        hd'.congr fun _ _ => ⟨trivial, rfl, rfl⟩
      refine ⟨d, S, hd'.toIsLift, hd'.isCovered, fun {y} hy hy' => (hd'.apply_eq hy hy').trans ?_⟩
      by_cases hx' : ∃ k, proj y ∈ (e k).target
      · obtain ⟨k, hk⟩ := hx'
        have h4 : (lift (e k ((e k).symm (proj y))) : Cover I M) ∈ regular := by
          rw [(e k).right_inv hk, lift_mem_regular_iff]
          refine hy'.resolve_left ?_
          rintro rfl
          exact hx ⟨k, proj_lift (I := I) x ▸ hk⟩
        obtain ⟨c, S', hc⟩ := he k _ ((e k).map_target hk)
        rw [← hc.apply_lift, hc.mem_regular_iff hc.lift_mem_source] at h4
        have h5 := (h1 k).2 _ h4 (by simpa only [proj_lift] using (e k).map_target hk)
        simp only [proj_lift, (e k).right_inv hk] at h5
        exact h5.trans (hV hk).symm
      · simp only [V, dif_neg hx']
  · by_cases hx : ∃ k, x ∈ (e k).target
    · obtain ⟨k, hk⟩ := hx
      simp only [hV hk, hm]
    · simp only [V, dif_neg hx, hR]
  · have hp' : p ∈ (e k).source := (hs k p).2 (by linarith)
    exact ⟨h3 k p (by linarith), (hV ((e k).map_source hp')).trans
      (congrArg (m k) ((e k).left_inv hp'))⟩

namespace QuaternionBundle.Ends

/-- The late part of an end is closed. -/
private theorem isClosed_image (W : F.Ends N ε) (k : κ) {r : ℝ} (hr : 0 < r) :
    IsClosed ((W.endAt k).map '' {p | r ≤ ε k * p.1}) := by
  convert W.isEndSystem.isClosed_inter k hr using 1
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    have h1 := ((W.endAt k).mem_source_map p).2 (hr.trans_le hp)
    exact ⟨(W.endAt k).map.map_source h1, hp.trans_eq (W.isEndSystem.apply_map k p h1).symm⟩
  · rintro ⟨hx, hx'⟩
    obtain ⟨p, hp, rfl⟩ := (W.endAt k).map.image_source_eq_target.symm ▸ hx
    exact ⟨p, hx'.trans_eq (W.isEndSystem.apply_map k p hp), rfl⟩

/-- What is left without the late parts of half-cylinders is closed. -/
private theorem isClosed_compl {e : ∀ k, OpenPartialHomeomorph (ℝ × (N k).Slice) M}
    (hs : ∀ k p, p ∈ (e k).source ↔ 0 < ε k * p.1) {r : ℝ} (hr : 0 ≤ r) :
    IsClosed (⋃ k, e k '' {p | r < ε k * p.1})ᶜ :=
  (isOpen_iUnion fun k => (e k).isOpen_image_of_subset_source
    (isOpen_lt continuous_const (continuous_const.mul continuous_fst))
      fun p hp => (hs k p).2 (hr.trans_lt hp)).isClosed_compl

/-- The rest of the orbifold is compact. -/
private theorem isCompact_compl (W : F.Ends N ε) {r : ℝ} (hr : 0 ≤ r) :
    IsCompact (⋃ k, (W.endAt k).map '' {p | r < ε k * p.1})ᶜ := by
  refine (W.isEndSystem.isCompact_le r).of_isClosed_subset
    (isClosed_compl (fun k => (W.endAt k).mem_source_map) hr) fun x hx => ?_
  by_contra hxr
  have hxr : r < W.time x := not_le.1 hxr
  obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (hr.trans_lt hxr)
  exact hx (mem_iUnion.2 ⟨k, p, hxr.trans_eq (W.isEndSystem.apply_map k p hp), rfl⟩)

/-- The end as a map which keeps the sections. -/
private theorem agreesAlong [J.Boundaryless] (W : F.Ends N ε) (k : κ) :
    (N k).bundle.cylinder.AgreesAlong F.toMetricBundle (W.endAt k).map :=
  ⟨(W.endAt k).isIdentification.toIsIdentification.isPositive,
    (W.endAt k).isIdentification.isCovered⟩

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type*}
  [TopologicalSpace M₁] [OrbifoldSpace I₁ M₁] {T₁ : MetricFrame I₁ M₁ 4} {F₁ : QuaternionBundle T₁}
  {j : OpenPartialHomeomorph M₁ M} {U : M₁ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **One end is exchanged.**  Two orbifolds with ends have isomorphic bundles, and the ends of the
first one lie in those of the second one.  Then the second one has a metric and a bundle with the
end `i` of the first one in the place of its own. -/
theorem exists_exchanged [I.Boundaryless] [T2Space M] [I₁.Boundaryless] [T2Space M₁]
    [J.Boundaryless] [Finite κ] (W : F.Ends N ε) (W₁ : F₁.Ends N ε) (i : κ)
    (hs : j.source = univ) (ht : j.target = univ) (hp : T₁.IsPositive T j)
    (hU : F₁.toMetricBundle.IsCovered F.toMetricBundle j U)
    (hmul : ∀ x p q, U x (p * q) = U x p * U x q)
    (hi : ∀ k r, ∃ r', ∀ t y, r' < ε k * t → ∃ s z, r < ε k * s ∧
      j ((W₁.endAt k).map (t, y)) = (W.endAt k).map (s, z)) :
    ∃ (T₂ : MetricFrame I M 4) (F₂ : QuaternionBundle T₂) (W₂ : F₂.Ends N ε)
      (V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (r : ℝ), T₂.IsPositive T (.refl M) ∧
        F₂.toMetricBundle.IsCovered F.toMetricBundle (.refl M) V ∧
        (∀ x p q, V x (p * q) = V x p * V x q) ∧
        (∀ k ≠ i, ∀ t y, r < ε k * t → (W₂.endAt k).map (t, y) = (W.endAt k).map (t, y) ∧
          V ((W.endAt k).map (t, y)) = .refl ℝ ℍ[ℝ]) ∧
        ∀ t y, r < ε i * t → (W₂.endAt i).map (t, y) = j ((W₁.endAt i).map (t, y)) ∧
          V (j ((W₁.endAt i).map (t, y))) = U ((W₁.endAt i).map (t, y)) := by
  classical
  choose a ha using hi
  let q : M₁ ≃ₜ M := j.toHomeomorphOfSourceEqUnivTargetEqUniv hs ht
  -- the ends of the first orbifold, begun late
  obtain ⟨T₃, F₃, W₃, h1, h2, h3⟩ := QuaternionBundle.exists_lateEnds_of_agreesAlong (F := F₁)
    (le_max_left 0 (a i 0)) W₁.sign_mul_self (fun k => (W₁.endAt k).mem_source_map)
    W₁.agreesAlong (fun k => W₁.isClosed_image k one_pos) W₁.isEndSystem.disjoint
    fun r hr => W₁.isCompact_compl hr
  have h1 (k : κ) : (N k).bundle.cylinder.AgreesAlong F₁.toMetricBundle (W₃.endAt k).map := by
    simpa using (W₃.agreesAlong k).trans h1.symm
  let e (k : κ) : OpenPartialHomeomorph (ℝ × (N k).Slice) M :=
    if k = i then (W₃.endAt k).map.trans j else (W.endAt k).map
  let m (k : κ) (p : ℝ × (N k).Slice) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
    if k = i then U ((W₃.endAt k).map p) else .refl ℝ ℍ[ℝ]
  have hei : e i = (W₃.endAt i).map.trans j := if_pos rfl
  have hmi : m i = fun p => U ((W₃.endAt i).map p) := funext fun p => if_pos rfl
  have he {k : κ} (hk : k ≠ i) : e k = (W.endAt k).map := if_neg hk
  have hm {k : κ} (hk : k ≠ i) : m k = fun _ => .refl ℝ ℍ[ℝ] := funext fun p => if_neg hk
  have hs' (k : κ) (p : ℝ × (N k).Slice) : p ∈ (e k).source ↔ 0 < ε k * p.1 := by
    rcases eq_or_ne k i with rfl | hk
    · rw [hei, OpenPartialHomeomorph.trans_source, hs, preimage_univ, inter_univ]
      exact (W₃.endAt k).mem_source_map p
    · rw [he hk]
      exact (W.endAt k).mem_source_map p
  have hp' (k : κ) : (N k).frame.cylinder.IsPositive T (e k) := by
    rcases eq_or_ne k i with rfl | hk
    · exact hei ▸ (h1 k).isPositive.trans hp
    · exact he hk ▸ (W.agreesAlong k).isPositive
  have hU' (k : κ) : (N k).bundle.cylinder.IsCovered F.toMetricBundle (e k) (m k) := by
    rcases eq_or_ne k i with rfl | hk
    · rw [hei, hmi]
      exact (h1 k).isCovered.trans hU
    · rw [he hk, hm hk]
      exact (W.agreesAlong k).isCovered
  have hm' (k : κ) (x) (p q : ℍ[ℝ]) : m k x (p * q) = m k x p * m k x q := by
    rcases eq_or_ne k i with rfl | hk
    · rw [hmi]
      exact hmul _ p q
    · rw [hm hk]
      rfl
  have hC (k : κ) : IsClosed (e k '' {p | 1 ≤ ε k * p.1}) := by
    rcases eq_or_ne k i with rfl | hk
    · rw [hei, OpenPartialHomeomorph.coe_trans, image_comp]
      exact q.isClosedMap _ (W₃.isClosed_image k one_pos)
    · exact he hk ▸ W.isClosed_image k one_pos
  have hd (k : κ) : (e k).target ⊆ (W.endAt k).map.target := by
    rcases eq_or_ne k i with rfl | hk
    · rw [← (e k).image_source_eq_target]
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨t, h4, h5⟩ := h3 k p ((hs' k p).1 hp)
      obtain ⟨u, z, hu, h6⟩ := ha k 0 t p.2 ((le_max_right _ _).trans_lt h4)
      have h7 : e k p = (W.endAt k).map (u, z) := by
        rw [hei, OpenPartialHomeomorph.coe_trans, comp_apply, h5, h6]
      exact h7 ▸ (W.endAt k).map.map_source (((W.endAt k).mem_source_map _).2 hu)
    · rw [he hk]
  have hK (r : ℝ) (hr : 0 ≤ r) : IsCompact (⋃ k, e k '' {p | r < ε k * p.1})ᶜ := by
    obtain ⟨b, hb⟩ := (finite_range fun k => a k r).bddAbove
    refine ((W₁.isEndSystem.isCompact_le (max (max b r) (max 0 (a i 0) + 4))).image
      q.continuous).of_isClosed_subset (isClosed_compl hs' hr) fun x hx => ?_
    obtain ⟨y, rfl⟩ := q.surjective x
    refine ⟨y, by_contra fun hy => hx (mem_iUnion.2 ?_), rfl⟩
    obtain ⟨h4, h5⟩ := max_lt_iff.1 (not_le.1 (show ¬W₁.time y ≤ _ from hy))
    obtain ⟨h4, h6⟩ := max_lt_iff.1 h4
    obtain ⟨k, p, hp, rfl⟩ := W₁.isEndSystem.exists_map_eq (hr.trans_lt h6)
    rw [W₁.isEndSystem.apply_map k p hp] at h4 h5 h6
    rcases eq_or_ne k i with rfl | hk
    · refine ⟨k, p, h6, ?_⟩
      rw [hei]
      exact congrArg j (h2 k p h5.le)
    · obtain ⟨u, z, hu, h8⟩ := ha k r p.1 p.2 ((hb (mem_range_self k)).trans_lt h4)
      exact ⟨k, (u, z), hu, (he hk ▸ h8.symm :)⟩
  obtain ⟨T₂, F₂, W₂, V, h4, h5, h6, h7⟩ := QuaternionBundle.exists_ends_of_isCovered (F := F)
    W.sign_mul_self hs' hp' hm' hU' hC
      (fun k l hkl => (W.isEndSystem.disjoint hkl).mono (hd k) (hd l)) hK
  refine ⟨T₂, F₂, W₂, V, max 4 (max 0 (a i 0) + 4), h4, h5, h6, fun k hk t y hr => ?_,
    fun t y hr => ?_⟩
  · have h8 := h7 k (t, y) ((le_max_left _ _).trans hr.le)
    rwa [he hk, hm hk] at h8
  · have h8 := h7 i (t, y) ((le_max_left _ _).trans hr.le)
    have h9 := h2 i (t, y) ((le_max_right _ _).trans hr.le)
    simpa only [hei, hmi, OpenPartialHomeomorph.coe_trans, comp_apply, h9] using h8

/-- **One end begins later** than the others, for some metric and some connection. -/
theorem exists_lateEnd [I.Boundaryless] [T2Space M] [J.Boundaryless] [Finite κ] (W : F.Ends N ε)
    (i : κ) {c : ℝ} (hc : 0 ≤ c) :
    ∃ (T₁ : MetricFrame I M 4) (F₁ : QuaternionBundle T₁) (W₁ : F₁.Ends N ε)
      (V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), T₁.IsPositive T (.refl M) ∧
        F₁.toMetricBundle.IsCovered F.toMetricBundle (.refl M) V ∧
        (∀ x p q, V x (p * q) = V x p * V x q) ∧
        (∀ k ≠ i, ∀ t y, 4 ≤ ε k * t → (W₁.endAt k).map (t, y) = (W.endAt k).map (t, y) ∧
          V ((W.endAt k).map (t, y)) = .refl ℝ ℍ[ℝ]) ∧
        ∀ t y, 4 ≤ ε i * t → (W₁.endAt i).map (t, y) = (W.endAt i).map (t + ε i * c, y) ∧
          V ((W.endAt i).map (t + ε i * c, y)) = .refl ℝ ℍ[ℝ] := by
  classical
  let w (k : κ) : F.Ends N ε := if k = i then W.late hc else W
  have hwi : w i = W.late hc := if_pos rfl
  have hw {k : κ} (hk : k ≠ i) : w k = W := if_neg hk
  have hd (k : κ) : ((w k).endAt k).map.target ⊆ (W.endAt k).map.target := by
    rcases eq_or_ne k i with rfl | hk
    · exact hwi ▸ fun x hx => ((W.mem_target_late hc k).1 hx).1
    · rw [hw hk]
  have hs (k : κ) := ((w k).endAt k).mem_source_map
  obtain ⟨T₁, F₁, W₁, V, h1, h2, h3, h4⟩ := QuaternionBundle.exists_ends_of_isCovered (F := F)
    (m := fun _ _ => .refl ℝ ℍ[ℝ]) W.sign_mul_self hs (fun k => ((w k).agreesAlong k).isPositive)
    (fun _ _ _ _ => rfl) (fun k => ((w k).agreesAlong k).isCovered)
    (fun k => (w k).isClosed_image k one_pos)
    (fun k l hkl => (W.isEndSystem.disjoint hkl).mono (hd k) (hd l)) fun r hr => by
      refine (W.isEndSystem.isCompact_le (r + c)).of_isClosed_subset (isClosed_compl hs hr)
        fun x hx => by_contra fun hx' => hx (mem_iUnion.2 ?_)
      have h5 : r + c < W.time x := not_le.1 hx'
      obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq ((add_nonneg hr hc).trans_lt h5)
      rw [W.isEndSystem.apply_map k p hp] at h5
      rcases eq_or_ne k i with rfl | hk
      · have h6 : p.1 - ε k * c + ε k * c = p.1 := sub_add_cancel _ _
        refine ⟨k, (p.1 - ε k * c, p.2), ?_, ?_⟩
        · show r < ε k * (p.1 - ε k * c)
          rw [mul_sub, ← mul_assoc, W.sign_mul_self, one_mul]
          exact lt_sub_iff_add_lt.2 h5
        · rw [hwi, W.late_map, h6]
          rfl
      · exact ⟨k, p, (le_add_of_nonneg_right hc).trans_lt h5, hw hk ▸ rfl⟩
  refine ⟨T₁, F₁, W₁, V, h1, h2, h3, fun k hk t y ht => ?_, fun t y ht => ?_⟩
  · have h5 := h4 k (t, y) ht
    rwa [hw hk] at h5
  · have h5 := h4 i (t, y) ht
    rwa [hwi, W.late_map] at h5

end QuaternionBundle.Ends

end FurtherProofs.Orbifold

/-
The part of a four-orbifold between disjoint walls has these walls as its ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.OnPart
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.PrescribedPieces
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.TimeOnEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Identification
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Mul
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.One
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Piece

/-!
# Pieces between walls exist

Disjoint walls bound an open part of a four-orbifold with a bundle.  On the neighbourhoods of the
walls the metric and the connection are those of cylinders.  They may be changed near the walls such
that these cylinders become infinite ends.

## Main results

* `FurtherProofs.Orbifold.Wall.exists_end`: the neighbourhood of a wall as an end.
* `FurtherProofs.Orbifold.exists_isPiece`: pieces exist.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function TopologicalSpace

noncomputable section

namespace FurtherProofs.Orbifold

section Sign

variable {ε : ℝ} (hε : ε * ε = 1)
include hε

private theorem abs_mul_eq (t : ℝ) : |ε * t| = |t| := by
  rw [abs_mul, (abs_eq zero_le_one).2 (mul_self_eq_one_iff.1 hε), one_mul]

/-- The place on a wall at the times with the sign `ε`. -/
private theorem exists_signedPlace {r : ℝ} (hr : 0 ≤ r) :
    ∃ φ : OpenPartialHomeomorph ℝ ℝ, (∀ t, t ∈ φ.source ↔ -1 < ε * t) ∧
      (∀ t, φ t = ε * endPlace r (ε * t)) ∧
        (∀ p, p ∈ φ.target ↔ -(r + 4) < ε * p ∧ ε * p < r + 3) ∧ ContDiffOn ℝ ∞ φ φ.source ∧
          ContDiffOn ℝ ∞ φ.symm φ.target ∧ ∀ t ∈ φ.source, 0 < deriv φ t := by
  let m := Homeomorph.mulLeft₀ ε (left_ne_zero_of_mul_eq_one hε)
  have hm : ContDiff ℝ ∞ m := contDiff_const.mul contDiff_id
  have hm' : ContDiff ℝ ∞ m.symm := contDiff_const.mul contDiff_id
  let φ := (m.transOpenPartialHomeomorph (endPlace r)).transHomeomorph m
  have hs (t : ℝ) : t ∈ φ.source ↔ -1 < ε * t := by
    show ε * t ∈ (endPlace r).source ↔ _
    rw [endPlace_source hr]
    rfl
  refine ⟨φ, hs, fun _ => rfl, fun p => ?_,
    hm.comp_contDiffOn ((contDiffOn_endPlace hr).comp hm.contDiffOn fun _ => id),
    hm'.comp_contDiffOn ((contDiffOn_endPlace_symm hr).comp hm'.contDiffOn fun _ => id),
    fun t ht => ?_⟩
  · show ε⁻¹ * p ∈ (endPlace r).target ↔ _
    rw [endPlace_target hr, inv_eq_of_mul_eq_one_left hε]
    rfl
  · have h1 : deriv φ t = ε * (ε * deriv (endPlace r) (ε * t)) := by
      show deriv (fun t => ε * endPlace r (ε * t)) t = _
      rw [deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul]
    rw [h1, ← mul_assoc, hε, one_mul]
    exact deriv_endPlace_pos hr ((hs t).1 ht)

end Sign

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {F : QuaternionBundle T} {r : ℝ}

/-- The neighbourhood of a wall as an end of an open part. -/
theorem Wall.exists_end [J.Boundaryless] {N : SliceDatum J} (w : Wall F N r) (hr : 0 ≤ r)
    {ε : ℝ} (hε : ε * ε = 1) {O : Opens M} [Nonempty O]
    (hO : ∀ x ∈ w.map.target, x ∈ O ↔ ε * w.place x < r + 3) {G : T.Stretch}
    (hG : ∀ x ∈ w.map.target, G.toFun x = w.metric.toFun x) :
    ∃ e : OpenPartialHomeomorph (ℝ × N.Slice) O, (∀ p, p ∈ e.source ↔ -1 < ε * p.1) ∧
      (∀ p ∈ e.source, (e p : M) = w.map (ε * endPlace r (ε * p.1), p.2) ∧
        ε * w.place (e p) = endPlace r (ε * p.1)) ∧
      (∀ x : O, x ∈ e.target ↔ x.1 ∈ w.map.target) ∧
      N.bundle.cylinder.AgreesAlong ((F.stretch G).onPart O).toMetricBundle e ∧
      ∀ s, ∀ hs : IsOpen s, (∀ p ∈ s, ε * p.1 < 2 * r + 4) →
        N.bundle.cylinder.toMetricBundle.IsIdentification ((F.stretch G).onPart O).toMetricBundle
          (e.restrOpen s hs) := by
  obtain ⟨φ, h1, h2, h3, h4, h5, h6⟩ := exists_signedPlace hε hr
  have hεε (t : ℝ) : ε * (ε * t) = t := by rw [← mul_assoc, hε, one_mul]
  let i := O.openPartialHomeomorphSubtypeCoe ‹Nonempty O›
  have hi : i.target = O := O.openPartialHomeomorphSubtypeCoe_target _
  let j := w.map.trans i.symm
  have hj : N.bundle.cylinder.toMetricBundle.IsIdentification
      ((F.stretch G).onPart O).toMetricBundle j :=
    (w.isIdentification.trans_ofSet ((F.toMetricBundle.isIdentification_ofSet
      w.map.open_target).stretch hG) subset_rfl).trans
        ((F.stretch G).isIdentification_onPart (j := i) fun _ _ => rfl).symm
  have hes (p : ℝ × N.Slice) : p ∈ ((φ.prod (.refl _)).trans j).source ↔ -1 < ε * p.1 := by
    refine ⟨fun hp => (h1 _).1 hp.1.1, fun hp => ?_⟩
    have h7 := (h3 _).1 (φ.map_source ((h1 _).2 hp))
    have h8 : (φ p.1, p.2) ∈ w.map.source := by
      rw [w.source_eq]
      refine ⟨abs_lt.1 ?_, mem_univ _⟩
      rw [← abs_mul_eq hε]
      exact abs_lt.2 ⟨h7.1, h7.2.trans (by linarith)⟩
    refine ⟨⟨(h1 _).2 hp, mem_univ _⟩, h8, ?_⟩
    rw [mem_preimage, i.symm_source, hi]
    exact (hO _ (w.map.map_source h8)).2 (by rw [w.place_map h8]; exact h7.2)
  refine ⟨(φ.prod (.refl _)).trans j, hes, fun p hp => ?_,
    fun x => ⟨fun hx => hx.1.2, fun hx => ?_⟩,
    ((MetricBundle.AgreesAlong.refl N.bundle.toMetricBundle).prod h4 h5 h6).trans
      ⟨hj.toIsIdentification.isPositive, hj.isCovered⟩, fun s hs h => ?_⟩
  · have h7 : (((φ.prod (.refl _)).trans j) p : M) = w.map (ε * endPlace r (ε * p.1), p.2) := by
      rw [← h2]
      exact i.right_inv hp.2.2
    refine ⟨h7, ?_⟩
    rw [h7, w.place_map, hεε]
    rw [← h2]
    exact hp.2.1
  · refine ⟨⟨mem_univ _, hx⟩, (h3 _).2 ?_, mem_univ _⟩
    have h7 := w.place_map (w.map.map_target hx)
    have h8 := w.mem_target_iff.1 hx
    rw [← abs_mul_eq hε, abs_lt] at h8
    rw [w.map.right_inv hx] at h7
    show -(r + 4) < ε * (w.map.symm x).1 ∧ ε * (w.map.symm x).1 < r + 3
    exact h7 ▸ ⟨h8.1, (hO _ hx).1 x.2⟩
  · have h7 {t : ℝ} (ht : ε * t < 2 * r + 4) : φ t = t + -(ε * (r + 3)) := by
      rw [h2, endPlace_of_le hr ht.le, mul_sub, hεε, sub_eq_add_neg]
    refine .of_forall_exists fun p hp => ⟨_,
      (N.bundle.toMetricBundle.isIdentification_translate (-(ε * (r + 3)))).trans hj,
      ⟨mem_univ _, ?_⟩, ?_⟩
    · show (p.1 + -(ε * (r + 3)), p.2) ∈ j.source
      rw [← h7 (h p hp.2)]
      exact hp.1.2
    · filter_upwards [hs.mem_nhds hp.2] with q hq
      exact congrArg (fun t => j (t, q.2)) (h7 (h q hq))

variable {κ : Type*} [Finite κ] {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- The metric of several walls. -/
private theorem exists_stretch_eq (w : ∀ k, Wall F (N k) r)
    (hw : Pairwise (onFun Disjoint fun k => (w k).core)) :
    ∃ G : T.Stretch, (∀ k, ∀ x ∈ (w k).core, G.toFun x = (w k).metric.toFun x) ∧
      ∀ x, (∀ k, x ∉ (w k).core) → G.toFun x = 1 := by
  classical
  have := Fintype.ofFinite κ
  suffices H : ∀ A : Finset κ, ∃ G : T.Stretch,
      (∀ k ∈ A, ∀ x ∈ (w k).core, G.toFun x = (w k).metric.toFun x) ∧
        ∀ x, (∀ k ∈ A, x ∉ (w k).core) → G.toFun x = 1 by
    obtain ⟨G, h1, h2⟩ := H Finset.univ
    exact ⟨G, fun k => h1 k (Finset.mem_univ k), fun x hx => h2 x fun k _ => hx k⟩
  intro A
  induction A using Finset.cons_induction with
  | empty => exact ⟨1, fun k hk => absurd hk (Finset.notMem_empty k), fun _ _ => rfl⟩
  | cons l A hl ih =>
    obtain ⟨G, h1, h2⟩ := ih
    have hkl {k : κ} (hk : k ∈ A) : k ≠ l := fun h => hl (h ▸ hk)
    refine ⟨G * (w l).metric, fun k hk x hx => ?_, fun x hx => ?_⟩
    · rw [MetricFrame.Stretch.mul_toFun]
      rcases Finset.mem_cons.1 hk with rfl | hk
      · rw [h2 x fun m hm => disjoint_right.1 (hw (hkl hm)) hx, one_mul]
      · rw [h1 k hk x hx, (w l).metric_eq_one (disjoint_left.1 (hw (hkl hk)) hx), mul_one]
    · rw [MetricFrame.Stretch.mul_toFun, h2 x fun k hk => hx k (Finset.mem_cons_of_mem hk),
        (w l).metric_eq_one (hx l (Finset.mem_cons_self l A)), mul_one]

/-- **Pieces exist.** -/
theorem exists_isPiece [T2Space M] [J.Boundaryless] (w : ∀ k, Wall F (N k) r) (hr : 0 ≤ r)
    (hε : ∀ k, ε k * ε k = 1) {O : Opens M} [Nonempty O]
    (hO : ∀ x, x ∈ O ↔ ∀ k, ε k * (w k).place x < r + 3)
    (hw : Pairwise (onFun Disjoint fun k => (w k).core))
    (hw' : ∀ k l x, k ≠ l → x ∈ (w k).core → ε l * (w l).place x ≤ -(r + 4))
    (hK : IsCompact {x | ∀ k, ε k * (w k).place x ≤ 0}) :
    ∃ (T₁ : MetricFrame I O 4) (F₁ : QuaternionBundle T₁) (W : F₁.Ends N ε), IsPiece w W := by
  obtain ⟨G, hG, hG'⟩ := exists_stretch_eq w hw
  have hεε (k : κ) (t : ℝ) : ε k * (ε k * t) = t := by rw [← mul_assoc, hε, one_mul]
  have hm := strictMonoOn_endPlace hr
  choose e hes hev het hea hei using fun k => (w k).exists_end hr (hε k) (O := O) (G := G)
    (fun x hx => (hO x).trans ⟨fun h => h k, fun h l => by
      by_cases hkl : k = l
      · exact hkl ▸ h
      · linarith [hw' k l x hkl ((w k).target_subset hx)]⟩)
    fun x hx => hG k x ((w k).target_subset hx)
  have hd : Pairwise (onFun Disjoint fun k => (e k).target) := fun k l hkl =>
    disjoint_left.2 fun x hx hx' => disjoint_left.1 (hw hkl) ((w k).target_subset ((het k x).1 hx))
      ((w l).target_subset ((het l x).1 hx'))
  have hplace (k : κ) : Continuous fun x : O => ε k * (w k).place x :=
    continuous_const.mul ((w k).continuous_place.comp continuous_subtype_val)
  -- the points near a wall
  have hmem (k : κ) {x : O} (hx : -(r + 4) < ε k * (w k).place x) :
      ∃ p, -1 < ε k * p.1 ∧ e k p = x ∧ ε k * (w k).place x = endPlace r (ε k * p.1) := by
    have h1 : x ∈ (e k).target := by
      refine (het k x).2 ((w k).mem_target_iff.2 ?_)
      rw [← abs_mul_eq (hε k)]
      exact abs_lt.2 ⟨hx, ((hO x).1 x.2 k).trans (by linarith)⟩
    obtain ⟨p, hp, rfl⟩ := (e k).image_source_eq_target.symm ▸ h1
    exact ⟨p, (hes k p).1 hp, rfl, (hev k p hp).2⟩
  have himg (k : κ) {a : ℝ} (ha : -1 < a) : e k '' {p | a ≤ ε k * p.1} =
      {x : O | endPlace r a ≤ ε k * (w k).place x} := by
    ext x
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨p, hp : a ≤ ε k * p.1, rfl⟩
      have h1 := ha.trans_le hp
      exact ((hm.le_iff_le ha h1).2 hp).trans_eq (hev k p ((hes k p).2 h1)).2.symm
    · obtain ⟨p, hp, rfl, h1⟩ := hmem k ((endPlace_mem hr ha).1.trans_le hx)
      exact ⟨p, (hm.le_iff_le ha hp).1 (hx.trans_eq h1), rfl⟩
  -- the bundle
  obtain ⟨T₁, F₁, h1, h2⟩ := QuaternionBundle.exists_forall_isIdentification_of_restrOpen
    (F := (F.stretch G).onPart O) (F' := fun k => (N k).bundle.cylinder) (j := e) hea hd
    (D := fun k => {x : O | ε k * (w k).place x < r + 1})
    (fun k => isOpen_lt (hplace k) continuous_const)
    (fun k => eq_univ_of_forall fun x => by
      by_cases hx : ε k * (w k).place x < r + 1
      · exact .inr hx
      · obtain ⟨p, hp, rfl, -⟩ := hmem k (x := x) (by linarith)
        exact .inl ((e k).map_source ((hes k p).2 hp)))
    (s := fun k => {p | ε k * p.1 < 2 * r + 4})
    (fun k => isOpen_lt (continuous_const.mul continuous_fst) continuous_const)
    (fun k => hei k _ _ fun _ => id) fun k p hp (hp' : ε k * (w k).place (e k p) < r + 1) => by
      rw [(hev k p hp).2, show r + 1 = endPlace r (2 * r + 4) by
        rw [endPlace_of_le hr le_rfl]; ring] at hp'
      exact (hm.lt_iff_lt ((hes k p).1 hp) (by linarith : -1 < 2 * r + 4)).1 hp'
  -- the time
  obtain ⟨τ, hτ, hτ1, hτ2⟩ := exists_timeOnEnds (ε := ε) (δ := 1 / 2) (by positivity)
    (fun k x hx => ((hea k).isPositive x hx).imp fun _ => And.left) hd
    (fun k p hp => (hes k p).2 (by linarith)) fun k => by
      rw [himg k (by norm_num)]
      exact isClosed_le continuous_const (hplace k)
  let m (k : κ) : OpenPartialHomeomorph (ℝ × (N k).Slice) O := (e k).restrOpen {p | 0 < ε k * p.1}
    (isOpen_lt continuous_const (continuous_const.mul continuous_fst))
  have hms (k : κ) (p : ℝ × (N k).Slice) : p ∈ (m k).source ↔ 0 < ε k * p.1 :=
    ⟨fun h => h.2, fun h => ⟨(hes k p).2 (by linarith), h⟩⟩
  refine ⟨T₁, F₁, ⟨fun k => ⟨m k, hms k, (h1 k).restrOpen _⟩, hε, τ, hτ, fun R => ?_,
    fun k p hp => hτ1 k p ((hms k p).1 hp).le, ?_, fun k l hkl => ?_⟩, hO _, hw,
      fun hkl hx => hw' _ _ _ hkl hx, fun k p hp => (hev k p ((hes k p).2 (by linarith))).1,
        G, (OpenPartialHomeomorph.ofSet _ _).trans (O.openPartialHomeomorphSubtypeCoe ‹Nonempty O›),
          hG, hG', ?_, fun _ _ => rfl,
            h2.symm.trans ((F.stretch G).isIdentification_onPart fun _ _ => rfl)⟩
  · have h3 (k : κ) : IsCompact (e k '' (((fun t => ε k * t) '' Icc 0 R) ×ˢ univ)) :=
      ((isCompact_Icc.image (f := (ε k * ·)) (continuous_const.mul continuous_id)).prod
        isCompact_univ).image_of_continuousOn ((e k).continuousOn.mono <| by
          rintro ⟨_, y⟩ ⟨⟨t, ht, rfl⟩, -⟩
          refine (hes k _).2 ?_
          rw [hεε]
          linarith [ht.1])
    have h4 : IsCompact {x : O | ∀ k, ε k * (w k).place x ≤ 0} :=
      (Topology.IsInducing.subtypeVal.isCompact_preimage_iff fun x hx =>
        ⟨⟨x, (hO x).2 fun k => (hx k).trans_lt (by linarith)⟩, rfl⟩).2 hK
    refine (h4.union (isCompact_iUnion h3)).of_isClosed_subset
      (isClosed_le hτ.continuous continuous_const) fun x (hx : τ x ≤ R) => ?_
    by_cases h5 : ∀ k, ε k * (w k).place x ≤ 0
    · exact .inl h5
    · push Not at h5
      obtain ⟨k, hk⟩ := h5
      obtain ⟨p, hp, rfl, h6⟩ := hmem k (x := x) (by linarith)
      have h7 : 0 ≤ ε k * p.1 := by
        by_contra! h7
        rw [h6, endPlace_of_le hr (by linarith)] at hk
        linarith
      exact .inr (mem_iUnion.2 ⟨k, p,
        ⟨⟨_, ⟨h7, (hτ1 k p h7).symm.trans_le hx⟩, hεε k _⟩, mem_univ _⟩, rfl⟩)
  · ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨k, hx⟩
      obtain ⟨p, hp, rfl⟩ := (m k).image_source_eq_target.symm ▸ hx
      have h3 := (hms k p).1 hp
      exact h3.trans_eq (hτ1 k p h3.le).symm
    · intro (hx : 0 < τ x)
      obtain ⟨k, p, hp, rfl⟩ := hτ2 x hx.le
      exact ⟨k, (m k).map_source ((hms k p).2 (hτ1 k p hp ▸ hx))⟩
  · exact (hd hkl).mono (fun _ hx => hx.1) fun _ hx => hx.1
  · ext x
    simp

end FurtherProofs.Orbifold

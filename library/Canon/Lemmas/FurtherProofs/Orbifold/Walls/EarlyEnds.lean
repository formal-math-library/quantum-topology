/-
Ends of the parts between walls which begin earlier.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.CubeTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.ExistsPiece

/-!
# Early ends

The part between walls contains the whole neighbourhoods of the walls on their inner sides, and
there, too, its metric is that of a cylinder.  So the ends of the part may begin earlier.

## Main results

* `FurtherProofs.Orbifold.IsPiece.exists_end`: the neighbourhood of a wall in the part.
* `FurtherProofs.Orbifold.IsPiece.exists_early`: the ends of a part may begin earlier.
* `FurtherProofs.Orbifold.WallPart.exists_areEarlyEnds`: early ends exist.
-/

open scoped Manifold
open Set Manifold Function TopologicalSpace
open FurtherProofs.InstantonKnot (translate)

noncomputable section

namespace FurtherProofs.Orbifold

section Piece

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [J.Boundaryless] {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {r : ℝ}
  {w : ∀ k, Wall F (N k) r} {O : Opens M} {T₁ : MetricFrame I O 4} {F₁ : QuaternionBundle T₁}
  {W : F₁.Ends N ε}

/-- **The neighbourhood of a wall** in a part is an end which begins earlier. -/
theorem IsPiece.exists_end (h : IsPiece w W) (hr : 0 ≤ r) [Nonempty O] (k : κ) :
    ∃ e : OpenPartialHomeomorph (ℝ × (N k).Slice) O, (∀ p, p ∈ e.source ↔ -1 < ε k * p.1) ∧
      (∀ p ∈ e.source, (e p : M) = (w k).map (ε k * endPlace r (ε k * p.1), p.2) ∧
        ε k * (w k).place (e p) = endPlace r (ε k * p.1)) ∧
      (∀ x : O, x ∈ e.target ↔ x.1 ∈ (w k).map.target) ∧
      (N k).bundle.cylinder.toMetricBundle.IsIdentification F₁.toMetricBundle e := by
  obtain ⟨G, j, hG, -, hjs, hj, hjG⟩ := h.exists_isIdentification
  obtain ⟨e, hes, hev, het, -, hei⟩ := (w k).exists_end hr (W.sign_mul_self k) (O := O) (G := G)
    (fun x hx => h.mem_iff.trans ⟨fun h => h k, fun h' l => by
      by_cases hkl : k = l
      · exact hkl ▸ h'
      · linarith [h.place_le hkl ((w k).target_subset hx)]⟩)
    fun x hx => hG k x ((w k).target_subset hx)
  refine ⟨e, hes, hev, het, .of_forall_exists fun p hp => ?_⟩
  rcases lt_or_ge (ε k * p.1) (2 * r + 4) with hp' | hp'
  · -- the part near the inner boundary
    have hs : IsOpen {p : ℝ × (N k).Slice | ε k * p.1 < 2 * r + 4} :=
      isOpen_lt (continuous_const.mul continuous_fst) continuous_const
    let i := O.openPartialHomeomorphSubtypeCoe ‹Nonempty O›
    have h1 {q : ℝ × (N k).Slice} (hq : q ∈ e.source) (hq' : ε k * q.1 < 2 * r + 4) :
        e q ∈ j.source := by
      rw [hjs]
      intro l
      by_cases hkl : k = l
      · subst hkl
        have h2 := (strictMonoOn_endPlace hr).lt_iff_lt ((hes q).1 hq)
          (show (-1 : ℝ) < 2 * r + 4 by linarith)
        rw [(hev q hq).2]
        exact (h2.2 hq').trans_eq (by rw [endPlace_of_le hr le_rfl]; ring)
      · linarith [h.place_le hkl ((w k).target_subset ((het _).1 (e.map_source hq)))]
    have h2 {q : ℝ × (N k).Slice} (hq : q ∈ e.source) (hq' : ε k * q.1 < 2 * r + 4) :
        j (e q) = i (e q) := hj _ (h1 hq hq')
    refine ⟨_, ((hei _ hs fun _ => id).trans ((F.stretch G).isIdentification_onPart (j := i)
      fun _ _ => rfl)).trans hjG.symm, ⟨⟨⟨hp, hp'⟩, mem_univ _⟩, ?_⟩, ?_⟩
    · show i (e p) ∈ j.target
      exact h2 hp hp' ▸ j.map_source (h1 hp hp')
    · filter_upwards [e.open_source.mem_nhds hp, hs.mem_nhds hp'] with q hq hq'
      exact (j.left_inv (h1 hq hq')).symm.trans (congrArg j.symm (h2 hq hq'))
  · have h0 : 0 < ε k * p.1 := by linarith
    refine ⟨_, (W.endAt k).isIdentification, ((W.endAt k).mem_source_map p).2 h0, ?_⟩
    filter_upwards [e.open_source.mem_nhds hp, (isOpen_lt continuous_const
      (continuous_const.mul continuous_fst)).mem_nhds h0] with q hq hq0
    exact Subtype.ext ((hev q hq).1.trans (h.coe_map k q hq0).symm)

/-- **The ends of a part may begin earlier.** -/
theorem IsPiece.exists_early [Finite κ] (h : IsPiece w W) (hr : 0 ≤ r) {b : ℝ} (hb : 0 ≤ b)
    (hb' : b < 1) : ∃ W' : F₁.Ends N ε, W.IsShift W' ∧ ∀ k t y, 0 < t →
      ((W'.endAt k).map (ε k * t, y) : M) = (w k).map (ε k * endPlace r (t - b), y) := by
  rcases isEmpty_or_nonempty O with hO | hO
  · exact ⟨W, ⟨0, 0, fun k p _ => isEmptyElim ((W.endAt k).map p)⟩,
      fun k t y _ => isEmptyElim ((W.endAt k).map (ε k * t, y))⟩
  have hεε (k : κ) (t : ℝ) : ε k * (ε k * t) = t := by rw [← mul_assoc, W.sign_mul_self, one_mul]
  have hm := strictMonoOn_endPlace hr
  choose e hes hev het hei using h.exists_end hr
  let e' (k : κ) := (translate (N k).Slice (-(ε k * b))).trans (e k)
  have hmul (k : κ) (p : ℝ × (N k).Slice) :
      ε k * (translate (N k).Slice (-(ε k * b)) p).1 = ε k * p.1 - b := by
    show ε k * (p.1 + -(ε k * b)) = _
    rw [mul_add, mul_neg, hεε, sub_eq_add_neg]
  have hes' (k : κ) (p : ℝ × (N k).Slice) : p ∈ (e' k).source ↔ -1 < ε k * p.1 - b :=
    (and_iff_right (mem_univ p)).trans ((hes k _).trans (congrArg (-1 < ·) (hmul k p)).to_iff)
  have hei' (k : κ) := ((N k).bundle.toMetricBundle.isIdentification_translate
    (-(ε k * b))).trans (hei k)
  have hplace (k : κ) {p : ℝ × (N k).Slice} (hp : -1 < ε k * p.1 - b) :
      ε k * (w k).place (e' k p) = endPlace r (ε k * p.1 - b) :=
    ((hev k _ ((hes' k p).2 hp).2).2).trans (congrArg (endPlace r) (hmul k p))
  have hmap (k : κ) {p : ℝ × (N k).Slice} (hp : 0 < ε k * p.1) : (W.endAt k).map p = e k p :=
    Subtype.ext ((h.coe_map k p hp).trans (hev k p ((hes k p).2 (by linarith))).1.symm)
  have hd : Pairwise (onFun Disjoint fun k => (e' k).target) := fun k l hkl =>
    disjoint_left.2 fun x hx hx' => disjoint_left.1 (h.disjoint_core hkl)
      ((w k).target_subset ((het k x).1 hx.1)) ((w l).target_subset ((het l x).1 hx'.1))
  obtain ⟨δ, hδ, ha⟩ : ∃ δ, 0 < δ ∧ -1 < -δ - b := ⟨(1 - b) / 2, by linarith, by linarith⟩
  have hC (k : κ) : IsClosed (e' k '' {p | -δ ≤ ε k * p.1}) := by
    suffices h1 : e' k '' {p | -δ ≤ ε k * p.1} =
        {x : O | endPlace r (-δ - b) ≤ ε k * (w k).place x} from
      h1 ▸ isClosed_le continuous_const
        (continuous_const.mul ((w k).continuous_place.comp continuous_subtype_val))
    ext x
    constructor
    · rintro ⟨p, hp : -δ ≤ ε k * p.1, rfl⟩
      have h1 := sub_le_sub_right hp b
      exact ((hm.le_iff_le ha (ha.trans_le h1)).2 h1).trans_eq (hplace k (ha.trans_le h1)).symm
    · intro (hx : endPlace r (-δ - b) ≤ ε k * (w k).place x)
      have h1 : x ∈ (e k).target := (het k x).2 <| (w k).mem_target_iff.2 <| by
        have h2 := (endPlace_mem hr ha).1.trans_le hx
        have h3 := h.mem_iff.1 x.2 k
        rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with h4 | h4 <;> rw [h4] at h2 h3 <;>
          rw [abs_lt] <;> constructor <;> linarith
      obtain ⟨p, hp, rfl⟩ : ∃ p ∈ (e' k).source, e' k p = x :=
        ⟨_, (e' k).map_target ⟨h1, mem_univ _⟩, (e' k).right_inv ⟨h1, mem_univ _⟩⟩
      have h2 := (hes' k p).1 hp
      rw [hplace k h2, hm.le_iff_le ha h2] at hx
      exact ⟨p, (sub_le_sub_iff_right b).1 hx, rfl⟩
  obtain ⟨τ, hτ, hτ1, hτ2⟩ := exists_timeOnEnds hδ
    (fun k x hx => (hei' k x hx).imp fun _ h => h.toIsLift) hd
    (fun k p hp => (hes' k p).2 (by linarith)) hC
  let m (k : κ) : OpenPartialHomeomorph (ℝ × (N k).Slice) O := (e' k).restrOpen {p | 0 < ε k * p.1}
    (isOpen_lt continuous_const (continuous_const.mul continuous_fst))
  have hms (k : κ) (p : ℝ × (N k).Slice) : p ∈ (m k).source ↔ 0 < ε k * p.1 :=
    ⟨fun h => h.2, fun h => ⟨(hes' k p).2 (by linarith), h⟩⟩
  refine ⟨⟨fun k => ⟨m k, hms k, (hei' k).restrOpen _⟩, W.sign_mul_self, τ, hτ, fun R => ?_,
    fun k p hp => hτ1 k p ((hms k p).1 hp).le, ?_, fun k l hkl => ?_⟩,
      ⟨fun _ => -b, b, fun k p hp => ?_⟩, fun k t y ht => ?_⟩
  · refine (W.isEndSystem.isCompact_le (max R 0)).of_isClosed_subset
      (isClosed_le hτ.continuous continuous_const) fun x (hx : τ x ≤ R) => ?_
    show W.time x ≤ max R 0
    by_contra! hx'
    obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq ((le_max_right R 0).trans_lt hx')
    have h1 := ((W.endAt k).mem_source_map p).1 hp
    have h2 : ε k * (p.1 + ε k * b) = ε k * p.1 + b := by rw [mul_add, hεε]
    have h3 := hτ1 k (p.1 + ε k * b, p.2) (h2.symm ▸ by linarith)
    have h4 : e' k (p.1 + ε k * b, p.2) = (W.endAt k).map p :=
      (congrArg (fun t => e k (t, p.2)) (add_neg_cancel_right p.1 (ε k * b))).trans (hmap k h1).symm
    rw [h4, h2] at h3
    have h5 : ε k * p.1 + b ≤ R := h3.symm.trans_le hx
    have h6 : R < ε k * p.1 :=
      (le_max_left R 0).trans_lt (hx'.trans_eq (W.isEndSystem.apply_map k p hp))
    linarith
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
  · refine Eq.trans ?_ (hmap k ?_).symm
    · exact congrArg (fun t => e k (p.1 + t, p.2)) (mul_neg _ _).symm
    · rw [mul_add, hεε]
      linarith
  · have h1 := hmul k (ε k * t, y)
    rw [hεε] at h1
    refine ((hev k _ ((hes' k (ε k * t, y)).2 ?_).2).1).trans ?_
    · rw [hεε]
      linarith
    · exact congrArg (fun t => (w k).map (ε k * endPlace r t, y)) h1

end Piece

variable {M : Type} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r : ℝ}

/-- **Early ends exist.** -/
theorem WallPart.exists_areEarlyEnds {κ : Type} [Finite κ] {N : κ → SliceDatum (𝓡 3)}
    {w : ∀ k, Wall F (N k) r} {ε : κ → ℝ} (X : WallPart w ε) (hr : 0 ≤ r) {b : ℝ} (hb : 0 ≤ b)
    (hb' : b < 1) : ∃ W, X.AreEarlyEnds b W :=
  X.isPiece.exists_early hr hb hb'

end FurtherProofs.Orbifold

/-
Joins of cylinders over closed orbifolds exist.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.Cross
import Canon.Lemmas.Manifold.PartialGluing
import Canon.Lemmas.FurtherProofs.Orbifold.Union.Agree
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.CylinderJoin

/-!
# Existence of joins over orbifolds

The complement of the slits is glued to the product of `S` and the punctured plane along the
crosswise map.  The time is the one of the cylinder off the slits.  It is proper.

## Main result

* `FurtherProofs.Orbifold.Join.IsPair.exists_isJoin`: the join exists.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace FurtherProofs.Orbifold.Join

open InstantonKnot.Join (fold norm_fold_le mem_ring_of_norm_fold_lt analyticAt_fold)

section Topology

variable {S Y : Type} [TopologicalSpace S] [CompactSpace S] [TopologicalSpace Y] [T2Space Y]
  {u : Bool → OpenPartialHomeomorph (ℝ × S) Y}

/-- The slits are closed. -/
theorem isClosed_slits (h : IsPair u) : IsClosed (slits u) := by
  have h1 (b : Bool) : Continuous fun s => u b (0, s) :=
    (u b).continuousOn.comp_continuous (by fun_prop) fun s => h.mem_source b _
  have h2 : slits u = Icc (-1) 1 ×ˢ ⋃ b, range fun s => u b (0, s) := by
    ext q
    simp [slits, abs_le]
  rw [h2]
  exact isClosed_Icc.prod (isClosed_iUnion_of_finite fun b => (isCompact_range (h1 b)).isClosed)

/-- The topological join. -/
private theorem exists_isJoin_of_cross [T2Space S] [Nonempty S] [CompactSpace Y] (h : IsPair u)
    {e : OpenPartialHomeomorph (ℝ × ℝ × S) (ℝ × Y)}
    (he : e.source = {p | toPlane p ≠ 0 ∧ ‖toPlane p‖ ≠ 1}) (he' : ∀ p, e p = cross u p) :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : T2Space Z) (i : OpenPartialHomeomorph (ℝ × Y) Z)
      (r : OpenPartialHomeomorph (ℝ × ℝ × S) Z) (t : Z → ℝ), IsJoin u i r t := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have hes {p : ℝ × ℝ × S} : p ∈ e.source ↔ toPlane p ≠ 0 ∧ ‖toPlane p‖ ≠ 1 := he ▸ Iff.rfl
  have hne {p : ℝ × ℝ × S} (hp : ‖toPlane p‖ = 1) : toPlane p ≠ 0 :=
    norm_pos_iff.1 (hp ▸ one_pos)
  have het : e.target ⊆ (slits u)ᶜ := fun q hq => by
    rw [← e.right_inv hq, he']
    have h1 := hes.1 (e.map_target hq)
    exact h.cross_notMem h1.1 h1.2
  have hcross {b : Bool} {p : ℝ × ℝ × S} (hp : tube (u b) p ∉ slits u) :
      tube (u b) p ∈ e.target := by
    obtain ⟨q, h1, h2, h3⟩ := h.exists_cross_eq hp
    rw [← h3, ← he']
    exact e.map_source (hes.2 ⟨h1, h2⟩)
  -- the parts of the tubes over the disc
  have ht (b : Bool) : Continuous (tube (u b)) := continuousOn_univ.1
    ((tube (u b)).continuousOn.mono fun p _ => ⟨mem_univ _, h.mem_source b _⟩)
  let K : Set (ℝ × Y) := ⋃ b, tube (u b) '' (toPlane ⁻¹' Metric.closedBall 0 2)
  have hK : IsCompact K := isCompact_iUnion fun b =>
    (isCompact_preimage_toPlane (isCompact_closedBall 0 2)).image (ht b)
  obtain ⟨Z, _, _, r, i, hr, hi, hZ, hri⟩ := Topology.exists_glued
    (U := {p : ℝ × ℝ × S | toPlane p ≠ 0}) (W := (slits u)ᶜ) (e := e)
    (isOpen_ne_fun continuous_toPlane continuous_const) (isClosed_slits h).isOpen_compl
    ⟨(0, 1, s₀), fun h1 => one_ne_zero (congrArg Complex.re h1)⟩
    ⟨(2, u true (0, s₀)), fun h1 => by norm_num [slits] at h1⟩ (fun p hp => (hes.1 hp).1) het
    (fun p hp hp' q hq hq' => by
      have hp1 : ‖toPlane p‖ = 1 := by
        by_contra h1
        exact hp' (hes.2 ⟨hp, h1⟩)
      have hq1 : q ∉ K := fun h1 => by
        obtain ⟨b, p', -, rfl⟩ := mem_iUnion.1 h1
        exact hq' (hcross hq)
      refine ⟨{p | 2⁻¹ < ‖toPlane p‖ ∧ ‖toPlane p‖ < 2},
        ((isOpen_lt continuous_const continuous_toPlane.norm).inter
          (isOpen_lt continuous_toPlane.norm continuous_const)).mem_nhds ?_, Kᶜ,
        hK.isClosed.isOpen_compl.mem_nhds hq1, fun z hz _ hz' => hz' ?_⟩
      · show 2⁻¹ < ‖toPlane p‖ ∧ ‖toPlane p‖ < 2
        rw [hp1]
        norm_num
      · rw [he']
        exact mem_iUnion.2 ⟨_, planeMap fold z,
          mem_closedBall_zero_iff.2 (norm_fold_le hz.1 hz.2), rfl⟩)
  have hrs {p : ℝ × ℝ × S} : p ∈ r.source ↔ toPlane p ≠ 0 := hr ▸ Iff.rfl
  have hright (p : ℝ × ℝ × S) (hp : toPlane p ≠ 0) (h1 : ‖toPlane p‖ ≠ 1) :
      r p = i (cross u p) :=
    (hri p hp _ (h.cross_notMem hp h1)).2 ⟨hes.2 ⟨hp, h1⟩, he' p⟩
  have hcompl : i.targetᶜ = r '' {p | ‖toPlane p‖ = 1} := by
    ext z
    constructor
    · intro hz
      have hz' := (hZ.ge (mem_univ z)).resolve_right hz
      have h1 := hrs.1 (r.map_target hz')
      refine ⟨r.symm z, by_contra fun h2 => hz ?_, r.right_inv hz'⟩
      rw [← r.right_inv hz', hright _ h1 h2]
      exact i.map_source (hi.ge (h.cross_notMem h1 h2))
    · rintro ⟨p, hp, rfl⟩ hz
      have h1 := (hri p (hne hp) _ (hi.le (i.map_target hz))).1 (i.right_inv hz).symm
      exact (hes.1 h1.1).2 hp
  -- the time
  classical
  let t (z : Z) : ℝ := if z ∈ i.target then (i.symm z).1 else (fold (toPlane (r.symm z))).im
  have ht1 (q : ℝ × Y) (hq : q ∈ i.source) : t (i q) = q.1 := by
    show (if _ then _ else _) = _
    rw [if_pos (i.map_source hq), i.left_inv hq]
  have ht2 (p : ℝ × ℝ × S) (hp : toPlane p ≠ 0) : t (r p) = (fold (toPlane p)).im := by
    by_cases h1 : ‖toPlane p‖ = 1
    · show (if _ then _ else _) = _
      rw [if_neg (hcompl.ge ⟨p, h1, rfl⟩), r.left_inv (hrs.2 hp)]
    · rw [hright p hp h1, ht1 _ (hi.ge (h.cross_notMem hp h1))]
      rfl
  have htc : Continuous t := continuous_iff_continuousAt.2 fun z => by
    rcases hZ.ge (mem_univ z) with hz | hz
    · have h1 := hrs.1 (r.map_target hz)
      refine ContinuousAt.congr (Complex.continuous_im.continuousAt.comp
        ((analyticAt_fold h1).continuousAt.comp (f := fun z => toPlane (r.symm z))
          (continuous_toPlane.continuousAt.comp (r.continuousAt_symm hz)))) ?_
      filter_upwards [r.open_target.mem_nhds hz] with y hy
      exact (ht2 _ (hrs.1 (r.map_target hy))).symm.trans (congrArg t (r.right_inv hy))
    · refine ContinuousAt.congr (i.continuousAt_symm hz).fst ?_
      filter_upwards [i.open_target.mem_nhds hz] with y hy
      exact (ht1 _ (i.map_target hy)).symm.trans (congrArg t (i.right_inv hy))
  refine ⟨Z, _, ‹_›, i, r, t, hi, hr, hright, hcompl, htc, ht1, ht2, fun a b => ?_⟩
  -- the time is proper
  let K₁ : Set (ℝ × Y) := Icc a b ×ˢ univ \ ⋃ b, tube (u b) '' (toPlane ⁻¹' Metric.ball 0 2)
  let K₂ : Set (ℝ × ℝ × S) := toPlane ⁻¹' (Metric.closedBall 0 5 \ Metric.ball 0 5⁻¹)
  have h1 : IsCompact K₁ := by
    refine (isCompact_Icc.prod isCompact_univ).diff (isOpen_iUnion fun b => ?_)
    exact (tube (u b)).isOpen_image_of_subset_source
      (Metric.isOpen_ball.preimage continuous_toPlane) fun p _ => ⟨mem_univ _, h.mem_source b _⟩
  have h2 : IsCompact K₂ :=
    isCompact_preimage_toPlane ((isCompact_closedBall 0 5).diff Metric.isOpen_ball)
  have h3 : K₁ ⊆ i.source := fun q hq => hi.ge fun ⟨h3, b, s, h4⟩ => hq.2 <| by
    refine mem_iUnion.2 ⟨b, (q.1, 0, s), ?_, Prod.ext rfl h4⟩
    show toPlane (q.1, (0 : ℝ), s) ∈ Metric.ball 0 2
    rw [mem_ball_zero_iff, ← Complex.abs_im_eq_norm.2 rfl]
    exact h3.trans_lt one_lt_two
  have h4 : K₂ ⊆ r.source := fun p hp => hrs.2 fun h4 => hp.2 (by
    rw [h4]
    exact Metric.mem_ball_self (by norm_num))
  refine ((h1.image_of_continuousOn (i.continuousOn.mono h3)).union
    (h2.image_of_continuousOn (r.continuousOn.mono h4))).of_isClosed_subset
      (isClosed_Icc.preimage htc) fun z hz => ?_
  by_cases hz' : z ∈ i.target
  · have h5 := i.map_target hz'
    by_cases h6 : i.symm z ∈ ⋃ b, tube (u b) '' (toPlane ⁻¹' Metric.ball 0 2)
    · obtain ⟨b', p, hp, h7⟩ := mem_iUnion.1 h6
      obtain ⟨q, hq, hq1, h8⟩ := h.exists_cross_eq (h7 ▸ hi.le h5)
      refine .inr ⟨q, mem_ring_of_norm_fold_lt hq ?_, ?_⟩
      · have h9 : fold (toPlane q) = toPlane p := congrArg toPlane (h.tube_eq_iff.1 h8).2
        rw [h9]
        exact mem_ball_zero_iff.1 hp
      · rw [hright q hq hq1, h8, h7, i.right_inv hz']
    · have h7 := ht1 _ h5
      rw [i.right_inv hz'] at h7
      exact .inl ⟨_, ⟨⟨h7 ▸ hz, mem_univ _⟩, h6⟩, i.right_inv hz'⟩
  · obtain ⟨p, hp, rfl⟩ := hcompl.le hz'
    have hp : ‖toPlane p‖ = 1 := hp
    refine .inr ⟨p, ⟨?_, ?_⟩, rfl⟩
    · rw [mem_closedBall_zero_iff, hp]
      norm_num
    · rw [mem_ball_zero_iff, hp]
      norm_num

omit [CompactSpace S] [T2Space Y] in
/-- Joins are normal. -/
theorem IsJoin.t4Space {Z : Type} [TopologicalSpace Z] [T2Space Z]
    {i : OpenPartialHomeomorph (ℝ × Y) Z} {r : OpenPartialHomeomorph (ℝ × ℝ × S) Z} {t : Z → ℝ}
    (h : IsJoin u i r t) : T4Space Z := by
  have : WeaklyLocallyCompactSpace Z := ⟨fun z => ⟨_, h.isCompact_time (t z - 1) (t z + 1),
    h.continuous_time.continuousAt (Icc_mem_nhds (by linarith) (by linarith))⟩⟩
  have : SigmaCompactSpace Z := ⟨⟨fun n : ℕ => t ⁻¹' Icc (-n) n, fun n => h.isCompact_time _ _, by
    refine eq_univ_of_forall fun z => mem_iUnion.2 ?_
    obtain ⟨n, hn⟩ := exists_nat_ge |t z|
    exact ⟨n, abs_le.1 hn⟩⟩⟩
  infer_instance

end Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {Y : Type}
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [OrbifoldSpace I Y]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {S : Type}
  [TopologicalSpace S] [CompactSpace S] [T2Space S] [Nonempty S] [OrbifoldSpace I' S] {n : ℕ}
  {T : MetricFrame I Y (n + 1)} {T' : MetricFrame I' S n} {F : QuaternionBundle T}
  {G : QuaternionBundle T'} {u : Bool → OpenPartialHomeomorph (ℝ × S) Y}

/-- **Joins exist.** -/
theorem IsPair.exists_isJoin (h : IsPair u)
    (hu : ∀ b, G.cylinder.AgreesAlong F.toMetricBundle (u b)) :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : OrbifoldSpace (𝓘(ℝ, ℝ).prod I) Z) (_ : T2Space Z)
      (T₀ : MetricFrame (𝓘(ℝ, ℝ).prod I) Z (n + 2)) (F₀ : QuaternionBundle T₀)
      (i : OpenPartialHomeomorph (ℝ × Y) Z) (r : OpenPartialHomeomorph (ℝ × ℝ × S) Z) (t : Z → ℝ),
      IsJoin u i r t ∧ F.cylinder.AgreesAlong F₀.toMetricBundle i ∧
        G.cylinder.cylinder.AgreesAlong F₀.toMetricBundle r := by
  obtain ⟨e, he, he', h1⟩ := MetricBundle.exists_agreesAlong_of_agreesAt
    ((isOpen_ne_fun continuous_toPlane continuous_const).inter
      (isOpen_ne_fun continuous_toPlane.norm continuous_const)) h.injOn_cross
    fun p hp => agreesAt_cross (F := F.toMetricBundle) (G := G.toMetricBundle) h hu hp.1 hp.2
  obtain ⟨Z, _, _, i, r, t, hJ⟩ := exists_isJoin_of_cross h he he'
  have := hJ.t4Space
  have ht : G.cylinder.cylinder.AgreesAlong F.cylinder.toMetricBundle (tube (u true)) :=
    agreesAlong_tube (hu true)
  have hts (p : ℝ × ℝ × S) : p ∈ (tube (u true)).source := ⟨mem_univ _, h.mem_source _ _⟩
  let a := (tube (u true)).symm.trans r
  have ha (p : ℝ × ℝ × S) : a (tube (u true) p) = r p :=
    congrArg r ((tube (u true)).left_inv (hts p))
  have has (p : ℝ × ℝ × S) (hp : toPlane p ≠ 0) : tube (u true) p ∈ a.source :=
    ⟨(tube (u true)).map_source (hts p), by
      show (tube (u true)).symm (tube (u true) p) ∈ r.source
      rw [(tube (u true)).left_inv (hts p), hJ.source_right]
      exact hp⟩
  have hia : i.target ∪ a.target = univ := eq_univ_of_forall fun z => by
    by_cases hz : z ∈ i.target
    · exact .inl hz
    · obtain ⟨p, hp, rfl⟩ := hJ.compl_target.le hz
      exact .inr (ha p ▸ a.map_source (has p (norm_pos_iff.1 (hp ▸ one_pos))))
  have h2 : F.cylinder.AgreesAlong F.cylinder.toMetricBundle (a.trans i.symm) := .of_forall <| by
    rintro q ⟨⟨hq, hq'⟩, hqi⟩
    obtain ⟨p, -, rfl⟩ := (tube (u true)).image_source_eq_target.ge hq
    have hq' : (tube (u true)).symm (tube (u true) p) ∈ r.source := hq'
    have hqi : a (tube (u true) p) ∈ i.target := hqi
    rw [(tube (u true)).left_inv (hts p), hJ.source_right] at hq'
    rw [ha] at hqi
    have hp1 : ‖toPlane p‖ ≠ 1 := fun h3 => hJ.compl_target.ge ⟨p, h3, rfl⟩ hqi
    refine (ht.agreesAt (hts p)).of_comp_eq
      (agreesAt_cross (F := F.toMetricBundle) (G := G.toMetricBundle) h hu hq' hp1) ?_
    filter_upwards [continuous_toPlane.continuousAt.eventually_ne hq',
      continuous_toPlane.norm.continuousAt.eventually_ne hp1] with p' h3 h4
    refine (congrArg i.symm ((ha p').trans (hJ.apply_right p' h3 h4))).trans (i.left_inv ?_)
    exact hJ.source_left.ge (h.cross_notMem h3 h4)
  obtain ⟨s₀⟩ := ‹Nonempty S›
  obtain ⟨_, T₀, F₀, h3, h4⟩ := QuaternionBundle.exists_agreesAlong_of_nonempty (F := F.cylinder)
    (F' := F.cylinder) (a := i) (a' := a)
    ⟨(2, u true (0, s₀)), hJ.source_left.ge fun h3 => by norm_num [slits] at h3⟩
    ⟨_, has (0, 1, s₀) fun h3 => one_ne_zero (congrArg Complex.re h3)⟩ hia h2
  refine ⟨Z, _, _, ‹_›, T₀, F₀, i, r, t, hJ, h3, .of_forall fun p hp => ?_⟩
  exact ((h4.agreesAt (has p (hJ.source_right.le hp))).comp (ht.agreesAt (hts p))).congr
    (.of_forall fun q => (ha q).symm)

end FurtherProofs.Orbifold.Join

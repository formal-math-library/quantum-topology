/-
The join of a cylinder over an orbifold is this cylinder far out.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Timed
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.Cross
import Canon.Lemmas.FurtherProofs.Orbifold.Union.LocalGroups

/-!
# The time of a join over orbifolds

## Main results

* `FurtherProofs.Orbifold.Join.IsJoin.isTimed`: far out the join is the cylinder.
* `FurtherProofs.Orbifold.Join.IsJoin.hasIndexStep`: the local groups.
-/

open scoped Manifold
open Set

noncomputable section

namespace FurtherProofs.Orbifold.Join

open InstantonKnot.Join (fold_mem_slit_iff)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {S Y Z : Type}
  [TopologicalSpace S] [OrbifoldSpace I' S] [TopologicalSpace Y] [OrbifoldSpace (𝓡 3) Y]
  [TopologicalSpace Z] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) Z] {TS : MetricFrame I' S 2}
  {T : MetricFrame (𝓡 3) Y 3} {T₀ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) Z 4} {F : QuaternionBundle T}
  {G : QuaternionBundle TS} {F₀ : QuaternionBundle T₀}
  {u : Bool → OpenPartialHomeomorph (ℝ × S) Y} {i : OpenPartialHomeomorph (ℝ × Y) Z}
  {r : OpenPartialHomeomorph (ℝ × ℝ × S) Z} {t : Z → ℝ}

/-- A half line away from zero. -/
private theorem exists_halfLine (x : ℝ) : ∃ L : Set ℝ, IsPreconnected L ∧ x ∈ L ∧
    (∀ s ∈ L, |x| ≤ |s|) ∧ ∀ a, ∃ s ∈ L, a < |s| := by
  rcases le_total 0 x with h | h
  · refine ⟨Ici x, isPreconnected_Ici, self_mem_Ici, fun s hs => abs_le_abs_of_nonneg h hs,
      fun a => ⟨x + |a| + 1, ?_, ?_⟩⟩
    · show x ≤ _
      linarith [abs_nonneg a]
    · linarith [le_abs_self (x + |a| + 1), le_abs_self a]
  · refine ⟨Iic x, isPreconnected_Iic, self_mem_Iic, fun s hs => abs_le_abs_of_nonpos h hs,
      fun a => ⟨x - |a| - 1, ?_, ?_⟩⟩
    · show _ ≤ x
      linarith [abs_nonneg a]
    · linarith [neg_le_abs (x - |a| - 1), le_abs_self a]

/-- Far out the join is the cylinder. -/
theorem IsJoin.isTimed (h : IsJoin u i r t) (hu : IsPair u)
    (hi : F.cylinder.AgreesAlong F₀.toMetricBundle i)
    (hr : G.cylinder.cylinder.AgreesAlong F₀.toMetricBundle r) {b : ℝ} (hb : 1 ≤ b) :
    IsTimed F F₀ i t b where
  mem_source q hq := h.source_left.ge fun hs => (hs.1.trans_lt (hb.trans_lt hq)).false
  mem_target z hz := by
    by_contra hz'
    obtain ⟨p, hp, rfl⟩ := h.compl_target.subset hz'
    have hp : ‖toPlane p‖ = 1 := hp
    have hp0 : toPlane p ≠ 0 := norm_ne_zero_iff.1 (hp.trans_ne one_ne_zero)
    rw [h.time_right p hp0] at hz
    exact ((((fold_mem_slit_iff hp0).2 hp).2).trans_lt (hb.trans_lt hz)).false
  agreesAlong := hi
  continuous_time := h.continuous_time
  time_apply := h.time_left
  isCompact_time := h.isCompact_time
  exists_mem V hV hne := by
    have key {q : ℝ × Y} (hq : q ∈ i.source) (hqV : i q ∈ V) : ∃ z ∈ V, b < |t z| := by
      obtain ⟨L, hL, hqL, h1, h2⟩ := exists_halfLine q.1
      have hs (s : ℝ) (hs : s ∈ L) : (s, q.2) ∈ i.source := h.source_left.ge fun hq' =>
        (h.source_left.le hq) ⟨(h1 s hs).trans hq'.1, hq'.2⟩
      obtain ⟨s, hsL, h3⟩ := h2 b
      refine ⟨i (s, q.2), ?_, h3.trans_eq (congrArg abs (h.time_left _ (hs s hsL)).symm)⟩
      exact (mem_iff_of_isClopenOnStratumAt (U := i ⁻¹' V) hL (x := q.2) (fun s hsL => by
        obtain ⟨e, he, -⟩ := hi.isPositive _ (hs s hsL)
        exact (hV _).preimage he) hqL hsL).1 hqV
    obtain ⟨z, hz⟩ := hne
    by_cases hz' : z ∈ i.target
    · exact key (i.map_target hz') ((i.right_inv hz').symm ▸ hz)
    · obtain ⟨p, hp, rfl⟩ := h.compl_target.subset hz'
      have hp : ‖toPlane p‖ = 1 := hp
      obtain ⟨L, hL, hpL, h1, h2⟩ := exists_halfLine p.1
      have h3 (s : ℝ) (hs : s ∈ L) : 1 ≤ ‖toPlane (s, p.2)‖ := by
        rw [← hp, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
          ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
        have h4 := sq_le_sq.2 (h1 s hs)
        show p.2.1 * p.2.1 + p.1 * p.1 ≤ p.2.1 * p.2.1 + s * s
        nlinarith
      have hs (s : ℝ) (hs : s ∈ L) : (s, p.2) ∈ r.source :=
        h.source_right.ge (norm_pos_iff.1 (one_pos.trans_le (h3 s hs)))
      obtain ⟨s, hsL, h4⟩ := h2 1
      have h5 : r (s, p.2) ∈ V := (mem_iff_of_isClopenOnStratumAt (U := r ⁻¹' V) hL (x := p.2)
        (fun s hsL => by
          obtain ⟨e, he, -⟩ := hr.isPositive _ (hs s hsL)
          exact (hV _).preimage he) hpL hsL).1 hz
      have h6 : 1 < ‖toPlane (s, p.2)‖ := h4.trans_le (Complex.abs_im_le_norm (toPlane (s, p.2)))
      have h7 := norm_pos_iff.1 (one_pos.trans h6)
      rw [h.apply_right _ h7 h6.ne'] at h5
      exact key (h.source_left.ge (hu.cross_notMem h7 h6.ne')) h5

/-- The local groups of the join. -/
theorem IsJoin.hasIndexStep (h : IsJoin u i r t) (hu : IsPair u)
    (huF : ∀ b, G.cylinder.AgreesAlong F.toMetricBundle (u b))
    (hi : F.cylinder.AgreesAlong F₀.toMetricBundle i)
    (hr : G.cylinder.cylinder.AgreesAlong F₀.toMetricBundle r) {ν : ℕ}
    (hY : HasIndexStep ν (𝓡 3) Y) : HasIndexStep ν (𝓘(ℝ, ℝ).prod (𝓡 3)) Z :=
  ⟨hY.dvd, fun y => by
    by_cases hy : OrbifoldSpace.proj y ∈ i.target
    · exact hi.isPositive.hasOrderAt hY.prod.hasOrder hy
    · obtain ⟨p, hp, hpy⟩ := h.compl_target.subset hy
      have hp' : p ∈ r.source :=
        h.source_right.ge (norm_pos_iff.1 (one_pos.trans_eq (show ‖toPlane p‖ = 1 from hp).symm))
      have h1 := (agreesAlong_tube (huF true)).symm.trans hr
      refine h1.isPositive.hasOrderAt hY.prod.hasOrder (hpy ▸ ?_)
      exact ⟨r.map_source hp', (r.left_inv hp').symm ▸ ⟨mem_univ _, hu.mem_source _ _⟩⟩⟩

end FurtherProofs.Orbifold.Join

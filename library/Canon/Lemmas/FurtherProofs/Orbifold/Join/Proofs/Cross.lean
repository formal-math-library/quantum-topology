/-
The map by which two tubes over orbifolds are joined crosswise.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.Fold

/-!
# The crosswise gluing over orbifolds

The product of `S` and the punctured plane, without the unit circle, goes to the complement of the
slits: the outside of the circle to the first tube, the inside to the second one.

## Main results

* `FurtherProofs.Orbifold.Join.IsPair.injOn_cross`,
  `FurtherProofs.Orbifold.Join.IsPair.cross_notMem`: the map is injective, with values off the
  slits.
* `FurtherProofs.Orbifold.Join.IsPair.agreesAt_cross`: it keeps bundles which come from `S`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold.Join

open InstantonKnot.Join (fold slit fold_mem_slit_iff fold_eq_fold_iff exists_fold_eq analyticAt_fold
  deriv_fold_ne_zero)

section Topology

variable {S Y Z : Type*} [TopologicalSpace S] [TopologicalSpace Y]
  {u : Bool → OpenPartialHomeomorph (ℝ × S) Y}

theorem tube_apply (v : OpenPartialHomeomorph (ℝ × S) Y) (p : ℝ × ℝ × S) :
    tube v p = (p.1, v p.2) := rfl

namespace IsPair

variable (h : IsPair u)
include h

theorem tube_eq_iff {b b' : Bool} {p p' : ℝ × ℝ × S} :
    tube (u b) p = tube (u b') p' ↔ b = b' ∧ p = p' := by
  rw [tube_apply, tube_apply, Prod.mk.injEq, h.apply_eq_iff, Prod.ext_iff (x := p)]
  tauto

theorem tube_mem_slits_iff {b : Bool} {p : ℝ × ℝ × S} :
    tube (u b) p ∈ slits u ↔ toPlane p ∈ slit := by
  constructor
  · rintro ⟨h1, b', s, h2⟩
    obtain ⟨-, h3⟩ := h.apply_eq_iff.1 h2
    exact ⟨(congrArg Prod.fst h3).symm, h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2, b, p.2.2, congrArg (u b) (Prod.ext (Eq.symm h1) rfl)⟩

/-- The crosswise map has values off the slits. -/
theorem cross_notMem {p : ℝ × ℝ × S} (hp : toPlane p ≠ 0) (h1 : ‖toPlane p‖ ≠ 1) :
    cross u p ∉ slits u := by
  rw [cross, h.tube_mem_slits_iff, toPlane_planeMap, fold_mem_slit_iff hp]
  exact h1

/-- The crosswise map is injective. -/
theorem injOn_cross : InjOn (cross u) {p | toPlane p ≠ 0 ∧ ‖toPlane p‖ ≠ 1} := by
  rintro p ⟨hp, hp1⟩ q ⟨hq, hq1⟩ h1
  obtain ⟨h2, h3⟩ := h.tube_eq_iff.1 h1
  have h4 : fold (toPlane p) = fold (toPlane q) := congrArg toPlane h3
  have h5 : toPlane p = toPlane q := by
    refine ((fold_eq_fold_iff hp hq).1 h4).resolve_right fun h5 => ?_
    have h6 : ‖toPlane p‖ = ‖toPlane q‖⁻¹ := by rw [h5, norm_neg, norm_inv]
    rw [decide_eq_decide, h6, one_lt_inv₀ (norm_pos_iff.2 hq)] at h2
    rcases hq1.lt_or_gt with h7 | h7
    · exact h7.not_gt (h2.1 h7)
    · exact h7.not_gt (h2.2 h7)
  exact Prod.ext (congrArg Complex.im h5) (Prod.ext (congrArg Complex.re h5)
    (congrArg (fun p => p.2.2) h3))

/-- Every point of the tubes off the slits is a value of the crosswise map. -/
theorem exists_cross_eq {b : Bool} {p : ℝ × ℝ × S} (hp : tube (u b) p ∉ slits u) :
    ∃ q : ℝ × ℝ × S, toPlane q ≠ 0 ∧ ‖toPlane q‖ ≠ 1 ∧ cross u q = tube (u b) p := by
  obtain ⟨w, hw, h1⟩ := exists_fold_eq (toPlane p)
  have h0 : w ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hw)
  have h2 : ‖w‖ ≠ 1 := fun h2 => hp (h.tube_mem_slits_iff.2 (h1 ▸ (fold_mem_slit_iff h0).2 h2))
  have h3 : 1 < ‖w‖ := lt_of_le_of_ne hw h2.symm
  have key {v : ℂ} (hv : fold v = toPlane p) (hb : decide (1 < ‖v‖) = b) :
      cross u (v.im, v.re, p.2.2) = tube (u b) p := by
    refine h.tube_eq_iff.2 ⟨hb, Prod.ext ?_ (Prod.ext ?_ rfl)⟩
    · exact congrArg Complex.im hv
    · exact congrArg Complex.re hv
  cases b
  · have h4 : ‖-w⁻¹‖ < 1 := by
      rw [norm_neg, norm_inv]
      exact inv_lt_one_of_one_lt₀ h3
    have h5 : -w⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero h0)
    exact ⟨((-w⁻¹).im, (-w⁻¹).re, p.2.2), h5, h4.ne,
      key (((fold_eq_fold_iff h5 h0).2 (.inr rfl)).trans h1) (decide_eq_false h4.not_gt)⟩
  · exact ⟨(w.im, w.re, p.2.2), h0, h2, key h1 (decide_eq_true h3)⟩

end IsPair

end Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y]
  [OrbifoldSpace I Y]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {S : Type*}
  [TopologicalSpace S] [OrbifoldSpace I' S] {n : ℕ} {T : MetricFrame I Y (n + 1)}
  {T' : MetricFrame I' S n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {F : MetricBundle T V} {G : MetricBundle T' V}
  {u : Bool → OpenPartialHomeomorph (ℝ × S) Y}

/-- Tubes keep bundles. -/
theorem agreesAlong_tube {v : OpenPartialHomeomorph (ℝ × S) Y} (h : G.cylinder.AgreesAlong F v) :
    G.cylinder.cylinder.AgreesAlong F.cylinder (tube v) :=
  h.prod contDiffOn_id contDiffOn_id fun t _ => by
    show 0 < deriv id t
    rw [deriv_id]
    exact one_pos

/-- The crosswise map keeps bundles. -/
theorem agreesAt_cross [FiniteDimensional ℝ V] (hu : IsPair u)
    (h : ∀ b, G.cylinder.AgreesAlong F (u b)) {p : ℝ × ℝ × S} (hp : toPlane p ≠ 0)
    (h1 : ‖toPlane p‖ ≠ 1) :
    G.cylinder.cylinder.AgreesAt F.cylinder (cross u) p := by
  refine (((agreesAlong_tube (h (decide (1 < ‖toPlane p‖)))).agreesAt
    ⟨mem_univ _, hu.mem_source _ _⟩).comp (G.agreesAt_planeMap_of_analyticAt (analyticAt_fold hp)
      (deriv_fold_ne_zero hp h1))).congr ?_
  have h2 : Continuous fun q : ℝ × ℝ × S => ‖toPlane q‖ := continuous_toPlane.norm
  have h3 : ∀ᶠ q in 𝓝 p, decide (1 < ‖toPlane q‖) = decide (1 < ‖toPlane p‖) := by
    rcases h1.lt_or_gt with h1 | h1
    · filter_upwards [h2.continuousAt.eventually_lt_const h1] with q hq
      rw [decide_eq_decide]
      exact ⟨fun h => absurd h hq.not_gt, fun h => absurd h h1.not_gt⟩
    · filter_upwards [h2.continuousAt.eventually_const_lt h1] with q hq
      rw [decide_eq_decide]
      exact ⟨fun _ => h1, fun _ => hq⟩
  filter_upwards [h3] with q hq
  show tube (u (decide (1 < ‖toPlane q‖))) (planeMap fold q) = _
  rw [hq]
  rfl

end FurtherProofs.Orbifold.Join

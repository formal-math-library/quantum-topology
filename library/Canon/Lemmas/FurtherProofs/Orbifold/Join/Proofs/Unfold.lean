/-
The join of a cylinder without the ring.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.Round
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.Slice
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Polar

/-!
# The join without the ring

Without the product of `S` and the unit circle the join of the cylinder over `Y` is the cylinder
without two round tubes.

## Main definition

* `FurtherProofs.Orbifold.Join.IsUnfolding u i r e`: the map `e` to the cylinder.

## Main results

* `FurtherProofs.Orbifold.Join.IsUnfolding.image_eq`: sets which correspond.
* `FurtherProofs.Orbifold.Join.IsJoin.exists_isUnfolding`: existence.
-/

open scoped Manifold
open Set

noncomputable section

namespace FurtherProofs.Orbifold.Join

open InstantonKnot.Join (far fold_neg_inv)

/-- By the map `e` the join of the cylinder over `Y` without the ring is the cylinder without the
round tubes of radius one.  Outside larger tubes nothing is changed. -/
structure IsUnfolding {S Y Z : Type*} [TopologicalSpace S] [TopologicalSpace Y] [TopologicalSpace Z]
    (u : Bool → OpenPartialHomeomorph (ℝ × S) Y) (i : OpenPartialHomeomorph (ℝ × Y) Z)
    (r : OpenPartialHomeomorph (ℝ × ℝ × S) Z) (e : OpenPartialHomeomorph Z (ℝ × Y)) : Prop where
  source_eq : e.source = i.target
  target_eq : e.target = {q | ∀ o p, tube (u o) p = q → 1 < ‖toPlane p‖}
  apply_left (q : ℝ × Y) : q ∈ i.source → e (i q) = q ∨ ∃ o p p', ‖toPlane p‖ < far ∧
    ‖toPlane p'‖ < far ∧ p'.2.2 = p.2.2 ∧ tube (u o) p = q ∧ tube (u o) p' = e (i q)
  apply_tube (o : Bool) (p : ℝ × ℝ × S) : 1 < ‖toPlane p‖ → ‖toPlane p‖ < Real.exp (2 * Real.pi) →
    e (r (planeMap (fun w => bif o then w else -w⁻¹) p)) = tube (u o) p

/-- The two sheets of the ring are exchanged twice. -/
theorem planeMap_planeMap {S : Type*} (o : Bool) (p : ℝ × ℝ × S) :
    planeMap (fun w => bif o then w else -w⁻¹) (planeMap (fun w => bif o then w else -w⁻¹) p) =
      p := by
  cases o
  · have h : -(-(toPlane p)⁻¹)⁻¹ = toPlane p := by rw [inv_neg, inv_inv, neg_neg]
    exact Prod.ext (congrArg Complex.im h) (Prod.ext (congrArg Complex.re h) rfl)
  · rfl

namespace IsUnfolding

variable {S Y Z : Type*} [TopologicalSpace S] [TopologicalSpace Y] [TopologicalSpace Z]
  {u : Bool → OpenPartialHomeomorph (ℝ × S) Y} {i : OpenPartialHomeomorph (ℝ × Y) Z}
  {r : OpenPartialHomeomorph (ℝ × ℝ × S) Z} {e : OpenPartialHomeomorph Z (ℝ × Y)}
  (h : IsUnfolding u i r e)
include h

/-- The ring in polar coordinates. -/
theorem apply_ring (o : Bool) {X : Type*} (k : X → S × Circle) (p : ℝ × X)
    (hp : (bif o then p.1 else -p.1) ∈ Ioo 0 1) : e (r (ring k p)) = tube (u o) (polar o k p) := by
  rw [← planeMap_planeMap o (ring k p)]
  refine h.apply_tube o (polar o k p) ?_ ?_
  · rw [norm_toPlane_polar, Real.one_lt_exp_iff]
    exact mul_pos Real.two_pi_pos hp.1
  · rw [norm_toPlane_polar, Real.exp_lt_exp]
    exact mul_lt_of_lt_one_right Real.two_pi_pos hp.2

/-- Outside the larger tubes nothing is changed. -/
theorem apply_eq {q : ℝ × Y} (hq : q ∈ i.source)
    (hq' : ∀ o p, tube (u o) p = q → far ≤ ‖toPlane p‖) : e (i q) = q :=
  (h.apply_left q hq).resolve_right fun ⟨o, p, _, hp, _, _, h1, _⟩ => (hq' o p h1).not_gt hp

/-- Sets which contain the larger tubes or do not meet them are not changed. -/
theorem image_eq {A : Set (ℝ × Y)} (hA : ∀ o, (∀ p, ‖toPlane p‖ < far → tube (u o) p ∈ A) ∨
    ∀ p, ‖toPlane p‖ < far → tube (u o) p ∉ A) :
    e '' (i '' (i.source ∩ A)) = {q ∈ A | ∀ o p, tube (u o) p = q → 1 < ‖toPlane p‖} := by
  have h1 (q) (hq : q ∈ i.source) : e (i q) ∈ A ↔ q ∈ A := by
    rcases h.apply_left q hq with h1 | ⟨o, p, p', hp, hp', -, h1, h2⟩
    · rw [h1]
    · rw [← h2, ← h1]
      exact (hA o).elim (fun h3 => iff_of_true (h3 _ hp') (h3 _ hp))
        fun h3 => iff_of_false (h3 _ hp') (h3 _ hp)
  refine Subset.antisymm ?_ fun q hq => ?_
  · rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨(h1 q hq.1).2 hq.2, h.target_eq.le (e.map_source (h.source_eq.ge (i.map_source hq.1)))⟩
  · obtain ⟨z, hz, rfl⟩ := e.image_source_eq_target.ge (h.target_eq.ge hq.2)
    obtain ⟨q, hq', rfl⟩ := i.image_source_eq_target.ge (h.source_eq.le hz)
    exact ⟨_, ⟨q, ⟨hq', (h1 q hq').1 hq.1⟩, rfl⟩, rfl⟩

end IsUnfolding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {Y Z : Type*}
  [TopologicalSpace Y] [T2Space Y] [OrbifoldSpace I Y] [TopologicalSpace Z]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod I) Z]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {S : Type*}
  [TopologicalSpace S] [CompactSpace S] [OrbifoldSpace I' S] {n : ℕ} {T : MetricFrame I Y (n + 1)}
  {TS : MetricFrame I' S n} {T₀ : MetricFrame (𝓘(ℝ, ℝ).prod I) Z (n + 2)} {F : QuaternionBundle T}
  {G : QuaternionBundle TS} {F₀ : QuaternionBundle T₀}
  {u : Bool → OpenPartialHomeomorph (ℝ × S) Y} {i : OpenPartialHomeomorph (ℝ × Y) Z}
  {r : OpenPartialHomeomorph (ℝ × ℝ × S) Z} {t : Z → ℝ}

omit [T2Space Y] [CompactSpace S] in
/-- Outside the round tubes there are no slits. -/
theorem IsJoin.mem_source (h : IsJoin u i r t) {q : ℝ × Y}
    (hq : ∀ o p, tube (u o) p = q → 1 < ‖toPlane p‖) : q ∈ i.source := by
  refine h.source_left.ge fun ⟨h1, o, s, h2⟩ => (hq o (q.1, 0, s) (Prod.ext rfl h2)).not_ge ?_
  rwa [← Complex.abs_im_eq_norm.2 (show (toPlane (q.1, 0, s)).re = 0 from rfl)]

omit [T2Space Y] [CompactSpace S] in
/-- Far out nothing is changed. -/
theorem IsUnfolding.apply_far {e : OpenPartialHomeomorph Z (ℝ × Y)} (he : IsUnfolding u i r e)
    (h : IsJoin u i r t) {s : ℝ} (hs : far ≤ |s|) (x : Y) : e (i (s, x)) = (s, x) := by
  have h1 (o p) (hp : tube (u o) p = (s, x)) : far ≤ ‖toPlane p‖ := by
    obtain rfl : p.1 = s := congrArg Prod.fst hp
    exact hs.trans (Complex.abs_im_le_norm (toPlane p))
  exact he.apply_eq (h.mem_source fun o p hp =>
    (Real.one_lt_exp_iff.2 (by positivity)).trans_le (h1 o p hp)) h1

/-- **The join without the ring** is the cylinder without round tubes. -/
theorem IsJoin.exists_isUnfolding [Nonempty Y] (h : IsJoin u i r t) (hu : IsPair u)
    (huF : ∀ b, G.cylinder.AgreesAlong F.toMetricBundle (u b))
    (hi : F.cylinder.AgreesAlong F₀.toMetricBundle i) :
    ∃ e, IsUnfolding u i r e ∧ F₀.AgreesAlong F.cylinder.toMetricBundle e := by
  obtain ⟨g, hgs, hgt, hg, hg1, -, hg3⟩ := hu.exists_widened huF
  have hgi : g.target = i.source := hgt.trans h.source_left.symm
  have hb {q : ℝ × Y} (hq : q ∈ g.source) : g.symm (i.symm (i (g q))) = q := by
    rw [i.left_inv (hgi ▸ g.map_source hq), g.left_inv hq]
  refine ⟨i.symm.trans g.symm, ⟨?_, ?_, fun q hq => ?_, fun o p h1 h2 => ?_⟩,
    hi.symm.trans hg.symm⟩
  · exact inter_eq_left.2 fun z hz => hgi.ge (i.map_target hz)
  · exact (inter_eq_left.2 fun q hq => show g q ∈ i.source from
      hgi.le (g.map_source hq)).trans hgs
  · have h1 : q ∈ g.target := hgi.ge hq
    have h2 : i.symm.trans g.symm (i q) = g.symm q := congrArg g.symm (i.left_inv hq)
    rw [h2]
    refine (hg3 _ (g.map_target h1)).imp (fun h3 => ?_) fun ⟨o, p, p', hp, hp', hpp, h3, h4⟩ => ?_
    · rw [← h3, g.right_inv h1]
    · exact ⟨o, p', p, hp', hp, hpp.symm, h4.trans (g.right_inv h1), h3⟩
  · have h0 : toPlane p ≠ 0 := norm_pos_iff.1 (one_pos.trans h1)
    have h3 : r (planeMap (fun w => bif o then w else -w⁻¹) p) = i (g (tube (u o) p)) := by
      rw [hg1 o _ h1 h2]
      cases o
      · have h4 : ‖-(toPlane p)⁻¹‖ < 1 := by
          rw [norm_neg, norm_inv]
          exact inv_lt_one_of_one_lt₀ h1
        refine (h.apply_right (planeMap (fun w => -w⁻¹) p) (neg_ne_zero.2 (inv_ne_zero h0))
          h4.ne).trans (congrArg i ?_)
        rw [cross, toPlane_planeMap, decide_eq_false h4.not_gt]
        refine congrArg _ (Prod.ext ?_ (Prod.ext ?_ rfl))
        · exact congrArg Complex.im (fold_neg_inv (toPlane p))
        · exact congrArg Complex.re (fold_neg_inv (toPlane p))
      · refine (h.apply_right p h0 h1.ne').trans (congrArg i ?_)
        rw [cross, decide_eq_true h1]
    rw [h3]
    refine hb (hgs.ge fun b p' hp' => ?_)
    obtain ⟨rfl, rfl⟩ := hu.tube_eq_iff.1 hp'
    exact h1

end FurtherProofs.Orbifold.Join

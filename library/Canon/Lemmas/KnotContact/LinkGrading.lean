/-
The grading of the chords of a conormal torus and a fibre sphere by a connecting path is given by
Morse indices.
-/
import Canon.Lemmas.KnotContact.LinkGrading.HorizontalPath
import Canon.Lemmas.KnotContact.MorseChords

/-!
# The degrees of mixed chords are Morse indices

For any path that connects the conormal torus of a knot with the fibre sphere over a point off the
knot, the degree of a chord to the torus is the index of the distance from the point at the chord,
and that of a chord to the fibre is one more, up to the shift of the path, which is added to the
first and subtracted from the second.  Degenerate chords have no degree.

## Main results

* `KnotContact.LinkChord.hasGrading_toKnot_iff`, `KnotContact.LinkChord.hasGrading_fromKnot_iff`,
  `KnotContact.LinkChord.hasGrading_pure_iff`: the degrees for any connecting path.
* `KnotContact.LinkChord.hasGrading_iff`: the degrees for a path whose planes do not turn.
-/

open EmbeddedKahler Set
open scoped RealInnerProductSpace

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {p : Space}

namespace LinkChord

variable {δ : ConnectingPath K p} {d k : ℤ} {c : LinkChord K p}

/-- The second derivative of the squared distance to a point on a normal line of the knot. -/
theorem footHessian_eq {x : Phase} {r : ℝ} (h : x.1 - p = r • x.2) :
    ∃ a : ℝ, 0 < a ∧ footHessian K p x.1 = a * (1 + liftCurvature K x * r) := by
  have hv := norm_ne_zero_iff.2 (K.deriv_ne_zero 0 (parameter K x.1))
  refine ⟨‖deriv (K 0) (parameter K x.1)‖ ^ 2, by positivity, ?_⟩
  rw [footHessian, h, real_inner_smul_left, real_inner_self_eq_norm_sq, liftCurvature]
  field_simp

/-- No point lies on both components of the link. -/
theorem notMem_unitConormal (hp : ∀ s, K 0 s ≠ p) {x : Phase} (hx : x ∈ unitFibre p) :
    x ∉ unitConormal K :=
  fun ⟨s, hs, _⟩ => hp s (hs.trans hx.1)

/-- The height of the end of a chord in its direction. -/
theorem inner_finish (c : LinkChord K p) (h : ‖c.start.2‖ = 1) :
    ⟪c.finish.1, c.finish.2⟫ = ⟪c.start.1, c.start.2⟫ + c.length := by
  rw [finish, reebFlow, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, h]
  ring

/-- The vector from the point to the end of a chord that begins over it. -/
theorem finish_sub_eq (c : LinkChord K p) (h : c.start ∈ unitFibre p) :
    c.finish.1 - p = c.length • c.finish.2 :=
  (congrArg (c.finish.1 - ·) h.1.symm).trans (add_sub_cancel_left _ _)

/-- The vector from the point to the start of a chord that ends over it. -/
theorem start_sub_eq (c : LinkChord K p) (h : c.finish ∈ unitFibre p) :
    c.start.1 - p = (-c.length) • c.start.2 :=
  (congrArg (c.start.1 - ·) h.1.symm).trans
    ((sub_add_cancel_left _ _).trans (neg_smul _ _).symm)

/-- **The degree of a chord to the torus** from the fibre sphere is the index of the distance from
the point, up to the shift by the connecting path. -/
theorem hasGrading_toKnot_iff (hp : ∀ s, K 0 s ≠ p) (hd : δ.HasShift d) (hc : c.IsToKnot) :
    c.HasGrading δ k ↔ footHessian K p c.finish.1 ≠ 0 ∧ k = c.degree + d := by
  have hs : c.start ∈ unitFibre p := hc.1
  have hf : c.finish ∈ unitConormal K := hc.2
  obtain ⟨hT, hu, huT⟩ := isUnitPair_liftTangent hf
  obtain ⟨a, ha, ha'⟩ := footHessian_eq (c.finish_sub_eq hs)
  have hdeg : (c.degree : ℤ) = if 1 + liftCurvature K c.finish * c.length < 0 then 1 else 0 := by
    rw [degree, dif_neg fun g => notMem_unitConormal hp hs g.1,
      if_neg fun g => notMem_unitConormal hp hs g.1, ha']
    simp only [mul_neg_iff, ha, ha.not_gt, true_and, false_and, or_false]
    split_ifs <;> rfl
  have h1 (m : ℤ) : HasMaslovDegree (sphereTangent c.start.2) 0 (linkPlane K p c.finish)
      (liftPhase K c.finish + m) (linkPlane K p c.start) (fibrePhase c.start + (m + d : ℤ))
      (k + 1) ↔ footHessian K p c.finish.1 ≠ 0 ∧ k = c.degree + d := by
    rw [linkPlane_eq_liftPlane hp hf, linkPlane_eq_turnedPlane hp hs hT huT, liftPlane, liftPhase,
      c.inner_finish hs.2, fibrePhase, ha', hdeg]
    refine (hasMaslovDegree_toKnot_iff hu hT huT c.length_pos m (m + d) k).trans ?_
    rw [add_sub_cancel_left, mul_ne_zero_iff, and_iff_right ha.ne']
  constructor
  · rintro ⟨θ, hθ, h⟩
    obtain ⟨m, hm, hn⟩ := hθ.exists_int hp hd
    rw [hm _ hf, hn _ hs] at h
    exact (h1 m).1 h
  · intro h
    obtain ⟨θ, hθ⟩ := ConnectingPath.exists_isGrading hp δ
    obtain ⟨m, hm, hn⟩ := hθ.exists_int hp hd
    exact ⟨θ, hθ, by rw [hm _ hf, hn _ hs]; exact (h1 m).2 h⟩

/-- **The degree of a chord to the fibre sphere** from the torus is one more than the index of the
distance from the point, up to the shift by the connecting path. -/
theorem hasGrading_fromKnot_iff (hp : ∀ s, K 0 s ≠ p) (hd : δ.HasShift d) (hc : c.IsFromKnot) :
    c.HasGrading δ k ↔ footHessian K p c.start.1 ≠ 0 ∧ k = c.degree - d := by
  have hs : c.start ∈ unitConormal K := hc.1
  have hf : c.finish ∈ unitFibre p := hc.2
  obtain ⟨hT, hu, huT⟩ := isUnitPair_liftTangent hs
  obtain ⟨a, ha, ha'⟩ := footHessian_eq (c.start_sub_eq hf)
  rw [mul_neg, ← sub_eq_add_neg] at ha'
  have hdeg : (c.degree : ℤ) = if 1 - liftCurvature K c.start * c.length < 0 then 2 else 1 := by
    rw [degree, dif_neg fun g => notMem_unitConormal hp hf g.2, if_pos hc, ha']
    simp only [mul_neg_iff, ha, ha.not_gt, true_and, false_and, or_false]
    split_ifs <;> rfl
  have h1 (m : ℤ) : HasMaslovDegree (sphereTangent c.start.2) 0 (linkPlane K p c.finish)
      (fibrePhase c.finish + (m + d : ℤ)) (linkPlane K p c.start) (liftPhase K c.start + m)
      (k + 1) ↔ footHessian K p c.start.1 ≠ 0 ∧ k = c.degree - d := by
    rw [linkPlane_eq_liftPlane hp hs, linkPlane_eq_turnedPlane hp hf hT huT, liftPlane, liftPhase,
      fibrePhase, c.inner_finish hu, ha', hdeg]
    refine (hasMaslovDegree_fromKnot_iff hu hT huT c.length_pos m (m + d) k).trans ?_
    rw [add_sub_cancel_left, mul_ne_zero_iff, and_iff_right ha.ne']
  constructor
  · rintro ⟨θ, hθ, h⟩
    obtain ⟨m, hm, hn⟩ := hθ.exists_int hp hd
    rw [hm _ hs, hn _ hf] at h
    exact (h1 m).1 h
  · intro h
    obtain ⟨θ, hθ⟩ := ConnectingPath.exists_isGrading hp δ
    obtain ⟨m, hm, hn⟩ := hθ.exists_int hp hd
    exact ⟨θ, hθ, by rw [hm _ hs, hn _ hf]; exact (h1 m).2 h⟩

/-- **The degree of a chord of the torus** does not depend on the connecting path: it is its degree
in the Legendrian algebra of the torus. -/
theorem hasGrading_pure_iff (hp : ∀ s, K 0 s ≠ p) (hc : c.IsPure) :
    c.HasGrading δ k ↔ (c.toReebChord hc).HasGrading k := by
  obtain ⟨d, hd⟩ := δ.exists_hasShift hp
  have hs : c.start ∈ unitConormal K := hc.1
  have hf : c.finish ∈ unitConormal K := hc.2
  have h0 (r : ℝ) : HasMaslovDegree (sphereTangent c.start.2) 0 (liftPlane K c.finish)
      (liftPhase K c.finish + r) (liftPlane K c.start) (liftPhase K c.start + r) (k + 1) ↔
        HasMaslovDegree (sphereTangent c.start.2) 0 (liftPlane K c.finish) (liftPhase K c.finish)
          (liftPlane K c.start) (liftPhase K c.start) (k + 1) := by
    simp only [HasMaslovDegree, add_sub_add_right_eq_sub]
  constructor
  · rintro ⟨θ, hθ, h⟩
    obtain ⟨m, hm, -⟩ := hθ.exists_int hp hd
    rw [hm _ hf, hm _ hs, linkPlane_eq_liftPlane hp hf, linkPlane_eq_liftPlane hp hs, h0] at h
    exact ReebChord.hasGrading_iff.2 ((ChordGrading.eq_degree_add_one
      (c.toReebChord hc) h).imp_right add_right_cancel)
  · rintro ⟨γ, θ, hθ, h, hk⟩
    have h1 := sub_liftPhase_eq hθ fun t => ⟨(h t).1, projectedPlane_eq (h t).1 ▸ (h t).2⟩
    obtain ⟨θ', hθ'⟩ := ConnectingPath.exists_isGrading hp δ
    obtain ⟨m, hm, -⟩ := hθ'.exists_int hp hd
    refine ⟨θ', hθ', ?_⟩
    rw [hm _ hf, hm _ hs, linkPlane_eq_liftPlane hp hf, linkPlane_eq_liftPlane hp hs, h0,
      ← h0 (θ 0 - liftPhase K c.finish)]
    change HasMaslovDegree _ _ (projectedPlane K c.finish) _ (projectedPlane K c.start) _ _ at hk
    rw [projectedPlane_eq hf, projectedPlane_eq hs] at hk
    have h2 : liftPhase K c.start + (θ 0 - liftPhase K c.finish) = θ 1 := by
      rw [show θ 0 - liftPhase K c.finish = _ from h1]
      exact add_sub_cancel _ _
    rwa [add_sub_cancel, h2]

/-- The chords of the link to or from the point are nondegenerate. -/
theorem footHessian_ne_zero (h : HasMorseLinkChords K p) {x : Phase}
    (hx : x ∈ unitConormal K) {r : ℝ} (hr : x.1 - p = r • x.2) : footHessian K p x.1 ≠ 0 := by
  obtain ⟨s, hs, -, ho⟩ := hx
  rw [← hs] at hr ⊢
  exact h.mixed s (by rw [hr, real_inner_smul_left, ho, mul_zero])

/-- The degrees of nondegenerate chords, for a connecting path with the shift `d`. -/
theorem hasGrading_iff_of_hasShift (h : HasMorseLinkChords K p) (hd : δ.HasShift d)
    (c : LinkChord K p) (k : ℤ) : (c.IsToKnot → (c.HasGrading δ k ↔ k = c.degree + d)) ∧
      (c.IsFromKnot → (c.HasGrading δ k ↔ k = c.degree - d)) ∧
        (c.IsPure → (c.HasGrading δ k ↔ k = c.degree)) := by
  refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_⟩
  · rw [hasGrading_toKnot_iff h.notMem hd hc,
      and_iff_right (footHessian_ne_zero h hc.2 (c.finish_sub_eq hc.1))]
  · rw [hasGrading_fromKnot_iff h.notMem hd hc,
      and_iff_right (footHessian_ne_zero h hc.1 (c.start_sub_eq hc.2))]
  · rw [hasGrading_pure_iff h.notMem hc, ReebChord.hasGrading_iff,
      and_iff_right (h.pure _), degree, dif_pos hc]

/-- **The degrees of the chords of the link** are `KnotContact.LinkChord.degree` if the planes along
the connecting path do not turn and the knot is curved against the covector where it begins. -/
theorem hasGrading_iff (h : HasMorseLinkChords K p)
    (hδ : ∀ t, LinearIndependent ℝ fun i => (δ.frame t i).2) {s : ℝ}
    (hs : K 0 s = (δ.point 0).1) (hκ : ⟪(δ.point 0).2, deriv (deriv (K 0)) s⟫ < 0)
    (c : LinkChord K p) (k : ℤ) : c.HasGrading δ k ↔ k = c.degree := by
  have hd : δ.HasShift 0 := by
    have h1 := ConnectingPath.hasShift_of_linearIndependent hδ
    rwa [if_pos] at h1
    rw [liftCurvature, ← hs, (deriv_parameter K s).1, (deriv_parameter K s).2]
    exact div_neg_of_neg_of_pos hκ (pow_pos (norm_pos_iff.2 (K.deriv_ne_zero 0 s)) 2)
  obtain ⟨h1, h2, h3⟩ := hasGrading_iff_of_hasShift h hd c k
  rw [add_zero] at h1
  rw [sub_zero] at h2
  have hf : c.finish ∈ unitConormal K ∪ unitFibre p := c.finish_mem
  rcases c.start_mem with h4 | h4 <;> rcases hf with h5 | h5
  · exact h3 ⟨h4, h5⟩
  · exact h2 ⟨h4, h5⟩
  · exact h1 ⟨h4, h5⟩
  · have h6 := congrArg norm ((c.finish_sub_eq h4).symm.trans (sub_eq_zero.2 h5.1))
    rw [norm_smul, h5.2, norm_zero, mul_one, norm_eq_zero] at h6
    exact absurd h6 c.length_pos.ne'

end LinkChord

end KnotContact

end

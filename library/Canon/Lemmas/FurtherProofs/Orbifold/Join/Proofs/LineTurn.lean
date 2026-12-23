/-
Rotations which make a full turn across a line in the join.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SignedConjugation
import Canon.Lemmas.FurtherProofs.Orbifold.Join.CollarSection
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.Cross
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.InnerOver

/-!
# Full turns across a line in the join

A join of cylinders contains the product of a surface `S` and the punctured plane.  About a section
of imaginary units over `S` there are rotations which make a full turn across a line parallel to the
imaginary axis.  They are an automorphism of the bundle over the join.  It is conjugation with a
section of length one off the lines over the two copies of `S`.

## Main definition

* `FurtherProofs.Orbifold.Join.lineRotor r b ξ`: the unit quaternions of these rotations.

## Main result

* `FurtherProofs.Orbifold.Join.IsJoin.exists_lineTurn`: **the automorphism**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold.Join

open InstantonKnot.Join (fold im_fold re_fold)

/-- The distance from the imaginary axis, in the left half plane for `true`, in the right one for
`false`. -/
def side (b : Bool) (w : ℂ) : ℝ := bif b then -w.re else w.re

private theorem side_eq_abs {b : Bool} {w : ℂ} (h : 0 < side b w) : side b w = |w.re| := by
  cases b
  exacts [(abs_of_pos h).symm, (abs_of_neg (neg_pos.1 h)).symm]

theorem continuous_side (b : Bool) : Continuous (side b) := by
  cases b
  exacts [Complex.continuous_re, Complex.continuous_re.neg]

variable {S Y Z : Type*} [TopologicalSpace S] [TopologicalSpace Y] [TopologicalSpace Z]
  {u : Bool → OpenPartialHomeomorph (ℝ × S) Y} {i : OpenPartialHomeomorph (ℝ × Y) Z}
  {r : OpenPartialHomeomorph (ℝ × ℝ × S) Z} {t : Z → ℝ} {b : Bool} {ξ : S → ℍ[ℝ]}

variable (r b ξ) in
open scoped Classical in
/-- Across the line at distance one from the imaginary axis the rotations about the axis `ξ` make a
full turn. -/
def lineRotor (z : Z) : ℍ[ℝ] :=
  if z ∈ r.target then
    rotor (Real.smoothTransition (side b (toPlane (r.symm z)) - 1 / 2)) (ξ (r.symm z).2.2)
  else 1

theorem norm_lineRotor (h1 : ∀ s, ‖ξ s‖ = 1 ∧ (ξ s).re = 0) (z : Z) : ‖lineRotor r b ξ z‖ = 1 := by
  rw [lineRotor]
  split_ifs
  exacts [norm_rotor (h1 _) _, norm_one]

section

variable {p : ℝ × ℝ × S} (hp : p ∈ r.source)
include hp

private theorem lineRotor_apply : lineRotor r b ξ (r p) =
    rotor (Real.smoothTransition (side b (toPlane p) - 1 / 2)) (ξ p.2.2) := by
  rw [lineRotor, if_pos (r.map_source hp), r.left_inv hp]

theorem lineRotor_eq_one (h : side b (toPlane p) ≤ 1 / 2) : lineRotor r b ξ (r p) = 1 := by
  rw [lineRotor_apply hp, Real.smoothTransition.zero_of_nonpos (by linarith)]
  simp [rotor]

theorem lineRotor_eq_neg_one (h : 3 / 2 ≤ side b (toPlane p)) : lineRotor r b ξ (r p) = -1 := by
  rw [lineRotor_apply hp, Real.smoothTransition.one_of_one_le (by linarith)]
  simp [rotor]

end

/-- The points which lie in both parts of the join. -/
theorem IsJoin.exists_cross_eq (h : IsJoin u i r t) (hu : IsPair u) {q : ℝ × Y} (hq : q ∈ i.source)
    (hz : i q ∈ r.target) : ∃ p ∈ r.source, ‖toPlane p‖ ≠ 1 ∧ r p = i q ∧ cross u p = q := by
  obtain ⟨p, hp, hpq⟩ := r.image_source_eq_target.ge hz
  have hp0 := h.source_right.le hp
  have hp1 : ‖toPlane p‖ ≠ 1 := fun h2 => h.compl_target.ge ⟨p, h2, hpq⟩ (i.map_source hq)
  exact ⟨p, hp, hp1, hpq, i.injOn (h.source_left.ge (hu.cross_notMem hp0 hp1)) hq
    ((h.apply_right p hp0 hp1).symm.trans hpq)⟩

/-- Near the other points of the join the points of the plane are far from the imaginary axis, or
they are near the puncture. -/
private theorem IsJoin.eventually_far [T2Space Z] [CompactSpace S] (h : IsJoin u i r t) {z : Z}
    (hz : z ∉ r.target) : ∀ᶠ z' in 𝓝 z, ∀ p, toPlane p ≠ 0 → r p = z' →
      ‖toPlane p‖ < 1 / 2 ∨ 2 < |(toPlane p).re| := by
  let m := 2 * (|t z| + 1) + 2
  let A : Set ℂ := Metric.closedBall 0 m \ Metric.ball 0 (1 / 2)
  have hA : IsCompact A := (isCompact_closedBall 0 m).diff Metric.isOpen_ball
  have hA0 : toPlane ⁻¹' A ⊆ r.source := fun p hp => h.source_right.ge fun h0 =>
    hp.2 (by simp [h0])
  have h1 : IsClosed (r '' (toPlane ⁻¹' A)) :=
    ((isCompact_preimage_toPlane hA).image_of_continuousOn (r.continuousOn.mono hA0)).isClosed
  filter_upwards [h1.isOpen_compl.mem_nhds fun ⟨p, hp, h2⟩ => hz (h2 ▸ r.map_source (hA0 hp)),
    h.continuous_time.continuousAt.eventually (Metric.ball_mem_nhds (t z) one_pos)]
  rintro _ h2 h3 p hp0 rfl
  refine or_iff_not_imp_left.2 fun h4 => ?_
  have h5 : m < ‖toPlane p‖ := lt_of_not_ge fun h5 => h2 ⟨p, ⟨mem_closedBall_zero_iff.2 h5,
    fun h6 => h4 (mem_ball_zero_iff.1 h6)⟩, rfl⟩
  have h6 : |(toPlane p).im| / 2 ≤ |(fold (toPlane p)).im| := by
    have h6 := inv_nonneg.2 (Complex.normSq_nonneg (toPlane p))
    rw [im_fold, abs_div, abs_mul, abs_two, abs_of_nonneg (add_nonneg zero_le_one h6)]
    gcongr
    exact le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right h6)
  rw [h.time_right p hp0, Real.dist_eq] at h3
  have h7 := abs_sub_abs_le_abs_sub (fold (toPlane p)).im (t z)
  have h8 := Complex.norm_le_abs_re_add_abs_im (toPlane p)
  linarith

/-- The points of the plane behind the turn, outside the unit circle. -/
private def behind (b : Bool) : Set (ℝ × ℝ × S) := {p | 1 < ‖toPlane p‖ ∧ 0 < side b (toPlane p)}

private theorem isOpen_behind (b : Bool) : IsOpen (behind b : Set (ℝ × ℝ × S)) :=
  (isOpen_lt continuous_const continuous_toPlane.norm).inter
    (isOpen_lt continuous_const ((continuous_side b).comp continuous_toPlane))

variable (r b ξ) in
open scoped Classical in
/-- Behind the turn, outside the unit circle, the sign is changed. -/
private def lineSection (z : Z) : ℍ[ℝ] :=
  if z ∈ r '' behind b then -lineRotor r b ξ z else lineRotor r b ξ z

private theorem lineSection_eq_or (z : Z) :
    lineSection r b ξ z = lineRotor r b ξ z ∨ lineSection r b ξ z = -lineRotor r b ξ z := by
  rw [lineSection]
  split_ifs
  exacts [.inr rfl, .inl rfl]

private theorem IsJoin.behind_subset (h : IsJoin u i r t) : behind b ⊆ r.source := fun _ hp =>
  h.source_right.ge (norm_pos_iff.1 (one_pos.trans hp.1))

private theorem IsJoin.mem_image_behind_iff (h : IsJoin u i r t) {p : ℝ × ℝ × S}
    (hp : p ∈ r.source) : r p ∈ r '' behind b ↔ p ∈ behind b :=
  r.injOn.mem_image_iff h.behind_subset hp

/-- The section is one far out. -/
private theorem IsJoin.eventually_lineSection [T2Space Z] [CompactSpace S] (h : IsJoin u i r t)
    {z : Z} (hz : z ∉ r.target) : ∀ᶠ z' in 𝓝 z, lineSection r b ξ z' = 1 := by
  filter_upwards [h.eventually_far hz] with z' h1
  by_cases hz' : z' ∈ r.target
  · obtain ⟨p, hp, rfl⟩ := r.image_source_eq_target.ge hz'
    have h2 := h1 p (h.source_right.le hp) rfl
    have h3 := Complex.abs_re_le_norm (toPlane p)
    rw [lineSection]
    rcases le_or_gt (side b (toPlane p)) (1 / 2) with h4 | h4
    · rw [if_neg, lineRotor_eq_one hp h4]
      rw [h.mem_image_behind_iff hp]
      rintro ⟨h5, h6⟩
      rw [← side_eq_abs h6] at h2
      rcases h2 with h2 | h2 <;> linarith
    · have h5 := side_eq_abs (one_half_pos.trans h4)
      have h6 := h2.resolve_left (by linarith)
      rw [if_pos ((h.mem_image_behind_iff hp).2 ⟨by linarith, by linarith⟩),
        lineRotor_eq_neg_one hp (by linarith), neg_neg]
  · rw [lineSection, if_neg, lineRotor, if_neg hz']
    rintro ⟨p, hp, rfl⟩
    exact hz' (r.map_source (h.behind_subset hp))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod I) Z] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [I'.Boundaryless] [OrbifoldSpace I' S] {n : ℕ} {TS : MetricFrame I' S n} {G : QuaternionBundle TS}
  {T₀ : MetricFrame (𝓘(ℝ, ℝ).prod I) Z (n + 1 + 1)} {F₀ : QuaternionBundle T₀}
  (hr : G.cylinder.cylinder.AgreesAlong F₀.toMetricBundle r) (hξ : G.IsSmooth ξ)
include hr hξ

/-- The rotations are smooth over the product of the surface and the plane. -/
theorem isSmoothAt_lineRotor {z : Z} (hz : z ∈ r.target) : F₀.IsSmoothAt (lineRotor r b ξ) z := by
  obtain ⟨p, hp, rfl⟩ := r.image_source_eq_target.ge hz
  refine (hr.isCovered.isSmoothAt_comp_iff hp).1 ((isSmoothAt_rotor (F := G.cylinder.cylinder)
    (θ := fun p => Real.smoothTransition (side b (toPlane p) - 1 / 2)) (η := fun p => ξ p.2.2) ?_
      (hξ.comp_snd.comp_snd.isSmoothAt p)).congr_of_eventuallyEq ?_)
  · have h1 : ContDiff ℝ ∞ fun x : ℝ => Real.smoothTransition ((bif b then -x else x) - 1 / 2) :=
      Real.smoothTransition.contDiff.comp (.sub (by cases b; exacts [contDiff_id, contDiff_neg])
        contDiff_const)
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I')) 𝓘(ℝ, ℝ) ∞
        fun p : ℝ × ℝ × OrbifoldSpace.Cover I' S => p.2.1 := contMDiff_fst.comp contMDiff_snd
    exact (h1.contMDiff.comp h2).contMDiffAt
  · filter_upwards [r.open_source.mem_nhds hp] with q hq using lineRotor_apply hq

variable [T2Space Z] [CompactSpace S] (h : IsJoin u i r t) (hu : IsPair u)
include h hu

/-- Off the lines over the two surfaces the section is smooth. -/
private theorem IsJoin.isSmoothAt_lineSection {q : ℝ × Y} (hq : q ∈ i.source)
    (hq' : ∀ b s, u b (0, s) ≠ q.2) : F₀.IsSmoothAt (lineSection r b ξ) (i q) := by
  by_cases hz : i q ∈ r.target
  · have h1 := isSmoothAt_lineRotor (b := b) hr hξ hz
    obtain ⟨p, hp, hp1, hpq, h4⟩ := h.exists_cross_eq hu hq hz
    have h2 : p ∈ behind b ∨ ‖toPlane p‖ < 1 ∨ side b (toPlane p) < 0 := by
      by_contra! h2
      have h3 : (toPlane p).re = 0 := by
        have h3 := not_lt.1 fun h3 => h2.1 ⟨lt_of_le_of_ne h2.2.1 hp1.symm, h3⟩
        have h4 := h3.antisymm h2.2.2
        cases b
        exacts [h4, neg_eq_zero.1 h4]
      refine hq' (decide (1 < ‖toPlane p‖)) p.2.2 (Eq.trans ?_ (congrArg Prod.snd h4))
      refine congrArg (u _) (Prod.ext ?_ rfl)
      show 0 = (fold (toPlane p)).re
      rw [re_fold, h3, zero_mul, zero_div]
    rw [← hpq] at h1 ⊢
    rcases h2 with h2 | h2
    · refine (MetricBundle.IsSmoothAt.smul ((isSmoothFunction_const (-1 : ℝ)).isSmoothFunctionAt _)
        h1).congr_of_eventuallyEq ?_
      filter_upwards [(r.isOpen_image_of_subset_source (isOpen_behind b) h.behind_subset).mem_nhds
        (mem_image_of_mem r h2)] with z hz using (if_pos hz).trans (neg_one_smul ℝ _).symm
    · refine h1.congr_of_eventuallyEq ?_
      have h3 : IsOpen {p | p ∈ r.source ∧ (‖toPlane p‖ < 1 ∨ side b (toPlane p) < 0)} :=
        r.open_source.inter ((isOpen_lt continuous_toPlane.norm continuous_const).union
          (isOpen_lt ((continuous_side b).comp continuous_toPlane) continuous_const))
      filter_upwards [(r.isOpen_image_of_subset_source h3 fun _ => And.left).mem_nhds
        (mem_image_of_mem r ⟨hp, h2⟩)]
      rintro _ ⟨p', ⟨hp', h4⟩, rfl⟩
      refine if_neg fun h5 => ?_
      obtain ⟨h5, h6⟩ := (h.mem_image_behind_iff hp').1 h5
      rcases h4 with h4 | h4
      exacts [h4.not_gt h5, h4.not_gt h6]
  · exact (QuaternionBundle.isSmooth_one.isSmoothAt _).congr_of_eventuallyEq
      (h.eventually_lineSection hz)

/-- **The full turns across a line** are an automorphism of the bundle over the join. -/
theorem IsJoin.exists_lineTurn (h1 : ∀ s, ‖ξ s‖ = 1 ∧ (ξ s).re = 0) (b : Bool) :
    ∃ U ∈ F₀.innerOver (i '' {q | q ∈ i.source ∧ ∀ b s, u b (0, s) ≠ q.2}),
      ∀ z q, U z q = lineRotor r b ξ z * q * (lineRotor r b ξ z)⁻¹ := by
  have h2 (z : Z) := lineSection_eq_or (r := r) (b := b) (ξ := ξ) z
  obtain ⟨U, c, hU, hUq⟩ := QuaternionBundle.exists_isBundleMap_of_sign (F := F₀)
    (v := lineRotor r b ξ) (norm_lineRotor h1) fun z => by
      by_cases hz : z ∈ r.target
      · refine .inl ?_
        filter_upwards [r.open_target.mem_nhds hz] with z' hz' using isSmoothAt_lineRotor hr hξ hz'
      · refine .inr ?_
        filter_upwards [h.eventually_lineSection (b := b) (ξ := ξ) hz] with z' h3
        obtain h4 | h4 := h2 z'
        exacts [.inl (h4 ▸ h3), .inr (by rw [← h3, h4, neg_neg])]
  refine ⟨U, ⟨⟨c, hU⟩, lineSection r b ξ, ?_⟩, hUq⟩
  rintro _ ⟨q, ⟨hq, hq'⟩, rfl⟩
  refine ⟨h.isSmoothAt_lineSection hr hξ hu hq hq', ?_, fun x => ?_⟩
  · obtain h4 | h4 := h2 (i q) <;> simp [h4, norm_lineRotor h1]
  · obtain h4 | h4 := h2 (i q) <;> simp [h4, hUq]

end FurtherProofs.Orbifold.Join

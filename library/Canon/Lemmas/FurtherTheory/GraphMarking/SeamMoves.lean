/-
The moves between standard pants decompositions with seams are moves between markings by seam
triangles.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.HalfTwistChart
import Canon.Lemmas.FurtherTheory.GraphMarking.Seams
import Canon.Surface.GraphMarking.Moves
import Canon.Surface.LegoGraph

/-!
# Seam triangles and their moves

The markings by seam triangles are the standard pants decompositions with seams.  Under this
correspondence twist, braiding and S-moves are the same on both sides, and a fusion between
standard seams is a fusion.

## Main results

* `FurtherTheory.Marking.isTwistMove_iff_of_seams`, `isBraidingMove_iff_of_seams`,
  `isSMove_iff_of_seams`, `isFusionMove_of_seams`.
-/

open scoped Manifold ContDiff
open Metric Set Surface Surface.Planar

noncomputable section

namespace FurtherTheory.Marking

/-- The standard seams of the four-holed sphere lie below its holes. -/
theorem fusionSeam_spec {s : Set ℂ} (hs : s ∈ fusionSeams) :
    s ⊆ holedDisc 4 fourHoles ∩ {z | z.im ≤ 0} ∧ (s ∩ openHoledDisc 4 fourHoles).Nonempty := by
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]
  -- the segments between points below the holes lie there
  have hseg : ∀ {a b : ℂ}, a ∈ closedBall (0 : ℂ) 4 ∩ {z | z.im ≤ -1 / 2} →
      b ∈ closedBall (0 : ℂ) 4 ∩ {z | z.im ≤ -1 / 2} →
      segment ℝ a b ⊆ holedDisc 4 fourHoles ∩ {z | z.im ≤ 0} := by
    intro a b ha hb z hz
    obtain ⟨hz4, hzi⟩ := ((convex_closedBall (0 : ℂ) 4).inter
      (convex_halfSpace_im_le (-1 / 2))).segment_subset ha hb hz
    refine ⟨⟨hz4, ?_⟩, by simp only [mem_ofPred_eq] at hzi ⊢; linarith⟩
    simp only [mem_iUnion, mem_ball, dist_eq_norm, exists_prop, not_exists, not_and, not_lt]
    intro w hw
    have hwi : w.im = 0 := by
      simp only [fourHoles, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> simp
    have := Complex.abs_im_le_norm (z - w)
    rw [Complex.sub_im, hwi, sub_zero] at this
    simp only [mem_ofPred_eq] at hzi
    linarith [neg_abs_le z.im]
  have hend : ∀ a ∈ ({-2 - Complex.I / 2, -Complex.I / 2, 2 - Complex.I / 2, fusionPoint,
      1 - 2 * Complex.I, -4 * Complex.I} : Set ℂ),
      a ∈ closedBall (0 : ℂ) 4 ∩ {z | z.im ≤ -1 / 2} := by
    intro a ha
    have : a.re * a.re + a.im * a.im ≤ 4 ^ 2 ∧ a.im ≤ -1 / 2 := by
      simp only [mem_insert_iff, mem_singleton_iff, fusionPoint] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [Complex.div_ofNat_re, Complex.div_ofNat_im]
    refine ⟨mem_closedBall_zero_iff.2 ?_, this.2⟩
    exact (pow_le_pow_iff_left₀ (norm_nonneg a) (by norm_num) two_ne_zero).1 (hsq a ▸ this.1)
  -- their midpoints lie in the open part
  have hmid : ∀ {a b : ℂ}, (a + b).re * (a + b).re + (a + b).im * (a + b).im < 64 →
      (∀ w ∈ fourHoles, 1 < (a + b - 2 * w).re * (a + b - 2 * w).re +
        (a + b - 2 * w).im * (a + b - 2 * w).im) →
      (segment ℝ a b ∩ openHoledDisc 4 fourHoles).Nonempty := by
    intro a b h4 hh
    refine ⟨(a + b) / 2, ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩, ?_, ?_⟩
    · rw [Complex.real_smul, Complex.real_smul]
      push_cast
      ring
    · rw [← hsq] at h4
      rw [mem_ball_zero_iff, norm_div, Complex.norm_ofNat]
      nlinarith [norm_nonneg (a + b)]
    · simp only [mem_iUnion, mem_closedBall, exists_prop, not_exists, not_and, not_le]
      intro w hw
      have h := hh w hw
      rw [← hsq] at h
      rw [dist_eq_norm, show (a + b) / 2 - w = (a + b - 2 * w) / 2 by ring, norm_div,
        Complex.norm_ofNat]
      nlinarith [norm_nonneg (a + b - 2 * w)]
  simp only [fusionSeams, mem_insert_iff, mem_singleton_iff] at hs
  refine ⟨?_, ?_⟩
  · rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    case inr.inr.inr.inl =>
      exact union_subset (hseg (hend _ (by simp)) (hend _ (by simp)))
        (hseg (hend _ (by simp)) (hend _ (by simp)))
    all_goals exact hseg (hend _ (by simp)) (hend _ (by simp))
  · rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    case' inr.inr.inr.inl => refine Nonempty.mono (inter_subset_inter_left _ subset_union_left) ?_
    all_goals
      refine hmid ?_ ?_
      · norm_num [fusionPoint, Complex.div_ofNat_re, Complex.div_ofNat_im]
      · norm_num [fourHoles, fusionPoint, Complex.div_ofNat_re, Complex.div_ofNat_im]

/-- The mirror in the imaginary axis keeps the four-holed sphere, its lower half and its open
part, and exchanges the two circles of the fusion. -/
theorem mirror_spec : (∀ z ∈ holedDisc 4 fourHoles ∩ {z | z.im ≤ 0},
      mirror z ∈ holedDisc 4 fourHoles ∩ {z | z.im ≤ 0}) ∧
    (∀ z ∈ openHoledDisc 4 fourHoles, mirror z ∈ openHoledDisc 4 fourHoles) ∧
    mirror '' sphere (-1) 2 = sphere 1 2 := by
  have hn : ∀ z w : ℂ, w.im = 0 → dist (mirror z) w = dist z (-w) := fun z w hw => by
    rw [dist_eq_norm, dist_eq_norm, ← Complex.norm_conj, ← norm_neg]
    congr 1
    apply Complex.ext <;> simp [mirror, hw]
    ring
  have hh : ∀ w ∈ fourHoles, w.im = 0 ∧ -w ∈ fourHoles := fun w hw => by
    simp only [fourHoles, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
    rcases hw with rfl | rfl | rfl <;> simp
  have hmm : ∀ z, mirror (mirror z) = z := fun z => by simp [mirror]
  refine ⟨?_, ?_, ?_⟩
  · rintro z ⟨⟨h4, hz⟩, hi⟩
    refine ⟨⟨?_, fun h => hz ?_⟩, by simpa [mirror] using hi⟩
    · rw [mem_closedBall, hn z 0 rfl, neg_zero]
      exact h4
    · obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 h
      exact mem_iUnion₂.2 ⟨-w, (hh w hw).2, by rwa [mem_ball, ← hn z w (hh w hw).1]⟩
  · rintro z ⟨h4, hz⟩
    refine ⟨?_, fun h => hz ?_⟩
    · rw [mem_ball, hn z 0 rfl, neg_zero]
      exact h4
    · obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 h
      exact mem_iUnion₂.2 ⟨-w, (hh w hw).2, by rwa [mem_closedBall, ← hn z w (hh w hw).1]⟩
  · ext z
    refine ⟨?_, fun hz => ⟨mirror z, ?_, hmm z⟩⟩
    · rintro ⟨w, hw, rfl⟩
      rwa [mem_sphere, hn w 1 rfl]
    · rw [mem_sphere, hn z (-1) (by simp), neg_neg]
      exact hz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S}

/-- The marking `N` by seam triangles is the pants decomposition `M` with its seams. -/
def IsOfSeams (M : Surface.Marking X) (N : Marking X IsStraightTriangle) : Prop :=
  N.curves = M.curves ∧ N.points = M.points ∧ N.edges = M.seams ∧ N.distinguished = ∅

variable {M M' : Surface.Marking X} {N N' : Marking X IsStraightTriangle}

/-- Charts of a marking by seam triangles are standard charts. -/
theorem IsPantsChart.isStandardChart (hN : IsOfSeams M N) {G D : Set (Set ℂ)} {φ : ℂ → S}
    (h : N.IsPantsChart G D φ) : M.IsStandardChart φ := by
  obtain ⟨⟨D₀, hG⟩, hφ, hs, -⟩ := h
  obtain ⟨-, -, -, rfl⟩ := isStraightTriangle_iff.1 hG
  rw [hN.1, hN.2.1] at hφ
  exact ⟨hφ, hN.2.2.1 ▸ hs⟩

/-- Standard charts are charts of the marking by seam triangles. -/
theorem IsOfSeams.isPantsChart (hN : IsOfSeams M N) {φ : ℂ → S} (h : M.IsStandardChart φ) :
    N.IsPantsChart standardSeams ∅ φ := by
  refine ⟨⟨∅, isStraightTriangle_iff.2 ⟨rfl, rfl, rfl, rfl⟩⟩, ?_, hN.2.2.1 ▸ h.2,
    by simp [hN.2.2.2, seamsIn]⟩
  rw [hN.1, hN.2.1]
  exact h.1

omit [TopologicalSpace S] in
/-- The seams which meet `U` and the others are all seams. -/
theorem sdiff_union_seamsIn (F : Set (Set S)) (U : Set S) : F \ seamsIn F U ∪ seamsIn F U = F :=
  sdiff_union_of_subset fun _ h => h.1

omit [TopologicalSpace S] in
/-- When the seams which meet `U` are exchanged for others, the new ones are those which meet `U`
and the rest stays. -/
theorem seamsIn_exchange {F F' T : Set (Set S)} {U : Set S} (h : F = F' \ seamsIn F' U ∪ T)
    (hT : ∀ A ∈ T, (A ∩ U).Nonempty) :
    seamsIn F U = T ∧ F \ seamsIn F U = F' \ seamsIn F' U := by
  have h1 : seamsIn F U = T := by
    subst h
    refine subset_antisymm ?_ fun A hA => ⟨Or.inr hA, hT A hA⟩
    rintro A ⟨hA | hA, hne⟩
    exacts [absurd ⟨hA.1, hne⟩ hA.2, hA]
  refine ⟨h1, ?_⟩
  rw [h1, h, union_sdiff_right]
  exact sdiff_eq_left.2 (disjoint_left.2 fun A hA hAT => hA.2 ⟨hA.1, hT A hAT⟩)

/-- Braiding moves correspond to braiding moves. -/
theorem isBraidingMove_iff_of_seams (hN : IsOfSeams M N) (hN' : IsOfSeams M' N') :
    N.IsBraidingMove N' ↔ M.IsBraidingMove M' := by
  have hU : ∀ φ : ℂ → S, (φ ∘ halfTwist) '' openHoledDisc 2 pantsHoles =
      φ '' openHoledDisc 2 pantsHoles := fun φ => by rw [image_comp, halfTwist_image_open]
  constructor
  · rintro ⟨hc, hp, G, D, φ, hφ', hφ, ho⟩
    have hs' := hφ'.isStandardChart hN'
    have hs := (hφ.isStandardChart hN).2
    refine ⟨φ, hs', hN.1 ▸ hN'.1 ▸ hc, hN.2.1 ▸ hN'.2.1 ▸ hp, ?_⟩
    have ho' := ho.1
    rw [hU] at hs
    rw [hN.2.2.1, hN'.2.2.1] at ho'
    rw [← sdiff_union_seamsIn M.seams (φ '' openHoledDisc 2 pantsHoles), ho', hs]
    simp only [image_comp]
  · rintro ⟨φ, hs', hc, hp, hs⟩
    obtain ⟨h1, h2⟩ := seamsIn_exchange hs (U := φ '' openHoledDisc 2 pantsHoles) (by
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨z, hz, hzi⟩ := (PantsModel.seams_subset isPantsSeams_standardSeams hs).2
      exact ⟨φ (halfTwist z), mem_image_of_mem _ (mem_image_of_mem _ hz),
        mem_image_of_mem _ (halfTwist_mem_iff.2 (PantsModel.inner_eq ▸ hzi))⟩)
    have hst : M.IsStandardChart (φ ∘ halfTwist) := by
      refine ⟨?_, ?_⟩
      · rw [hc, hp]
        exact BordismPresentation.ArbitrarySeams.isPieceChart_comp_halfTwist hs'.1
      · rw [hU, h1]
        simp only [image_comp]
    refine ⟨hN.1.trans (hc.trans hN'.1.symm), hN.2.1.trans (hp.trans hN'.2.1.symm),
      standardSeams, ∅, φ, hN'.isPantsChart hs', hN.isPantsChart hst, ?_, ?_⟩
    · rw [hN.2.2.1, hN'.2.2.1, h2]
    · rw [hN.2.2.2, hN'.2.2.2]

/-- A fusion between standard seams is a fusion. -/
theorem isFusionMove_of_seams (hN : IsOfSeams M N) (hN' : IsOfSeams M' N')
    (h : M.IsFusionMove M') : N.IsFusionMove N' := by
  obtain ⟨c, hc, φ, hφ, himg, hpt, hin, hc', hp', hs'⟩ := h
  obtain ⟨hlow, hopen, hcirc⟩ := mirror_spec
  have hpnt : mirror fusionPoint = 1 - 2 * Complex.I := by
    apply Complex.ext <;> simp [mirror, fusionPoint]
  obtain ⟨h1, h2⟩ := seamsIn_exchange hs' (U := φ '' openHoledDisc 4 fourHoles) (by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨z, hz, hzo⟩ := (fusionSeam_spec hs).2
    exact ⟨φ (mirror z), mem_image_of_mem _ (mem_image_of_mem _ hz),
      mem_image_of_mem _ (hopen z hzo)⟩)
  refine ⟨c, hN.1.symm ▸ hc, φ, by rwa [hN.1, hN.2.1], himg, hN.2.1.symm ▸ hpt, ?_, ?_,
    ⟨?_, ?_⟩, ?_⟩
  · rw [hN.1, hN'.1, hc', ← hcirc]
    rfl
  · rw [hN.2.1, hN'.2.1, hp', hpnt]
  · rw [hN.2.2.1, hN'.2.2.1]
    exact h2.symm
  · rw [hN.2.2.2, hN'.2.2.2]
  · rw [hN.2.2.1, hN'.2.2.1]
    rintro A ⟨hA | hA, hne⟩
    · obtain ⟨s, hs, rfl⟩ := hin.subset ⟨hA, hne⟩
      exact ⟨s, (fusionSeam_spec hs).1, rfl⟩
    · obtain ⟨s, hs, rfl⟩ := h1.subset ⟨hA, hne⟩
      exact ⟨mirror '' s, image_subset_iff.2 fun z hz => hlow z ((fusionSeam_spec hs).1 hz), rfl⟩

variable [FiniteDimensional ℝ E] [T2Space S]

/-- Twist moves correspond to twist moves. -/
theorem isTwistMove_iff_of_seams (hN : IsOfSeams M N) (hN' : IsOfSeams M' N') :
    N.IsTwistMove N' ↔ M.IsTwistMove M' := by
  simp only [IsTwistMove, Surface.Marking.IsTwistMove, hN.1, isImage_iff_of_seams hN hN']

/-- S-moves correspond to S-moves. -/
theorem isSMove_iff_of_seams (hN : IsOfSeams M N) (hN' : IsOfSeams M' N') :
    N.IsSMove N' ↔ M.IsSMove M' := by
  constructor
  · rintro ⟨c, hc, G, D, φ, hφ, hl, hr, tc, tb, htc, htb, hi⟩
    refine ⟨c, hN.1 ▸ hc, φ, hφ.isStandardChart hN, fun a ha => ?_, tc, tb, tc * tb * tc, htc, htb,
      rfl, (isImage_iff_of_seams hN' hN).1 hi⟩
    rcases Finset.mem_insert.1 ha with rfl | ha
    exacts [hl, Finset.mem_singleton.1 ha ▸ hr]
  · rintro ⟨c, hc, φ, hφ, hh, tc, tb, s, htc, htb, hs, hi⟩
    refine ⟨c, hN.1.symm ▸ hc, standardSeams, ∅, φ, hN.isPantsChart hφ, hh _ (by simp [pantsHoles]),
      hh _ (by simp [pantsHoles]), tc, tc⁻¹ * s * tc⁻¹, htc, ?_, ?_⟩
    · have e : HomeoMod.mk (tc⁻¹ * s * tc⁻¹) = HomeoMod.mk tb := by
        simp only [HomeoMod.mk, QuotientGroup.mk_mul, QuotientGroup.mk_inv] at hs ⊢
        rw [hs]
        group
      exact e ▸ htb
    · rw [isImage_iff_of_seams hN' hN]
      convert hi using 2
      group

end FurtherTheory.Marking

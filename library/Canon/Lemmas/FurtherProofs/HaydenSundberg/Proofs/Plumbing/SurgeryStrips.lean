/-
The two compressed sheets of the plumbing model as strip surfaces in the ball.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Plumbing.BallStep
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Plumbing.Charts
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Plumbing.Closed
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.Plumbing.SlidStrip

/-!
# The compressed sheets are strip surfaces

Compressed along one of its two discs the sheet of the plumbing model consists of the knot, a long
strip and two parallel plates.  So in the ball it is a strip surface with a short strip, the middle
of the top of the other band, and a split cap.

## Main results

* `FurtherProofs.HaydenSundberg.Plumbing.exists_stripSurface_firstSurgery`,
  `FurtherProofs.HaydenSundberg.Plumbing.exists_stripSurface_secondSurgery`.
-/

open Set Metric Function Topology Knot

noncomputable section

namespace FurtherProofs.HaydenSundberg.Plumbing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private abbrev B4 := closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The plates in the ball inside, at twice their size. -/
private def plates (c h : ℂ × ℝ → ℝ) : Set E4 :=
  (fun y : E3 => (2 / (2 + h (place y))) • (stereoInv y : E4)) ''
    {y | |c (place y)| = 1 ∧ 0 ≤ h (place y)}

/-- A compressed sheet in the ball. -/
private theorem ballPoint_surgery (s : Set (ℂ × ℝ)) (c h : ℂ × ℝ → ℝ) :
    ballPoint '' surgery s c h = stripSurface (Subtype.val '' (stereoInv '' (place.symm '' knot)))
      (Subtype.val '' (stereoInv '' (place.symm '' s))) (plates c h) := by
  rw [surgery, image_union, image_union, union_assoc, stripSurface, image_union _ _ (plates c h)]
  refine congrArg₂ _ ?_ (congrArg₂ _ ?_ ?_)
  · ext x
    constructor
    · rintro ⟨p, ⟨hp, h0, h1⟩, rfl⟩
      have h2 : 0 < 1 + p.2.2 := by linarith
      rw [mem_ofPred_eq, norm_ballPoint h0]
      refine ⟨(le_inv_comm₀ one_half_pos h2).2 (by linarith), inv_le_one_of_one_le₀ (by linarith),
        _, ⟨_, ⟨_, hp, rfl⟩, rfl⟩, ?_⟩
      rw [ballPoint, smul_smul, inv_inv, mul_inv_cancel₀ h2.ne', one_smul]
    · rintro ⟨h1, h2, _, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, hx⟩
      have h3 : 0 < ‖x‖ := by linarith
      refine ⟨(q.1, q.2, ‖x‖⁻¹ - 1), ⟨hq, ?_, ?_⟩, ?_⟩
      · exact sub_nonneg.2 ((one_le_inv₀ h3).2 h2)
      · have := (inv_le_comm₀ h3 two_pos).2 (by rwa [← one_div])
        show ‖x‖⁻¹ - 1 ≤ 1
        linarith
      · show (1 + (‖x‖⁻¹ - 1))⁻¹ • (stereoInv (place.symm q) : E4) = x
        rw [hx, add_sub_cancel, inv_inv, smul_smul, mul_inv_cancel₀ h3.ne', one_smul]
  · ext x
    constructor
    · rintro ⟨p, ⟨hp, h1⟩, rfl⟩
      refine ⟨_, ⟨_, ⟨_, ⟨_, hp, rfl⟩, rfl⟩, rfl⟩, ?_⟩
      rw [ballPoint, h1]
      norm_num
    · rintro ⟨_, ⟨_, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      refine ⟨(q.1, q.2, 1), ⟨hq, rfl⟩, ?_⟩
      rw [ballPoint]
      norm_num
  · have h1 : ∀ d : ℝ, 0 ≤ d → (1 + (1 + d))⁻¹ = 1 / 2 * (2 / (2 + d)) := fun d hd => by
      field_simp
      ring
    ext x
    constructor
    · rintro ⟨⟨z, t, u⟩, ⟨h2, h3, h4⟩, rfl⟩
      dsimp only at h2 h3 h4
      refine ⟨_, ⟨place.symm (z, t), ?_, rfl⟩, ?_⟩
      · rw [mem_ofPred_eq, place.apply_symm_apply]
        exact ⟨h2, h3⟩
      · rw [ballPoint, h4, h1 _ h3, mul_smul]
        dsimp only
        rw [place.apply_symm_apply]
    · rintro ⟨_, ⟨y, ⟨h2, h3⟩, rfl⟩, rfl⟩
      refine ⟨((place y).1, (place y).2, 1 + h (place y)), ⟨h2, h3, rfl⟩, ?_⟩
      rw [ballPoint, h1 _ h3, mul_smul]
      dsimp only
      rw [Prod.mk.eta, place.symm_apply_apply]

/-- **Compressed sheets.**  The strip `s` runs across the boundary of the unit square in the
coordinates `e`, and the plates are two squares in the coordinates `e'`. -/
private theorem exists_stripSurface {e e' : ℝ × ℝ × ℝ ≃ₜ ℂ × ℝ} {s t : Set (ℂ × ℝ)}
    {h : ℂ × ℝ → ℝ} {μ ν : ℝ} (hμ : 0 ≤ μ) (hν : 1 < ν)
    (hK : BoundsStrip (fun q => stereoInv (place.symm (e q))) μ (stereoInv '' (place.symm '' knot)))
    (hs : ∀ q, e q ∈ s ↔ ‖q.2‖ = 1 ∧ |q.1| ≤ 1 ∧ 0 ≤ q.2.2 + μ * |q.2.1|)
    (ht : ∀ q, e q ∈ t ↔ ‖q.2‖ = 1 ∧ |q.1| ≤ 1 ∧ 0 ≤ q.2.2 + -ν * |q.2.1|)
    (hh : Continuous h) (hpos : ∀ q, 0 < h (e' q) ↔ ‖q.2‖ < 1) (hnn : ∀ q, 0 ≤ h (e' q) ↔ ‖q.2‖ ≤ 1)
    (hrim : ∀ p, |(e'.symm p).1| = 1 ∧ h p = 0 ↔ p ∈ knot \ s ∨
      ‖(e.symm p).2‖ = 1 ∧ |(e.symm p).1| ≤ 1 ∧ (e.symm p).2.2 + μ * |(e.symm p).2.1| = 0) :
    ∃ L T, IsStripSurgery (Subtype.val '' (stereoInv '' (place.symm '' knot)))
        (Subtype.val '' (stereoInv '' (place.symm '' t))) L ∧
      IsSplitCap T ∧ T ∩ sphere 0 1 = L ∧ TopologicallyIsotopicRelBoundary
        (ballPoint '' surgery s (fun p => (e'.symm p).1) h)
        (stripSurface (Subtype.val '' (stereoInv '' (place.symm '' knot)))
          (Subtype.val '' (stereoInv '' (place.symm '' t))) T) := by
  set j : ℝ × ℝ × ℝ → S3 := fun q => stereoInv (place.symm (e q)) with hj'
  have hj : IsOpenEmbedding j := isOpenEmbedding_stereoInv.comp (e.trans place.symm).isOpenEmbedding
  have hset : ∀ (A : Set (ℂ × ℝ)) (P : ℝ × ℝ × ℝ → Prop), (∀ q, e q ∈ A ↔ P q) →
      stereoInv '' (place.symm '' A) = j '' {q | P q} := fun A P hA => by
    rw [show A = e '' {q | P q} by
      ext p
      rw [e.image_eq_preimage_symm, mem_preimage, mem_ofPred_eq, ← hA, e.apply_symm_apply],
      image_image, image_image]
  have hT : IsSplitCap (plates (fun p => (e'.symm p).1) h) := by
    refine isSplitCap_plates (place.trans e'.symm) (D := fun y => h (place y))
      (hh.comp place.continuous) (fun y => ?_) fun y => ?_
    · rw [← hpos, Homeomorph.trans_apply, e'.apply_symm_apply]
    · rw [← hnn, Homeomorph.trans_apply, e'.apply_symm_apply]
  have hT' : Subtype.val '' (Subtype.val ⁻¹' plates (fun p => (e'.symm p).1) h : Set B4) =
      plates (fun p => (e'.symm p).1) h :=
    (Subtype.image_preimage_coe _ _).trans (inter_eq_right.2 hT.1)
  have hmain := exists_short_strip hj hμ hν hK (hT'.symm ▸ hT) fun u => ?_
  · rwa [hT', boundaryStrip, boundaryStrip, ← hset s _ hs, ← hset t _ ht,
      ← ballPoint_surgery] at hmain
  have hinj : Injective fun p => stereoInv (place.symm p) :=
    stereoInv_injective.comp place.symm.injective
  rw [boundaryStrip, ← hset s _ hs, image_image, image_image]
  constructor
  · rintro ⟨y, ⟨h1, h2⟩, hy⟩
    have h3 : 2 / (2 + h (place y)) = 1 := by
      have := congrArg norm hy
      dsimp only at this
      rwa [norm_smul, mem_sphere_zero_iff_norm.1 (stereoInv y).2, mul_one,
        Real.norm_of_nonneg (by positivity), show ‖(spherePoint u : E4)‖ = 1 from
          mem_sphere_zero_iff_norm.1 u.2] at this
    have h4 : h (place y) = 0 := by
      rw [div_eq_one_iff_eq (by linarith)] at h3
      linarith
    obtain rfl : stereoInv (place.symm (place y)) = u := Subtype.ext (by
      dsimp only at hy
      rw [h3, one_smul] at hy
      rwa [place.symm_apply_apply])
    refine ((hrim (place y)).1 ⟨h1, h4⟩).imp (fun h5 => ⟨⟨_, h5.1, rfl⟩, fun h6 =>
      h5.2 (hinj.mem_set_image.1 h6)⟩) fun h5 => ⟨e.symm (place y), h5, ?_⟩
    rw [hj']
    dsimp only
    rw [e.apply_symm_apply]
  · have key : ∀ p, |(e'.symm p).1| = 1 ∧ h p = 0 →
        spherePoint (stereoInv (place.symm p)) ∈
          (Subtype.val ⁻¹' plates (fun p => (e'.symm p).1) h : Set B4) := fun p hp => by
      refine ⟨place.symm p, ?_, ?_⟩
      · rw [mem_ofPred_eq, place.apply_symm_apply]
        exact ⟨hp.1, hp.2.ge⟩
      · dsimp only
        rw [place.apply_symm_apply, hp.2, add_zero, div_self two_ne_zero, one_smul]
        rfl
    rintro (⟨⟨p, hp, rfl⟩, h1⟩ | ⟨q, hq, rfl⟩)
    · exact key p ((hrim p).2 (.inl ⟨hp, fun h2 => h1 ⟨p, h2, rfl⟩⟩))
    · exact key (e q) ((hrim (e q)).2 (.inr (by rwa [e.symm_apply_apply])))

section Bands

variable {x : ℝ × ℝ} {μ : ℝ} {p : ℂ × ℝ}

/-- The boundary of the square above a slope is the boundary without the middle of its bottom. -/
private theorem above_iff (hμ : 1 ≤ μ) (hx : ‖x‖ = 1) :
    (x.2 = -1 → 1 ≤ μ * |x.1|) ↔ 0 ≤ x.2 + μ * |x.1| := by
  refine ⟨fun h => ?_, fun h h' => by linarith⟩
  have h1 : |x.2| ≤ 1 := (norm_snd_le x).trans_eq hx
  rcases max_choice ‖x.1‖ ‖x.2‖ with h2 | h2
  · have h3 : |x.1| = 1 := h2.symm.trans hx
    rw [h3]
    linarith [(abs_le.1 h1).1]
  · have h3 : |x.2| = 1 := h2.symm.trans hx
    have h4 := abs_nonneg x.1
    rcases (abs_eq zero_le_one).1 h3 with h5 | h5
    · rw [h5]
      positivity
    · linarith [h h5]

/-- The two ends of this part of the boundary. -/
private theorem end_iff (hμ : 1 < μ) :
    ‖x‖ = 1 ∧ x.2 + μ * |x.1| = 0 ↔ x.2 = -1 ∧ μ * |x.1| = 1 := by
  constructor
  · rintro ⟨hx, h⟩
    have h1 : |x.2| ≤ 1 := (norm_snd_le x).trans_eq hx
    have h4 := abs_nonneg x.1
    rcases max_choice ‖x.1‖ ‖x.2‖ with h2 | h2
    · have h3 : |x.1| = 1 := h2.symm.trans hx
      rw [h3] at h
      linarith [(abs_le.1 h1).1]
    · have h3 : |x.2| = 1 := h2.symm.trans hx
      rcases (abs_eq zero_le_one).1 h3 with h5 | h5
      · rw [h5] at h
        nlinarith
      · exact ⟨h5, by linarith⟩
  · rintro ⟨h, h'⟩
    refine ⟨?_, by linarith⟩
    rw [Prod.norm_def, h, norm_neg, norm_one, Real.norm_eq_abs, max_eq_right]
    nlinarith [abs_nonneg x.1]

/-- The two bands meet at the height `0` only. -/
private theorem height_eq_zero (h1 : firstDepth p = 0) (h2 : |(firstCoord p).im| ≤ 1)
    (h3 : secondDepth p = 0) (h4 : |p.1.re| ≤ 1) : p.2 = 0 := by
  rcases firstDepth_eq_zero h1 with h | h | h
  · exact h
  · rw [secondDepth, h] at h3
    have := min_le_left ((3 : ℝ) * (2 - 3)) (4 - |p.1.im|)
    linarith
  · rcases secondDepth_eq_zero h3 with h' | h' | h'
    · exact h'
    · rw [firstCoord_of_ge (by rw [h']; norm_num)] at h
      linarith
    · have h5 := (Complex.abs_im_le_norm p.1).trans ((norm_firstCoord p).ge.trans
        (Complex.norm_le_abs_re_add_abs_im _))
      linarith

/-- The rim of the plates of the first surgery. -/
private theorem first_rim : |(firstCoord p).im| = 1 ∧ firstDepth p = 0 ↔
    p ∈ knot \ secondStrip ∨ p.2 = 0 ∧ |p.1.im| = 1 ∧ |p.1.re| ≤ 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    by_cases h3 : p.2 = 0 ∧ |p.1.re| ≤ 1
    · rw [firstCoord_of_le (by rw [h3.1]; norm_num)] at h1
      exact .inr ⟨h3.1, h1, h3.2⟩
    · exact .inl ⟨.inl ⟨h2, h1, fun h => (not_le.1 fun h4 => h3 ⟨h, h4⟩).le⟩, fun h =>
        h3 ⟨height_eq_zero h2 h1.le h.1.1 h.1.2, h.1.2⟩⟩
  · rintro (⟨h | h, h'⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨h.2.1, h.1⟩
    · exact absurd ⟨⟨h.1, h.2.1.le⟩, h.2.2⟩ h'
    · rw [firstDepth, firstCoord_of_le (by rw [h1]; norm_num), h1]
      refine ⟨h2, ?_⟩
      rw [zero_mul, min_eq_left (show (0 : ℝ) ≤ 3 / 4 by norm_num), min_eq_left (by linarith)]

/-- The rim of the plates of the second surgery. -/
private theorem second_rim : |p.1.re| = 1 ∧ secondDepth p = 0 ↔
    p ∈ knot \ firstStrip ∨ p.2 = 0 ∧ |(firstCoord p).re| = 1 ∧ |(firstCoord p).im| ≤ 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    by_cases h3 : p.2 = 0 ∧ |(firstCoord p).im| ≤ 1
    · refine .inr ⟨h3.1, ?_, h3.2⟩
      rwa [firstCoord_of_le (by rw [h3.1]; norm_num)]
    · refine .inl ⟨.inr ⟨h2, h1, fun h => (not_le.1 fun h4 => h3 ⟨h, ?_⟩).le⟩, fun h =>
        h3 ⟨height_eq_zero h.1.1 h.1.2 h2 h1.le, h.1.2⟩⟩
      rwa [firstCoord_of_le (by rw [h]; norm_num)]
  · rintro (⟨h | h, h'⟩ | ⟨h1, h2, h3⟩)
    · exact absurd ⟨⟨h.1, h.2.1.le⟩, h.2.2⟩ h'
    · exact ⟨h.2.1, h.1⟩
    · rw [firstCoord_of_le (by rw [h1]; norm_num)] at h2 h3
      refine ⟨h2, ?_⟩
      rw [secondDepth, h1, zero_mul, min_eq_left (by linarith)]

variable {q : ℝ × ℝ × ℝ}

/-- The first rectangle without the middle of its bottom. -/
private theorem first_above : firstDepth (firstChart q) = 0 ∧
    ((firstChart q).2 = 0 → 1 ≤ |(firstChart q).1.re|) ↔
      ‖q.2‖ = 1 ∧ 0 ≤ q.2.2 + 2 * |q.2.1| := by
  rw [firstDepth_eq_zero_iff]
  refine and_congr_right fun h => ?_
  rw [← above_iff one_le_two h]
  have h1 : (firstChart q).2 = 0 ↔ q.2.2 = -1 := by
    show 3 / 2 + 3 / 2 * q.2.2 = 0 ↔ _
    constructor <;> intro h <;> linarith
  rw [h1]
  refine forall_congr' fun h2 => ?_
  rw [← firstCoord_of_le (p := firstChart q) (by rw [h1.2 h2]; norm_num)]
  show 1 ≤ |(firstCoord (turn _ * ⟨2 * q.2.1, q.1⟩, _)).re| ↔ _
  rw [firstCoord_turn_mul, ← abs_two, ← abs_mul, abs_two]

/-- The second rectangle without the middle of its bottom. -/
private theorem second_above : secondDepth (secondChart q) = 0 ∧
    ((secondChart q).2 = 0 → 1 ≤ |(secondChart q).1.im|) ↔
      ‖q.2‖ = 1 ∧ 0 ≤ q.2.2 + 4 * |q.2.1| := by
  rw [secondDepth_eq_zero_iff]
  refine and_congr_right fun h => ?_
  rw [← above_iff (by norm_num) h]
  have h1 : (secondChart q).2 = 0 ↔ q.2.2 = -1 := by
    show 1 + q.2.2 = 0 ↔ _
    constructor <;> intro h <;> linarith
  rw [h1]
  refine forall_congr' fun h2 => ?_
  show 1 ≤ |4 * q.2.1| ↔ _
  rw [abs_mul, abs_of_pos four_pos]

/-- The knot near the second strip. -/
private theorem boundsStrip_second : BoundsStrip (fun q => stereoInv (place.symm (secondChart q))) 4
    (stereoInv '' (place.symm '' knot)) := by
  intro q h1 h2 h3
  dsimp only
  rw [stereoInv_injective.mem_set_image, place.symm.injective.mem_set_image]
  have hA : firstDepth (secondChart q) = 0 ∧ |(firstCoord (secondChart q)).im| = 1 ∧
      ((secondChart q).2 = 0 → 1 ≤ |(secondChart q).1.re|) ↔
        ‖q.2‖ = 1 ∧ 1 ≤ |q.1| ∧ q.2.2 + 4 * |q.2.1| = 0 := by
    have h5 : (secondChart q).2 = 0 ↔ q.2.2 = -1 := by
      show 1 + q.2.2 = 0 ↔ _
      constructor <;> intro h <;> linarith
    have h6 : |(secondChart q).1.im| = 4 * |q.2.1| := by
      show |4 * q.2.1| = _
      rw [abs_mul, abs_of_pos four_pos]
    constructor
    · rintro ⟨h7, h8, h9⟩
      suffices h0 : (secondChart q).2 = 0 by
        rw [firstCoord_of_le (by rw [h0]; norm_num), h6] at h8
        have := (end_iff (by norm_num)).2 ⟨h5.1 h0, h8⟩
        exact ⟨this.1, h9 h0, this.2⟩
      have h10 := (norm_snd_le q.2).trans h3
      rcases firstDepth_eq_zero h7 with h | h | h
      · exact h
      · change 1 + q.2.2 = 3 at h
        linarith [le_abs_self q.2.2, Real.norm_eq_abs q.2.2]
      · exfalso
        by_cases h11 : (secondChart q).2 ≤ 3 / 4 ∨ 5 / 4 ≤ (secondChart q).2
        · rw [h11.elim firstCoord_of_le firstCoord_of_ge] at h
          exact h1.ne h
        · push Not at h11
          have h12 := (Complex.abs_im_le_norm (secondChart q).1).trans
            ((norm_firstCoord (secondChart q)).ge.trans (Complex.norm_le_abs_re_add_abs_im _))
          rw [h, h8, h6] at h12
          change 3 / 4 < 1 + q.2.2 ∧ 1 + q.2.2 < 5 / 4 at h11
          have h13 : ‖q.2‖ < 7 / 8 := max_lt (by rw [Real.norm_eq_abs]; linarith)
            (abs_lt.2 ⟨by linarith, by linarith⟩)
          linarith
    · rintro ⟨h7, h8, h9⟩
      obtain ⟨h10, h11⟩ := (end_iff (by norm_num)).1 ⟨h7, h9⟩
      have h12 := h5.2 h10
      rw [firstDepth, firstCoord_of_le (by rw [h12]; norm_num), h6, h12, zero_mul,
        min_eq_left (show (0 : ℝ) ≤ 3 / 4 by norm_num)]
      exact ⟨min_eq_left (sub_nonneg.2 h1.le), h11, fun _ => h8⟩
  have hB := second_above (q := q)
  show (firstDepth _ = 0 ∧ _ ∧ _ ∨ secondDepth _ = 0 ∧ |q.1| = 1 ∧ _) ↔ _
  rw [hA, and_left_comm (a := secondDepth _ = 0), hB]
  tauto

/-- The knot near the first strip. -/
private theorem boundsStrip_first : BoundsStrip (fun q => stereoInv (place.symm (firstChart q))) 2
    (stereoInv '' (place.symm '' knot)) := by
  intro q h1 h2 h3
  dsimp only
  rw [stereoInv_injective.mem_set_image, place.symm.injective.mem_set_image]
  have hw : firstCoord (firstChart q) = ⟨2 * q.2.1, q.1⟩ := firstCoord_turn_mul _ _
  have hB : secondDepth (firstChart q) = 0 ∧ |(firstChart q).1.re| = 1 ∧
      ((firstChart q).2 = 0 → 1 ≤ |(firstChart q).1.im|) ↔
        ‖q.2‖ = 1 ∧ 1 ≤ |q.1| ∧ q.2.2 + 2 * |q.2.1| = 0 := by
    have h5 : (firstChart q).2 = 0 ↔ q.2.2 = -1 := by
      show 3 / 2 + 3 / 2 * q.2.2 = 0 ↔ _
      constructor <;> intro h <;> linarith
    have h6 : |2 * q.2.1| = 2 * |q.2.1| := by rw [abs_mul, abs_two]
    have h0 : (firstChart q).2 = 0 → (firstChart q).1 = ⟨2 * q.2.1, q.1⟩ := fun h => by
      rw [← hw, firstCoord_of_le (by rw [h]; norm_num)]
    constructor
    · rintro ⟨h7, h8, h9⟩
      suffices h : (firstChart q).2 = 0 by
        have h10 := h9 h
        rw [h0 h] at h8 h10
        have := (end_iff one_lt_two).2 ⟨h5.1 h, h6.symm.trans h8⟩
        exact ⟨this.1, h10, this.2⟩
      rcases secondDepth_eq_zero h7 with h | h | h
      · exact h
      · exfalso
        rw [← firstCoord_of_ge (by rw [h]; norm_num), hw] at h8
        change |2 * q.2.1| = 1 at h8
        change 3 / 2 + 3 / 2 * q.2.2 = 2 at h
        have h13 : ‖q.2‖ < 7 / 8 := max_lt (by rw [Real.norm_eq_abs]; linarith)
          (abs_lt.2 ⟨by linarith, by linarith⟩)
        linarith
      · exfalso
        have h10 := (norm_fst_le q.2).trans h3
        rw [Real.norm_eq_abs] at h10
        have h11 := (Complex.abs_im_le_norm (firstChart q).1).trans (norm_firstCoord _).ge
        rw [h, hw] at h11
        have h12 : ‖(⟨2 * q.2.1, q.1⟩ : ℂ)‖ ^ 2 = 2 * q.2.1 * (2 * q.2.1) + q.1 * q.1 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
        have h13 := sq_le_sq' (by linarith [abs_nonneg q.2.1]) h10
        have h14 := sq_lt_sq' (by linarith [abs_nonneg q.1]) h1
        rw [sq_abs] at h13 h14
        nlinarith
    · rintro ⟨h7, h8, h9⟩
      obtain ⟨h10, h11⟩ := (end_iff one_lt_two).1 ⟨h7, h9⟩
      have h12 := h5.2 h10
      rw [secondDepth, h0 h12, h12, zero_mul]
      exact ⟨min_eq_left (by linarith), h6.trans h11, fun _ => h8⟩
  have hA := first_above (q := q)
  show (firstDepth _ = 0 ∧ |(firstCoord (firstChart q)).im| = 1 ∧ _ ∨ _) ↔ _
  rw [and_left_comm (a := firstDepth _ = 0), hA, hw]
  refine (or_congr_right hB).trans ?_
  tauto

end Bands

/-- **The sheet compressed along the first disc** is a strip surface with the middle of the top of
the second band as strip. -/
theorem exists_stripSurface_firstSurgery :
    ∃ L T, IsStripSurgery (Subtype.val '' (stereoInv '' (place.symm '' knot)))
        (Subtype.val '' (stereoInv '' (place.symm '' secondShort))) L ∧
      IsSplitCap T ∧ T ∩ sphere 0 1 = L ∧
      TopologicallyIsotopicRelBoundary (ballPoint '' firstSurgery)
        (stripSurface (Subtype.val '' (stereoInv '' (place.symm '' knot)))
          (Subtype.val '' (stereoInv '' (place.symm '' secondShort))) T) := by
  refine exists_stripSurface (e := secondChart) (e' := firstChart) (μ := 4) (ν := 8) (by norm_num)
    (by norm_num) boundsStrip_second (fun q => ?_) (fun q => ?_) continuous_firstDepth
    (fun q => (firstDepth_firstChart q).1) (fun q => (firstDepth_firstChart q).2) fun p =>
      first_rim.trans (or_congr_right ?_)
  · have := second_above (q := q)
    show (secondDepth _ = 0 ∧ |q.1| ≤ 1) ∧ _ ↔ _
    tauto
  · rw [and_left_comm, top_iff (by norm_num)]
    show 1 + q.2.2 = 2 ∧ |q.1| ≤ 1 ∧ |4 * q.2.1| ≤ 1 / 2 ↔ _
    rw [abs_mul, abs_of_pos (four_pos : (0 : ℝ) < 4)]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rw [and_left_comm (a := ‖(secondChart.symm p).2‖ = 1), end_iff (by norm_num)]
    show _ ↔ |p.1.re| ≤ 1 ∧ p.2 - 1 = -1 ∧ 4 * |p.1.im / 4| = 1
    rw [abs_div, abs_of_pos (four_pos : (0 : ℝ) < 4), mul_div_cancel₀ _ four_pos.ne']
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- **The sheet compressed along the second disc** is a strip surface with the middle of the top of
the first band as strip. -/
theorem exists_stripSurface_secondSurgery :
    ∃ L T, IsStripSurgery (Subtype.val '' (stereoInv '' (place.symm '' knot)))
        (Subtype.val '' (stereoInv '' (place.symm '' firstShort))) L ∧
      IsSplitCap T ∧ T ∩ sphere 0 1 = L ∧
      TopologicallyIsotopicRelBoundary (ballPoint '' secondSurgery)
        (stripSurface (Subtype.val '' (stereoInv '' (place.symm '' knot)))
          (Subtype.val '' (stereoInv '' (place.symm '' firstShort))) T) := by
  refine exists_stripSurface (e := firstChart) (e' := secondChart) (μ := 2) (ν := 4) (by norm_num)
    (by norm_num) boundsStrip_first (fun q => ?_) (fun q => ?_) continuous_secondDepth
    (fun q => (secondDepth_secondChart q).1) (fun q => (secondDepth_secondChart q).2) fun p =>
      second_rim.trans (or_congr_right ?_)
  · have := first_above (q := q)
    show (firstDepth _ = 0 ∧ |(firstCoord (firstChart q)).im| ≤ 1) ∧ _ ↔ _
    rw [show firstCoord (firstChart q) = ⟨2 * q.2.1, q.1⟩ from firstCoord_turn_mul _ _]
    tauto
  · have h0 : (firstChart q).2 = 3 → (firstChart q).1 = ⟨2 * q.2.1, q.1⟩ := fun h =>
      (firstCoord_of_ge (by rw [h]; norm_num)).symm.trans (firstCoord_turn_mul _ _)
    have h1 : (firstChart q).2 = 3 ↔ q.2.2 = 1 := by
      show 3 / 2 + 3 / 2 * q.2.2 = 3 ↔ _
      constructor <;> intro h <;> linarith
    rw [and_left_comm, top_iff (by norm_num), and_left_comm (a := |q.1| ≤ 1), ← h1]
    refine and_congr_right fun h => ?_
    rw [h0 h]
    show |q.1| ≤ 1 ∧ |2 * q.2.1| ≤ 1 / 2 ↔ _
    rw [abs_mul, abs_two]
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, ?_⟩ <;> linarith
  · rw [and_left_comm (a := ‖(firstChart.symm p).2‖ = 1), end_iff one_lt_two]
    show _ ↔ |(firstCoord p).im| ≤ 1 ∧ (p.2 - 3 / 2) / (3 / 2) = -1 ∧
      2 * |(firstCoord p).re / 2| = 1
    rw [abs_div, abs_two, mul_div_cancel₀ _ two_ne_zero]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

end FurtherProofs.HaydenSundberg.Plumbing

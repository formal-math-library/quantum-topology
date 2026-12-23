/-
The sum along the slits is mapped to the ring with the turned strands.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PartDescent
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingIsomorphism
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingPhase

/-!
# The turned strands

Two strands are cut along discs across them, and two copies are glued so that the strands are
exchanged when one goes through a disc.  If the strands are then turned about each other by half a
turn they become the strands of another hole.  So the sum along the slits is, up to a neighbourhood
of the edges of the discs, the covering of the ring off the other hole.

## Main definitions

* `FurtherProofs.PropertyP.innerPhase`, `FurtherProofs.PropertyP.outerPhase`: the rotation of
  the strands, on the two copies.

## Main results

* `FurtherProofs.PropertyP.RingHole.IsHalfBraid.exists_slitMap`: the map to the covering.
* `FurtherProofs.PropertyP.RingHole.IsHalfBraid.exists_slitTurn`: the change of the frame.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Module Filter TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-- The change of a frame with the same unit function on both sides and a homotopy. -/
theorem SpinTurn.exists_both_comp {G : Type} [Group G] {q : G → ℍ[ℝ]} {X Y : Piece G q} {f : X → Y}
    (hf : Piece.IsPart f) {S : SpinTurn Y} (hSl : ∀ y, S.left y = 1) (hSr : ∀ y, S.right y = 1)
    {u : X → ℍ[ℝ]} (hu : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ u) (hu1 : ∀ x, ‖u x‖ = 1)
    (huG : ∀ (g : G) x, u (g • x) = u x) (hfu : ∀ i x, mfderiv (𝓡 4) (𝓡 4) f x (X.frame i x) =
      ∑ j, (pairTurn (u x) (u x) * S.path (1, f x)) i j • Y.frame j (f x)) :
    ∃ T : SpinTurn X, T.IsTurn f ∧ (∀ x, T.left x = u x) ∧
      ∀ x, u x = 1 → (∀ t, S.path (t, f x) = 1) → T.IsReflAt x := by
  refine ⟨S.comp hf.contMDiff hf.map_smul (SpinTurn.both hu hu1 huG), fun i x => ?_, fun x => ?_,
    fun x hx hS => IsReflAt.comp ⟨hSl _, hSr _, hS⟩ ⟨hx, hx, fun _ => rfl⟩ _ _⟩
  · rw [hfu, matrix_comp]
    have h1 : (SpinTurn.both hu hu1 huG).matrix x = pairTurn (u x) (u x) := one_mul _
    have h2 : S.matrix (f x) = S.path (1, f x) := by
      rw [SpinTurn.matrix, hSl, hSr, pairTurn_one, mul_one]
    rw [h1, h2]
  · exact (congrArg (u x * ·) (hSl (f x))).trans (mul_one _)

/-- The angle by which the strands are turned, on the side of the slits where it begins with zero
and ends with half a turn. -/
def slitAngle (φ : ℝ → ℝ) (ε y : ℝ) : ℝ := φ y + (1 - ε) * (Real.pi / 2)

/-- A square root of the inverse rotation of the strands. -/
def innerPhase (φ : ℝ → ℝ) (ε : ℝ) (q : ℂ × ℂ) : ℂ :=
  Complex.exp ((-(slitAngle φ ε (ringLog q) / 2) : ℝ) * Complex.I)

/-- The same off the slits.  Off a box nothing is turned. -/
def outerPhase (φ : ℝ → ℝ) (ε c₀ R₀ : ℝ) (q : ℂ × ℂ) : ℂ :=
  if |ringLog q| ≤ c₀ ∧ ‖q.2‖ ≤ R₀ then
    if ε * ringLog q < 0 then innerPhase φ ε q else Complex.I * innerPhase φ ε q
  else 1

/-- The speed of the rotation. -/
def slitSpeed (φ : ℝ → ℝ) (R₀ r : ℝ) (q : ℂ × ℂ) : ℝ :=
  deriv φ (ringLog q) * Real.smoothTransition ((R₀ ^ 2 - ‖q.2‖ ^ 2) / (2 * r))

namespace RingHole

variable (F : RingHole)

/-- The part of the ring where the strands are turned without slits. -/
def innerPart (R₀ r : ℝ) : Set (ℂ × ℂ) :=
  {q | q ∈ F.part ∧ |ringLog q| < 2 * r ∧ ‖q.2‖ < R₀ ∧ ‖F q‖ < r / 2}

/-- The part of the ring off the slits and a neighbourhood of their edges. -/
def outerPart (c₀ R₀ r : ℝ) : Set (ℂ × ℂ) :=
  {q | q ∈ F.part ∧ (|ringLog q| ≤ c₀ → ‖q.2‖ ≤ R₀ → ringLog q ≠ 0 ∧ ‖F q‖ < r / 2)}

variable {F} {m : ℕ} {F₀ : RingHole} {a : ℝ → ℂ} {φ : ℝ → ℝ} {ε c₀ c R₀ R r : ℝ}

theorem continuousOn_norm : ContinuousOn (fun q => ‖F q‖) F.part :=
  (F.contDiffOn.continuousOn.mono fun _ hq => hq.1).norm

theorem continuousOn_ringLog : ContinuousOn ringLog F.part :=
  contDiffOn_log_norm.continuousOn.mono fun _ hq => hq.1.1

theorem isOpen_innerPart (R₀ r : ℝ) : IsOpen (F.innerPart R₀ r) := by
  have h1 := continuousOn_ringLog.abs.isOpen_inter_preimage F.part.2 (isOpen_Iio (a := 2 * r))
  have h2 := continuousOn_norm.isOpen_inter_preimage F.part.2 (isOpen_Iio (a := r / 2))
  convert (h1.inter h2).inter (isOpen_lt continuous_snd.norm (continuous_const (y := R₀))) using 1
  ext q
  exact ⟨fun h => ⟨⟨⟨h.1, h.2.1⟩, h.1, h.2.2.2⟩, h.2.2.1⟩,
    fun h => ⟨h.1.1.1, h.1.1.2, h.2, h.1.2.2⟩⟩

theorem isOpen_outerPart (c₀ R₀ r : ℝ) : IsOpen (F.outerPart c₀ R₀ r) := by
  have h1 := continuousOn_ringLog.abs.isOpen_inter_preimage F.part.2 (isOpen_Ioi (a := c₀))
  have h2 := F.part.2.inter (isOpen_lt (continuous_const (y := R₀)) continuous_snd.norm)
  have h3 := continuousOn_norm.isOpen_inter_preimage F.part.2 (isOpen_Iio (a := r / 2))
  have h4 := continuousOn_ringLog.isOpen_inter_preimage F.part.2 (isOpen_ne (x := (0 : ℝ)))
  convert (h1.union h2).union (h3.inter h4) using 1
  ext q
  simp only [outerPart, Set.mem_ofPred_eq, mem_union, mem_inter_iff, SetLike.mem_coe, mem_preimage,
    mem_Ioi, mem_Iio]
  by_cases hq : q ∈ F.part
  · by_cases hq1 : |ringLog q| ≤ c₀ <;> by_cases hq2 : ‖q.2‖ ≤ R₀ <;>
      simp [hq, hq1, hq2, not_le.1, and_comm]
  · simp [hq]

section Phase

variable (h : F.IsHalfBraid F₀ a φ ε c₀ c R₀ R) (hr : IsSlitRadius a c₀ R₀ r)
include h

omit F F₀ a c R R₀ m r h in
theorem contDiff_slitAngle (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (slitAngle φ ε) :=
  hφ.add contDiff_const

theorem IsHalfBraid.deriv_eq_zero {y : ℝ} (hy : c₀ < |y|) : deriv φ y = 0 := by
  have h1 : ∃ b, φ =ᶠ[𝓝 y] fun _ => b := by
    rcases lt_abs.1 hy with hy | hy
    · exact ⟨ε * Real.pi, (eventually_gt_nhds hy).mono fun x hx => h.angle_right hx.le⟩
    · exact ⟨0, (eventually_lt_nhds (by linarith : y < -c₀)).mono fun x hx => h.angle_left hx.le⟩
  obtain ⟨b, hb⟩ := h1
  rw [hb.deriv_eq, deriv_const]

/-- Off the box nothing is turned. -/
theorem IsHalfBraid.slitAngle_eq {y : ℝ} (hy : c₀ ≤ |y|) :
    slitAngle φ ε y = if ε * y < 0 then 0 else Real.pi := by
  have hc := h.length_pos
  rcases h.sign_eq with rfl | rfl <;> rcases le_abs.1 hy with hy | hy
  · rw [slitAngle, h.angle_right hy, if_neg (by linarith)]
    ring
  · rw [slitAngle, h.angle_left (by linarith), if_pos (by linarith)]
    ring
  · rw [slitAngle, h.angle_right hy, if_pos (by linarith)]
    ring
  · rw [slitAngle, h.angle_left (by linarith), if_neg (by linarith)]
    ring

omit h in
theorem innerPhase_congr {p q : ℂ × ℂ} (hpq : p.1 = q.1) : innerPhase φ ε p = innerPhase φ ε q := by
  simp only [innerPhase, ringLog, hpq]

omit h in
theorem outerPhase_congr {p q : ℂ × ℂ} (hpq : p.1 = q.1) (h : ‖p.2‖ = ‖q.2‖) :
    outerPhase φ ε c₀ R₀ p = outerPhase φ ε c₀ R₀ q := by
  have h1 : ringLog p = ringLog q := by rw [ringLog, hpq, ringLog]
  rw [outerPhase, outerPhase, h1, h, innerPhase_congr hpq]

/-- Off the box nothing is turned. -/
theorem IsHalfBraid.outerPhase_eq {q : ℂ × ℂ} (hq : ‖q.2‖ ≤ R₀) : outerPhase φ ε c₀ R₀ q =
    if ε * ringLog q < 0 then innerPhase φ ε q else Complex.I * innerPhase φ ε q := by
  rw [outerPhase]
  split_ifs with h1 h2 h2
  · rfl
  · rfl
  · have h3 := h.slitAngle_eq (y := ringLog q) (by
      by_contra! h3
      exact h1 ⟨h3.le, hq⟩)
    rw [innerPhase, h3, if_pos h2]
    simp
  · have h3 := h.slitAngle_eq (y := ringLog q) (by
      by_contra! h3
      exact h1 ⟨h3.le, hq⟩)
    rw [innerPhase, h3, if_neg h2]
    have h4 : Complex.exp (-(Real.pi / 2 * Complex.I)) = -Complex.I := by
      rw [Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    push_cast
    rw [neg_mul, h4]
    simp

include hr

/-- In the part with slits. -/
theorem IsHalfBraid.slitSpeed_eq {q : ℂ × ℂ} (hq : q ∈ F.part) (hy : |ringLog q| ≤ c₀)
    (hR : ‖q.2‖ < R) (hF : ‖F q‖ < r / 2) : slitSpeed φ R₀ r q = deriv φ (ringLog q) := by
  have h1 := h.new_eq hq.1.1 (hy.trans_lt h.length_lt) hR
  have h2 : ‖q.2 ^ 2‖ ≤ ‖F q‖ + ‖a (ringLog q)‖ := by
    rw [h1]
    exact norm_le_add_norm_add _ _
  rw [norm_pow] at h2
  have h3 := hr.norm_lt hy
  have h4 := hr.pos
  rw [slitSpeed, Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).2 (by linarith)),
    mul_one]

/-- Off the box nothing is turned. -/
theorem IsHalfBraid.slitSpeed_eq_zero {q : ℂ × ℂ} (hq : c₀ < |ringLog q| ∨ R₀ < ‖q.2‖) :
    slitSpeed φ R₀ r q = 0 := by
  rcases hq with h1 | h1
  · exact mul_eq_zero_of_left (h.deriv_eq_zero h1) _
  · refine mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg ?_ ?_))
    · nlinarith [h.radius_pos]
    · linarith [hr.pos]

omit hr in
/-- The box lies in the inner part of the ring. -/
theorem IsHalfBraid.lt_of_ringHeight {q : ℂ × ℂ} (hq : 4 < ringHeight q) :
    c₀ < |ringLog q| ∨ R₀ < ‖q.2‖ := by
  by_contra! h1
  have h2 : 4 < ringLog q ^ 2 + ‖q.2‖ ^ 2 := hq
  have h3 := h.sq_add_sq_le
  have h4 := h.length_lt
  have h5 := h.radius_lt
  nlinarith [abs_nonneg (ringLog q), sq_abs (ringLog q), norm_nonneg q.2]

theorem IsHalfBraid.isPhase_inner :
    IsPhase (innerPhase φ ε) (slitSpeed φ R₀ r) (F.innerPart R₀ r) where
  isOpen := isOpen_innerPart R₀ r
  congr hpq _ := innerPhase_congr hpq
  exists_eq {q} hq := by
    refine ⟨1, slitAngle φ ε, norm_one, contDiff_slitAngle h.contDiff_angle, ?_,
      .of_forall fun p => (one_mul _).symm⟩
    rw [h.slitSpeed_eq hr hq.1 ?_ (hq.2.2.1.trans h.radius_lt) hq.2.2.2]
    · exact deriv_add_const _
    · have h1 := hr.lt
      exact (hq.2.1.trans h1).le

theorem IsHalfBraid.isPhase_outer :
    IsPhase (outerPhase φ ε c₀ R₀) (slitSpeed φ R₀ r) (F.outerPart c₀ R₀ r) where
  isOpen := isOpen_outerPart c₀ R₀ r
  congr := outerPhase_congr
  exists_eq {q} hq := by
    have hc : ContinuousAt ringLog q :=
      continuousOn_ringLog.continuousAt (F.part.2.mem_nhds hq.1)
    by_cases hbox : |ringLog q| ≤ c₀ ∧ ‖q.2‖ ≤ R₀
    · obtain ⟨h0, hF⟩ := hq.2 hbox.1 hbox.2
      have hr0 := hr.pos
      have hq2 := h.norm_snd_lt hr hq.1.1.1 hbox.1 (hbox.2.trans_lt h.radius_lt) (by linarith)
      have hε : ε ≠ 0 := by
        rcases h.sign_eq with rfl | rfl <;> norm_num
      have h1 : ∀ᶠ p in 𝓝 q, (ε * ringLog p < 0 ↔ ε * ringLog q < 0) := by
        have h2 : ContinuousAt (fun p => ε * ringLog p) q := hc.const_mul ε
        rcases (mul_ne_zero hε h0).lt_or_gt with h3 | h3
        · exact (h2.eventually_lt continuousAt_const h3).mono fun p hp => iff_of_true hp h3
        · exact (continuousAt_const.eventually_lt h2 h3).mono fun p hp =>
            iff_of_false hp.not_gt h3.not_gt
      refine ⟨if ε * ringLog q < 0 then 1 else Complex.I, slitAngle φ ε, ?_,
        contDiff_slitAngle h.contDiff_angle, ?_, ?_⟩
      · split_ifs <;> simp
      · rw [h.slitSpeed_eq hr hq.1 hbox.1 (hq2.trans h.radius_lt) hF]
        exact deriv_add_const _
      · filter_upwards [h1, continuous_snd.norm.continuousAt.eventually_lt continuousAt_const hq2]
          with p hp hp2
        rw [h.outerPhase_eq hp2.le]
        by_cases h3 : ε * ringLog q < 0
        · rw [if_pos h3, if_pos (hp.2 h3), one_mul, innerPhase]
        · rw [if_neg h3, if_neg (hp.not.2 h3), innerPhase]
    · have h1 : c₀ < |ringLog q| ∨ R₀ < ‖q.2‖ := by
        by_contra! h1
        exact hbox h1
      refine ⟨1, 0, norm_one, contDiff_const, ?_, ?_⟩
      · rw [deriv_zero, h.slitSpeed_eq_zero hr h1]
        rfl
      · have h2 : ∀ᶠ p in 𝓝 q, c₀ < |ringLog p| ∨ R₀ < ‖p.2‖ := h1.elim
          (fun h1 => (continuousAt_const.eventually_lt hc.abs h1).mono fun p hp => .inl hp)
          fun h1 => (continuousAt_const.eventually_lt continuous_snd.norm.continuousAt h1).mono
            fun p hp => .inr hp
        filter_upwards [h2] with p hp
        rw [outerPhase, if_neg fun h3 => hp.elim h3.1.not_gt h3.2.not_gt]
        simp

omit hr in
theorem IsHalfBraid.innerPhase_pow (q : ℂ × ℂ) :
    (innerPhase φ ε q ^ 2)⁻¹ ^ 2 = Complex.exp (φ (ringLog q) * Complex.I) ^ 2 := by
  have h1 : Complex.exp ((1 - ε : ℝ) * Real.pi * Complex.I) = 1 := by
    rcases h.sign_eq with rfl | rfl
    · simp
    · rw [← Complex.exp_two_pi_mul_I]
      congr 2
      push_cast
      ring
  rw [innerPhase, ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul, ← mul_one (Complex.exp (_ * (φ (ringLog q) * Complex.I))), ← h1,
    ← Complex.exp_add, slitAngle]
  congr 1
  push_cast
  ring

omit hr in
/-- The old hole at the image of a point in the box. -/
theorem IsHalfBraid.old_phaseTurn {b : ℂ × ℂ → ℂ} {q : ℂ × ℂ} (hq : q.1 ≠ 0) (hy : |ringLog q| < c)
    (hR : ‖q.2‖ < R) (hb : ‖b q‖ = 1)
    (hbq : (b q ^ 2)⁻¹ ^ 2 = Complex.exp (φ (ringLog q) * Complex.I) ^ 2) :
    F₀ (phaseTurn b q) = (b q ^ 2)⁻¹ ^ 2 * F q := by
  have h1 : ‖(phaseTurn b q).2‖ < R := by simpa [phaseTurn, hb] using hR
  rw [h.old_eq (q := phaseTurn b q) hq hy h1, h.new_eq hq hy hR, mul_add, ← mul_pow, hbq]
  rfl

/-- The strands are turned, where nothing is cut. -/
theorem IsHalfBraid.exists_inner (m : ℕ) [Nonempty (F₀.piece m)] :
    ∃ f : F.piece m → F₀.piece m, Piece.IsPartOn f (F.base m ⁻¹' F.innerPart R₀ r) ∧
      (∀ x, F.base m x ∈ F.innerPart R₀ r →
        F₀.base m (f x) = phaseTurn (innerPhase φ ε) (F.base m x) ∧
        F₀.root m 0 (f x) = (innerPhase φ ε (F.base m x) ^ 2)⁻¹ * F.root m 0 x ∧
        F₀.root m 1 (f x) = F.root m 1 x) ∧
      ∀ i x, F.base m x ∈ F.innerPart R₀ r →
        mfderiv (𝓡 4) (𝓡 4) f x ((F.piece m).frame i x) =
        ∑ j, (pairTurn (unitQuaternion unitI (innerPhase φ ε (F.base m x))) (unitQuaternion unitI
          (innerPhase φ ε (F.base m x))) * ringShear (slitSpeed φ R₀ r (F.base m x))
            (F₀.base m (f x))) i j • (F₀.piece m).frame j (f x) := by
  have hb := h.isPhase_inner hr
  have hne {q : ℂ × ℂ} (hq : q ∈ F.innerPart R₀ r) : innerPhase φ ε q ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.1 ((hb.norm_eq hq).trans_ne one_ne_zero))
  refine hb.exists_isPartOn m (κ := fun q => (innerPhase φ ε q ^ 2)⁻¹) (fun q hq =>
    (((hb.contDiffAt hq.1 hq.2.1.1).continuousAt.pow 2).inv₀ (hne hq.1)).continuousWithinAt)
    fun q hq => ⟨inv_ne_zero (hne hq.1), ?_⟩
  exact h.old_phaseTurn hq.2.1.1 ((hq.1.2.1.trans hr.lt).trans h.length_lt)
    (hq.1.2.2.1.trans h.radius_lt) (hb.norm_eq hq.1) (h.innerPhase_pow q)

/-- The strands are turned off the slits, and nothing is changed off the box. -/
theorem IsHalfBraid.exists_outer (m : ℕ) [Nonempty (F₀.piece m)] :
    ∃ f : F.piece m → F₀.piece m, Piece.IsPartOn f (F.base m ⁻¹' F.outerPart c₀ R₀ r) ∧
      (∀ x, F.base m x ∈ F.outerPart c₀ R₀ r →
        F₀.base m (f x) = phaseTurn (outerPhase φ ε c₀ R₀) (F.base m x) ∧
        (|ringLog (F.base m x)| ≤ c₀ → ‖(F.base m x).2‖ ≤ R₀ →
          F₀.root m 0 (f x) = (outerPhase φ ε c₀ R₀ (F.base m x) ^ 2)⁻¹ * F.root m 0 x) ∧
        F₀.root m 1 (f x) = F.root m 1 x) ∧
      ∀ i x, F.base m x ∈ F.outerPart c₀ R₀ r →
        mfderiv (𝓡 4) (𝓡 4) f x ((F.piece m).frame i x) =
        ∑ j, (pairTurn (unitQuaternion unitI (outerPhase φ ε c₀ R₀ (F.base m x)))
          (unitQuaternion unitI (outerPhase φ ε c₀ R₀ (F.base m x))) *
            ringShear (slitSpeed φ R₀ r (F.base m x)) (F₀.base m (f x))) i j •
              (F₀.piece m).frame j (f x) := by
  obtain ⟨k, hk, hk0, hk1⟩ := h.exists_root
  have hb := h.isPhase_outer hr
  have hne {q : ℂ × ℂ} (hq : q ∈ F.outerPart c₀ R₀ r) : outerPhase φ ε c₀ R₀ q ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.1 ((hb.norm_eq hq).trans_ne one_ne_zero))
  let κ (q : ℂ × ℂ) : ℂ :=
    if |ringLog q| ≤ c₀ ∧ ‖q.2‖ ≤ R₀ then (outerPhase φ ε c₀ R₀ q ^ 2)⁻¹ else k q
  suffices h3 : ContinuousOn κ (F.outerPart c₀ R₀ r ∩ F.part) ∧ ∀ q ∈ F.outerPart c₀ R₀ r ∩ F.part,
      κ q ≠ 0 ∧ F₀ (phaseTurn (outerPhase φ ε c₀ R₀) q) = κ q ^ 2 * F q by
    obtain ⟨f, hf, hf1, hf2⟩ := hb.exists_isPartOn m h3.1 h3.2
    exact ⟨f, hf, fun x hx => ⟨(hf1 x hx).1, fun h1 h2 => (hf1 x hx).2.1.trans (congrArg
      (· * F.root m 0 x) (if_pos ⟨h1, h2⟩)), (hf1 x hx).2.2⟩, hf2⟩
  refine ⟨fun q hq => ContinuousAt.continuousWithinAt ?_, fun q hq => ?_⟩
  · have hc : ContinuousAt ringLog q :=
      continuousOn_ringLog.continuousAt (F.part.2.mem_nhds hq.2)
    by_cases hbox : |ringLog q| ≤ c₀ ∧ ‖q.2‖ ≤ R₀
    · have hr0 := hr.pos
      have hq2 := h.norm_snd_lt hr hq.2.1.1 hbox.1 (hbox.2.trans_lt h.radius_lt)
        (by linarith [(hq.1.2 hbox.1 hbox.2).2])
      refine (((hb.contDiffAt hq.1 hq.2.1.1).continuousAt.pow 2).inv₀ (hne hq.1)).congr ?_
      filter_upwards [hc.abs.eventually_lt continuousAt_const (hbox.1.trans_lt h.length_lt),
        continuous_snd.norm.continuousAt.eventually_lt continuousAt_const hq2,
        F.part.2.mem_nhds hq.2] with p hp hp2 hp3
      by_cases h1 : |ringLog p| ≤ c₀ ∧ ‖p.2‖ ≤ R₀
      · exact (if_pos h1).symm
      · have h2 : c₀ < |ringLog p| := not_le.1 fun h2 => h1 ⟨h2, hp2.le⟩
        refine Eq.trans ?_ (if_neg h1).symm
        show (outerPhase φ ε c₀ R₀ p ^ 2)⁻¹ = k p
        rw [outerPhase, if_neg h1, hk1 p hp3.1.1 h2 hp (hp2.trans h.radius_lt)]
        simp
    · have h1 : ∀ᶠ p in 𝓝 q, ¬(|ringLog p| ≤ c₀ ∧ ‖p.2‖ ≤ R₀) := by
        rcases not_and_or.1 hbox with h1 | h1
        · exact (continuousAt_const.eventually_lt hc.abs (not_le.1 h1)).mono fun p hp h2 =>
            hp.not_ge h2.1
        · exact (continuousAt_const.eventually_lt continuous_snd.norm.continuousAt
            (not_le.1 h1)).mono fun p hp h2 => hp.not_ge h2.2
      exact (hk.continuousAt (inter_mem ((isOpen_ring 3).mem_nhds hq.2.1) h1)).congr
        (h1.mono fun p hp => (if_neg hp).symm)
  · by_cases hbox : |ringLog q| ≤ c₀ ∧ ‖q.2‖ ≤ R₀
    · have h1 : κ q = (outerPhase φ ε c₀ R₀ q ^ 2)⁻¹ := if_pos hbox
      rw [h1]
      refine ⟨inv_ne_zero (hne hq.1), h.old_phaseTurn hq.2.1.1 (hbox.1.trans_lt h.length_lt)
        (hbox.2.trans_lt h.radius_lt) (hb.norm_eq hq.1) ?_⟩
      rw [h.outerPhase_eq hbox.2, ← h.innerPhase_pow]
      split_ifs
      · rfl
      · simp [mul_pow]
    · have h1 : κ q = k q := if_neg hbox
      have h2 : phaseTurn (outerPhase φ ε c₀ R₀) q = q := by
        simp [phaseTurn, outerPhase, if_neg hbox]
      rw [h1, h2]
      exact hk0 q hq.2.1 hbox

omit h hr in
theorem slitSpeed_phaseTurn {b : ℂ × ℂ → ℂ} {q : ℂ × ℂ} (hb : ‖b q‖ = 1) :
    slitSpeed φ R₀ r (phaseTurn b q) = slitSpeed φ R₀ r q := by
  have h1 : ‖(phaseTurn b q).2‖ = ‖q.2‖ := by simp [phaseTurn, hb]
  rw [slitSpeed, slitSpeed, h1]
  rfl

omit hr in
/-- The strands are exchanged by half a turn. -/
theorem IsHalfBraid.new_neg {q : ℂ × ℂ} (hq : q.1 ≠ 0) (hy : |ringLog q| < c) (hR : ‖q.2‖ < R) :
    F (q.1, -q.2) = F q := by
  rw [h.new_eq (q := (q.1, -q.2)) hq hy ((norm_neg _).trans_lt hR), h.new_eq hq hy hR, neg_sq]
  rfl

variable {T : F.piece m → F.piece m} {χ : F.piece m → ℝ} {W : Piece (Fin 2 → ℤˣ) pairTwist}
  {l k : F.piece m → W}

/-- **The sum along the slits** is mapped to the covering off the other hole.  The frame turns with
a function `u` on both sides, and there is a shear. -/
theorem IsHalfBraid.exists_slitMap [Nonempty (F.piece m)] [Nonempty (F₀.piece m)]
    (hT : F.IsTurnOn m T (F.slitPart m r R₀)) (hχ : ∀ x ∈ F.slitPart m r R₀, χ x = 1)
    (hW : Piece.IsSlitSum unitI T (F.slit m r ε R₀ R) χ (F.slitPart m r R₀) l k) :
    ∃ (μ : W → F₀.piece m) (u : W → ℂ) (O : Set W),
      O = l '' (F.base m ⁻¹' F.outerPart c₀ R₀ r) ∪ k '' (F.base m ⁻¹' F.innerPart R₀ r) ∧
      Piece.IsPartOn μ O ∧
      (∀ x, F.base m x ∈ F.outerPart c₀ R₀ r →
        F₀.base m (μ (l x)) = phaseTurn (outerPhase φ ε c₀ R₀) (F.base m x) ∧
        u (l x) = (slitTurn (χ x) (F.slit m r ε R₀ R x))⁻¹ *
          outerPhase φ ε c₀ R₀ (F.base m x)) ∧
      (∀ x, F.base m x ∈ F.innerPart R₀ r →
        F₀.base m (μ (k x)) = phaseTurn (innerPhase φ ε) (F.base m x)) ∧
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ u O ∧ (∀ z ∈ O, ‖u z‖ = 1 ∧ ∀ g : Fin 2 → ℤˣ, u (g • z) = u z) ∧
      ∀ i, ∀ z ∈ O, mfderiv (𝓡 4) (𝓡 4) μ z (W.frame i z) =
        ∑ j, (pairTurn (unitQuaternion unitI (u z)) (unitQuaternion unitI (u z)) *
          ringShear (slitSpeed φ R₀ r (F₀.base m (μ z))) (F₀.base m (μ z))) i j •
            (F₀.piece m).frame j (μ z) := by
  obtain ⟨f, hf, hf1, hf2⟩ := h.exists_outer hr m
  obtain ⟨g, hg, hg1, hg2⟩ := h.exists_inner hr m
  have hpo := h.isPhase_outer hr
  have hpi := h.isPhase_inner hr
  have hr0 := hr.pos
  have hr1 := hr.lt
  set V := F.slitPart m r R₀
  set H := F.slit m r ε R₀ R
  set A := F.base m ⁻¹' F.outerPart c₀ R₀ r
  set B := F.base m ⁻¹' F.innerPart R₀ r
  have hA : ∀ x ∈ A, -H x ∈ Complex.slitPlane := fun x hx =>
    (h.neg_slit_mem_iff hr).2 fun h1 =>
      (hx.2 (by simpa [h1.1] using h.length_pos.le) h1.2.1.le).1 h1.1
  have hB : ∀ y ∈ B, y ∈ V ∧ H y ∈ Complex.slitPlane := fun y hy =>
    ⟨⟨hy.2.1, hy.2.2.1, hy.2.2.2.trans (by linarith)⟩, by
      rw [show H y = _ from h.slit_eq hy.2.2.1.le, Complex.mem_slitPlane_iff]
      exact .inl (sub_pos.2 (hy.2.2.2.trans (by linarith)))⟩
  have hε : ε ≠ 0 := by
    rcases h.sign_eq with rfl | rfl <;> norm_num
  have hx0 : ∀ x ∈ A, |ringLog (F.base m x)| < 2 * r → ‖(F.base m x).2‖ < R₀ →
      x ∈ V ∧ x ∈ B ∧ (H x).im = -(ε * ringLog (F.base m x)) ∧ (H x).im ≠ 0 := fun x hx h1 h2 => by
    obtain ⟨h3, h4⟩ := hx.2 (h1.trans hr1).le h2.le
    have h5 : (H x).im = -(ε * ringLog (F.base m x)) := rfl
    exact ⟨⟨h1, h2, h4.trans (by linarith)⟩, ⟨hx.1, h1, h2, h4⟩, h5,
      h5 ▸ neg_ne_zero.2 (mul_ne_zero hε h3)⟩
  have hpos : ∀ x ∈ A, x ∈ V → 0 < (H x).im → f x = g x := fun x hx hxV hxH => by
    obtain ⟨-, h1, h2, -⟩ := hx0 x hx hxV.1 hxV.2.1
    obtain ⟨h3, h4, h5⟩ := hf1 x hx
    obtain ⟨h6, h7, h8⟩ := hg1 x h1
    have h9 : outerPhase φ ε c₀ R₀ (F.base m x) = innerPhase φ ε (F.base m x) := by
      rw [h.outerPhase_eq hxV.2.1.le, if_pos (by linarith)]
    refine IsLabelling.ext (h3.trans (Eq.trans ?_ h6.symm)) (Fin.forall_fin_two.2
      ⟨(h4 (hxV.1.trans hr1).le hxV.2.1.le).trans (Eq.trans ?_ h7.symm), h5.trans h8.symm⟩)
    · rw [phaseTurn, phaseTurn, h9]
    · rw [h9]
  have hneg : ∀ x ∈ A, x ∈ V → (H x).im < 0 → T x ∈ B ∧ f x = g (T x) := fun x hx hxV hxH => by
    obtain ⟨-, h1, h2, -⟩ := hx0 x hx hxV.1 hxV.2.1
    obtain ⟨h3, h4, h5⟩ := hf1 x hx
    obtain ⟨h6, h7, h8⟩ := hT x hxV
    have h9 : T x ∈ B := by
      have h10 : ‖F (F.base m (T x))‖ = ‖F (F.base m x)‖ := by
        rw [h6, h.new_neg h1.1.1.1 ((h1.2.1.trans hr1).trans h.length_lt)
          (h1.2.2.1.trans h.radius_lt)]
      refine ⟨base_mem (T x), ?_, ?_, h10.trans_lt h1.2.2.2⟩
      · rw [h6]
        exact h1.2.1
      · rw [h6]
        exact (norm_neg _).trans_lt h1.2.2.1
    obtain ⟨h10, h11, h12⟩ := hg1 _ h9
    have h13 : outerPhase φ ε c₀ R₀ (F.base m x) ^ 2 = -innerPhase φ ε (F.base m x) ^ 2 := by
      rw [h.outerPhase_eq hxV.2.1.le, if_neg (by linarith), mul_pow, Complex.I_sq, neg_one_mul]
    have h14 : innerPhase φ ε (F.base m (T x)) = innerPhase φ ε (F.base m x) :=
      innerPhase_congr (by rw [h6])
    refine ⟨h9, IsLabelling.ext (h3.trans (Eq.trans ?_ h10.symm)) (Fin.forall_fin_two.2
      ⟨(h4 (hxV.1.trans hr1).le hxV.2.1.le).trans (Eq.trans ?_ h11.symm),
        h5.trans (h8.symm.trans h12.symm)⟩)⟩
    · rw [phaseTurn, phaseTurn, h13, h14, h6]
      simp [inv_neg]
    · rw [h13, h14, h7]
      simp [inv_neg]
  -- the common part
  have hxy : ∀ x ∈ A, ∀ y ∈ B, l x = k y →
      x ∈ V ∧ (0 < (H x).im ∧ x = y ∨ (H x).im < 0 ∧ T x = y) := fun x hx y hy hxy => by
    obtain ⟨hyV, hyH⟩ := hB y hy
    obtain ⟨hxV, h1⟩ := hW.of_eq (hA x hx) hyV hyH hxy
    rcases h1.lt_or_gt with h2 | h2
    · exact ⟨hxV, .inr ⟨h2, hW.isPartOn_right.injOn (hB _ (hneg x hx hxV h2).1) ⟨hyV, hyH⟩
        ((hW.eq_of_im_neg hxV h2).symm.trans hxy)⟩⟩
    · exact ⟨hxV, .inl ⟨h2, hW.isPartOn_right.injOn ⟨hxV, Complex.mem_slitPlane_iff.2 (.inr h1)⟩
        ⟨hyV, hyH⟩ ((hW.eq_of_im_pos hxV h2).symm.trans hxy)⟩⟩
  have hfg : ∀ x ∈ A, ∀ y ∈ B, l x = k y ↔ f x = g y := fun x hx y hy => by
    refine ⟨fun h1 => ?_, fun h1 => ?_⟩
    · obtain ⟨hxV, ⟨h2, rfl⟩ | ⟨h2, rfl⟩⟩ := hxy x hx y hy h1
      · exact hpos x hx hxV h2
      · exact (hneg x hx hxV h2).2
    · have h2 : phaseTurn (outerPhase φ ε c₀ R₀) (F.base m x) =
          phaseTurn (innerPhase φ ε) (F.base m y) := by rw [← (hf1 x hx).1, h1, (hg1 y hy).1]
      have h3 : (F.base m x).1 = (F.base m y).1 := (Prod.ext_iff.1 h2).1
      have h4 : ‖(F.base m x).2‖ = ‖(F.base m y).2‖ := by
        rw [← hpo.norm_snd hx, h2, hpi.norm_snd hy]
      have h5 : ringLog (F.base m x) = ringLog (F.base m y) := by rw [ringLog, h3, ringLog]
      obtain ⟨hxV, -, -, h6⟩ := hx0 x hx (h5 ▸ hy.2.1) (h4 ▸ hy.2.2.1)
      rcases h6.lt_or_gt with h7 | h7
      · obtain ⟨h8, h9⟩ := hneg x hx hxV h7
        rw [hW.eq_of_im_neg hxV h7, hg.injOn h8 hy (h9.symm.trans h1)]
      · rw [hW.eq_of_im_pos hxV h7, hg.injOn (hx0 x hx hxV.1 hxV.2.1).2.1 hy
          ((hpos x hx hxV h7).symm.trans h1)]
  have hlA := hW.isPartOn_left.mono hf.isOpen (fun g _ => hf.smul_mem g) hA
  have hkB := hW.isPartOn_right.mono hg.isOpen (fun a _ => hg.smul_mem a) hB
  obtain ⟨μ, hμ, hμl, hμk⟩ := hlA.exists_isPartOn hkB hf hg hfg
  have hb : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ × ℂ) ∞ (F.base m) := contMDiff_base
  have hH : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ H := contMDiff_slit r ε R₀ R
  have hHT : ∀ x ∈ V, H (T x) = H x := fun x hx => by
    have h1 := h.new_neg (base_mem x).1.1 ((hx.1.trans hr1).trans h.length_lt)
      (hx.2.1.trans h.radius_lt)
    simp only [H, slit, discCut, (hT x hx).1, norm_neg, h1, ringLog]
  have hHG (g : Fin 2 → ℤˣ) (x : F.piece m) : H (g • x) = H x := by
    simp only [H, slit, base_smul]
  have hmul {a b : F.piece m → ℂ} {x : F.piece m} (ha : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ a x)
      (ha0 : ‖a x‖ = 1) (hb : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ b x) :
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun x => (a x)⁻¹ * b x) x :=
    contDiff_mul.contDiffAt.comp_contMDiffAt (((contDiffAt_inv ℝ (norm_ne_zero_iff.1
      (ha0.trans_ne one_ne_zero))).comp_contMDiffAt ha).prodMk_space hb)
  obtain ⟨u, hu, hul, huk⟩ := hlA.exists_descent hkB (J := 𝓘(ℝ, ℂ))
    (f := fun x => (slitTurn (χ x) (H x))⁻¹ * outerPhase φ ε c₀ R₀ (F.base m x))
    (g := fun y => (quarterTurn (H y))⁻¹ * innerPhase φ ε (F.base m y)) (fun x hx =>
      (hmul ((contDiffAt_slitTurn (p := (χ x, H x)) (hA x hx)).comp_contMDiffAt
        (f := fun x => (χ x, H x)) ((hW.contMDiff_cut.prodMk_space hH) x)) (norm_slitTurn _ _)
          ((hpo.contDiffAt hx hx.1.1.1).comp_contMDiffAt (hb x))).contMDiffWithinAt)
    (fun x hx => (hmul ((contDiffAt_quarterTurn (hB x hx).2).comp_contMDiffAt (hH x))
      (norm_quarterTurn _) ((hpi.contDiffAt hx hx.1.1.1).comp_contMDiffAt
        (hb x))).contMDiffWithinAt) (fun x hx y hy h1 => by
      obtain ⟨hxV, ⟨h2, rfl⟩ | ⟨h2, rfl⟩⟩ := hxy x hx y hy h1
      · rw [hχ x hxV, slitTurn_of_im_pos h2, h.outerPhase_eq hxV.2.1.le, if_pos]
        have h3 : 0 < -(ε * ringLog (F.base m x)) := h2
        linarith
      · rw [hχ x hxV, slitTurn_of_im_neg h2, h.outerPhase_eq hxV.2.1.le, if_neg, hHT x hxV,
          innerPhase_congr (show (F.base m (T x)).1 = (F.base m x).1 by rw [(hT x hxV).1]), mul_inv,
          mul_mul_mul_comm, inv_mul_cancel₀ Complex.I_ne_zero, one_mul]
        have h3 : -(ε * ringLog (F.base m x)) < 0 := h2
        linarith)
  have key {j : F.piece m → W} {D : Set (F.piece m)} {e : F.piece m → F₀.piece m}
      (hj : Piece.IsPartOn j D) (hjμ : MapsTo j D (l '' A ∪ k '' B)) (hμj : ∀ x ∈ D, μ (j x) = e x)
      {p b : ℂ} {x : F.piece m} (hx : x ∈ D) (hp : ‖p‖ = 1) (hub : u (j x) = p⁻¹ * b)
      (hjf : ∀ i, mfderiv (𝓡 4) (𝓡 4) j x ((F.piece m).frame i x) =
        ∑ n, pairTurn (unitQuaternion unitI p) (unitQuaternion unitI p) i n • W.frame n (j x))
      {v : ℝ} (hv : slitSpeed φ R₀ r (F₀.base m (e x)) = v)
      (hef : ∀ i, mfderiv (𝓡 4) (𝓡 4) e x ((F.piece m).frame i x) =
        ∑ n, (pairTurn (unitQuaternion unitI b) (unitQuaternion unitI b) *
          ringShear v (F₀.base m (e x))) i n • (F₀.piece m).frame n (e x)) (i : Fin 4) :
      mfderiv (𝓡 4) (𝓡 4) μ (j x) (W.frame i (j x)) =
        ∑ n, (pairTurn (unitQuaternion unitI (u (j x))) (unitQuaternion unitI (u (j x))) *
          ringShear (slitSpeed φ R₀ r (F₀.base m (μ (j x)))) (F₀.base m (μ (j x)))) i n •
            (F₀.piece m).frame n (μ (j x)) := by
    have hp0 : p ≠ 0 := norm_ne_zero_iff.1 (hp.trans_ne one_ne_zero)
    refine Piece.mfderiv_eq_of_comp ((hj.contMDiffAt hx).mdifferentiableAt (by simp))
      ((hμ.contMDiffAt (hjμ hx)).mdifferentiableAt (by simp)) ?_ hjf
      (eventually_of_mem (hj.isOpen.mem_nhds hx) hμj) (fun i => ?_) i
    · rw [det_pairTurn, norm_unitQuaternion unitI_mul_self hp]
      simp
    · rw [hμj x hx, hv, hub, ← mul_assoc, ← pairTurn_mul, ← unitQuaternion_mul unitI_mul_self,
        mul_inv_cancel_left₀ hp0]
      exact hef i
  refine ⟨μ, u, _, rfl, hμ, fun x hx => ⟨by rw [hμl x hx, (hf1 x hx).1], hul x hx⟩,
    fun x hx => by rw [hμk x hx, (hg1 x hx).1], hu, ?_, ?_⟩
  · rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · refine ⟨?_, fun g => ?_⟩
      · rw [hul x hx, norm_mul, norm_inv, norm_slitTurn, hpo.norm_eq hx, inv_one, one_mul]
      · rw [← hlA.map_smul g hx, hul x hx, hul _ (hlA.smul_mem g hx), hW.cut_smul, hHG, base_smul]
    · refine ⟨?_, fun g => ?_⟩
      · rw [huk x hx, norm_mul, norm_inv, norm_quarterTurn, hpi.norm_eq hx, inv_one, one_mul]
      · rw [← hkB.map_smul g hx, huk x hx, huk _ (hkB.smul_mem g hx), hHG, base_smul]
  · rintro i _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact key hlA (fun x hx => .inl ⟨x, hx, rfl⟩) hμl hx (norm_slitTurn _ _) (hul x hx)
        (fun i => hW.mfderiv_left i (hA x hx)) (by rw [(hf1 x hx).1, slitSpeed_phaseTurn
          (hpo.norm_eq hx)]) (fun i => hf2 i x hx) i
    · exact key hkB (fun x hx => .inr ⟨x, hx, rfl⟩) hμk hx (norm_quarterTurn _) (huk x hx)
        (fun i => hW.mfderiv_right i (hB x hx).1 (hB x hx).2) (by rw [(hg1 x hx).1,
          slitSpeed_phaseTurn (hpi.norm_eq hx)]) (fun i => hg2 i x hx) i

omit h hr in
/-- The shear is a change of the frame within its spin structure. -/
theorem exists_shearTurn (hφ : ContDiff ℝ ∞ φ) (R₀ r : ℝ) : ∃ S : SpinTurn (F₀.piece m),
    ∀ x, S.left x = 1 ∧ S.right x = 1 ∧ ∀ t, S.path (t, x) =
      ringShear (t * slitSpeed φ R₀ r (F₀.base m x)) (F₀.base m x) := by
  have hb : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ × ℂ) ∞ (F₀.base m) := contMDiff_base
  refine ⟨{ SpinTurn.refl (F₀.piece m) with
    path p := ringShear (p.1 * slitSpeed φ R₀ r (F₀.base m p.2)) (F₀.base m p.2)
    contMDiff_path i j p := ?_
    det_ne_zero p := ?_
    path_smul g t x := ?_
    path_zero x := ?_ }, fun x => ⟨rfl, rfl, fun t => rfl⟩⟩
  · have h1 : ContMDiffAt (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℂ × ℂ) ∞ (fun p : ℝ × F₀.piece m =>
        F₀.base m p.2) p := (hb.comp contMDiff_snd) p
    have h2 : (F₀.base m p.2).1 ≠ 0 := (base_mem p.2).1.1
    have h3 : ContDiffAt ℝ ∞ (slitSpeed φ R₀ r) (F₀.base m p.2) :=
      ((contDiff_infty_iff_deriv.1 hφ).2.contDiffAt.comp _ (contDiffOn_log_norm.contDiffAt
        ((isOpen_ne_fun continuous_fst continuous_const).mem_nhds h2))).mul
          (Real.smoothTransition.contDiff.comp ((contDiff_const.sub
            (contDiff_snd.norm_sq ℝ)).div_const _)).contDiffAt
    have h4 : ContMDiffAt (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ) ∞ (fun p : ℝ × F₀.piece m =>
        p.1 * slitSpeed φ R₀ r (F₀.base m p.2)) p :=
      contMDiffAt_fst.mul (h3.comp_contMDiffAt (f := fun p : ℝ × F₀.piece m => F₀.base m p.2) h1)
    exact (contDiffAt_ringShear (p := (p.1 * slitSpeed φ R₀ r (F₀.base m p.2), F₀.base m p.2)) h2
      i j).comp_contMDiffAt (f := fun p : ℝ × F₀.piece m =>
        (p.1 * slitSpeed φ R₀ r (F₀.base m p.2), F₀.base m p.2)) (h4.prodMk_space h1)
  · rw [det_ringShear]
    exact one_ne_zero
  · simp only [base_smul]
  · rw [zero_mul, ringShear_zero]

/-- **The sum along the slits** is mapped to the covering off the other hole, and the map respects
the spin structures and the complex structure.  Near the boundary it is the identity. -/
theorem IsHalfBraid.exists_slitTurn [Nonempty (F.piece m)] [Nonempty (F₀.piece m)]
    (hT : F.IsTurnOn m T (F.slitPart m r R₀)) (hχ : ∀ x ∈ F.slitPart m r R₀, χ x = 1)
    (hχ0 : ∀ x, 4 < ringHeight (F.base m x) → χ x = 0)
    (hW : Piece.IsSlitSum unitI T (F.slit m r ε R₀ R) χ (F.slitPart m r R₀) l k) :
    ∃ (O : Opens W) (hO : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ O, g • x ∈ O) (μ : W → F₀.piece m),
      (O : Set W) = l '' (F.base m ⁻¹' F.outerPart c₀ R₀ r) ∪
        k '' (F.base m ⁻¹' F.innerPart R₀ r) ∧ Piece.IsPartOn μ O ∧
      (∀ x, F.base m x ∈ F.outerPart c₀ R₀ r →
        F₀.base m (μ (l x)) = phaseTurn (outerPhase φ ε c₀ R₀) (F.base m x)) ∧
      (∀ x, F.base m x ∈ F.innerPart R₀ r →
        F₀.base m (μ (k x)) = phaseTurn (innerPhase φ ε) (F.base m x)) ∧
      ∃ S : SpinTurn (W.restrict O hO), S.IsTurn (Y := F₀.piece m) (fun x : O => μ x) ∧
        (∀ x, unitI = star (S.left x) * unitI * S.left x) ∧
          ∀ x : O, 4 < ringHeight (F₀.base m (μ x)) → S.IsReflAt x := by
  obtain ⟨μ, u, O, hO, hμ, hμl, hμk, hu, hu1, hμf⟩ := h.exists_slitMap hr hT hχ hW
  obtain ⟨S, hS⟩ := exists_shearTurn (F₀ := F₀) (m := m) h.contDiff_angle R₀ r
  let O' : Opens W := ⟨O, hμ.isOpen⟩
  have hO' (g : Fin 2 → ℤˣ) : ∀ x ∈ O', g • x ∈ O' := fun x => hμ.smul_mem g
  have hμ' : Piece.IsPart (X := W.restrict O' hO') (Y := F₀.piece m) fun x : O' => μ x :=
    Piece.isPartOn_iff_isPart_restrict.1 hμ
  obtain ⟨S', h1, h2, h3⟩ := SpinTurn.exists_both_comp hμ' (fun y => (hS y).1) (fun y => (hS y).2.1)
    (u := fun x : O' => unitQuaternion unitI (u x)) (contMDiff_unitQuaternion contMDiff_const
      (hu.comp_contMDiff contMDiff_subtype_val fun x => x.2)) (fun x =>
        norm_unitQuaternion unitI_mul_self (hu1 x.1 x.2).1) (fun g x =>
          congrArg (unitQuaternion unitI) ((hu1 x.1 x.2).2 g)) fun i x => by
      refine (congrArg (fun B => B (W.frame i x.1)) (Piece.mfderiv_restrict (X := W) (U := O')
        (x := x) ((hμ.contMDiffAt x.2).mdifferentiableAt (by simp)))).trans
          ((hμf i x.1 x.2).trans ?_)
      rw [(hS (μ x.1)).2.2, one_mul]
  refine ⟨O', hO', μ, hO, hμ, fun x hx => (hμl x hx).1, hμk, S', h1, fun x => ?_, fun x hx =>
    h3 x ?_ fun t => ?_⟩
  · have h4 := norm_unitQuaternion unitI_mul_self (hu1 x.1 x.2).1
    have h5 : unitI * unitQuaternion unitI (u x.1) = unitQuaternion unitI (u x.1) * unitI := by
      simp [unitQuaternion, mul_add, add_mul]
    rw [h2 x, mul_assoc, h5, ← mul_assoc, star_mul_self_of_norm_eq_one h4, one_mul]
  · suffices h4 : u x.1 = 1 by simp [h4, unitQuaternion]
    have hb {b : ℂ × ℂ → ℂ} {q : ℂ × ℂ} (hb : ‖b q‖ = 1) (hq : 4 < ringHeight (phaseTurn b q)) :
        4 < ringHeight q ∧ (c₀ < |ringLog q| ∨ R₀ < ‖q.2‖) := by
      rw [ringHeight, show ‖(phaseTurn b q).2‖ = ‖q.2‖ by simp [phaseTurn, hb]] at hq
      exact ⟨hq, h.lt_of_ringHeight hq⟩
    rcases hO.subset x.2 with ⟨y, hy, hyx⟩ | ⟨y, hy, hyx⟩
    · rw [← hyx, (hμl y hy).1] at hx
      obtain ⟨h4, h5⟩ := hb ((h.isPhase_outer hr).norm_eq hy) hx
      rw [← hyx, (hμl y hy).2, hχ0 y h4, slitTurn_zero, inv_one, one_mul, outerPhase,
        if_neg fun h6 => h5.elim h6.1.not_gt h6.2.not_gt]
    · rw [← hyx, hμk y hy] at hx
      obtain ⟨-, h5⟩ := hb ((h.isPhase_inner hr).norm_eq hy) hx
      exact (h5.elim ((hy.2.1.trans hr.lt).not_gt) hy.2.2.1.not_gt).elim
  · rw [(hS (μ x.1)).2.2, h.slitSpeed_eq_zero hr (h.lt_of_ringHeight hx), mul_zero, ringShear_zero]

end Phase

end RingHole

end FurtherProofs.PropertyP

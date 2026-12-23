/-
The covering of the ring with slits is another filling.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SlitImage
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SlitPaths
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SlitTorusEnd
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.FilledPart

/-!
# The covering of the ring with slits

The strands of `F₀` in the ring are those of `F`, turned about each other by half a turn.  The
covering for `F` is cut along discs across the strands and glued again, so that the strands are
exchanged there.  The result contains the covering for `F`, and it is the covering for `F₀`, but for
a part of a box around the strands.  There it has a torus end.

## Main definitions

* `FurtherProofs.PropertyP.SlitFilling`: the result, with all its maps.

## Main results

* `FurtherProofs.PropertyP.RingHole.IsHalfBraid.nonempty_slitFilling`
* `FurtherProofs.PropertyP.SlitFilling.isRingMap`,
  `FurtherProofs.PropertyP.SlitFilling.exists_isFilledPart`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-- The points of a compact set which keep a distance from the edges of the slits lie in a compact
set of the sum. -/
theorem Piece.IsSlitSum.exists_isCompact {G : Type} [Group G] {q : G → ℍ[ℝ]} {X W : Piece G q}
    {s : ℍ[ℝ]} {T : X → X} {f : X → ℂ} {χ : X → ℝ} {V : Set X} {l k : X → W}
    (hW : IsSlitSum s T f χ V l k) (hf : Continuous f)
    (hV : ∀ x, 0 < (f x).re → |(f x).im| ≤ (f x).re → x ∈ V)
    (hT : ∀ x ∈ V, T x ∈ V ∧ f (T x) = f x ∧ T (T x) = x) {M : Set X} (hM : IsCompact M)
    (hMT : ∀ x ∈ M, x ∈ V → T x ∈ M) {b : ℝ} (hb : 0 < b) :
    ∃ N : Set W, IsCompact N ∧ (∀ x ∈ M, b ≤ ‖f x‖ → -f x ∈ Complex.slitPlane → l x ∈ N) ∧
      ∀ x ∈ M, b ≤ ‖f x‖ → x ∈ V → f x ∈ Complex.slitPlane → k x ∈ N := by
  have h1 : IsCompact {x | x ∈ M ∧ b ≤ ‖f x‖} :=
    hM.inter_right (isClosed_le continuous_const hf.norm)
  have h0 {z : ℂ} (hz : b ≤ ‖z‖) (hz0 : z.im = 0) : z.re ≠ 0 := fun hz1 => by
    rw [show z = 0 from Complex.ext hz1 hz0, norm_zero] at hz
    exact hz.not_gt hb
  have h2 {x : X} (hx : b ≤ ‖f x‖) (hx' : (f x).re ≤ |(f x).im|) : -f x ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_cases h3 : (f x).im = 0
    · rw [h3, abs_zero] at hx'
      exact .inl (neg_pos.2 (lt_of_le_of_ne hx' (h0 hx h3)))
    · exact .inr (by simpa using h3)
  have h3 {x : X} (hx : b ≤ ‖f x‖) (hx' : |(f x).im| ≤ (f x).re) : 0 < (f x).re := by
    refine lt_of_le_of_ne ((abs_nonneg _).trans hx') fun h3 => h0 hx ?_ h3.symm
    exact abs_nonpos_iff.1 (h3 ▸ hx')
  have hc1 := Complex.continuous_re.comp hf
  have hc2 := (Complex.continuous_im.comp hf).abs
  refine ⟨l '' {x | (x ∈ M ∧ b ≤ ‖f x‖) ∧ (f x).re ≤ |(f x).im|} ∪
    k '' {x | (x ∈ M ∧ b ≤ ‖f x‖) ∧ |(f x).im| ≤ (f x).re}, ?_, fun x hx hxb hx' => ?_,
      fun x hx hxb hxV hx' => ?_⟩
  · exact IsCompact.union ((h1.inter_right (isClosed_le hc1 hc2)).image_of_continuousOn
      (hW.isPartOn_left.contMDiffOn.continuousOn.mono fun x hx => h2 hx.1.2 hx.2))
      ((h1.inter_right (isClosed_le hc2 hc1)).image_of_continuousOn
        (hW.isPartOn_right.contMDiffOn.continuousOn.mono fun x hx =>
          ⟨hV x (h3 hx.1.2 hx.2) hx.2, .inl (h3 hx.1.2 hx.2)⟩))
  · rcases le_or_gt (f x).re |(f x).im| with h4 | h4
    · exact .inl ⟨x, ⟨⟨hx, hxb⟩, h4⟩, rfl⟩
    have h5 := hV x ((abs_nonneg _).trans_lt h4) h4.le
    have h6 : (f x).im ≠ 0 := fun h6 => by
      rcases hx' with h7 | h7
      · exact (neg_pos.1 h7).not_gt ((abs_nonneg _).trans_lt h4)
      · simp [h6] at h7
    rcases h6.lt_or_gt with h7 | h7
    · rw [hW.eq_of_im_neg h5 h7]
      obtain ⟨-, h8, -⟩ := hT x h5
      exact .inr ⟨T x, ⟨⟨hMT x hx h5, h8 ▸ hxb⟩, h8 ▸ h4.le⟩, rfl⟩
    · rw [hW.eq_of_im_pos h5 h7]
      exact .inr ⟨x, ⟨⟨hx, hxb⟩, h4.le⟩, rfl⟩
  · rcases le_or_gt |(f x).im| (f x).re with h4 | h4
    · exact .inr ⟨x, ⟨⟨hx, hxb⟩, h4⟩, rfl⟩
    have h6 : (f x).im ≠ 0 := fun h6 => by
      rcases hx' with h7 | h7
      · rw [h6, abs_zero] at h4
        exact h4.not_gt h7
      · exact h7 h6
    rcases h6.lt_or_gt with h7 | h7
    · obtain ⟨h8, h9, h10⟩ := hT x hxV
      rw [← h10, ← hW.eq_of_im_neg h8 (h9 ▸ h7)]
      exact .inl ⟨T x, ⟨⟨hMT x hx hxV, h9 ▸ hxb⟩, h9 ▸ h4.le⟩, rfl⟩
    · rw [← hW.eq_of_im_pos hxV h7]
      exact .inl ⟨x, ⟨⟨hx, hxb⟩, h4.le⟩, rfl⟩

namespace RingHole

variable {F F₀ : RingHole} {m : ℕ} {a : ℝ → ℂ} {φ : ℝ → ℝ} {ε c₀ c R₀ R r : ℝ}

section

variable (h : F.IsHalfBraid F₀ a φ ε c₀ c R₀ R) (hr : IsSlitRadius a c₀ R₀ r)
include h hr

/-- The quarter of the plane around the positive numbers is reached only near the slits. -/
theorem IsHalfBraid.mem_slitPart_of_le {x : F.piece m} (h1 : 0 < (F.slit m r ε R₀ R x).re)
    (hx : |(F.slit m r ε R₀ R x).im| ≤ (F.slit m r ε R₀ R x).re) : x ∈ F.slitPart m r R₀ := by
  have hb : F.base m x ∈ F.part := IsLabelling.base_mem x
  have h0 := hr.pos
  change 0 < discCut R₀ R (F.base m x) * (r - ‖F (F.base m x)‖ + 1) - 1 at h1
  have h2 : 0 ≤ discCut R₀ R (F.base m x) := Real.smoothTransition.nonneg _
  have h3 : discCut R₀ R (F.base m x) ≤ 1 := Real.smoothTransition.le_one _
  have h4 : discCut R₀ R (F.base m x) * (r - ‖F (F.base m x)‖ + 1) ≤ r - ‖F (F.base m x)‖ + 1 := by
    refine mul_le_of_le_one_left ?_ h3
    by_contra! h4
    nlinarith
  have h5 : |ringLog (F.base m x)| ≤ r - ‖F (F.base m x)‖ := by
    have h5 : |ringLog (F.base m x)| = |(F.slit m r ε R₀ R x).im| := by
      rcases h.sign_eq with rfl | rfl <;> simp [slit]
    rw [h5]
    exact hx.trans (by
      show discCut R₀ R (F.base m x) * (r - ‖F (F.base m x)‖ + 1) - 1 ≤ _
      linarith)
  have h6 : ‖(F.base m x).2‖ < R := by
    by_contra! h6
    rw [discCut_of_ge h.radius_pos h.radius_lt h6] at h1
    linarith
  have h7 := norm_nonneg (F (F.base m x))
  have h8 := abs_nonneg (ringLog (F.base m x))
  have h9 := hr.lt
  exact ⟨by linarith, h.norm_snd_lt hr hb.1.1 (by linarith) h6 (by linarith), by linarith⟩

end

/-- The part of an open box which keeps a distance from the strands is open. -/
theorem isOpen_boxPart (F : RingHole) (c R ρ : ℝ) : IsOpen (F.boxPart c R ρ) := by
  have h1 : ContinuousOn (fun q => (|ringLog q|, ‖q.2‖, ‖F q‖)) F.part :=
    continuousOn_ringLog.abs.prodMk (continuous_snd.norm.continuousOn.prodMk continuousOn_norm)
  exact h1.isOpen_inter_preimage F.part.isOpen (isOpen_Iio.prod (isOpen_Iio.prod isOpen_Ioi))

/-- The part of a box which keeps a distance from the strands is compact. -/
theorem isCompact_cutPart (F : RingHole) {c R r : ℝ} (hcR : c ^ 2 + R ^ 2 < 9) (hr : 0 < r) :
    IsCompact (F.part ∩ F.cutPart c R r) := by
  have h1 : IsCompact {q : ℂ × ℂ | q ∈ Metric.closedBall 0 (Real.exp c) ×ˢ Metric.closedBall 0 R ∧
      Real.exp (-c) ≤ ‖q.1‖} := ((isCompact_closedBall _ _).prod
    (isCompact_closedBall _ _)).inter_right (isClosed_le continuous_const continuous_fst.norm)
  have h2 {q : ℂ × ℂ} (hq : q.1 ≠ 0) : |ringLog q| ≤ c ↔
      ‖q.1‖ ≤ Real.exp c ∧ Real.exp (-c) ≤ ‖q.1‖ := by
    have h0 := norm_pos_iff.2 hq
    rw [abs_le, and_comm, ringLog, Real.log_le_iff_le_exp h0, Real.le_log_iff_exp_le h0]
  have h3 {q : ℂ × ℂ} (hq : q ∈ Metric.closedBall 0 (Real.exp c) ×ˢ Metric.closedBall 0 R ∧
      Real.exp (-c) ≤ ‖q.1‖) : q.1 ≠ 0 ∧ |ringLog q| ≤ c ∧ ‖q.2‖ ≤ R := by
    have h0 : q.1 ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans_le hq.2)
    exact ⟨h0, (h2 h0).2 ⟨mem_closedBall_zero_iff.1 hq.1.1, hq.2⟩, mem_closedBall_zero_iff.1 hq.1.2⟩
  have h4 {q : ℂ × ℂ} (hq : q ∈ Metric.closedBall 0 (Real.exp c) ×ˢ Metric.closedBall 0 R ∧
      Real.exp (-c) ≤ ‖q.1‖) : q ∈ ring 3 := by
    obtain ⟨h4, h5, h6⟩ := h3 hq
    refine ⟨h4, ?_⟩
    show ringLog q ^ 2 + ‖q.2‖ ^ 2 < 3 ^ 2
    rw [← sq_abs]
    nlinarith [abs_nonneg (ringLog q), norm_nonneg q.2]
  convert h1.of_isClosed_subset ((F.contDiffOn.continuousOn.mono
    fun q => h4).norm.preimage_isClosed_of_isClosed h1.isClosed (isClosed_Ici (a := r / 2)))
      inter_subset_left using 1
  ext q
  refine ⟨fun ⟨hq, hq'⟩ => ⟨⟨⟨mem_closedBall_zero_iff.2 ((h2 hq.1.1).1 hq'.1).1,
    mem_closedBall_zero_iff.2 hq'.2.1⟩, ((h2 hq.1.1).1 hq'.1).2⟩, hq'.2.2⟩, fun hq => ?_⟩
  exact ⟨⟨h4 hq.1, norm_pos_iff.1 ((half_pos hr).trans_le hq.2)⟩, (h3 hq.1).2.1, (h3 hq.1).2.2,
    hq.2⟩

section

variable (h : F.IsHalfBraid F₀ a φ ε c₀ c R₀ R) (hr : IsSlitRadius a c₀ R₀ r)
include h hr

/-- The larger box contains both points or none of them. -/
theorem IsTurned.mem_iff {q p : ℂ × ℂ} (hqp : F.IsTurned F₀ c₀ R₀ q p) (hq : q ∈ F.part)
    (hp : p ∈ F₀.part) {c₁ R₁ ρ : ℝ} (hc₁ : c₁ < c) (hR₁ : R₁ < R)
    (ha : ∀ y, |y| < c₁ → ‖a y‖ + 3 * r < R₀ ^ 2) (hρ : ρ ≤ r) :
    p ∈ F₀.boxPart c₁ R₁ ρ ↔ q ∈ F.boxPart c₁ R₁ ρ := by
  have key (hy : |ringLog q| < c₁) (hR : ‖q.2‖ < R₁) : ρ < ‖F₀ p‖ ↔ ρ < ‖F q‖ := by
    by_cases h1 : |ringLog q| ≤ c₀ ∧ ‖q.2‖ ≤ R₀
    · rw [hqp.norm_eq h1.1 h1.2]
    rw [hqp.eq_of_not h1]
    rcases le_or_gt |ringLog q| c₀ with h2 | h2
    · have h3 : R₀ < ‖q.2‖ := not_le.1 fun h3 => h1 ⟨h2, h3⟩
      have h4 : R₀ ^ 2 < ‖q.2 ^ 2‖ := by
        rw [norm_pow]
        exact pow_lt_pow_left₀ h3 h.radius_pos.le two_ne_zero
      have h5 {w : ℂ} (hw : ‖w‖ = ‖a (ringLog q)‖) : ρ < ‖q.2 ^ 2 + w‖ := by
        have h5 : ‖q.2 ^ 2‖ ≤ ‖q.2 ^ 2 + w‖ + ‖w‖ := norm_le_add_norm_add _ _
        linarith [ha _ hy, hr.pos]
      rw [h.old_eq hq.1.1 (hy.trans hc₁) (hR.trans hR₁), h.new_eq hq.1.1 (hy.trans hc₁)
        (hR.trans hR₁)]
      refine iff_of_true (h5 ?_) (h5 rfl)
      rw [norm_mul, norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow, one_mul]
    · obtain ⟨k, -, hk, hk1⟩ := h.exists_root
      rw [(hk q hq.1 h1).2, hk1 q hq.1.1 h2 (hy.trans hc₁) (hR.trans hR₁), one_pow, one_mul]
  simp only [boxPart, Set.mem_ofPred_eq, hqp.ringLog_eq, hqp.norm_snd, hq, hp, true_and]
  exact and_congr_right fun hy => and_congr_right fun hR => key hy hR

/-- Off the part which is replaced one is not near the edges of the slits. -/
theorem le_norm_slit_of_notMem {x : F.piece m}
    (hx : F.base m x ∉ F.cutPart c₀ R₀ r) : r / 2 ≤ ‖F.slit m r ε R₀ R x‖ := by
  by_contra! h1
  have h0 := hr.pos
  have h2 := h.mem_slitPart hr (h1.trans (half_lt_self h0))
  refine hx ⟨(h2.1.trans hr.lt).le, h2.2.1.le, ?_⟩
  have h3 := (Complex.abs_re_le_norm _).trans_lt h1
  rw [h.slit_eq h2.2.1.le] at h3
  linarith [(abs_lt.1 h3).2]

omit hr in
/-- Off the open box the holes are the same. -/
theorem IsHalfBraid.mem_part_of_le {q : ℂ × ℂ} (hq : q ∈ F₀.part)
    (hq' : c₀ ≤ |ringLog q| ∨ R₀ ≤ ‖q.2‖) : q ∈ F.part := by
  refine ⟨hq.1, ?_⟩
  by_cases h1 : |ringLog q| ≤ c₀ ∧ ‖q.2‖ ≤ R₀
  · have h2 := h1.1.trans_lt h.length_lt
    have h3 := h1.2.trans_lt h.radius_lt
    rw [h.new_eq hq.1.1 h2 h3]
    rcases hq' with h4 | h4
    · have h5 : Complex.exp (φ (ringLog q) * Complex.I) ^ 2 = 1 := by
        rcases le_abs'.1 h4 with h5 | h5
        · simp [h.angle_left h5]
        · rw [h.angle_right h5]
          rcases h.sign_eq with rfl | rfl <;> simp [Complex.exp_neg]
      have h6 := hq.2
      rwa [h.old_eq hq.1.1 h2 h3, h5, one_mul] at h6
    · intro h5
      have h6 := h.norm_coeff_lt h1.1
      rw [← norm_neg, ← eq_neg_of_add_eq_zero_left h5, norm_pow] at h6
      exact h6.not_ge (pow_le_pow_left₀ h.radius_pos.le h4 2)
  · obtain ⟨k, -, hk, -⟩ := h.exists_root
    have h2 := hq.2
    rw [(hk q hq.1 h1).2] at h2
    exact right_ne_zero_of_mul h2

end

end RingHole

/-- **The covering of the ring with slits, and its maps.**  The strands of `F₀` are those of `F`,
turned by half a turn.  The covering for `F` is cut along discs across the strands and glued again
so that the strands are exchanged.  It contains the covering for `F`, and a part of it lies in the
covering for `F₀`.  Around the edges of the discs it has a torus end. -/
structure SlitFilling (F F₀ : RingHole) (m : ℕ) where
  /-- The strands are the roots of `-coeff`. -/
  coeff : ℝ → ℂ
  /-- The angle by which the strands are turned. -/
  angle : ℝ → ℝ
  /-- The direction of the half turn. -/
  sign : ℝ
  /-- Half of the length of the smaller box. -/
  c₀ : ℝ
  /-- Half of the length of the larger box. -/
  c : ℝ
  /-- The radius of the smaller box. -/
  R₀ : ℝ
  /-- The radius of the larger box. -/
  R : ℝ
  /-- The size of the slits. -/
  r : ℝ
  isHalfBraid : F.IsHalfBraid F₀ coeff angle sign c₀ c R₀ R
  isSlitRadius : RingHole.IsSlitRadius coeff c₀ R₀ r
  /-- The half turn of the covering. -/
  turn : F.piece m → F.piece m
  /-- The frame is turned where this function is not zero. -/
  cut : F.piece m → ℝ
  /-- The sum along the slits. -/
  sum : Piece (Fin 2 → ℤˣ) pairTwist
  /-- The covering off the slits. -/
  left : F.piece m → sum
  /-- The neighbourhood of the slits. -/
  right : F.piece m → sum
  isTurnOn : F.IsTurnOn m turn (F.slitPart m r R₀)
  cut_eq_one : ∀ x ∈ F.slitPart m r R₀, cut x = 1
  cut_eq_zero (x : F.piece m) : 4 < ringHeight (F.base m x) → cut x = 0
  isSlitSum : Piece.IsSlitSum unitI turn (F.slit m r sign R₀ R) cut (F.slitPart m r R₀) left right
  /-- The part which lies in the other covering. -/
  part : Opens sum
  smul_mem (g : Fin 2 → ℤˣ) : ∀ x ∈ part, g • x ∈ part
  /-- The map to the other covering. -/
  toOld : sum → F₀.piece m
  isPartOn : Piece.IsPartOn toOld part
  exists_turn_old : ∃ S : SpinTurn (sum.restrict part smul_mem),
    S.IsTurn (Y := F₀.piece m) (fun x : part => toOld x) ∧
      (∀ x, unitI = star (S.left x) * unitI * S.left x) ∧
        ∀ x : part, 4 < ringHeight (F₀.base m (toOld x)) → S.IsReflAt x
  left_mem_iff (x : F.piece m) : -F.slit m r sign R₀ R x ∈ Complex.slitPlane →
    (left x ∈ part ↔ F.base m x ∉ F.cutPart c₀ R₀ r)
  isTurned_left (x : F.piece m) : -F.slit m r sign R₀ R x ∈ Complex.slitPlane → left x ∈ part →
    F.IsTurned F₀ c₀ R₀ (F.base m x) (F₀.base m (toOld (left x)))
  right_mem_iff : ∀ x ∈ F.slitPart m r R₀, F.slit m r sign R₀ R x ∈ Complex.slitPlane →
    (right x ∈ part ↔ F.base m x ∉ F.cutPart c₀ R₀ r)
  isTurned_right : ∀ x ∈ F.slitPart m r R₀, F.slit m r sign R₀ R x ∈ Complex.slitPlane →
    right x ∈ part → F.IsTurned F₀ c₀ R₀ (F.base m x) (F₀.base m (toOld (right x)))
  mem_image (y : F₀.piece m) : F₀.base m y ∉ F₀.cutPart c₀ R₀ r → y ∈ toOld '' part
  /-- The covering is moved off the slits. -/
  push : F.piece m → F.piece m
  isPart_new : Piece.IsPart (left ∘ push)
  exists_turn_new : ∃ S : SpinTurn (F.piece m), S.IsTurn (left ∘ push) ∧
    (∀ x, unitI = star (S.left x) * unitI * S.left x) ∧
      ∀ x, 4 < ringHeight (F.base m x) → S.IsReflAt x
  push_eq (x : F.piece m) : 4 < ringHeight (F.base m x) → push x = x
  base_push (x : F.piece m) : F.base m (push x) = F.push r R₀ R coeff 1 (F.base m x)
  push_mem (x : F.piece m) : -F.slit m r sign R₀ R (push x) ∈ Complex.slitPlane ∧
    r / 2 ≤ ‖F.slit m r sign R₀ R (push x)‖
  /-- The frame which is constant along the end. -/
  frame : Fin 4 → (x : sum) → TangentSpace (𝓡 4) x
  isLocalFrameOn : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ frame univ
  isTwist : IsTwist frame pairTwist
  /-- The torus end. -/
  torusEnd : TorusEnd frame (Fin 2 → ℤˣ)
  /-- The time along the end. -/
  time : sum → ℝ
  isTorusTime : IsTorusTime time fun _ : Fin 1 => torusEnd
  leftCommutator_eq (x : sum) : 0 < time x → leftCommutator isLocalFrameOn (fun _ => unitI) x = 0
  left_frame (x : F.piece m) : -F.slit m r sign R₀ R x ∈ Complex.slitPlane →
    r / 2 ≤ ‖F.slit m r sign R₀ R x‖ →
      time (left x) ≤ 0 ∧ ∀ i, frame i (left x) = sum.frame i (left x)
  right_frame : ∀ x ∈ F.slitPart m r R₀, F.slit m r sign R₀ R x ∈ Complex.slitPlane →
    r / 2 ≤ ‖F.slit m r sign R₀ R x‖ →
      time (right x) ≤ 0 ∧ ∀ i, frame i (right x) = sum.frame i (right x)
  exists_lt_time (s : ℝ) : ∃ b > 0, ∀ x, ‖F.slit m r sign R₀ R x‖ < b →
    (-F.slit m r sign R₀ R x ∈ Complex.slitPlane → s < time (left x)) ∧
      (F.slit m r sign R₀ R x ∈ Complex.slitPlane → s < time (right x))
  isCircleEnd (Θ : ℝ → sum → sum) (Θ' : ℝ → F.piece m → F.piece m) (ζ : sum → ℂ) :
    (∀ s, F.IsRotation m s (Θ' s)) →
    (∀ x, -F.slit m r sign R₀ R x ∈ Complex.slitPlane → (∀ s, Θ s (left x) = left (Θ' s x)) ∧
      (F.base m x).1 = ‖(F.base m x).1‖ * ζ (left x)) →
    (∀ x ∈ F.slitPart m r R₀, F.slit m r sign R₀ R x ∈ Complex.slitPlane →
      (∀ s, Θ s (right x) = right (Θ' s x)) ∧ (F.base m x).1 = ‖(F.base m x).1‖ * ζ (right x)) →
    torusEnd.IsCircleEnd Θ ζ (1 / 2)

namespace SlitFilling

variable {F F₀ : RingHole} {m : ℕ} (S : SlitFilling F F₀ m)

/-- The sum with the frame which is constant along the end. -/
def total : Piece (Fin 2 → ℤˣ) pairTwist := S.sum.reframe S.isLocalFrameOn S.isTwist

/-- Near the boundary of the ring one is not in the box. -/
theorem not_le_and_le {q : ℂ × ℂ} (hq : 4 < ringHeight q) : ¬(|ringLog q| ≤ S.c₀ ∧ ‖q.2‖ ≤ S.R₀) :=
  fun h1 => by
    have h2 : 4 < ringLog q ^ 2 + ‖q.2‖ ^ 2 := hq
    have h3 := S.isHalfBraid.sq_add_sq_le
    have h4 := h1.1.trans_lt S.isHalfBraid.length_lt
    have h5 := h1.2.trans_lt S.isHalfBraid.radius_lt
    rw [← sq_abs] at h2
    nlinarith [abs_nonneg (ringLog q), norm_nonneg q.2]

/-- The end does not meet the part which lies in the other covering. -/
theorem time_le {z : S.sum} (hz : z ∈ S.part) :
    S.time z ≤ 0 ∧ ∀ i, S.frame i z = S.sum.frame i z := by
  have h1 {x : F.piece m} (hx : F.base m x ∉ F.cutPart S.c₀ S.R₀ S.r) :
      S.r / 2 ≤ ‖F.slit m S.r S.sign S.R₀ S.R x‖ :=
    RingHole.le_norm_slit_of_notMem S.isHalfBraid S.isSlitRadius hx
  rcases S.isSlitSum.exists_eq z with ⟨x, hx, rfl⟩ | ⟨x, hxV, hx, rfl⟩
  · exact S.left_frame x hx (h1 ((S.left_mem_iff x hx).1 hz))
  · exact S.right_frame x hxV hx (h1 ((S.right_mem_iff x hxV hx).1 hz))

/-- The sum is related to both coverings. -/
theorem isRingMap : IsRingMap (W := S.total) (F₀.base m) (F.base m) (fun _ => unitI) S.part
    S.smul_mem S.toOld (S.left ∘ S.push) := by
  have h1 {x : F.piece m} (hx : 4 < ringHeight (F.base m x)) : S.left (S.push x) ∈ S.part ∧
      F₀.base m (S.toOld (S.left (S.push x))) = F.base m x := by
    have h2 := (S.push_mem x).1
    rw [S.push_eq x hx] at h2 ⊢
    have h3 := (S.left_mem_iff x h2).2 fun h3 => S.not_le_and_le hx ⟨h3.1, h3.2.1⟩
    exact ⟨h3, (S.isTurned_left x h2 h3).eq_of_not (S.not_le_and_le hx)⟩
  have h2 : IsRingMap (F₀.base m) (F.base m) (fun _ => unitI) S.part S.smul_mem S.toOld
      (S.left ∘ S.push) := ⟨S.isPartOn, S.isPart_new, S.exists_turn_old, S.exists_turn_new,
    fun x hx => (h1 hx).1, fun x hx => (h1 hx).2⟩
  exact h2.reframe S.isLocalFrameOn S.isTwist (fun x hx => (S.time_le hx).2) fun x =>
    (S.left_frame _ (S.push_mem x).1 (S.push_mem x).2).2

/-- **The sum is the old covering with another filling** of a part of the box. -/
theorem exists_isFilledPart : ∃ K : Set (F₀.piece m), IsFilledPart (W := S.total) (fun _ => unitI)
    (fun _ => unitI) S.part S.smul_mem S.toOld S.time (fun _ : Fin 1 => S.torusEnd) K ∧
      ∃ K', K ⊆ K' ∧ IsCompact K' ∧ ∀ x ∈ K', ringHeight (F₀.base m x) < 4 := by
  have h2 := S.isRingMap
  have hOt {z : S.sum} (hz : z ∈ S.part) := S.time_le hz
  obtain ⟨a, φ, ε, c₀, c, R₀, R, r, h, hr, T, χ, W, l, k, hT, hχ, hχ0, hW, O, hO, μ, hμ, hμT, hlO,
    hlT, hkO, hkT, hs, p, hp, hpS, hp1, hpb, hp2, e, he, ht, Φ, t, hΦ, hΦI, hlt, hkt, hts, hΦc⟩ := S
  have hr0 := hr.pos
  have hb (x : F.piece m) : F.base m x ∈ F.part := IsLabelling.base_mem x
  have hb₀ (x : F₀.piece m) : F₀.base m x ∈ F₀.part := IsLabelling.base_mem x
  obtain ⟨c₁, R₁, hc₁, hc₁', hR₁, hR₁', ha⟩ := RingHole.exists_boxSize h hr
  have hc : c₁ ^ 2 + R₁ ^ 2 < 4 := by
    have h1 := h.sq_add_sq_le
    nlinarith [h.length_pos, h.radius_pos]
  set K := F₀.base m ⁻¹' F₀.boxPart c₁ R₁ (r / 4)
  refine ⟨K, ?_, F₀.base m ⁻¹' (F₀.part ∩ F₀.cutPart c₁ R₁ (r / 2)), fun x hx => ⟨hx.1, hx.2.1.le,
    hx.2.2.1.le, by linarith [hx.2.2.2]⟩, IsLabelling.isCompact_preimage_base
      (F₀.isCompact_cutPart (by linarith) (by linarith)) inter_subset_left, fun x hx => ?_⟩
  swap
  · show ringLog (F₀.base m x) ^ 2 + ‖(F₀.base m x).2‖ ^ 2 < 4
    have h3 := hx.2.1
    have h4 := hx.2.2.1
    rw [← sq_abs]
    nlinarith [abs_nonneg (ringLog (F₀.base m x)), norm_nonneg (F₀.base m x).2]
  have hN {q : ℂ × ℂ} (hq : q ∈ F.cutPart c₀ R₀ r) (hq' : q ∈ F.part) :
      q ∈ F.boxPart c₁ R₁ (r / 4) :=
    ⟨hq', hq.1.trans_lt hc₁, hq.2.1.trans_lt hR₁, by linarith [hq.2.2]⟩
  have hPl {x : F.piece m} (hx : -F.slit m r ε R₀ R x ∈ Complex.slitPlane) :
      (l x ∈ O → μ (l x) ∈ K) ↔ F.base m x ∈ F.boxPart c₁ R₁ (r / 4) := by
    by_cases h3 : l x ∈ O
    · exact (forall_prop_of_true h3).trans ((hlT x hx h3).mem_iff h hr (hb x) (hb₀ _) hc₁' hR₁'
        ha (by linarith))
    · exact iff_of_true (fun h4 => absurd h4 h3) (hN (by simpa using mt (hlO x hx).2 h3) (hb x))
  have hPk {x : F.piece m} (hxV : x ∈ F.slitPart m r R₀)
      (hx : F.slit m r ε R₀ R x ∈ Complex.slitPlane) :
      (k x ∈ O → μ (k x) ∈ K) ↔ F.base m x ∈ F.boxPart c₁ R₁ (r / 4) := by
    by_cases h3 : k x ∈ O
    · exact (forall_prop_of_true h3).trans ((hkT x hxV hx h3).mem_iff h hr (hb x) (hb₀ _) hc₁'
        hR₁' ha (by linarith))
    · exact iff_of_true (fun h4 => absurd h4 h3) (hN (by simpa using mt (hkO x hxV hx).2 h3) (hb x))
  have hbc : Continuous (F₀.base m) := IsLabelling.contMDiff_base.continuous
  have hF₀ : Continuous fun y => ‖F₀ (F₀.base m y)‖ :=
    RingHole.continuousOn_norm.comp_continuous hbc hb₀
  have hlog : Continuous fun y => ringLog (F₀.base m y) :=
    RingHole.continuousOn_ringLog.comp_continuous hbc hb₀
  have hS : {z | z ∈ O → μ z ∈ K} = l '' {x | -F.slit m r ε R₀ R x ∈ Complex.slitPlane ∧
      F.base m x ∈ F.boxPart c₁ R₁ (r / 4)} ∪ k '' {x | x ∈ F.slitPart m r R₀ ∧
        F.slit m r ε R₀ R x ∈ Complex.slitPlane ∧ F.base m x ∈ F.boxPart c₁ R₁ (r / 4)} := by
    ext z
    constructor
    · intro hz
      rcases hW.exists_eq z with ⟨x, hx, rfl⟩ | ⟨x, hxV, hx, rfl⟩
      · exact .inl ⟨x, ⟨hx, (hPl hx).1 hz⟩, rfl⟩
      · exact .inr ⟨x, ⟨hxV, hx, (hPk hxV hx).1 hz⟩, rfl⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact (hPl hx.1).2 hx.2
      · exact (hPk hx.1 hx.2.1).2 hx.2.2
  have hK : IsOpen K := (F₀.isOpen_boxPart _ _ _).preimage hbc
  have hSo : IsOpen {z | z ∈ O → μ z ∈ K} := by
    have h3 : IsOpen {x : F.piece m | F.base m x ∈ F.boxPart c₁ R₁ (r / 4)} :=
      (F.isOpen_boxPart _ _ _).preimage IsLabelling.contMDiff_base.continuous
    have h4 (g : Fin 2 → ℤˣ) {x : F.piece m} (hx : F.base m x ∈ F.boxPart c₁ R₁ (r / 4)) :
        F.base m (g • x) ∈ F.boxPart c₁ R₁ (r / 4) := by rwa [RingHole.base_smul]
    rw [hS]
    refine IsOpen.union (hW.isPartOn_left.mono (hW.isPartOn_left.isOpen.inter h3) (fun g x hx =>
      ⟨hW.isPartOn_left.smul_mem g hx.1, h4 g hx.2⟩) inter_subset_left).isOpen_image
      (hW.isPartOn_right.mono ?_ (fun g x hx => ?_) fun x hx => ⟨hx.1, hx.2.1⟩).isOpen_image
    · convert hW.isPartOn_right.isOpen.inter h3 using 1
      exact Set.ext fun x => and_assoc.symm
    · have h5 := hW.isPartOn_right.smul_mem g ⟨hx.1, hx.2.1⟩
      exact ⟨h5.1, h5.2, h4 g hx.2.2⟩
  exact {
    isPartOn := h2.isPartOn
    isField := ⟨contMDiff_const, fun _ => unitI_mul_self, fun _ _ => rfl⟩
    carriesField := by
      obtain ⟨S, hS, hS', -⟩ := h2.exists_turn_old
      exact ⟨S, hS, hS'⟩
    isTorusTime := hΦ
    exists_bound := ⟨0, 0, fun x hx => ⟨fun i => by rw [frameDeriv_fun_const, norm_zero], hΦI x hx⟩⟩
    nonempty := by
      have h0 : ringLog (1, 0) = 0 := by simp [ringLog]
      have h3 : 3 * r < ‖F₀ (1, 0)‖ := by
        rw [h.old_eq one_ne_zero (by rw [h0, abs_zero]; linarith [h.length_pos])
          (by simpa using h.radius_pos.trans h.radius_lt), h0, zero_pow two_ne_zero, zero_add,
          norm_mul, norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow, one_mul]
        simpa using hr.norm_sub_lt (y := 0) (by simpa using hr0.le)
      obtain ⟨x, hx⟩ : (1, 0) ∈ range (F₀.base m) := RingHole.range_base.superset
        ⟨mem_ring.2 ⟨one_ne_zero, by simp [ringHeight]⟩, norm_pos_iff.1 (by linarith)⟩
      refine ⟨x, hb₀ x, ?_⟩
      rw [hx, h0, abs_zero]
      exact ⟨h.length_pos.trans hc₁, by simpa using h.radius_pos.trans hR₁, by linarith⟩
    compl_subset x hx := by
      rw [hK.interior_eq]
      obtain ⟨h4, h5, h6⟩ := by simpa using mt (hs x) hx
      exact ⟨hb₀ x, h4.trans_lt hc₁, h5.trans_lt hR₁, by linarith⟩
    eventually_mem x hx := hSo.mem_nhds fun h3 => absurd h3 hx
    mem_of_pos x hx ht := absurd ht (hOt hx).1.not_gt
    exists_joinedIn x s hx := by
      obtain ⟨b, hb, hbt⟩ := hts s
      obtain ⟨y, hy, hyb, hxy⟩ := RingHole.exists_joinedIn_slitSum h hr (h.length_pos.trans hc₁)
        hc₁' hR₁ hR₁' ha (by linarith) (by linarith) hT hW (hS.subset hx) hb
      exact ⟨l y, (hbt y hyb).1 hy, hS ▸ hxy⟩
    exists_isCompact s {M} hM := by
      obtain ⟨b, hb0, hbt⟩ := hts s
      obtain ⟨ρ, hρ, hρr, hρM⟩ : ∃ ρ > 0, ρ ≤ r ∧ ∀ y ∈ M, ρ / 2 ≤ ‖F₀ (F₀.base m y)‖ := by
        obtain ⟨ρ, hρ, hρM⟩ := hM.exists_forall_le' (f := fun y => ‖F₀ (F₀.base m y)‖) (a := 0)
          hF₀.continuousOn fun y _ => norm_pos_iff.2 (hb₀ y).2
        exact ⟨min ρ r, lt_min hρ hr0, min_le_right _ _, fun y hy => by
          linarith [hρM y hy, min_le_left ρ r]⟩
      let C : Set (ℂ × ℂ) := F₀.base m '' {y | y ∈ M ∧ (c₀ ≤ |ringLog (F₀.base m y)| ∨
        R₀ ≤ ‖(F₀.base m y).2‖)} ∪ F.part ∩ F.cutPart c₀ R₀ ρ
      have h3 : IsCompact {y | y ∈ M ∧ (c₀ ≤ |ringLog (F₀.base m y)| ∨ R₀ ≤ ‖(F₀.base m y).2‖)} :=
        hM.inter_right ((isClosed_le continuous_const hlog.abs).union
          (isClosed_le continuous_const hbc.snd.norm))
      have h4 : IsCompact (F.base m ⁻¹' C) := by
        refine IsLabelling.isCompact_preimage_base ((h3.image
          IsLabelling.contMDiff_base.continuous).union (F.isCompact_cutPart ?_ hρ))
          (union_subset ?_ inter_subset_left)
        · nlinarith [h.length_pos, h.radius_pos]
        · rintro _ ⟨y, hy, rfl⟩
          exact h.mem_part_of_le (hb₀ y) hy.2
      have hTV (x : F.piece m) (hx : x ∈ F.slitPart m r R₀) : T x ∈ F.slitPart m r R₀ ∧
          F.slit m r ε R₀ R (T x) = F.slit m r ε R₀ R x ∧ T (T x) = x :=
        ⟨(h.slit_turn hr hT hx).1, (h.slit_turn hr hT hx).2, (h.turn_turn hr hT hx).1⟩
      have hTC (x : F.piece m) (hx : F.base m x ∈ C) (hxV : x ∈ F.slitPart m r R₀) :
          F.base m (T x) ∈ C := by
        obtain ⟨-, h5, h6, h7⟩ := h.turn_turn hr hT hxV
        rcases hx with ⟨y, hy, hyx⟩ | hx
        · have h8 := hy.2
          rw [hyx] at h8
          exact absurd h8 (by simpa using ⟨hxV.1.trans hr.lt, hxV.2.1⟩)
        · refine .inr ⟨hb _, ?_⟩
          rw [RingHole.cutPart, Set.mem_ofPred_eq, h5, h6, h7]
          exact hx.2
      obtain ⟨N, hN, hNl, hNk⟩ := hW.exists_isCompact (RingHole.contMDiff_slit r ε R₀ R).continuous
        (fun x => h.mem_slitPart_of_le hr) hTV h4 hTC hb0
      have hC {q : ℂ × ℂ} (hq : q ∈ F.part) (h5 : q ∈ F.cutPart c₀ R₀ r ∨
          ∃ y ∈ M, F.IsTurned F₀ c₀ R₀ q (F₀.base m y)) : q ∈ C := by
        rcases h5 with h5 | ⟨y, hy, h5⟩
        · exact .inr ⟨hq, h5.1, h5.2.1, by linarith [h5.2.2]⟩
        by_cases h6 : |ringLog q| ≤ c₀ ∧ ‖q.2‖ ≤ R₀
        · exact .inr ⟨hq, h6.1, h6.2, (hρM y hy).trans_eq (h5.norm_eq h6.1 h6.2)⟩
        · refine .inl ⟨y, ⟨hy, ?_⟩, h5.eq_of_not h6⟩
          rw [h5.eq_of_not h6]
          exact (not_and_or.1 h6).imp (fun h7 => (not_le.1 h7).le) fun h7 => (not_le.1 h7).le
      refine ⟨N, hN, fun z hz hzM => ?_⟩
      rcases hW.exists_eq z with ⟨x, hx, rfl⟩ | ⟨x, hxV, hx, rfl⟩
      · refine hNl x (hC (hb x) ?_) (not_lt.1 fun h5 => ((hbt x h5).1 hx).not_ge hz) hx
        by_cases h5 : l x ∈ O
        · exact .inr ⟨_, hzM h5, hlT x hx h5⟩
        · exact .inl (by simpa using mt (hlO x hx).2 h5)
      · refine hNk x (hC (hb x) ?_) (not_lt.1 fun h5 => ((hbt x h5).2 hx).not_ge hz) hxV hx
        by_cases h5 : k x ∈ O
        · exact .inr ⟨_, hzM h5, hkT x hxV hx h5⟩
        · exact .inl (by simpa using mt (hkO x hxV hx).2 h5) }

end SlitFilling

namespace RingHole

variable {F F₀ : RingHole} {a : ℝ → ℂ} {φ : ℝ → ℝ} {ε c₀ c R₀ R : ℝ}

/-- If the function is not zero on the core, the covering is not empty. -/
theorem nonempty_piece {F : RingHole} (hF : F (1, 0) ≠ 0) (m : ℕ) : Nonempty (F.piece m) := by
  obtain ⟨x, -⟩ : (1, 0) ∈ range (F.base m) :=
    range_base.superset ⟨mem_ring.2 ⟨one_ne_zero, by simp [ringHeight]⟩, hF⟩
  exact ⟨x⟩

/-- **The covering of the ring with slits exists**, and all its maps. -/
theorem IsHalfBraid.nonempty_slitFilling (h : F.IsHalfBraid F₀ a φ ε c₀ c R₀ R) (m : ℕ) :
    Nonempty (SlitFilling F F₀ m) := by
  obtain ⟨r, hr⟩ := h.exists_isSlitRadius
  have h0 : ringLog (1, 0) = 0 := by simp [ringLog]
  have hc : |ringLog (1, 0)| < c := by
    rw [h0, abs_zero]
    exact h.length_pos.trans h.length_lt
  have hR : ‖((1, 0) : ℂ × ℂ).2‖ < R := by simpa using h.radius_pos.trans h.radius_lt
  have : Nonempty (F.piece m) := nonempty_piece (by
    rw [h.new_eq one_ne_zero hc hR]
    simpa using h.coeff_ne_zero _) m
  have : Nonempty (F₀.piece m) := nonempty_piece (by
    rw [h.old_eq one_ne_zero hc hR]
    simpa using h.coeff_ne_zero _) m
  obtain ⟨T, χ, W, l, k, hT, hχ, hχ0, hW⟩ := h.exists_isSlitSum hr m
  obtain ⟨O, hO, μ, hμ, hμT, hl, hk, hs⟩ := h.exists_cutMap hr hT hχ hχ0 hW
  obtain ⟨p, hp, hpS, hp1, hpb, hp2⟩ := exists_isPart_slitSum h hr hχ0 hW
  obtain ⟨e, he, ht, Φ, t, hΦ, hΦI, hlt, hkt, hts, hΦc⟩ := h.exists_torusEnd hr hT hχ hW
  exact ⟨a, φ, ε, c₀, c, R₀, R, r, h, hr, T, χ, W, l, k, hT, hχ, hχ0, hW, O, hO, μ, hμ, hμT,
    fun x hx => (hl x hx).1, fun x hx => (hl x hx).2, fun x hxV hx => (hk x hxV hx).1,
      fun x hxV hx => (hk x hxV hx).2, hs, p, hp, hpS, hp1, hpb, hp2, e, he, ht, Φ, t, hΦ, hΦI, hlt,
        hkt, hts, hΦc⟩

end RingHole

end FurtherProofs.PropertyP

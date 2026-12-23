/-
Two strands in the ring are turned about each other by half a turn.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.NormalTurn
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingPiece
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.LiftMap
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.PullbackFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.SlitSum

/-!
# Two strands in the ring

Let `y` be the logarithm of the modulus of `q.1`.  In a box around the core of the ring the holes
are two strands, the zeros of `q.2 ^ 2 + a y`.  They are exchanged by the half turn `q.2 ↦ -q.2`,
which lifts to the covering off the holes.  Other holes arise from these when the strands are turned
about each other by half a turn along the box.

The covering is cut along discs across the strands and glued so that the strands are exchanged when
one goes through a disc.

## Main definitions

* `FurtherProofs.PropertyP.RingHole.IsHalfBraid F₁ F₀ a φ ε c₀ c R₀ R`: the holes of `F₀` are
  those of `F₁`, turned by the angle `φ`.
* `FurtherProofs.PropertyP.RingHole.slit`: a function which is positive on discs across the
  strands.
* `FurtherProofs.PropertyP.RingHole.IsTurnOn`: the half turn on the covering.

## Main results

* `FurtherProofs.PropertyP.RingHole.IsHalfBraid.exists_isSlitSum`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-- The logarithm of the modulus of the first coordinate. -/
def ringLog (q : ℂ × ℂ) : ℝ := Real.log ‖q.1‖

namespace RingHole

variable (F : RingHole) (m : ℕ)

/-- **The strands of `F₁` are turned by half a turn.**  In the box `|y| < c`, `‖q.2‖ < R` the holes
are two strands.  Those of `F₀` are turned by the angle `φ y`, which is constant off the smaller box
`|y| ≤ c₀`, `‖q.2‖ ≤ R₀`.  Off the smaller box the holes agree. -/
structure IsHalfBraid (F₁ F₀ : RingHole) (a : ℝ → ℂ) (φ : ℝ → ℝ) (ε c₀ c R₀ R : ℝ) : Prop where
  length_pos : 0 < c₀
  length_lt : c₀ < c
  radius_pos : 0 < R₀
  radius_lt : R₀ < R
  sq_add_sq_le : c ^ 2 + R ^ 2 ≤ 4
  contDiff_coeff : ContDiff ℝ ∞ a
  contDiff_angle : ContDiff ℝ ∞ φ
  coeff_ne_zero (y : ℝ) : a y ≠ 0
  norm_coeff_lt {y : ℝ} : |y| ≤ c₀ → ‖a y‖ < R₀ ^ 2
  sign_eq : ε = 1 ∨ ε = -1
  angle_left {y : ℝ} : y ≤ -c₀ → φ y = 0
  angle_right {y : ℝ} : c₀ ≤ y → φ y = ε * Real.pi
  new_eq {q : ℂ × ℂ} : q.1 ≠ 0 → |ringLog q| < c → ‖q.2‖ < R → F₁ q = q.2 ^ 2 + a (ringLog q)
  old_eq {q : ℂ × ℂ} : q.1 ≠ 0 → |ringLog q| < c → ‖q.2‖ < R →
    F₀ q = q.2 ^ 2 + Complex.exp (φ (ringLog q) * Complex.I) ^ 2 * a (ringLog q)
  exists_root : ∃ k : ℂ × ℂ → ℂ,
    ContinuousOn k {q | q ∈ ring 3 ∧ ¬(|ringLog q| ≤ c₀ ∧ ‖q.2‖ ≤ R₀)} ∧
    (∀ q ∈ ring 3, ¬(|ringLog q| ≤ c₀ ∧ ‖q.2‖ ≤ R₀) → k q ≠ 0 ∧ F₀ q = k q ^ 2 * F₁ q) ∧
    ∀ q, q.1 ≠ 0 → c₀ < |ringLog q| → |ringLog q| < c → ‖q.2‖ < R → k q = 1

/-- The square roots on the covering. -/
def root : Fin 2 → F.piece m → ℂ := (F.isLabelling m).root finrank_ring isLocalFrameOn_ringFrame

theorem continuous_root (i : Fin 2) : Continuous (F.root m i) := IsLabelling.continuous_root i

/-- A function of the second coordinate which is one for `‖q.2‖ ≤ R₀` and zero for `R ≤ ‖q.2‖`. -/
def discCut (R₀ R : ℝ) (q : ℂ × ℂ) : ℝ :=
  Real.smoothTransition ((R ^ 2 - ‖q.2‖ ^ 2) / (R ^ 2 - R₀ ^ 2))

/-- This function is positive or zero on the discs `y = 0`, `‖F q‖ ≤ r` across the strands and
nowhere else. -/
def slit (r ε R₀ R : ℝ) (x : F.piece m) : ℂ :=
  ⟨discCut R₀ R (F.base m x) * (r - ‖F (F.base m x)‖ + 1) - 1, -(ε * ringLog (F.base m x))⟩

/-- A neighbourhood of the slits. -/
def slitPart (r R₀ : ℝ) : Set (F.piece m) :=
  {x | |ringLog (F.base m x)| < 2 * r ∧ ‖(F.base m x).2‖ < R₀ ∧ ‖F (F.base m x)‖ < 2 * r}

/-- The map `T` is the half turn `q.2 ↦ -q.2` on the set `V`, and it changes the sign of the root of
`F`. -/
def IsTurnOn (T : F.piece m → F.piece m) (V : Set (F.piece m)) : Prop :=
  ∀ x ∈ V, F.base m (T x) = ((F.base m x).1, -(F.base m x).2) ∧
    F.root m 0 (T x) = -F.root m 0 x ∧ F.root m 1 (T x) = F.root m 1 x

/-- The slits are so small that on their neighbourhood the two square roots of `F q - a y` are
smooth functions. -/
structure IsSlitRadius (a : ℝ → ℂ) (c R r : ℝ) : Prop where
  pos : 0 < r
  lt : 2 * r < c
  norm_sub_lt {y : ℝ} : |y| ≤ 2 * r → ‖a y - a 0‖ + 3 * r < ‖a 0‖
  norm_lt {y : ℝ} : |y| ≤ c → ‖a y‖ + 3 * r < R ^ 2

variable {F m} {F₀ : RingHole} {a : ℝ → ℂ} {φ : ℝ → ℝ} {ε c₀ c R₀ R r : ℝ}

theorem IsHalfBraid.exists_isSlitRadius (h : F.IsHalfBraid F₀ a φ ε c₀ c R₀ R) :
    ∃ r, IsSlitRadius a c₀ R₀ r := by
  have ha := h.contDiff_coeff.continuous
  have h0 := norm_pos_iff.2 (h.coeff_ne_zero 0)
  obtain ⟨y, hy, hy'⟩ := (isCompact_Icc (a := -c₀) (b := c₀)).exists_isMaxOn
    (nonempty_Icc.2 (by linarith [h.length_pos])) ha.norm.continuousOn
  have h1 := h.norm_coeff_lt (abs_le.2 hy)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuous_iff.1 ha 0 (‖a 0‖ / 2) (half_pos h0)
  obtain ⟨r, hr, hr1⟩ : ∃ r > 0, r ≤ c₀ / 4 ∧ r ≤ δ / 4 ∧ r ≤ ‖a 0‖ / 8 ∧
      r ≤ (R₀ ^ 2 - ‖a y‖) / 4 :=
    ⟨min (min (c₀ / 4) (δ / 4)) (min (‖a 0‖ / 8) ((R₀ ^ 2 - ‖a y‖) / 4)), lt_min (lt_min
      (by linarith [h.length_pos]) (by linarith)) (lt_min (by linarith) (by linarith)),
        (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
          (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨r, hr, by linarith [h.length_pos], fun {x} hx => ?_, fun {x} hx => ?_⟩
  · have h2 := hδ' x (by
      rw [Real.dist_eq, sub_zero]
      linarith)
    rw [dist_eq_norm] at h2
    linarith
  · have h2 : ‖a x‖ ≤ ‖a y‖ := hy' (abs_le.1 hx)
    linarith

/-- The half turn turns the frame by half a turn. -/
theorem IsTurnOn.isHalfTurn {T : F.piece m → F.piece m} {V : Set (F.piece m)}
    (hT : F.IsTurnOn m T V) (hV : IsOpen V) (hVG : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V, g • x ∈ V)
    (hVT : MapsTo T V V) : Piece.IsHalfTurn unitI T V := by
  let L : ℂ × ℂ →L[ℝ] ℂ × ℂ := (ContinuousLinearMap.fst ℝ ℂ ℂ).prod (-ContinuousLinearMap.snd ℝ ℂ ℂ)
  have hb : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ × ℂ) ∞ (F.base m) := IsLabelling.contMDiff_base
  have hTL : EqOn (fun x => F.base m (T x)) (L ∘ F.base m) V := fun x hx => (hT x hx).1
  have hTs : ContMDiffOn (𝓡 4) (𝓡 4) ∞ T V := by
    refine IsLabelling.contMDiffOn_of_root hV ((L.contDiff.comp_contMDiff hb).contMDiffOn.congr hTL)
      (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · exact (IsLabelling.continuous_root 0).neg.continuousOn.congr fun x hx => (hT x hx).2.1
    · exact (IsLabelling.continuous_root 1).continuousOn.congr fun x hx => (hT x hx).2.2
  refine ⟨hV, fun g x => hVG g x, hVT, hTs, fun g x hx => ?_, fun {x} hx => ?_, fun i x hx => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hT _ (hVG g x hx)
    obtain ⟨h4, h5, h6⟩ := hT x hx
    refine IsLabelling.ext (h1.trans ?_) (Fin.forall_fin_two.2 ⟨h2.trans ?_, h3.trans ?_⟩)
    · exact (congrArg L (IsLabelling.base_smul g x)).trans (h4.symm.trans
        (IsLabelling.base_smul g (T x)).symm)
    · refine (congrArg Neg.neg (IsLabelling.root_smul g 0 x)).trans (Eq.trans ?_
        (IsLabelling.root_smul g 0 (T x)).symm)
      rw [← mul_neg]
      exact congrArg _ h5.symm
    · exact (IsLabelling.root_smul g 1 x).trans ((congrArg _ h6.symm).trans
        (IsLabelling.root_smul g 1 (T x)).symm)
  · obtain ⟨h1, h2, h3⟩ := hT _ (hVT hx)
    obtain ⟨h4, h5, h6⟩ := hT x hx
    refine IsLabelling.ext (h1.trans ?_) (Fin.forall_fin_two.2 ⟨h2.trans ?_, h3.trans h6⟩)
    · rw [h4]
      exact Prod.ext rfl (neg_neg _)
    · rw [h5]
      exact neg_neg _
  · refine mfderiv_eq_sum_of_comp (IsLabelling.isLocalDiffeomorph_base (T x)) (fun k =>
      IsLabelling.mfderiv_base_frame k _) ((hTs.contMDiffAt (hV.mem_nhds hx)).mdifferentiableAt
        (by simp)) (hTL.eventuallyEq_of_mem (hV.mem_nhds hx)) ?_
    refine (mfderiv_comp_apply x (L.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp))
      (hb.mdifferentiableAt (by simp)) _).trans ?_
    have h1 : mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) L (F.base m x) = L := by
      rw [mfderiv_eq_fderiv, L.fderiv]
    refine (congrArg₂ (fun (A : ℂ × ℂ →L[ℝ] ℂ × ℂ) (v : ℂ × ℂ) => A v) h1
      (IsLabelling.mfderiv_base_frame i x)).trans ?_
    rw [sum_smul_ringFrame]
    change ((ringFrame i (F.base m x) : ℂ × ℂ).1, -(ringFrame i (F.base m x) : ℂ × ℂ).2) = _
    fin_cases i <;> simp [ringFrame, pairTurn, leftMatrix, rightMatrix, unitI, Matrix.mul_apply,
      Fin.sum_univ_four, Complex.ext_iff]

theorem contDiff_discCut (R₀ R : ℝ) : ContDiff ℝ ∞ (discCut R₀ R) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_snd.norm_sq ℝ)).div_const _)

theorem contMDiff_slit (r ε R₀ R : ℝ) : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ (F.slit m r ε R₀ R) := fun x => by
  have hx : F.base m x ∈ F.part := IsLabelling.base_mem x
  have h1 : ContDiffAt ℝ ∞ (fun q => ‖F q‖) (F.base m x) :=
    (F.contDiffOn.contDiffAt ((isOpen_ring 3).mem_nhds hx.1)).norm ℝ hx.2
  have h2 : ContDiffAt ℝ ∞ (fun q => (⟨discCut R₀ R q * (r - ‖F q‖ + 1) - 1, -(ε * ringLog q)⟩ : ℂ))
      (F.base m x) := Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp (F.base m x)
    ((((contDiff_discCut R₀ R).contDiffAt.mul ((contDiffAt_const.sub h1).add
      contDiffAt_const)).sub contDiffAt_const).prodMk (contDiffAt_const.mul
        (contDiffOn_log_norm.contDiffAt ((isOpen_ne_fun continuous_fst continuous_const).mem_nhds
          hx.1.1))).neg)
  exact h2.comp_contMDiffAt (IsLabelling.contMDiff_base x)

theorem discCut_of_le {R₀ R : ℝ} {q : ℂ × ℂ} (h : 0 < R₀) (hR : R₀ < R) (hq : ‖q.2‖ ≤ R₀) :
    discCut R₀ R q = 1 := by
  refine Real.smoothTransition.one_of_one_le ((one_le_div ?_).2 ?_)
  · nlinarith
  · nlinarith [norm_nonneg q.2]

theorem discCut_of_ge {R₀ R : ℝ} {q : ℂ × ℂ} (h : 0 < R₀) (hR : R₀ < R) (hq : R ≤ ‖q.2‖) :
    discCut R₀ R q = 0 := by
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ ?_)
  · nlinarith [norm_nonneg q.2]
  · nlinarith

section Slit

variable (h : F.IsHalfBraid F₀ a φ ε c₀ c R₀ R) (hr : IsSlitRadius a c₀ R₀ r)
include h hr

/-- Near the strands one is in the smaller box. -/
theorem IsHalfBraid.norm_snd_lt {q : ℂ × ℂ} (hq : q.1 ≠ 0) (hy : |ringLog q| ≤ c₀)
    (hqR : ‖q.2‖ < R) (hF : ‖F q‖ ≤ 3 * r) : ‖q.2‖ < R₀ := by
  have h1 := h.new_eq hq (hy.trans_lt h.length_lt) hqR
  have h2 : ‖q.2 ^ 2‖ ≤ ‖F q‖ + ‖a (ringLog q)‖ := by
    rw [h1]
    exact norm_le_add_norm_add _ _
  rw [norm_pow] at h2
  have h3 := hr.norm_lt hy
  exact lt_of_pow_lt_pow_left₀ 2 h.radius_pos.le (by linarith)

omit hr in
theorem IsHalfBraid.slit_eq {x : F.piece m} (hx : ‖(F.base m x).2‖ ≤ R₀) :
    F.slit m r ε R₀ R x = ⟨r - ‖F (F.base m x)‖, -(ε * ringLog (F.base m x))⟩ := by
  rw [slit, discCut_of_le h.radius_pos h.radius_lt hx]
  congr 1
  ring

/-- The slits are discs. -/
theorem IsHalfBraid.neg_slit_mem_iff {x : F.piece m} : -F.slit m r ε R₀ R x ∈ Complex.slitPlane ↔
    ¬(ringLog (F.base m x) = 0 ∧ ‖(F.base m x).2‖ < R₀ ∧ ‖F (F.base m x)‖ ≤ r) := by
  have hx : F.base m x ∈ F.part := IsLabelling.base_mem x
  have hε : ε ≠ 0 := by
    rcases h.sign_eq with rfl | rfl <;> norm_num
  rw [← not_iff_not, not_not, Complex.mem_slitPlane_iff, not_or, not_not, not_lt, Complex.neg_im,
    neg_eq_zero, Complex.neg_re, neg_nonpos]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : ringLog (F.base m x) = 0 := (mul_eq_zero.1 (neg_eq_zero.1 h2)).resolve_left hε
    have h4 : 0 ≤ discCut R₀ R (F.base m x) * (r - ‖F (F.base m x)‖ + 1) - 1 := h1
    have h5 : 0 ≤ discCut R₀ R (F.base m x) := Real.smoothTransition.nonneg _
    have h6 : discCut R₀ R (F.base m x) ≤ 1 := Real.smoothTransition.le_one _
    have h7 : ‖(F.base m x).2‖ < R := by
      by_contra! h7
      rw [discCut_of_ge h.radius_pos h.radius_lt h7] at h4
      linarith
    have h8 : ‖F (F.base m x)‖ ≤ r := by
      by_contra! h8
      rcases h5.eq_or_lt with h9 | h9
      · rw [← h9] at h4
        linarith
      · linarith [mul_pos h9 (sub_pos.2 h8)]
    exact ⟨h3, h.norm_snd_lt hr hx.1.1 (by rw [h3, abs_zero]; exact h.length_pos.le) h7
      (by linarith [hr.pos]), h8⟩
  · rintro ⟨h1, h2, h3⟩
    rw [h.slit_eq h2.le]
    exact ⟨sub_nonneg.2 h3, by simp [h1]⟩

/-- **The sum along the slits.** -/
theorem IsHalfBraid.exists_isSlitSum (m : ℕ) : ∃ (T : F.piece m → F.piece m) (χ : F.piece m → ℝ)
    (W : Piece (Fin 2 → ℤˣ) pairTwist) (l k : F.piece m → W), F.IsTurnOn m T (F.slitPart m r R₀) ∧
      (∀ x ∈ F.slitPart m r R₀, χ x = 1) ∧ (∀ x, 4 < ringHeight (F.base m x) → χ x = 0) ∧
      Piece.IsSlitSum unitI T (F.slit m r ε R₀ R) χ (F.slitPart m r R₀) l k := by
  have hb : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ × ℂ) ∞ (F.base m) := IsLabelling.contMDiff_base
  have hb1 (x : F.piece m) : F.base m x ∈ F.part := IsLabelling.base_mem x
  have hlog : Continuous fun x => ringLog (F.base m x) :=
    (contDiffOn_log_norm.continuousOn.comp_continuous hb.continuous fun x => (hb1 x).1.1)
  have hF : Continuous fun x => ‖F (F.base m x)‖ :=
    (F.contDiffOn.continuousOn.comp_continuous hb.continuous fun x => (hb1 x).1).norm
  have hV : IsOpen (F.slitPart m r R₀) := (isOpen_lt hlog.abs continuous_const).inter
    ((isOpen_lt hb.continuous.snd.norm continuous_const).inter (isOpen_lt hF continuous_const))
  have hR := h.radius_pos
  have hR' := h.radius_lt
  have hc := h.length_pos
  have hr0 := hr.pos
  have hr1 := hr.lt
  -- points
  have hpt (v : ℂ) (hv : ‖v‖ < R₀) (hv0 : v ^ 2 + a 0 ≠ 0) : ∃ x : F.piece m,
      F.base m x = (1, v) ∧ F (F.base m x) = v ^ 2 + a 0 := by
    have h1 : F (1, v) = v ^ 2 + a 0 := by
      rw [h.new_eq one_ne_zero (by simpa [ringLog] using hc.trans h.length_lt) (hv.trans hR')]
      simp [ringLog]
    have h2 : ((1, v) : ℂ × ℂ) ∈ F.part := by
      refine ⟨mem_ring.2 ⟨one_ne_zero, ?_⟩, by rwa [h1]⟩
      have h3 := h.sq_add_sq_le
      simp only [ringHeight, norm_one, Real.log_one]
      nlinarith [norm_nonneg v, sq_nonneg c]
    obtain ⟨x, hx⟩ : (1, v) ∈ range (F.base m) := (F.isLabelling m).range_base.superset h2
    exact ⟨x, hx, by rw [hx, h1]⟩
  obtain ⟨x₀, hx₀, hx₀'⟩ := hpt 0 (by simpa using hR) (by simpa using h.coeff_ne_zero 0)
  have : Nonempty ((F.isLabelling m).piece finrank_ring isLocalFrameOn_ringFrame) := ⟨x₀⟩
  -- the half turn
  have hneg {x : F.piece m} (hx : x ∈ F.slitPart m r R₀) :
      F ((F.base m x).1, -(F.base m x).2) = F (F.base m x) := by
    have h1 := (hx.1.trans hr1).trans h.length_lt
    refine (h.new_eq (q := ((F.base m x).1, -(F.base m x).2)) (hb1 x).1.1 h1
      ((norm_neg _).trans_lt (hx.2.1.trans hR'))).trans (Eq.trans ?_
        (h.new_eq (hb1 x).1.1 h1 (hx.2.1.trans hR')).symm)
    simp [ringLog]
  obtain ⟨T, hT⟩ : ∃ T : F.piece m → F.piece m, F.IsTurnOn m T (F.slitPart m r R₀) := by
    obtain ⟨T, -, hT⟩ := IsLabelling.exists_lift (hA := F.isLabelling m) (hE := finrank_ring)
      (he := isLocalFrameOn_ringFrame) hV (g := fun x => ((F.base m x).1, -(F.base m x).2))
      (ρ := ![fun x => -F.root m 0 x, F.root m 1]) ((contDiff_fst.prodMk
        contDiff_snd.neg).comp_contMDiff hb).contMDiffOn (fun x hx =>
          ⟨by simpa [mem_ring, ringHeight] using (hb1 x).1, (hneg hx).trans_ne (hb1 x).2⟩)
      (Fin.forall_fin_two.2 ⟨(F.continuous_root m 0).neg.continuousOn,
        (F.continuous_root m 1).continuousOn⟩) (Fin.forall_fin_two.2 ⟨fun x hx => by
          refine (neg_sq _).trans ((IsLabelling.root_sq 0 x).trans ?_)
          exact congrArg (_ * ·) (hneg hx).symm, fun x hx => IsLabelling.root_sq 1 x⟩)
    exact ⟨T, fun x hx => ⟨(hT x hx).1, (hT x hx).2 0, (hT x hx).2 1⟩⟩
  have hTF {x : F.piece m} (hx : x ∈ F.slitPart m r R₀) : F (F.base m (T x)) = F (F.base m x) :=
    (congrArg F (hT x hx).1).trans (hneg hx)
  have hTL {x : F.piece m} (hx : x ∈ F.slitPart m r R₀) :
      ringLog (F.base m (T x)) = ringLog (F.base m x) := by
    rw [(hT x hx).1]
    rfl
  have hT2 {x : F.piece m} (hx : x ∈ F.slitPart m r R₀) :
      ‖(F.base m (T x)).2‖ = ‖(F.base m x).2‖ := by
    rw [(hT x hx).1, norm_neg]
  have hbG (g : Fin 2 → ℤˣ) (x : F.piece m) : F.base m (g • x) = F.base m x :=
    IsLabelling.base_smul g x
  have hTT := hT.isHalfTurn hV (fun g x hx => by
      rw [slitPart, Set.mem_ofPred_eq, hbG]
      exact hx) fun x hx => by
    rw [slitPart, Set.mem_ofPred_eq, hTF hx, hTL hx, hT2 hx]
    exact hx
  -- the cut-off
  let χ (q : ℂ × ℂ) : ℝ :=
    discCut R₀ R q * Real.smoothTransition ((c ^ 2 - ringLog q ^ 2) / (c ^ 2 - c₀ ^ 2))
  have hχ : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ fun x => χ (F.base m x) := fun x =>
    ((contDiff_discCut R₀ R).contDiffAt.mul (Real.smoothTransition.contDiff.contDiffAt.comp _
      ((contDiffAt_const.sub ((contDiffOn_log_norm.contDiffAt ((isOpen_ne_fun continuous_fst
        continuous_const).mem_nhds (hb1 x).1.1)).pow 2)).div_const _))).comp_contMDiffAt (hb x)
  have hc' := h.length_lt
  have hcl : {x | x ∈ F.slitPart m r R₀ ∧ |(F.slit m r ε R₀ R x).im| ≤ (F.slit m r ε R₀ R x).re} =
      {x | ‖(F.base m x).2‖ ≤ R₀ ∧ |ringLog (F.base m x)| ≤ r - ‖F (F.base m x)‖} := by
    have h1 {x : F.piece m} (hx : ‖(F.base m x).2‖ ≤ R₀) :
        |(F.slit m r ε R₀ R x).im| = |ringLog (F.base m x)| ∧
          (F.slit m r ε R₀ R x).re = r - ‖F (F.base m x)‖ := by
      rw [h.slit_eq hx]
      refine ⟨?_, rfl⟩
      rcases h.sign_eq with rfl | rfl <;> simp
    ext x
    refine ⟨fun ⟨hx, hx'⟩ => ⟨hx.2.1.le, ?_⟩, fun ⟨hx, hx'⟩ => ?_⟩
    · rwa [(h1 hx.2.1.le).1, (h1 hx.2.1.le).2] at hx'
    · have h2 := (abs_nonneg _).trans hx'
      have h3 := norm_nonneg (F (F.base m x))
      refine ⟨⟨by linarith, h.norm_snd_lt hr (hb1 x).1.1 (by linarith) (hx.trans_lt hR')
        (by linarith), by linarith⟩, ?_⟩
      rwa [(h1 hx).1, (h1 hx).2]
  have ha0 : 3 * r < ‖a 0‖ := by simpa using hr.norm_sub_lt (y := 0) (by simpa using hr0.le)
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_eq_mul_self ((r / 2 : ℝ) - a 0)
  have hv1 : v ^ 2 + a 0 = (r / 2 : ℝ) := by rw [sq, ← hv, sub_add_cancel]
  have hv2 : ‖v‖ < R₀ := by
    refine lt_of_pow_lt_pow_left₀ 2 hR.le ?_
    rw [← norm_pow, sq, ← hv]
    refine (norm_sub_le _ _).trans_lt ?_
    have h1 := hr.norm_lt (y := 0) (by simpa using hc.le)
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  obtain ⟨y₀, hy₀, hy₀'⟩ := hpt v hv2 (by
    rw [hv1]
    exact_mod_cast (half_pos hr0).ne')
  have hχ1 : ∀ x ∈ F.slitPart m r R₀, χ (F.base m x) = 1 := fun x hx => by
    have h1 : discCut R₀ R (F.base m x) = 1 := discCut_of_le hR hR' hx.2.1.le
    simp only [χ, h1, one_mul]
    refine Real.smoothTransition.one_of_one_le ((one_le_div ?_).2 ?_)
    · nlinarith
    · have h2 := hx.1
      nlinarith [abs_nonneg (ringLog (F.base m x)), sq_abs (ringLog (F.base m x))]
  obtain ⟨W, l, k, hW⟩ := hTT.exists_isSlitSum unitI_mul_self (h := F.slit m r ε R₀ R)
    (contMDiff_slit r ε R₀ R) (fun g x => by simp only [slit, hbG]) (fun x hx => by
      simp only [slit, discCut, hTF hx, hTL hx, hT2 hx]) (by
      rw [hcl]
      exact (isClosed_le hb.continuous.snd.norm continuous_const).inter (isClosed_le hlog.abs
        (continuous_const.sub hF))) hχ (fun g x => congrArg χ (hbG g x)) hχ1
    (x₀ := x₀) ((h.neg_slit_mem_iff hr).2 fun ⟨_, _, h1⟩ => by
      rw [hx₀'] at h1
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at h1
      linarith) (y₀ := y₀) (by
      have h1 : ‖F (F.base m y₀)‖ = r / 2 := by
        rw [hy₀', hv1, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have h2 : ringLog (F.base m y₀) = 0 := by simp [hy₀, ringLog]
      have h3 : ‖(F.base m y₀).2‖ < R₀ := by rwa [hy₀]
      refine ⟨⟨by rw [h2, abs_zero]; linarith, h3, by linarith⟩, ?_⟩
      rw [h.slit_eq h3.le, Complex.mem_slitPlane_iff]
      left
      show 0 < r - ‖F (F.base m y₀)‖
      linarith)
  refine ⟨T, fun x => χ (F.base m x), W, l, k, hT, hχ1, fun x hx => ?_, hW⟩
  by_cases h1 : R ≤ ‖(F.base m x).2‖
  · exact mul_eq_zero_of_left (discCut_of_ge hR hR' h1) _
  · refine mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg ?_ ?_))
    · have h2 : 4 < ringLog (F.base m x) ^ 2 + ‖(F.base m x).2‖ ^ 2 := hx
      have h3 := h.sq_add_sq_le
      nlinarith [norm_nonneg (F.base m x).2, not_le.1 h1]
    · nlinarith

end Slit

end RingHole

end FurtherProofs.PropertyP

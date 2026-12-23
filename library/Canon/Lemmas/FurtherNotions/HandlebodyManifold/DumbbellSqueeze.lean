/-
The half-space of dimension four is squeezed into a neighbourhood of the standard 1-handle.
-/
import Mathlib.Geometry.Manifold.SmoothApprox
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.Body
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.Dumbbell
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.FibreSqueeze

/-!
# The half-space in a neighbourhood of the standard 1-handle

The two feet of the standard 1-handle with the segment between them meet the fibres over the axis in
half-balls round the axis.  So the half-space is squeezed into a given neighbourhood of them, first
along the axis and then in the fibres.

## Main results

* `FurtherNotions.RelativeHandlebody.exists_squeeze_dumbbell`: such a squeeze, which is the identity
  near the feet and the segment.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The coordinate on the axis and the other three. -/
def axisSplit : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] ℝ × Space :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 1)).toContinuousLinearEquiv.trans split

/-- The coordinates of a point. -/
theorem axisSplit_apply (x : EuclideanSpace ℝ (Fin 4)) :
    axisSplit x = (x 1, !₂[x 0, x 2, x 3]) :=
  Prod.ext rfl (PiLp.ext fun i => by fin_cases i <;> rfl)

/-- The first coordinate of the half-space is one of those beside the axis. -/
theorem axisSplit_symm_apply_zero (q : ℝ × Space) : axisSplit.symm q 0 = q.2 0 := by
  have h := congrArg (fun q => q.2 0) (axisSplit_apply (axisSplit.symm q))
  rw [axisSplit.apply_symm_apply] at h
  exact h.symm

/-- The square of the radius of the fibre of the standard 1-handle over a point of its axis. -/
def dumbbellProfile (t : ℝ) : ℝ :=
  max 0 ((8 / 15) ^ 2 - (|t| - 17 / 15) ^ 2)

/-- The norm in the coordinates along the axis and beside it. -/
theorem norm_sq_eq_axisSplit (x : EuclideanSpace ℝ (Fin 4)) :
    ‖x‖ ^ 2 = (axisSplit x).1 ^ 2 + ‖(axisSplit x).2‖ ^ 2 := by
  rw [axisSplit_apply]
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  ring

/-- The standard 1-handle in the coordinates along the axis and beside it. -/
theorem mem_dumbbell_one_iff {x : EuclideanHalfSpace 4} :
    x ∈ dumbbell 1 ↔ |(axisSplit x.1).1| ≤ 5 / 3 ∧
      ‖(axisSplit x.1).2‖ ^ 2 ≤ dumbbellProfile (axisSplit x.1).1 := by
  have hn : ‖(axisSplit x.1).2‖ ^ 2 = x.1 0 ^ 2 + x.1 2 ^ 2 + x.1 3 ^ 2 := by
    rw [axisSplit_apply]
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have hv' (v : EuclideanHalfSpace 4) :
      ‖v.1‖ ^ 2 = v.1 0 ^ 2 + v.1 1 ^ 2 + v.1 2 ^ 2 + v.1 3 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  rw [hn, axisSplit_apply, dumbbellProfile]
  constructor
  · rintro (⟨b, v, hv, rfl⟩ | ⟨t, ht, rfl⟩)
    · have h1 := hv' v
      have h2 : ‖v.1‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hv
      have h3 : |v.1 1| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
      have h4 : |(modelFoot b v).1 1| = 17 / 15 - 8 / 15 * v.1 1 := by
        change |(if b then (1 : ℝ) else -1) * (17 / 15 - 8 / 15 * v.1 1)| = _
        rw [abs_mul, abs_of_nonneg (a := 17 / 15 - 8 / 15 * v.1 1) (by linarith [abs_le.1 h3])]
        cases b <;> simp
      refine ⟨h4.trans_le (by linarith [abs_le.1 h3]), le_max_of_le_right ?_⟩
      change (8 / 15 * v.1 0) ^ 2 + (8 / 15 * v.1 2) ^ 2 + (8 / 15 * v.1 3) ^ 2 ≤
        (8 / 15) ^ 2 - (|(modelFoot b v).1 1| - 17 / 15) ^ 2
      rw [h4]
      nlinarith
    · exact ⟨(abs_le.2 ht).trans (by norm_num), le_max_of_le_left (by simp [beside])⟩
  · rintro ⟨h1, h2⟩
    replace h1 : |x.1 1| ≤ 5 / 3 := h1
    replace h2 : x.1 0 ^ 2 + x.1 2 ^ 2 + x.1 3 ^ 2 ≤
      max 0 ((8 / 15) ^ 2 - (|x.1 1| - 17 / 15) ^ 2) := h2
    rcases le_or_gt 0 ((8 / 15) ^ 2 - (|x.1 1| - 17 / 15) ^ 2 : ℝ) with h | h
    · rw [max_eq_right h] at h2
      refine Or.inl ⟨decide (0 ≤ x.1 1), ⟨!₂[15 / 8 * x.1 0, 17 / 8 - 15 / 8 * |x.1 1|,
        15 / 8 * x.1 2, 15 / 8 * x.1 3], mul_nonneg (by norm_num) x.2⟩, ?_, ?_⟩
      · refine (sq_le_one_iff₀ (norm_nonneg _)).1 ((hv' _).trans_le ?_)
        change (15 / 8 * x.1 0) ^ 2 + (17 / 8 - 15 / 8 * |x.1 1|) ^ 2 + (15 / 8 * x.1 2) ^ 2 +
          (15 / 8 * x.1 3) ^ 2 ≤ 1
        nlinarith
      · refine Subtype.ext (PiLp.ext fun i => ?_)
        fin_cases i
        · exact (by ring : 8 / 15 * (15 / 8 * x.1 0) = x.1 0)
        · change (if decide (0 ≤ x.1 1) then (1 : ℝ) else -1) *
            (17 / 15 - 8 / 15 * (17 / 8 - 15 / 8 * |x.1 1|)) = x.1 1
          rcases le_or_gt 0 (x.1 1) with h3 | h3
          · rw [abs_of_nonneg h3, decide_eq_true h3, if_pos rfl]
            ring
          · rw [abs_of_neg h3, decide_eq_false h3.not_ge, if_neg Bool.false_ne_true]
            ring
        · exact (by ring : 8 / 15 * (15 / 8 * x.1 2) = x.1 2)
        · exact (by ring : 8 / 15 * (15 / 8 * x.1 3) = x.1 3)
    · rw [max_eq_left h.le] at h2
      refine Or.inr ⟨x.1 1, abs_le.1 (by nlinarith), Subtype.ext (PiLp.ext fun i => ?_)⟩
      fin_cases i
      · exact (pow_eq_zero_iff two_ne_zero).1 (by nlinarith : (x.1 0) ^ 2 = 0) |>.symm
      · rfl
      · exact (pow_eq_zero_iff two_ne_zero).1 (by nlinarith : (x.1 2) ^ 2 = 0) |>.symm
      · exact (pow_eq_zero_iff two_ne_zero).1 (by nlinarith : (x.1 3) ^ 2 = 0) |>.symm

/-- The radius of the fibres is continuous. -/
theorem continuous_dumbbellProfile : Continuous dumbbellProfile := by
  unfold dumbbellProfile
  fun_prop

/-- A neighbourhood of the standard 1-handle contains the points that are near it in the coordinates
along the axis and beside it. -/
theorem exists_pos_forall_mem_of_dumbbell_subset {V : Set (EuclideanHalfSpace 4)} (hV : IsOpen V)
    (h : dumbbell 1 ⊆ V) : ∃ η > 0, ∀ x : EuclideanHalfSpace 4, |(axisSplit x.1).1| < 5 / 3 + η →
      ‖(axisSplit x.1).2‖ ^ 2 < dumbbellProfile (axisSplit x.1).1 + η → x ∈ V := by
  let φ : EuclideanHalfSpace 4 → ℝ := fun x => max (|(axisSplit x.1).1| - 5 / 3)
    (‖(axisSplit x.1).2‖ ^ 2 - dumbbellProfile (axisSplit x.1).1)
  have hφ : Continuous φ := by
    have := continuous_dumbbellProfile
    fun_prop
  obtain ⟨η, hη, hK⟩ := ((isCompact_halfBall 3).diff hV).exists_forall_le' hφ.continuousOn
    (a := 0) fun x hx => by
      by_contra hx'
      exact hx.2 (h (mem_dumbbell_one_iff.2 (by simpa [φ] using hx')))
  refine ⟨min η (1 / 3), lt_min hη (by norm_num), fun x h1 h2 => ?_⟩
  by_contra hx
  have h3 : dumbbellProfile (axisSplit x.1).1 ≤ 1 / 3 :=
    max_le (by norm_num) (by nlinarith [sq_nonneg (|(axisSplit x.1).1| - 17 / 15)])
  have h4 : ‖x.1‖ ≤ 3 := by
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 ?_
    rw [norm_sq_eq_axisSplit, ← sq_abs (axisSplit x.1).1]
    nlinarith [abs_nonneg (axisSplit x.1).1, min_le_right η (1 / 3)]
  exact (hK x ⟨h4, hx⟩).not_gt
    (max_lt (by linarith [min_le_left η (1 / 3)]) (by linarith [min_le_left η (1 / 3)]))

/-- **The half-space is squeezed into a neighbourhood of the standard 1-handle.** -/
theorem exists_squeeze_dumbbell {V : Set (EuclideanHalfSpace 4)} (hV : IsOpen V)
    (h : dumbbell 1 ⊆ V) : ∃ e : EuclideanHalfSpace 4 → EuclideanHalfSpace 4,
      IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ e ∧ Injective e ∧ (∀ x, e x ∈ V) ∧
      ∀ᶠ x in 𝓝ˢ (dumbbell 1), e x = x := by
  obtain ⟨η, hη, hV⟩ := exists_pos_forall_mem_of_dumbbell_subset hV h
  obtain ⟨g, hg, hgp, -⟩ := (continuous_dumbbellProfile.add_const (η / 4)).exists_contDiff_approx ⊤
    (ε := fun _ => η / 4) continuous_const fun _ => by positivity
  have hg1 (t : ℝ) : dumbbellProfile t < g t := by
    linarith [(abs_lt.1 (Real.dist_eq _ _ ▸ hgp t)).1]
  have hg2 (t : ℝ) : g t + η / 2 < dumbbellProfile t + η := by
    linarith [(abs_lt.1 (Real.dist_eq _ _ ▸ hgp t)).2]
  have hg0 (t : ℝ) : 0 < g t := (le_max_left _ _).trans_lt (hg1 t)
  have hgη (t : ℝ) : g t < g t + η / 2 := by linarith
  have hq0 : (0 : ℝ) < (5 / 3 + η / 2) ^ 2 := by positivity
  have hqR : (5 / 3 + η / 2) ^ 2 < (5 / 3 + η) ^ 2 := by nlinarith
  let f : ℝ × Space → Space := fun p => fibreSqueeze (g p.1) (g p.1 + η / 2) p.2
  let τ : ℝ → ℝ := fibreSqueeze ((5 / 3 + η / 2) ^ 2) ((5 / 3 + η) ^ 2)
  let F : ℝ × Space → ℝ × Space := (fun p => (p.1, f p)) ∘ Prod.map τ id
  have hf : ContDiff ℝ ∞ f := contDiff_fibreSqueeze (hg.comp contDiff_fst)
    ((hg.comp contDiff_fst).add contDiff_const) contDiff_snd (fun _ => hg0 _) fun _ => hgη _
  have hτ : ContDiff ℝ ∞ τ := contDiff_fibreSqueeze contDiff_const contDiff_const contDiff_id
    (fun _ => hq0) fun _ => hqR
  have hF : ContDiff ℝ ∞ F := (contDiff_fst.prodMk hf).comp (hτ.prodMap contDiff_id)
  have hFi : Injective F := by
    refine Injective.comp (fun p p' hp => ?_)
      ((injective_fibreSqueeze hq0 hqR).prodMap injective_id)
    obtain ⟨t, y⟩ := p
    obtain ⟨t', y'⟩ := p'
    obtain rfl : t = t' := congrArg Prod.fst hp
    exact congrArg (Prod.mk t) (injective_fibreSqueeze (hg0 t) (hgη t) (congrArg Prod.snd hp))
  have hFd (p : ℝ × Space) : Injective (fderiv ℝ F p) := by
    have h1 : HasFDerivAt (Prod.map τ id : ℝ × Space → ℝ × Space)
        ((fderiv ℝ τ p.1).prodMap (.id ℝ Space)) p :=
      (hτ.differentiable (by simp) p.1).hasFDerivAt.prodMap p (hasFDerivAt_id _)
    have h2 := ((contDiff_fst.prodMk hf).differentiable (by simp) (Prod.map τ id p)).hasFDerivAt
    rw [(h2.comp p h1).fderiv]
    exact (injective_fderiv_prodMk_fst (hf.differentiable (by simp) _)
      (injective_fderiv_fibreSqueeze (hg0 _) (hgη _) _)).comp
        ((injective_fderiv_fibreSqueeze hq0 hqR _).prodMap injective_id)
  have hF0 (p : ℝ × Space) : ∃ c > 0, (F p).2 0 = c * p.2 0 := by
    refine ⟨_, inv_pos.2 (Real.sqrt_pos.2 (zero_lt_one.trans_le
      (one_le_squeezeDenom (hg0 (τ p.1)) (hgη (τ p.1)) (‖p.2‖ ^ 2)))), rfl⟩
  have he0 (x : EuclideanHalfSpace 4) :
      ∃ c > 0, axisSplit.symm (F (axisSplit x.1)) 0 = c * x.1 0 := by
    obtain ⟨c, hc, h1⟩ := hF0 (axisSplit x.1)
    refine ⟨c, hc, ?_⟩
    rw [axisSplit_symm_apply_zero, h1, axisSplit_apply]
    rfl
  refine ⟨fun x => ⟨axisSplit.symm (F (axisSplit x.1)), ?_⟩, ?_, ?_, ?_, ?_⟩
  · obtain ⟨c, hc, h1⟩ := he0 x
    exact h1.symm ▸ mul_nonneg hc.le x.2
  · refine isLocalDiffeomorph_of_ambient (F := axisSplit.symm ∘ F ∘ axisSplit)
      (axisSplit.symm.contDiff.comp (hF.comp axisSplit.contDiff)) (fun _ => rfl) (fun x => ?_)
      fun x hx => ?_
    · have h1 := (hF.differentiable (by simp) (axisSplit x)).hasFDerivAt.comp x
        axisSplit.hasFDerivAt
      rw [(axisSplit.symm.hasFDerivAt.comp x h1).fderiv]
      exact axisSplit.symm.injective.comp ((hFd _).comp axisSplit.injective)
    · obtain ⟨c, -, h1⟩ := he0 x
      exact h1.trans (by rw [hx, mul_zero])
  · exact fun x y hxy => Subtype.ext (axisSplit.injective (hFi (axisSplit.symm.injective
      (congrArg Subtype.val hxy))))
  · refine fun x => hV _ ?_ ?_ <;> rw [axisSplit.apply_symm_apply]
    · exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).1
        (norm_fibreSqueeze_sq_lt hq0 hqR (axisSplit x.1).1)
    · exact (norm_fibreSqueeze_sq_lt (hg0 _) (hgη _) _).trans (hg2 _)
  · have hO : IsOpen {x : EuclideanHalfSpace 4 | |(axisSplit x.1).1| < 5 / 3 + η / 2 ∧
        ‖(axisSplit x.1).2‖ ^ 2 < g (axisSplit x.1).1} := by
      have h1 : Continuous fun x : EuclideanHalfSpace 4 => axisSplit x.1 :=
        axisSplit.continuous.comp continuous_subtype_val
      exact (isOpen_lt h1.fst.abs continuous_const).inter
        (isOpen_lt (h1.snd.norm.pow 2) (hg.continuous.comp h1.fst))
    refine Filter.mem_of_superset (hO.mem_nhdsSet.2 fun x hx => ?_) fun x hx => ?_
    · obtain ⟨h1, h2⟩ := mem_dumbbell_one_iff.1 hx
      exact ⟨h1.trans_lt (by linarith), h2.trans_lt (hg1 _)⟩
    · have h1 : τ (axisSplit x.1).1 = (axisSplit x.1).1 := fibreSqueeze_of_le hqR (by
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hx.1.le 2)
      refine Subtype.ext ((axisSplit.symm_apply_eq).2 (Prod.ext h1 ?_))
      change fibreSqueeze (g (τ (axisSplit x.1).1)) (g (τ (axisSplit x.1).1) + η / 2) _ = _
      rw [h1]
      exact fibreSqueeze_of_le (hgη _) hx.2.le

end FurtherNotions.RelativeHandlebody

end

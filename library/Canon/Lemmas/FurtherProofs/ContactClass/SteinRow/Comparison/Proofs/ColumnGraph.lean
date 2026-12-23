/-
Columns over one disc in a page are isotopic.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Nice.SmoothCircles
import Canon.Lemmas.FurtherProofs.ContactClass.Levels.Interpolation
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.ColumnFunction

/-!
# Columns with one disc

The part of an open book where the sine of the angle is less than the height of columns is the
negative side of a regular level.  Two such parts are isotopic if the columns go through the page of
angle `π / 2` over the same disc.

## Main definitions

* `FurtherProofs.ContactClass.bookGraph`: the function of the level.

## Main results

* `FurtherProofs.ContactClass.IsColumnHeight.isMovedFixing`: the isotopy.
-/

open Set Function Filter Metric ContactClass
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
  {c c' : M → ℝ}

/-- The function that is negative where the sine of the angle is less than `c`. -/
def bookGraph (π : M → ℂ) (T : Knot.Tube L) (c : M → ℝ) (x : M) : ℝ :=
  (bookFunction π T x).im - ‖bookFunction π T x‖ * c x

/-- Off the binding the function has the sign of the difference. -/
theorem IsSmoothTurn.bookGraph_eq (h : IsSmoothTurn π T H) {x : M} (hx : x ∉ ⋃ i, range (L i)) :
    bookGraph π T c x = ‖bookFunction π T x‖ * ((π x).im - c x) ∧ 0 < ‖bookFunction π T x‖ := by
  obtain ⟨h1, h2⟩ := h.bookFunction_eq hx
  refine ⟨?_, norm_pos_iff.2 h2⟩
  rw [bookGraph, mul_sub, sub_left_inj]
  conv_lhs => rw [h1]
  simp

/-- The negative side of the level. -/
theorem IsSmoothTurn.bookGraph_neg (h : IsSmoothTurn π T H) :
    {x | bookGraph π T c x < 0} = {x | x ∉ (⋃ i, range (L i)) ∧ (π x).im < c x} := by
  ext x
  by_cases hx : x ∈ ⋃ i, range (L i)
  · refine iff_of_false (fun h1 : bookGraph π T c x < 0 => ?_) fun h1 => h1.1 hx
    simp [bookGraph, h.bookFunction_eq_zero_iff.2 hx] at h1
  · obtain ⟨h1, h2⟩ := h.bookGraph_eq (c := c) hx
    show bookGraph π T c x < 0 ↔ _
    rw [h1, ← smul_eq_mul, smul_neg_iff_of_pos_left h2, sub_neg]
    exact (and_iff_right hx).symm

/-- In the coordinates of a plane in the page, the level `1` is regular. -/
theorem IsPagePlane.fderiv_comp_ne_zero_iff {G : ℂ → M} (hG : IsPagePlane L π G)
    (h : IsSmoothTurn π T H) (hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ c) {z : ℂ} :
    fderiv ℝ (c ∘ G) z ≠ 0 ↔ ∃ v : TangentSpace (𝓡 3) (G z),
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π (G z) v = 0 ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) c (G z) v ≠ 0 := by
  have h1 : ∀ w : ℂ, fderiv ℝ (c ∘ G) z w =
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) c (G z) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) G z w) := fun w => by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp_apply z (hc.mdifferentiableAt (by simp))
      (hG.contMDiff.mdifferentiableAt (by simp)) w
  constructor
  · intro h0
    obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 h0
    exact ⟨_, hG.mfderiv_angle_mfderiv h z w, (h1 w).symm.trans_ne hw⟩
  · rintro ⟨v, hv, hv0⟩ h0
    obtain ⟨w, rfl⟩ := hG.exists_mfderiv_eq h hv
    exact hv0 ((h1 w).symm.trans (by rw [h0]; rfl))

variable [IsManifold (𝓡 3) ∞ M] [T2Space M]

/-- Heights of columns over one disc can be interpolated. -/
theorem IsColumnHeight.interpolate (hc : IsColumnHeight L π H c) (hc' : IsColumnHeight L π H c')
    (h : IsSmoothTurn π T H)
    (hcc : ∀ x ∉ ⋃ i, range (L i), π x = Complex.I → (1 ≤ c x ↔ 1 ≤ c' x)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : IsColumnHeight L π H fun x => (1 - s) * c x + s * c' x := by
  rcases hs.1.eq_or_lt with rfl | hs0
  · rwa [show (fun x => (1 - 0) * c x + 0 * c' x) = c from funext fun x => by ring]
  rcases hs.2.eq_or_lt with rfl | hs1
  · rwa [show (fun x => (1 - 1) * c x + 1 * c' x) = c' from funext fun x => by ring]
  obtain ⟨a, ha, hca⟩ := hc.turn
  obtain ⟨b, hb, hcb⟩ := hc'.turn
  have hs1' := sub_pos.2 hs1
  refine ⟨(contMDiff_const.mul hc.contMDiff).add (contMDiff_const.mul hc'.contMDiff), fun x => ?_,
    ⟨min a b, lt_min ha hb, fun x hx hπ t ht => ?_⟩, fun x hx => ?_, fun x hx hπ hx1 => ?_⟩
  · have := hc.nonneg x
    have := hc'.nonneg x
    positivity
  · rw [hca x hx hπ t (ht.trans (min_le_left _ _)), hcb x hx hπ t (ht.trans (min_le_right _ _))]
  · filter_upwards [hc.binding x hx, hc'.binding x hx] with y hy hy'
    simp [hy, hy']
  · have h1 : c x = 1 ∧ c' x = 1 := by
      by_cases h1 : 1 ≤ c x
      · have h2 := (hcc x hx hπ).1 h1
        constructor <;> nlinarith
      · have h2 := mt (hcc x hx hπ).2 h1
        nlinarith
    obtain ⟨F, hF, -, rfl⟩ := h.exists_isPagePlane hx hπ univ_mem
    have h2 : ∀ {k : M → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k →
        HasFDerivAt (fun z => k (F z)) (fderiv ℝ (k ∘ F) 0) 0 := fun hk =>
      ((hk.comp hF.contMDiff).contDiff.differentiable (by simp) 0).hasFDerivAt
    have h3 := h2 hc.contMDiff
    have h4 := h2 hc'.contMDiff
    obtain ⟨w, hw⟩ := exists_apply_pos ((hF.fderiv_comp_ne_zero_iff h hc.contMDiff).2
      (hc.regular _ hx hπ h1.1))
    have hw' := FarFloer.Sutured.LevelCircles.apply_nonneg_of_eventually (h3.sub_const 1)
      (h4.sub_const 1) (sub_eq_zero.2 h1.1) (sub_eq_zero.2 h1.2) (Eventually.of_forall fun z hz =>
        sub_nonneg.2 ((hcc _ (hF.mem_page z).1 (hF.mem_page z).2).1 (sub_pos.1 hz).le)) hw
    refine (hF.fderiv_comp_ne_zero_iff h ((contMDiff_const.mul hc.contMDiff).add
      (contMDiff_const.mul hc'.contMDiff))).1 fun h0 => ?_
    have h5 := ((h3.const_mul (1 - s)).add (h4.const_mul s)).fderiv.symm.trans h0
    have h6 : (1 - s) * fderiv ℝ (c ∘ F) 0 w + s * fderiv ℝ (c' ∘ F) 0 w = 0 :=
      DFunLike.congr_fun h5 w
    nlinarith [mul_pos hs1' hw, mul_nonneg hs0.le hw']

omit [IsManifold (𝓡 3) ∞ M] in
/-- The function of the level is smooth. -/
theorem IsColumnHeight.contMDiff_bookGraph (hc : IsColumnHeight L π H c) (h : IsSmoothTurn π T H) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (bookGraph π T c) := fun x => by
  have h1 := h.contMDiff_bookFunction x
  have h2 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => (bookFunction π T y).im) x :=
    Complex.imCLM.contDiff.contMDiff.contMDiffAt.comp x h1
  by_cases hx : x ∈ ⋃ i, range (L i)
  · refine h2.congr_of_eventuallyEq ?_
    filter_upwards [hc.binding x hx] with y hy
    simp [bookGraph, hy]
  · exact h2.sub (((contDiffAt_norm ℝ (h.bookFunction_eq hx).2).contMDiffAt.comp x h1).mul
      (hc.contMDiff x))

/-- Zero is a regular value of the function. -/
theorem IsColumnHeight.mfderiv_bookGraph_ne_zero (hc : IsColumnHeight L π H c)
    (h : IsSmoothTurn π T H) {x : M} (hx0 : bookGraph π T c x = 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (bookGraph π T c) x ≠ 0 := fun h0 => by
  have hs := hc.contMDiff_bookGraph h
  by_cases hx : x ∈ ⋃ i, range (L i)
  · obtain ⟨v, hv⟩ := h.surjective_mfderiv_bookFunction hx Complex.I
    have h1 : bookGraph π T c =ᶠ[𝓝 x] Complex.imCLM ∘ bookFunction π T := by
      filter_upwards [hc.binding x hx] with y hy
      simp [bookGraph, hy]
    have h2 := mfderiv_comp_apply x Complex.imCLM.differentiableAt.mdifferentiableAt
      (h.contMDiff_bookFunction.mdifferentiableAt (by simp)) v
    rw [← h1.mfderiv_eq, h0, hv, mfderiv_eq_fderiv, Complex.imCLM.fderiv] at h2
    have h3 : (0 : ℝ) = 1 := h2
    exact zero_ne_one h3
  obtain ⟨h1, h2⟩ := h.bookGraph_eq (c := c) hx
  have hcx : (π x).im = c x :=
    sub_eq_zero.1 ((mul_eq_zero.1 (h1.symm.trans hx0)).resolve_left h2.ne')
  -- the point is turned back to the page
  obtain ⟨σ, hσ, hσx⟩ : ∃ σ, |σ| ≤ Real.pi ∧ π x = Circle.exp σ * Complex.I := by
    refine ⟨(-Complex.I * π x).arg, Complex.abs_arg_le_pi _, ?_⟩
    have h3 := Complex.norm_mul_exp_arg_mul_I (-Complex.I * π x)
    rw [norm_mul, norm_neg, Complex.norm_I, (h.angle x hx).2.1, one_mul, Complex.ofReal_one,
      one_mul] at h3
    rw [Circle.coe_exp, h3, mul_right_comm, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  have him : ∀ t, (π (H t x)).im = Real.cos (t + σ) := fun t => by
    rw [h.angle_turn _ hx, hσx, ← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, Circle.coe_exp,
      Complex.mul_I_im, Complex.exp_ofReal_mul_I_re]
  have hcos : Real.cos σ = c x := by rw [← hcx, ← h.turn_zero x, him, zero_add]
  have hσ2 : |σ| ≤ Real.pi / 2 := not_lt.1 fun h3 => (hc.nonneg x).not_gt <| by
    rw [← hcos, ← Real.cos_abs]
    exact Real.cos_neg_of_pi_div_two_lt_of_lt h3 (by linarith [Real.pi_pos])
  obtain ⟨a, ha, hca⟩ := hc.turn
  have hq : H (-σ) x ∉ ⋃ i, range (L i) := h.turn_notMem _ hx
  have hqI : π (H (-σ) x) = Complex.I := by
    rw [h.angle_turn _ hx, hσx, ← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, neg_add_cancel,
      Circle.exp_zero, Circle.coe_one, one_mul]
  have hct : ∀ t, |t + σ| ≤ a → c (H t x) = c (H (-σ) x) := fun t ht => by
    rw [← hca _ hq hqI _ ht, ← h.add, add_neg_cancel_right]
  have hf : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → M} {v : V},
      ContMDiff 𝓘(ℝ, V) (𝓡 3) ∞ f → f v = x →
        HasFDerivAt (fun w => bookGraph π T c (f w)) (0 : V →L[ℝ] ℝ) v := by
    rintro V _ _ f v hf rfl
    have h3 := mfderiv_comp v (hs.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
    rw [h0, mfderiv_eq_fderiv] at h3
    exact ((hs.comp hf).contDiff.differentiable (by simp) v).hasFDerivAt.congr_fderiv
      (h3.trans (ContinuousLinearMap.zero_comp _))
  -- along the turn the function changes unless the point lies in the page
  have hσ0 : σ = 0 := by
    have h3 := (hf (h.contMDiff.comp (contMDiff_id.prodMk contMDiff_const))
      (h.turn_zero x)).hasDerivAt
    have h4 : HasDerivAt (fun t => ‖bookFunction π T x‖ * (Real.cos (t + σ) - c (H (-σ) x)))
        (‖bookFunction π T x‖ * -Real.sin σ) 0 := by
      have := ((((hasDerivAt_id (0 : ℝ)).add_const σ).cos).sub_const (c (H (-σ) x))).const_mul
        ‖bookFunction π T x‖
      simpa using this
    have h5 : ∀ᶠ t in 𝓝 (0 : ℝ), |t + σ| < a :=
      (continuous_id.add continuous_const).abs.continuousAt.eventually_lt_const
        (by simpa using hσ2.trans_lt ha)
    have h6 := h3.unique (h4.congr_of_eventuallyEq (h5.mono fun t ht => by
      show bookGraph π T c (H t x) = _
      rw [(h.bookGraph_eq (h.turn_notMem t hx)).1, h.bookFunction_turn, norm_mul, Circle.norm_coe,
        one_mul, him, hct t ht.le]))
    have h7 := neg_eq_zero.1 ((mul_eq_zero.1 h6.symm).resolve_left h2.ne')
    obtain ⟨h8, h9⟩ := abs_le.1 hσ2
    exact (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])).1 h7
  -- there it changes along the page
  have hπ : π x = Complex.I := by rw [hσx, hσ0, Circle.exp_zero, Circle.coe_one, one_mul]
  have hc1 : c x = 1 := by rw [← hcos, hσ0, Real.cos_zero]
  obtain ⟨F, hF, -, rfl⟩ := h.exists_isPagePlane hx hπ univ_mem
  refine (hF.fderiv_comp_ne_zero_iff h hc.contMDiff).2 (hc.regular _ hx hπ hc1) ?_
  have h3 : DifferentiableAt ℝ (fun z => ‖bookFunction π T (F z)‖) 0 :=
    ((contDiffAt_norm (n := 1) ℝ (h.bookFunction_eq hx).2).differentiableAt one_ne_zero).comp 0
      ((h.contMDiff_bookFunction.comp hF.contMDiff).contDiff.differentiable (by simp) 0)
  have h4 : HasFDerivAt (fun z => c (F z)) (fderiv ℝ (c ∘ F) 0) 0 :=
    ((hc.contMDiff.comp hF.contMDiff).contDiff.differentiable (by simp) 0).hasFDerivAt
  have h5 := (hf hF.contMDiff rfl).unique
    ((h3.hasFDerivAt.mul (h4.const_sub 1)).congr_of_eventuallyEq (Eventually.of_forall fun z => by
      show bookGraph π T c (F z) = ‖bookFunction π T (F z)‖ * (1 - c (F z))
      rw [(h.bookGraph_eq (hF.mem_page z).1).1, (hF.mem_page z).2, Complex.I_im]))
  rw [hc1, sub_self, zero_smul, add_zero, smul_neg] at h5
  exact (smul_eq_zero.1 (neg_eq_zero.1 h5.symm)).resolve_left h2.ne'

/-- **Columns over one disc are isotopic** by an isotopy that fixes the points at which they have
the same height. -/
theorem IsColumnHeight.isMovedFixing [CompactSpace M] (hc : IsColumnHeight L π H c)
    (hc' : IsColumnHeight L π H c') (h : IsSmoothTurn π T H)
    (hcc : ∀ x ∉ ⋃ i, range (L i), π x = Complex.I → (1 ≤ c x ↔ 1 ≤ c' x)) {K : Set M}
    (hK : ∀ x ∈ K, c x = c' x) :
    IsMovedFixing K {x | x ∉ (⋃ i, range (L i)) ∧ (π x).im < c x}
      {x | x ∉ (⋃ i, range (L i)) ∧ (π x).im < c' x} := by
  have e : ∀ s, (fun y => (1 - s) * bookGraph π T c y + s * bookGraph π T c' y) =
      bookGraph π T fun y => (1 - s) * c y + s * c' y := fun s => funext fun y => by
    simp only [bookGraph]
    ring
  obtain ⟨ψ, hψ, hψc, hψK⟩ := exists_isotopy_interpolation (hc.contMDiff_bookGraph h)
    (hc'.contMDiff_bookGraph h) fun s hs x hx => by
      rw [e]
      exact (hc.interpolate hc' h hcc hs).mfderiv_bookGraph_ne_zero h
        ((congrFun (e s) x).symm.trans hx)
  rw [h.bookGraph_neg, h.bookGraph_neg] at hψc
  exact ⟨ψ, hψ, fun t x hx => hψK x (by simp only [bookGraph, hK x hx]) t, hψc⟩

end FurtherProofs.ContactClass

end

/-
A disc in a plane over a line of the Reeb flow is determined by its punctures and chords.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.PlaneDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Point.FlatDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Point.RealEdge
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Discs in planes over lines of the flow

In the coordinate of the plane such a disc is a holomorphic function, whose imaginary part is the
place along the line.  It is constant on each arc of the boundary and given by the chord at the
puncture before the arc.  So two discs with the same punctures and chords differ by a translation
in the symplectisation.

## Main results

* `KnotContact.LinkDisc.isSame_of_flat`: discs with the same punctures and chords are the same.
* `KnotContact.LinkDisc.isSame_of_slit`: the strip with a slit is the only disc of its kind.
-/

open Filter Function MeasureTheory Set Topology
open scoped RealInnerProductSpace

noncomputable section

namespace KnotContact.LinkDisc

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase} {D D' : LinkDisc K p J}

theorem continuousOn_cylinderCoordinate {u : ℂ → Phase} {S : Set ℂ} (hu : ContinuousOn u S)
    (hne : ∀ z ∈ S, (u z).2 ≠ 0) (x : Phase) (T : ℝ) :
    ContinuousOn (fun z => cylinderCoordinate x T (u z)) S :=
  continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn
    (hu.snd.norm.log fun z hz => norm_ne_zero_iff.2 (hne z hz))).add
      ((Complex.continuous_ofReal.comp_continuousOn
        ((hu.fst.sub continuousOn_const).inner continuousOn_const)).mul continuousOn_const))

/-- A disc stays in a bounded part of space. -/
theorem exists_norm_le (D : LinkDisc K p J) :
    ∃ C, ∀ z ∈ puncturedHalf D.puncture, ‖(D.toFun z).1‖ ≤ C := by
  by_contra! h
  choose z hz hn using fun n : ℕ => h n
  have h1 : Tendsto (fun n => ‖(D.toFun (z n)).1‖) atTop atTop :=
    tendsto_atTop_mono (fun n => (hn n).le) tendsto_natCast_atTop_atTop
  let l : Ultrafilter ℂ := (Ultrafilter.of atTop).map z
  have h2 : Tendsto (fun z => ‖(D.toFun z).1‖) l atTop := by
    rw [Ultrafilter.coe_map, tendsto_map'_iff]
    exact h1.mono_left (Ultrafilter.of_le _)
  have h3 {y : Phase} (hy : Tendsto (fun z => unitCovector (D.toFun z)) l (𝓝 y)) : False :=
    not_tendsto_nhds_of_tendsto_atTop h2 _ hy.fst_nhds.norm
  rcases D.exists_limit l (eventually_map.2 (Eventually.of_forall hz)) with
    ⟨z, -, -, h⟩ | ⟨i, ⟨y, -, hy⟩, -⟩ | ⟨-, ⟨y, -, hy⟩, -⟩
  exacts [not_tendsto_nhds_of_tendsto_atTop h2 _ h.fst_nhds.norm, h3 hy, h3 hy]

variable (h0 : ∀ z ∈ puncturedHalf D.puncture,
  fderivWithin ℝ D.toFun upperHalf z Complex.I ∈ reebPlane (D.toFun z))

include h0

/-- On an arc of the boundary a flat disc does not move along the line. -/
theorem position_eq_of_flat {S : Set ℝ} (hS : S.OrdConnected)
    (hx : ∀ t ∈ S, ∀ i, t ≠ D.puncture i) {t t' : ℝ} (ht : t ∈ S) (ht' : t' ∈ S) :
    D.position t = D.position t' := by
  -- the places on the line where the knot is orthogonal to it
  set e := D.top.start.2
  let f (s : ℝ) : ℝ := ⟪K 0 s - D.top.start.1, e⟫
  have hN : volume (f '' {s | ⟪deriv (K 0) s, e⟫ = 0}) = 0 := by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fun _ => 0)
      (fun s hs => ?_) fun s _ => by simp [ContinuousLinearMap.det]
    have h1 := ((((K.contDiff 0).differentiable (by simp) s).hasDerivAt.sub_const
      D.top.start.1).inner ℝ (hasDerivAt_const s e))
    rw [inner_zero_right, zero_add, show ⟪deriv (K 0) s, e⟫ = 0 from hs] at h1
    exact h1.hasFDerivAt.hasFDerivWithinAt.congr_fderiv (by ext; simp)
  have hm {t : ℝ} (ht : t ∈ S) : (t : ℂ) ∈ puncturedHalf D.puncture :=
    ⟨by simp, fun i hi => hx t ht i (Complex.ofReal_injective hi)⟩
  have hS' : (fun t : ℝ => D.position t) '' S ⊆
      f '' {s | ⟪deriv (K 0) s, e⟫ = 0} ∪ {⟪p - D.top.start.1, e⟫} := by
    rintro _ ⟨t, ht, rfl⟩
    rcases D.boundary t (hx t ht) with ⟨hne, s, hs, ho⟩ | ⟨hp, -⟩
    · refine Or.inl ⟨s, ?_, by simp only [f, hs, position]; rfl⟩
      rw [(line_of_mem_reebPlane h0 (hm ht)).1, real_inner_smul_left, real_inner_comm] at ho
      exact (mul_eq_zero.1 ho).resolve_left (norm_ne_zero_iff.2 hne)
    · exact Or.inr (by simp only [position, hp]; rfl)
  have hc : ContinuousOn (fun t : ℝ => D.position t) S :=
    ((D.contDiffOn.continuousOn.comp Complex.continuous_ofReal.continuousOn
      fun t ht => hm ht).fst.sub continuousOn_const).inner continuousOn_const
  by_contra hne
  have h1 := ((hS.isPreconnected.image _ hc).ordConnected.uIcc_subset ⟨t, ht, rfl⟩
    ⟨t', ht', rfl⟩).trans hS'
  have h2 := (measure_mono h1).trans_eq (measure_union_null hN (measure_singleton _))
  simp [sub_eq_zero, Ne.symm hne] at h2

/-- The place of an arc of the boundary is that of the end of a chord at the end of the arc. -/
theorem position_eq_of_end {S : Set ℝ} (hS : S.OrdConnected) (hx : ∀ t ∈ S, ∀ i, t ≠ D.puncture i)
    {t x σ : ℝ} (ht : t ∈ S) (hσ : σ ≠ 0) {c : LinkChord K p} {b : Bool}
    (h : IsAsymptoticToCylinder D.toFun x σ (c.cylinder b)) {θ R : ℝ} (hθ : θ ∈ Icc 0 Real.pi)
    (hr : ∀ r, R ≤ σ * r → ∃ t' ∈ S, (t' : ℂ) = x + Complex.exp (r + θ * Complex.I)) :
    D.position t = ⟪c.start.1 - D.top.start.1, D.top.start.2⟫ +
      (bif b then Real.pi - θ else θ) / Real.pi * c.length := by
  obtain ⟨R₀, hR₀⟩ := exists_mem_puncturedHalf D.puncture x hσ
  obtain ⟨-, -, h3⟩ := line_of_isAsymptotic hσ h D.top.norm_start
    fun w hw hr => line_of_mem_reebPlane h0 (hR₀ w hw hr)
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨R₁, hR₁⟩ := h3 ε hε
  have h4 : max R R₁ ≤ σ * (max R R₁ / σ) := (mul_div_cancel₀ _ hσ).ge
  obtain ⟨t', ht', h5⟩ := hr _ ((le_max_left _ _).trans h4)
  have h6 := hR₁ ((max R R₁ / σ : ℝ) + θ * Complex.I) (by simpa [endStrip] using hθ)
    (by simpa using (le_max_right _ _).trans h4)
  rw [← h5] at h6
  rw [position_eq_of_flat h0 hS hx ht ht', Real.dist_eq]
  refine le_of_eq_of_le (congrArg _ ?_) h6
  simp only [position, inner_sub_left, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul,
    Complex.I_im, mul_one, zero_add]
  ring

/-- The arc after a puncture. -/
theorem position_eq_of_last {t : ℝ} {i : Fin D.arity} (hi : D.puncture i < t)
    (h : ∀ j, D.puncture j ≤ t → D.puncture j ≤ D.puncture i) :
    D.position t = ⟪(D.chord i).start.1 - D.top.start.1, D.top.start.2⟫ +
      (bif D.isPositive i then Real.pi - 0 else 0) / Real.pi * (D.chord i).length := by
  refine position_eq_of_end h0 (S := Ioc (D.puncture i) t) ordConnected_Ioc
    (fun s hs j hj => ?_) ⟨hi, le_rfl⟩ (neg_ne_zero.2 one_ne_zero) (D.asymptotic i)
    (left_mem_Icc.2 Real.pi_pos.le) (R := -Real.log (t - D.puncture i)) fun r hr =>
      ⟨D.puncture i + Real.exp r, ⟨lt_add_of_pos_right _ (Real.exp_pos r), ?_⟩, by simp⟩
  · rw [hj] at hs
    exact hs.1.not_ge (h j hs.2)
  · have := (Real.le_log_iff_exp_le (sub_pos.2 hi)).1 (by linarith : r ≤ _)
    linarith

/-- The first arc. -/
theorem position_eq_of_forall_lt {t : ℝ} (h : ∀ j, t < D.puncture j) :
    D.position t = D.top.length := by
  have h1 := position_eq_of_end h0 (S := Iic t) ordConnected_Iic
    (fun s hs j hj => (h j).not_ge (hj ▸ hs)) self_mem_Iic one_ne_zero D.asymptotic_top
    (right_mem_Icc.2 Real.pi_pos.le) (R := -t) fun r hr => ⟨-Real.exp r, ?_, ?_⟩
  · simpa [Real.pi_ne_zero] using h1
  · rw [mem_Iic]
    linarith [Real.add_one_le_exp r]
  · rw [Complex.exp_add, Complex.exp_pi_mul_I]
    simp

omit h0

section

variable (hD : ∀ z ∈ puncturedHalf D.puncture,
    fderivWithin ℝ D.toFun upperHalf z Complex.I ∈ reebPlane (D.toFun z))
  (hD' : ∀ z ∈ puncturedHalf D'.puncture,
    fderivWithin ℝ D'.toFun upperHalf z Complex.I ∈ reebPlane (D'.toFun z))
  (htop : D.top = D'.top) {a b : ℝ} (ha : 0 < a) (h : D.arity = D'.arity)
  (hi : ∀ i, D'.chord (Fin.cast h i) = D.chord i ∧
    D'.isPositive (Fin.cast h i) = D.isPositive i ∧
    D.puncture i = a * D'.puncture (Fin.cast h i) + b)

include hD hD' htop ha hi

/-- Flat discs with the same punctures and chords have the same places on the boundary. -/
theorem position_eq_position_of_flat {t : ℝ} (ht : ∀ i, t ≠ D'.puncture i) :
    D.position (a * t + b) = D'.position t := by
  have hle (i : Fin D.arity) (s : ℝ) :
      D.puncture i ≤ a * s + b ↔ D'.puncture (Fin.cast h i) ≤ s := by
    rw [(hi i).2.2, add_le_add_iff_right, mul_le_mul_iff_right₀ ha]
  have h1 : (a * t + b : ℂ) = (a * t + b : ℝ) := by push_cast; rfl
  rw [h1]
  rcases (Finset.univ.filter fun i => D'.puncture (Fin.cast h i) ≤ t).eq_empty_or_nonempty with
    h2 | h2
  · have h3 : ∀ j : Fin D.arity, t < D'.puncture (Fin.cast h j) := by
      simpa [Finset.filter_eq_empty_iff] using h2
    rw [position_eq_of_forall_lt hD fun j => not_le.1 fun h4 => (h3 j).not_ge ((hle j t).1 h4),
      position_eq_of_forall_lt hD' fun j => h3 (Fin.cast h.symm j), htop]
  · obtain ⟨i, h3, h4⟩ := Finset.exists_max_image _ D.puncture h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3 h4
    have h5 := lt_of_le_of_ne h3 (ht _).symm
    rw [position_eq_of_last hD (i := i) ?_ fun j hj => h4 j ((hle j t).1 hj),
      position_eq_of_last hD' h5 fun j hj => ?_, (hi i).1, (hi i).2.1, htop]
    · have h6 := h4 (Fin.cast h.symm j) hj
      rwa [(hi i).2.2, hle] at h6
    · rw [(hi i).2.2]
      exact add_lt_add_left (mul_lt_mul_of_pos_left h5 ha) b

/-- **Flat discs** with the same punctures and chords are the same. -/
theorem isSame_of_flat : D.IsSame D' := by
  have hT := D.top.length_pos
  have hm {z : ℂ} (hz : z ∈ puncturedHalf D'.puncture) : a * z + b ∈ puncturedHalf D.puncture :=
    ⟨by simpa using mul_nonneg ha.le hz.1, fun i hi' => hz.2 (Fin.cast h i) (by
      rw [(hi i).2.2] at hi'
      push_cast at hi'
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ha.ne') (add_right_cancel hi'))⟩
  -- the difference of the coordinates
  let F (z : ℂ) : ℂ := cylinderCoordinate D.top.start D.top.length (D.toFun (a * z + b)) -
    cylinderCoordinate D.top.start D.top.length (D'.toFun z)
  have him (z : ℂ) : (F z).im = Real.pi / D.top.length *
      ⟪(D.toFun (a * z + b)).1 - (D'.toFun z).1, D.top.start.2⟫ := by
    simp only [F, cylinderCoordinate, Complex.sub_im, Complex.im_ofReal_mul]
    simp [← mul_sub, ← inner_sub_left]
  have hpos (z : ℂ) : D.position (a * z + b) - D'.position z =
      ⟪(D.toFun (a * z + b)).1 - (D'.toFun z).1, D.top.start.2⟫ := by
    simp [position, ← htop, ← inner_sub_left]
  have hF : ∃ k : ℝ, ∀ z ∈ puncturedHalf D'.puncture, F z = k := by
    obtain ⟨C, hC⟩ := D.exists_norm_le
    obtain ⟨C', hC'⟩ := D'.exists_norm_le
    refine exists_eq_ofReal_of_puncturedHalf (C := Real.pi / D.top.length * (C + C'))
      (fun z hz => ?_) ?_ (fun t ht => ?_) fun z hz => ?_
    · have h1 := differentiableAt_coordinate hD' hz
      rw [← htop] at h1
      exact ((DifferentiableAt.comp z (differentiableAt_coordinate hD (by
        simpa using mul_pos ha hz)) ((differentiableAt_id.const_mul (a : ℂ)).add_const
          (b : ℂ))).sub h1).differentiableWithinAt
    · exact (continuousOn_cylinderCoordinate (D.contDiffOn.continuousOn.comp (by fun_prop)
        fun z hz => hm hz) (fun z hz => D.fibre_ne_zero _ (hm hz)) _ _).sub
          (continuousOn_cylinderCoordinate D'.contDiffOn.continuousOn D'.fibre_ne_zero _ _)
    · rw [him, ← hpos, position_eq_position_of_flat hD hD' htop ha h hi ht, sub_self, mul_zero]
    · rw [him, abs_mul, abs_of_pos (div_pos Real.pi_pos hT)]
      refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_)
        (div_pos Real.pi_pos hT).le
      rw [D.top.norm_start, mul_one]
      exact (norm_sub_le _ _).trans (add_le_add (hC _ (hm hz)) (hC' _ hz))
  obtain ⟨k, hk⟩ := hF
  refine ⟨a, ha, b, Real.exp (-(k * (D.top.length / Real.pi))), Real.exp_pos _, h, htop, hi,
    fun z hz => ?_⟩
  have hπT := div_pos Real.pi_pos hT
  have h1 : Real.pi / D.top.length * (Real.log ‖(D.toFun (a * z + b)).2‖ -
      Real.log ‖(D'.toFun z).2‖) = k := by
    have := congrArg Complex.re (hk z hz)
    simp only [F, cylinderCoordinate, Complex.sub_re, Complex.re_ofReal_mul] at this
    simpa [mul_sub] using this
  have h2 : D.position (a * z + b) = D'.position z := by
    have := him z
    rw [hk z hz, Complex.ofReal_im, ← hpos, zero_eq_mul, sub_eq_zero] at this
    exact this.resolve_left hπT.ne'
  have h3 := reebFlow_position hD' hz
  rw [← h2, ← htop, reebFlow_position hD (hm hz)] at h3
  refine Prod.ext (congrArg Prod.fst h3).symm ?_
  have h4 : ‖(D'.toFun z).2‖ =
      Real.exp (-(k * (D.top.length / Real.pi))) * ‖(D.toFun (a * z + b)).2‖ := by
    have h5 := norm_pos_iff.2 (D.fibre_ne_zero _ (hm hz))
    have h6 := norm_pos_iff.2 (D'.fibre_ne_zero z hz)
    rw [← Real.exp_log h5, ← Real.exp_add, ← Real.exp_log h6, ← h1]
    congr 1
    field_simp
    ring
  rw [(line_of_mem_reebPlane hD' hz).1, h4, mul_smul, ← htop,
    ← (line_of_mem_reebPlane hD (hm hz)).1]

end

/-- The signs of the punctures of a product disc with two of them. -/
theorem IsProductShape.isPositive_eq (hD : D.IsProductShape) (h : D.arity = 2) (i : Fin 2) :
    D.isPositive (Fin.cast h.symm i) = decide (i = 1) := by
  obtain ⟨-, h1, h2, -, h3⟩ := hD
  fin_cases i
  · exact h3 _ (by simp [h])
  · exact (congrArg D.isPositive (Fin.ext (by simp [h]))).trans h2

/-- A product disc at the parts of a chord on which the point lies is flat. -/
theorem IsProductShape.fderivWithin_mem_reebPlane (hp : ∀ s, K 0 s ≠ p) (hD : D.IsProductShape)
    (h : D.arity = 2) (h0 : D.top.length + (D.chord (Fin.cast h.symm 1)).length =
      (D.chord (Fin.cast h.symm 0)).length) :
    ∀ z ∈ puncturedHalf D.puncture,
      fderivWithin ℝ D.toFun upperHalf z Complex.I ∈ reebPlane (D.toFun z) := fun z hz => by
  refine LinkDisc.fderivWithin_mem_reebPlane hp D ?_ hz
  rw [← (finCongr h.symm).sum_comp, Fin.sum_univ_two]
  simp only [finCongr_apply, hD.isPositive_eq h]
  simp
  linarith

/-- **The strip with a slit** is the only disc of its kind. -/
theorem isSame_of_slit (hp : ∀ s, K 0 s ≠ p) (hD : D.IsProductShape) (hD' : D'.IsProductShape)
    (htop : D.top = D'.top) (h : D.arity = 2) (h' : D'.arity = 2)
    (hc : ∀ i, D.chord (Fin.cast h.symm i) = D'.chord (Fin.cast h'.symm i))
    (h0 : D.top.length + (D.chord (Fin.cast h.symm 1)).length =
      (D.chord (Fin.cast h.symm 0)).length) : D.IsSame D' := by
  have h1 : D.puncture (Fin.cast h.symm 0) < D.puncture (Fin.cast h.symm 1) :=
    D.puncture_strictMono (by simp [Fin.lt_def])
  have h2 : D'.puncture (Fin.cast h'.symm 0) < D'.puncture (Fin.cast h'.symm 1) :=
    D'.puncture_strictMono (by simp [Fin.lt_def])
  set x := D.puncture (Fin.cast h.symm 0)
  set x' := D'.puncture (Fin.cast h'.symm 0)
  set a := (D.puncture (Fin.cast h.symm 1) - x) / (D'.puncture (Fin.cast h'.symm 1) - x')
  refine isSame_of_flat (a := a) (b := x - a * x') (hD.fderivWithin_mem_reebPlane hp h h0)
    (hD'.fderivWithin_mem_reebPlane hp h' (by rwa [← htop, ← hc, ← hc])) htop
      (div_pos (sub_pos.2 h1) (sub_pos.2 h2)) (h.trans h'.symm) fun i => ?_
  obtain ⟨i, rfl⟩ := (finCongr h.symm).surjective i
  refine ⟨(hc i).symm, (hD'.isPositive_eq h' i).trans (hD.isPositive_eq h i).symm, ?_⟩
  fin_cases i
  · change x = a * x' + _
    ring
  · change D.puncture (Fin.cast h.symm 1) = a * D'.puncture (Fin.cast h'.symm 1) + _
    have := (sub_pos.2 h2).ne'
    simp only [a]
    field_simp
    ring

end KnotContact.LinkDisc

end

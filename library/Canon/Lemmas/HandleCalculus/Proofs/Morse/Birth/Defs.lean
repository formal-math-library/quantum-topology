/-
A birth inserted in a function on a manifold, and its critical points.
-/
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.PseudoGradient
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Stability
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.Limit

/-!
# A birth inserted in a function, in dimension `n + 1`

`HandleCalculus.IsBirth G G' j a c ψ` says that in the chart `ψ` the function `G` is the regular
model and `G'` the model with a birth, with `j` negative squares in the coordinates other than
the first, both rescaled by `a` and raised by `c`, and that the two functions agree elsewhere.
So `G'` has two critical points more, of the indices `j` and `j + 1`.

## Main definitions

* `HandleCalculus.IsBirth`: the inserted birth.

## Main results

* `HandleCalculus.exists_perm_morseSign`: signs are sorted by a permutation;
* `HandleCalculus.IsBirth.isCriticalPoint_iff`: the new critical points;
* `HandleCalculus.IsBirth.exists_chartHessian_eq`: their indices.
-/

noncomputable section

open Set Filter Metric Function Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus

open HandleCalculus.BirthModel

/-- A family of signs is the standard one of its number of negative entries, up to a
permutation. -/
theorem exists_perm_morseSign {m : ℕ} (w : Fin m → ℝ) (hw : ∀ l, w l ^ 2 = 1) :
    ∃ (i : ℕ) (σ : Equiv.Perm (Fin m)), i ≤ m ∧ ∀ l, w (σ l) = morseSign i l := by
  classical
  set i := Fintype.card {l : Fin m // w l = -1} with hi
  have him : i ≤ m := (Fintype.card_subtype_le _).trans (Fintype.card_fin m).le
  have hc : Fintype.card {l : Fin m // (l : ℕ) < i} = Fintype.card {l : Fin m // w l = -1} := by
    rw [Fintype.card_fin_lt_of_le him, hi]
  have hc' : Fintype.card {l : Fin m // ¬(l : ℕ) < i} =
      Fintype.card {l : Fin m // ¬w l = -1} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hc]
  refine ⟨i, Equiv.subtypeCongr (Fintype.equivOfCardEq hc) (Fintype.equivOfCardEq hc'), him,
    fun l => ?_⟩
  unfold morseSign
  split_ifs with h
  · rw [Equiv.subtypeCongr]
    have hs : (Equiv.sumCompl fun x : Fin m => (x : ℕ) < i).symm l = Sum.inl ⟨l, h⟩ := by
      rw [Equiv.symm_apply_eq]; rfl
    simp [hs, (Fintype.equivOfCardEq hc ⟨l, h⟩).2]
  · rw [Equiv.subtypeCongr]
    have hs : (Equiv.sumCompl fun x : Fin m => (x : ℕ) < i).symm l = Sum.inr ⟨l, h⟩ := by
      rw [Equiv.symm_apply_eq]; rfl
    simp [hs, (sq_eq_one_iff.1 (hw _)).resolve_right (Fintype.equivOfCardEq hc' ⟨l, h⟩).2]

theorem morseSign_sq {m : ℕ} (i : ℕ) (l : Fin m) : morseSign i l ^ 2 = 1 := by
  unfold morseSign; split_ifs <;> norm_num

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]

/-- Functions that agree near a point have the same second derivative there. -/
theorem chartHessian_congr {f g : M → ℝ} {x : M} (h : f =ᶠ[𝓝 x] g) :
    chartHessian (𝓡 (n + 1)) f x = chartHessian (𝓡 (n + 1)) g x := by
  have h' : f ∘ (extChartAt (𝓡 (n + 1)) x).symm =ᶠ[𝓝 (extChartAt (𝓡 (n + 1)) x x)]
      g ∘ (extChartAt (𝓡 (n + 1)) x).symm :=
    ((continuousAt_extChartAt_symm x).tendsto.eventually (by
      rwa [extChartAt_to_inv x])).mono fun y hy => hy
  exact h'.fderiv.fderiv_eq

variable [IsManifold (𝓡 (n + 1)) ∞ M]

/-- In the chart `ψ`, `G'` is `G` with a birth inserted whose new critical points have the
indices `j` and `j + 1`. -/
structure IsBirth (G G' : M → ℝ) (j : ℕ) (a c : ℝ)
    (ψ : OpenPartialHomeomorph M (BirthModel.Space n)) : Prop where
  /-- The lower index. -/
  le : j ≤ n
  /-- The scale. -/
  scale_pos : 0 < a
  /-- The chart is smooth. -/
  mem_atlas : ψ ∈ IsManifold.maximalAtlas (𝓡 (n + 1)) ∞ M
  /-- The chart is large. -/
  closedBall_subset : closedBall 0 128 ⊆ ψ.target
  /-- The old function in the chart. -/
  eq_flat : ∀ x ∈ ψ.source, G x = a * flat (morseSign j) (ψ x) + c
  /-- The new function in the chart. -/
  eq_height : ∀ x ∈ ψ.source, G' x = a * height (morseSign j) 0 (ψ x) + c
  /-- The functions agree outside. -/
  eq_outside : ∀ x ∉ ψ.source, G' x = G x

namespace IsBirth

variable {G G' : M → ℝ} {j : ℕ} {a c : ℝ} {ψ : OpenPartialHomeomorph M (BirthModel.Space n)}
  {x : M} (h : IsBirth G G' j a c ψ)
include h

omit [IsManifold (𝓡 (n + 1)) ∞ M] in
/-- Outside the ball in which the cut-off lives the two functions agree. -/
theorem eq_of_notMem (hx : x ∉ ψ.source ∩ ψ ⁻¹' ball 0 46) : G' x = G x := by
  by_cases hxs : x ∈ ψ.source
  · rw [h.eq_height x hxs, h.eq_flat x hxs, height_zero_eq_flat]
    have h46 : (46 : ℝ) ≤ ‖ψ x‖ := not_lt.1 fun hlt => hx ⟨hxs, mem_ball_zero_iff.2 hlt⟩
    nlinarith
  · exact h.eq_outside x hxs

omit [IsManifold (𝓡 (n + 1)) ∞ M] in
/-- The core ball is inside the chart. -/
theorem core_subset_source {r : ℝ} (hr : r ≤ 128) : ψ.symm '' closedBall 0 r ⊆ ψ.source := by
  rintro _ ⟨y, hy, rfl⟩
  exact ψ.map_target (h.closedBall_subset (closedBall_subset_closedBall hr hy))

omit [IsManifold (𝓡 (n + 1)) ∞ M] in
/-- The preimage of the ball of radius `46` is closed. -/
theorem isClosed_core [T2Space M] : IsClosed (ψ.symm '' closedBall 0 46) :=
  ((isCompact_closedBall (0 : BirthModel.Space n) 46).image_of_continuousOn
    (ψ.continuousOn_symm.mono
    ((closedBall_subset_closedBall (by norm_num)).trans h.closedBall_subset))).isClosed

omit [IsManifold (𝓡 (n + 1)) ∞ M] in
/-- Near a point outside the closed ball of radius `46` the two functions agree. -/
theorem eventuallyEq [T2Space M] (hx : x ∉ ψ.symm '' closedBall 0 46) : G' =ᶠ[𝓝 x] G := by
  filter_upwards [h.isClosed_core.isOpen_compl.mem_nhds hx] with y hy
  exact h.eq_of_notMem fun hy' => hy ⟨ψ y, ball_subset_closedBall hy'.2, ψ.left_inv hy'.1⟩

omit [IsManifold (𝓡 (n + 1)) ∞ M] in
/-- Outside the chart the two functions agree near each point. -/
theorem eventuallyEq_of_notMem [T2Space M] (hx : x ∉ ψ.source) : G' =ᶠ[𝓝 x] G :=
  h.eventuallyEq fun hmem => hx (h.core_subset_source (by norm_num) hmem)

/-- In the chart the old function has no critical point. -/
theorem not_isCriticalPoint (hG : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ G) (hx : x ∈ ψ.source) :
    ¬IsCriticalPoint (𝓡 (n + 1)) G x := by
  rw [isCriticalPoint_iff_fderiv_extend_eq_zero h.mem_atlas hx
    BoundarylessManifold.isInteriorPoint
    (hG.of_le (WithTop.coe_le_coe.2 le_top)).contMDiffAt]
  intro h0
  have hev : G ∘ (ψ.extend (𝓡 (n + 1))).symm =ᶠ[𝓝 (ψ x)]
      fun y => a * flat (morseSign j) y + c :=
    (ψ.open_target.eventually_mem (ψ.map_source hx)).mono fun y hy => by
      simp [h.eq_flat _ (ψ.map_target hy), ψ.right_inv hy]
  simp only [OpenPartialHomeomorph.extend_coe, Function.comp_apply, modelWithCornersSelf_coe,
    id_eq] at h0
  rw [hev.fderiv_eq, flat_eq_cubic,
    (((hasFDerivAt_cubic (morseSign j) 1 (ψ x)).const_mul a).add_const c).fderiv] at h0
  have h4 := DFunLike.congr_fun h0 (basisVector 0)
  simp only [smul_apply, zero_apply, smul_eq_mul, cubicD_basisVector_zero, mul_eq_zero,
    h.scale_pos.ne', false_or] at h4
  nlinarith [sq_nonneg (ψ x 0)]

/-- In the chart the critical points of the new function are the two points. -/
theorem isCriticalPoint_iff (hG' : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ G') (hx : x ∈ ψ.source) :
    IsCriticalPoint (𝓡 (n + 1)) G' x ↔ ψ x = axisPoint n 1 ∨ ψ x = axisPoint n (-1) := by
  rw [isCriticalPoint_iff_fderiv_extend_eq_zero h.mem_atlas hx
    BoundarylessManifold.isInteriorPoint
    (hG'.of_le (WithTop.coe_le_coe.2 le_top)).contMDiffAt]
  have hev : G' ∘ (ψ.extend (𝓡 (n + 1))).symm =ᶠ[𝓝 (ψ x)]
      fun y => a * height (morseSign j) 0 y + c :=
    (ψ.open_target.eventually_mem (ψ.map_source hx)).mono fun y hy => by
      simp [h.eq_height _ (ψ.map_target hy), ψ.right_inv hy]
  have hd : DifferentiableAt ℝ (height (morseSign j) 0) (ψ x) :=
    (contDiff_height _ 0).differentiable (by simp) _
  simp only [OpenPartialHomeomorph.extend_coe, Function.comp_apply, modelWithCornersSelf_coe,
    id_eq]
  rw [hev.fderiv_eq, fderiv_fun_add (hd.const_mul a) (differentiableAt_const c),
    fderiv_const_mul hd]
  simp only [fderiv_fun_const, Pi.zero_apply, add_zero, smul_eq_zero, h.scale_pos.ne', false_or]
  refine ⟨fun h0 => by_contra fun hne => ?_, ?_⟩
  · push Not at hne
    have := fderiv_height_field_pos (morseSign_sq j) (left_mem_Icc.2 zero_le_one) hne.1 hne.2
    simp [h0] at this
  · rintro (e | e) <;> rw [e]
    exacts [(fderiv_height_point _ 0 (one_pow 2)).1,
      (fderiv_height_point _ 0 (by norm_num)).1]

omit [IsManifold (𝓡 (n + 1)) ∞ M] in
/-- The point of the birth over `(u, 0)`, `u = ±1`, is in the chart. -/
theorem axisPoint_mem_target {u : ℝ} (hu : u ^ 2 = 1) : axisPoint n u ∈ ψ.target := by
  refine h.closedBall_subset (mem_closedBall_zero_iff.2 ?_)
  have : ‖axisPoint n u‖ ^ 2 = 1 := by
    rw [norm_sq_eq]
    simp [transSq, hu]
  nlinarith [norm_nonneg (axisPoint n u)]

/-- A new critical point: the index is `j` for `u = 1` and `j + 1` for `u = -1`. -/
theorem exists_chartHessian_eq (hG' : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ G') {u : ℝ}
    (hu : u = 1 ∨ u = -1) :
    IsCriticalPoint (𝓡 (n + 1)) G' (ψ.symm (axisPoint n u)) ∧
      ∃ A : BirthModel.Space n ≃L[ℝ] BirthModel.Space n, ∀ v,
        chartHessian (𝓡 (n + 1)) G' (ψ.symm (axisPoint n u)) v v =
          2 * morseForm (if u = 1 then j else j + 1) (A v) := by
  classical
  have hu2 : u ^ 2 = 1 := sq_eq_one_iff.2 hu
  set p := ψ.symm (axisPoint n u)
  have ht := h.axisPoint_mem_target hu2
  have hp : p ∈ ψ.source := ψ.map_target ht
  have hψp : ψ p = axisPoint n u := ψ.right_inv ht
  have hc : IsCriticalPoint (𝓡 (n + 1)) G' p := (h.isCriticalPoint_iff hG' hp).2 (by
    rw [hψp]
    rcases hu with rfl | rfl <;> simp)
  obtain ⟨T, hT⟩ := exists_chartHessian_eq_of_mem_maximalAtlas h.mem_atlas hp
    (hG'.of_le (WithTop.coe_le_coe.2 le_top)).contMDiffAt hc
  have hev : fderiv ℝ (G' ∘ ψ.symm) =ᶠ[𝓝 (ψ p)]
      fun y => a • fderiv ℝ (height (morseSign j) 0) y := by
    filter_upwards [ψ.open_target.mem_nhds (ψ.map_source hp)] with y hy
    have hev' : G' ∘ ψ.symm =ᶠ[𝓝 y] fun y => a * height (morseSign j) 0 y + c :=
      (ψ.open_target.eventually_mem hy).mono fun z hz => by
        simp [h.eq_height _ (ψ.map_target hz), ψ.right_inv hz]
    have hd : DifferentiableAt ℝ (height (morseSign (n := n) j) 0) y :=
      (contDiff_height _ 0).differentiable (by simp) _
    rw [hev'.fderiv_eq, fderiv_fun_add (hd.const_mul a) (differentiableAt_const c),
      fderiv_const_mul hd]
    simp
  have hd2 : DifferentiableAt ℝ (fderiv ℝ (height (morseSign (n := n) j) 0)) (axisPoint n u) :=
    (((contDiff_height _ 0).fderiv_right (m := ∞) (by simp)).differentiable (by simp)) _
  have hda : fderiv ℝ (fun y => a • fderiv ℝ (height (morseSign (n := n) j) 0) y) (axisPoint n u) =
      a • fderiv ℝ (fderiv ℝ (height (morseSign j) 0)) (axisPoint n u) :=
    (hd2.hasFDerivAt.const_smul a).fderiv
  -- the signs of the coordinates and their sorting
  set w : Fin (n + 1) → ℝ := Fin.cons u (morseSign j) with hw
  have hsort : ∃ σ : Equiv.Perm (Fin (n + 1)),
      ∀ l, w (σ l) = morseSign (if u = 1 then j else j + 1) l := by
    rcases hu with rfl | rfl
    · refine ⟨(Fin.cycleRange ⟨j, Nat.lt_succ_of_le h.le⟩), fun l => ?_⟩
      rw [if_pos rfl]
      rcases lt_trichotomy (l : ℕ) j with hl | hl | hl
      · have hl' : l < ⟨j, Nat.lt_succ_of_le h.le⟩ := hl
        rw [Fin.cycleRange_of_lt hl']
        have hnl : (l : ℕ) < n := hl.trans_le h.le
        have e : l + 1 = (⟨l, hnl⟩ : Fin n).succ :=
          Fin.ext (by simp [Fin.val_add_one_of_lt (lt_of_lt_of_le hl' (Fin.le_last _))])
        rw [e, hw, Fin.cons_succ]
        simp [morseSign, hl]
      · rw [Fin.cycleRange_of_eq (Fin.ext hl), hw, Fin.cons_zero]
        simp [morseSign, hl]
      · rw [Fin.cycleRange_of_gt (show ⟨j, Nat.lt_succ_of_le h.le⟩ < l from hl)]
        obtain ⟨l', rfl⟩ := Fin.exists_succ_eq.2 (show l ≠ 0 by
          rintro rfl; simp at hl)
        rw [hw, Fin.cons_succ]
        have h1 : j < (l' : ℕ) + 1 := by simpa using hl
        simp [morseSign, show ¬(l' : ℕ) < j by omega, show ¬(l' : ℕ) + 1 < j by omega]
    · refine ⟨1, fun l => ?_⟩
      rw [if_neg (by norm_num)]
      refine Fin.cases ?_ (fun l => ?_) l
      · simp [w, morseSign]
      · simp [w, morseSign]
  obtain ⟨σ, hσ⟩ := hsort
  set A : BirthModel.Space n ≃L[ℝ] BirthModel.Space n := T.trans
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm).toContinuousLinearEquiv.trans
      (ContinuousLinearEquiv.smulLeft (Units.mk0 (√a) (Real.sqrt_pos.2 h.scale_pos).ne')))
  refine ⟨hc, A, fun v => ?_⟩
  have hdiag : chartHessian (𝓡 (n + 1)) G' p v v = 2 * a * ∑ l, w l * T v l ^ 2 := by
    rw [hT, hev.fderiv_eq, hψp, hda, smul_apply, smul_apply,
      (fderiv_height_point _ 0 hu2).2, Fin.sum_univ_succ, mul_add, Finset.mul_sum, smul_eq_mul,
      mul_add, Finset.mul_sum]
    simp only [hw, Fin.cons_zero, Fin.cons_succ]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  rw [hdiag, morseForm, ← Equiv.sum_comp σ, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hAl : A v l = √a * T v (σ l) := by
    simp [A, ContinuousLinearEquiv.smulLeft, LinearIsometryEquiv.piLpCongrLeft_apply,
      Equiv.piCongrLeft']
  rw [hσ, hAl, mul_pow, Real.sq_sqrt h.scale_pos.le]
  ring

variable [T2Space M]

/-- A critical point of the new function is one of the two points or an old one. -/
theorem eq_or_of_isCriticalPoint (hG' : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ G')
    (hx : IsCriticalPoint (𝓡 (n + 1)) G' x) :
    x = ψ.symm (axisPoint n 1) ∨ x = ψ.symm (axisPoint n (-1)) ∨
      x ∉ ψ.source ∧ G' =ᶠ[𝓝 x] G ∧ IsCriticalPoint (𝓡 (n + 1)) G x := by
  by_cases hxs : x ∈ ψ.source
  · rcases (h.isCriticalPoint_iff hG' hxs).1 hx with e | e
    exacts [.inl (by rw [← e, ψ.left_inv hxs]), .inr (.inl (by rw [← e, ψ.left_inv hxs]))]
  · have hev : G' =ᶠ[𝓝 x] G := h.eventuallyEq_of_notMem hxs
    exact .inr (.inr ⟨hxs, hev, (isCriticalPoint_iff_of_eventuallyEq hev).1 hx⟩)

end IsBirth

end HandleCalculus

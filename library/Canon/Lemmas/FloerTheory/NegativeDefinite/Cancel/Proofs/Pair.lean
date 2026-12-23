/-
Cancelling two critical points of neighbouring index joined by one orbit.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.Cancel.Proofs.Escape

/-!
# Cancelling a pair

Two critical points in a slab of a function, joined by a single orbit about which the field has
the standard coordinates, are removed by changing the function on a compact part of the slab.  The
field is pushed along the axis in a tube so thin that the old orbits which leave the box never
return to it; then all orbits cross the slab, and their time is the new function.

## Main results

* `FloerTheory.NegativeDefinite.IsPairBox.exists_cancel`: the cancellation.
-/

noncomputable section

open Set Filter Function Canon Canon.MorseDynamics
open scoped Manifold ContDiff Topology

namespace FloerTheory.NegativeDefinite.IsPairBox

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] [IsManifold (𝓡 (n + 1)) ∞ M]
  {f : M → ℝ} {X : M → EuclideanSpace ℝ (Fin (n + 1))} {φ : ℝ → M → M} {O : Set M} {b c : ℝ}
  {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n + 1)))} {σ : ℝ → ℝ}
  {ε : Fin (n + 1) → ℝ} {u₀ u₁ R : ℝ}

/-- The points of the chart whose orbits reach above the upper level form an open set. -/
theorem isOpen_reach (h : IsPairBox f X φ O b c e σ ε u₀ u₁ R) :
    IsOpen (e.target ∩ e.symm ⁻¹' {x | ∃ t, c < f (φ t x)}) := by
  refine e.isOpen_inter_preimage_symm ?_
  simp only [Set.ofPred_exists]
  exact isOpen_iUnion fun t => isOpen_lt continuous_const
    (h.contMDiff_height.continuous.comp (h.isFlowOf.contMDiff_time t).continuous)

/-- Beside the axis up to a little beyond the upper zero the exit reaches the upper level. -/
theorem exists_side (h : IsPairBox f X φ O b c e σ ε u₀ u₁ R) :
    ∃ v, 0 < v ∧ v ≤ u₁ ∧ ∀ y ∈ pairBox ε u₀ u₁ R, part (-1) ε y = 0 → part 1 ε y = R →
      y 0 ≤ v → ∃ t, c < f (φ t (e.symm y)) := by
  set Bad := (pairBox ε u₀ u₁ R ∩ {y | part (-1) ε y = 0 ∧ part 1 ε y = R ∧ 0 ≤ y 0}) \
    (e.target ∩ e.symm ⁻¹' {x | ∃ t, c < f (φ t x)})
  have hcl : IsClosed {y : EuclideanSpace ℝ (Fin (n + 1)) |
      part (-1) ε y = 0 ∧ part 1 ε y = R ∧ 0 ≤ y 0} := by
    have h₁ : IsClosed {y | part (-1) ε y = 0} := isClosed_eq continuous_part continuous_const
    have h₂ : IsClosed {y | part 1 ε y = R} := isClosed_eq continuous_part continuous_const
    have h₃ : IsClosed {y : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ y 0} :=
      isClosed_le continuous_const (by fun_prop)
    exact h₁.inter (h₂.inter h₃)
  have hc : IsCompact Bad := ((isCompact_pairBox h.sign).inter_right hcl).diff h.isOpen_reach
  have hpos : ∀ y ∈ Bad, 0 < y 0 := fun y hy => by
    refine lt_of_le_of_ne hy.1.2.2.2 fun e' => hy.2 ⟨h.box_subset hy.1.1, ?_⟩
    exact h.ascends y hy.1.1 hy.1.2.1 e'.ge fun h0 =>
      absurd (hy.1.2.2.1.symm.trans h0) h.radius_pos.ne'
  have hc0 : Continuous fun y : EuclideanSpace ℝ (Fin (n + 1)) => y 0 := by fun_prop
  obtain ⟨m, hm, hm'⟩ := hc.exists_forall_le' hc0.continuousOn hpos
  refine ⟨min (m / 2) u₁, lt_min (half_pos hm) h.right_pos, min_le_right _ _,
    fun y hy h₂ h₁ hu => ?_⟩
  by_cases hy0 : y 0 ≤ 0
  · exact h.ascends y hy h₂ hy0 fun h0 => absurd (h₁.symm.trans h0) h.radius_pos.ne'
  by_contra hno
  have := hm' y ⟨⟨hy, h₂, h₁, (not_le.1 hy0).le⟩, fun h' => hno h'.2⟩
  linarith [min_le_left (m / 2) u₁]

/-- A thin exit reaches the upper level. -/
theorem exists_thin (h : IsPairBox f X φ O b c e σ ε u₀ u₁ R)
    (hside : ∀ y ∈ pairBox ε u₀ u₁ R, part (-1) ε y = 0 → part 1 ε y = R →
      ∃ t, c < f (φ t (e.symm y))) :
    ∃ r, 0 < r ∧ r ≤ R ∧ ∀ y ∈ exitSet ε u₀ u₁ R r, ∃ t, c < f (φ t (e.symm y)) := by
  set Bad := (pairBox ε u₀ u₁ R ∩ {y | part 1 ε y = R ∨ y 0 = u₀}) \
    (e.target ∩ e.symm ⁻¹' {x | ∃ t, c < f (φ t x)})
  have hc : IsCompact Bad := ((isCompact_pairBox h.sign).inter_right
    ((isClosed_eq continuous_part continuous_const).union
      (isClosed_eq (by fun_prop) continuous_const))).diff h.isOpen_reach
  have hpos : ∀ y ∈ Bad, 0 < part (-1) ε y := fun y hy => by
    refine lt_of_le_of_ne part_nonneg fun e' => hy.2 ⟨h.box_subset hy.1.1, ?_⟩
    rcases hy.1.2 with h' | h'
    · exact hside y hy.1.1 e'.symm h'
    · exact h.ascends y hy.1.1 e'.symm (h' ▸ by linarith [h.left_lt]) fun _ => h' ▸ h.left_lt
  obtain ⟨m, hm, hm'⟩ := hc.exists_forall_le' (f := part (-1) ε) continuous_part.continuousOn hpos
  refine ⟨min (m / 2) R, lt_min (half_pos hm) h.radius_pos, min_le_right _ _, fun y hy => ?_⟩
  by_contra hno
  have := hm' y ⟨⟨hy.1, hy.2.2⟩, fun h' => hno h'.2⟩
  linarith [min_le_left (m / 2) R, hy.2.1]

variable [T2Space M]

/-- The orbit pieces from a thin exit up to the upper level miss the axis. -/
theorem exists_swept (h : IsPairBox f X φ O b c e σ ε u₀ u₁ R) {r : ℝ}
    (hreach : ∀ y ∈ exitSet ε u₀ u₁ R r, ∃ t, c < f (φ t (e.symm y))) :
    ∃ S : Set M, IsClosed S ∧
      (∀ u ∈ Ioo u₀ u₁, e.symm (EuclideanSpace.single 0 u) ∉ S) ∧
      ∀ y ∈ exitSet ε u₀ u₁ R r, ∃ T, 0 ≤ T ∧ c < f (φ T (e.symm y)) ∧
        ∀ t ∈ Icc 0 T, φ t (e.symm y) ∈ S := by
  have hE : IsCompact (exitSet ε u₀ u₁ R r) := (isCompact_pairBox h.sign).inter_right
    ((isClosed_le continuous_part continuous_const).inter
      ((isClosed_eq continuous_part continuous_const).union
        (isClosed_eq (by fun_prop) continuous_const)))
  have hEt : exitSet ε u₀ u₁ R r ⊆ e.target := fun y hy => h.box_subset hy.1
  have hlater : ∀ {x : M} {s t : ℝ}, c < f (φ s x) → s ≤ t → c < f (φ t x) := by
    intro x s t hs hst
    rcases hst.eq_or_lt with rfl | hst
    · exact hs
    · exact sub_pos.1 ((h.isFlowCut_level (.inr rfl)).pos_of_lt h.isFlowOf
        (sub_nonneg.2 hs.le) hst)
  obtain ⟨N, hN⟩ := hE.elim_directed_cover
    (fun N : ℕ => e.target ∩ e.symm ⁻¹' {x | c < f (φ N x)})
    (fun N => e.isOpen_inter_preimage_symm (isOpen_lt continuous_const
      (h.contMDiff_height.continuous.comp (h.isFlowOf.contMDiff_time _).continuous)))
    (fun y hy => by
      obtain ⟨t, ht⟩ := hreach y hy
      obtain ⟨N, hN⟩ := exists_nat_ge t
      exact mem_iUnion.2 ⟨N, hEt hy, hlater ht hN⟩)
    (directed_of_isDirected_le fun N N' hNN y hy =>
      ⟨hy.1, hlater hy.2 (Nat.cast_le.2 hNN)⟩)
  set S := (fun q : ℝ × EuclideanSpace ℝ (Fin (n + 1)) => φ q.1 (e.symm q.2)) ''
    (Icc 0 (N : ℝ) ×ˢ exitSet ε u₀ u₁ R r)
  refine ⟨S, ?_, ?_, fun y hy => ⟨N, Nat.cast_nonneg N, (hN hy).2,
    fun t ht => ⟨(t, y), ⟨ht, hy⟩, rfl⟩⟩⟩
  · exact ((isCompact_Icc.prod hE).image_of_continuousOn
      (h.isFlowOf.continuous.comp_continuousOn (continuousOn_fst.prodMk
        ((e.continuousOn_symm.mono hEt).comp continuousOn_snd fun q hq => hq.2)))).isClosed
  rintro u hu ⟨⟨t, y⟩, ⟨ht, hy⟩, hty⟩
  have hty : φ t (e.symm y) = e.symm (EuclideanSpace.single 0 u) := hty
  by_cases hu1 : -1 ≤ u
  · -- then the orbit stays below the level
    obtain ⟨v, hv, hflow⟩ := h.flow_axis_mem ⟨h.right_pos.le, le_rfl⟩ ⟨hu1, hu.2.le⟩
      (sub_nonneg.2 ht.2)
    have hmem : e.symm (EuclideanSpace.single 0 v) ∈ O := h.box_mem
      ⟨_, ⟨⟨by simp; linarith [hv.1, h.left_lt], by simp; exact hv.2⟩,
        (part_single v).trans_le h.radius_pos.le, (part_single v).trans_le h.radius_pos.le⟩, rfl⟩
    have hc' : c < f (φ N (e.symm y)) := (hN hy).2
    rw [show (N : ℝ) = (N - t) + t by ring, h.isFlowOf.map_add, hty, hflow] at hc'
    linarith [(h.mem_Ioo _ hmem).2]
  -- then it comes from the axis
  rw [not_le] at hu1
  obtain ⟨v, hv, hflow⟩ := h.flip.flow_axis_mem (r := -1 - u) (u := -1 - u)
    ⟨by linarith, by linarith [hu.1]⟩ ⟨by linarith [hu.1], le_rfl⟩ ht.1
  have hflip : ∀ s : ℝ, (e.transHomeomorph (axisFlipHomeomorph n)).symm
      (EuclideanSpace.single 0 (-1 - s)) = e.symm (EuclideanSpace.single 0 s) := fun s => by
    show e.symm (axisFlip _) = _
    congr 1
    ext l
    rcases eq_or_ne l 0 with rfl | hl
    · simp [axisFlip_zero]
    · simp [axisFlip_of_ne hl, hl]
  obtain ⟨w, rfl⟩ : ∃ w, v = -1 - w := ⟨-1 - v, by ring⟩
  rw [hflip, hflip, ← hty, ← h.isFlowOf.map_add, neg_add_cancel, h.isFlowOf.map_zero] at hflow
  have hwbox : (EuclideanSpace.single 0 w : EuclideanSpace ℝ (Fin (n + 1))) ∈ e.target :=
    h.box_subset ⟨⟨by simp; linarith [hv.2, hu.1], by simp; linarith [hv.1, h.right_pos]⟩,
      (part_single w).trans_le h.radius_pos.le, (part_single w).trans_le h.radius_pos.le⟩
  have heq : y = EuclideanSpace.single 0 w := e.symm.injOn (hEt hy) hwbox hflow
  rcases hy.2.2 with h' | h'
  · rw [heq, part_single] at h'
    exact h.radius_pos.ne h'
  · rw [heq] at h'
    simp at h'
    linarith [hv.2, hu.1]

omit [T2Space M] in
/-- The reflection turns the direction of the axis round. -/
theorem differential_flip_symm_single (h : IsPairBox f X φ O b c e σ ε u₀ u₁ R)
    {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : axisFlip y ∈ e.target) :
    differential (𝓡 (n + 1)) (𝓡 (n + 1)) (e.transHomeomorph (axisFlipHomeomorph n)).symm y
        (EuclideanSpace.single 0 1) =
      -differential (𝓡 (n + 1)) (𝓡 (n + 1)) e.symm (axisFlip y) (EuclideanSpace.single 0 1) := by
  have hcomp : differential (𝓡 (n + 1)) (𝓡 (n + 1))
      (e.transHomeomorph (axisFlipHomeomorph n)).symm y =
      (differential (𝓡 (n + 1)) (𝓡 (n + 1)) e.symm (axisFlip y)).comp (fderiv ℝ axisFlip y) := by
    show mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (e.symm ∘ axisFlip) y = _
    rw [mfderiv_comp y ((mdifferentiable_chart h.mem_atlas).mdifferentiableAt_symm hy)
      (hasFDerivAt_axisFlip.differentiableAt.mdifferentiableAt), mfderiv_eq_fderiv]
    rfl
  rw [hcomp, ContinuousLinearMap.comp_apply, hasFDerivAt_axisFlip.fderiv, ← map_neg]
  congr 1
  ext l
  rcases eq_or_ne l 0 with rfl | hl
  · simp
    norm_num
  · simp [hl]

variable [CompactSpace M]

/-- **Cancellation.**  The pair is removed by a change of the function on a compact part of the
slab. -/
theorem exists_cancel (h : IsPairBox f X φ O b c e σ ε u₀ u₁ R) :
    ∃ (g : M → ℝ) (K : Set M), ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ g ∧ IsCompact K ∧ K ⊆ O ∧
      (∀ z ∉ K, g =ᶠ[𝓝 z] f) ∧ ∀ z ∈ O, ¬ Canon.IsCriticalPoint (𝓡 (n + 1)) g z := by
  -- the box
  obtain ⟨v₁, hv₁, hv₁', hside⟩ := h.exists_side
  obtain ⟨w₁, hw₁, hw₁', hside'⟩ := h.flip.exists_side
  have hb := h.mono (v₀ := -1 - w₁) (v₁ := v₁) (by linarith) hv₁' (by linarith) hv₁
  obtain ⟨r, hr, hrR, hreach⟩ := hb.exists_thin fun y hy h₂ h₁ =>
    hside y ⟨⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩, hy.2⟩ h₂ h₁ hy.1.2
  obtain ⟨r', hr', hr'R, hreach'⟩ := hb.flip.exists_thin fun y hy h₂ h₁ =>
    hside' y ⟨⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩, hy.2⟩ h₂ h₁
      (by linarith [hy.1.2])
  obtain ⟨S, hSc, hSax, hS⟩ := hb.exists_swept hreach
  obtain ⟨S', hS'c, hS'ax, hS'⟩ := hb.flip.exists_swept hreach'
  set v₀ := -1 - w₁ with hv₀def
  set a₀ := (v₀ - 1) / 2 with ha₀def
  set a₁ := v₁ / 2 with ha₁def
  have ha₀ : v₀ < a₀ ∧ a₀ < -1 := by constructor <;> linarith
  have ha₁ : 0 < a₁ ∧ a₁ < v₁ := by constructor <;> linarith
  -- the thickness
  set total : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y => part 1 ε y + part (-1) ε y
  have htotal : Continuous total := continuous_part.add continuous_part
  set Bad := (pairBox ε v₀ v₁ R ∩ e.symm ⁻¹' (S ∪ S')) ∩ {y | y 0 ∈ Icc a₀ a₁}
  have hBad : IsCompact Bad := ((isCompact_pairBox h.sign).of_isClosed_subset
    ((e.continuousOn_symm.mono hb.box_subset).preimage_isClosed_of_isClosed
      (isCompact_pairBox h.sign).isClosed (hSc.union hS'c)) inter_subset_left).inter_right
    (isClosed_Icc.preimage (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin (n + 1)) =>
      y 0))
  obtain ⟨m, hm, hm'⟩ := hBad.exists_forall_le' (f := total) htotal.continuousOn
    (a := 0) fun y hy => by
      refine lt_of_le_of_ne (add_nonneg part_nonneg part_nonneg) fun e' => ?_
      obtain ⟨h₁, h₂⟩ := (add_eq_zero_iff_of_nonneg part_nonneg part_nonneg).1 e'.symm
      have hy' := eq_single_of_part h.sign h₁ h₂
      rcases hy.1.2 with hyS | hyS
      · refine hSax (y 0) ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩ ?_
        rwa [← hy']
      · refine hS'ax (-1 - y 0) ⟨by linarith [hy.2.2], by linarith [hy.2.1]⟩ ?_
        have e'' : axisFlip (EuclideanSpace.single (0 : Fin (n + 1)) (-1 - y 0)) =
            EuclideanSpace.single 0 (y 0) := by
          ext l
          rcases eq_or_ne l 0 with rfl | hl
          · simp [axisFlip_zero]
          · simp [axisFlip_of_ne hl, hl]
        show e.symm (axisFlip _) ∈ S'
        rwa [e'', ← hy']
  obtain ⟨δ, hδ, hδm, hδr, hδr'⟩ : ∃ δ, 0 < δ ∧ 2 * δ < m ∧ 2 * δ ≤ r ∧ 2 * δ ≤ r' :=
    ⟨min m (min r r') / 3, by positivity, by linarith [min_le_left m (min r r')],
      by linarith [min_le_right m (min r r'), min_le_left r r', lt_min hm (lt_min hr hr')],
      by linarith [min_le_right m (min r r'), min_le_right r r', lt_min hm (lt_min hr hr')]⟩
  -- the push
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := v₀) (b := v₁)).exists_bound_of_continuousOn
    h.continuous_speed.continuousOn
  set β : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y =>
    (max C 0 + 1) * (ramp a₀ (-1) (y 0) * (1 - ramp 0 a₁ (y 0))) *
      (1 - ramp δ (2 * δ) (total y)) with hβdef
  set K := pairBox ε v₀ v₁ R ∩ {y | y 0 ∈ Icc a₀ a₁ ∧ total y ≤ 2 * δ}
  have hKc : IsCompact K := (isCompact_pairBox h.sign).inter_right
    ((isClosed_Icc.preimage (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin (n + 1)) =>
      y 0)).inter (isClosed_le htotal continuous_const))
  have hr01 : ∀ {x₀ x₁ x : ℝ}, 0 ≤ ramp x₀ x₁ x ∧ ramp x₀ x₁ x ≤ 1 := fun {_ _ _} =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hβs : ContDiff ℝ ∞ β := by
    have h0 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin (n + 1)) => y 0 :=
      (EuclideanSpace.proj (0 : Fin (n + 1)) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).contDiff
    rw [hβdef]
    exact (contDiff_const.mul ((contDiff_ramp.comp h0).mul
      (contDiff_const.sub (contDiff_ramp.comp h0)))).mul
      (contDiff_const.sub (contDiff_ramp.comp (contDiff_part.add contDiff_part)))
  have hβ0 : ∀ y, 0 ≤ β y := fun y => mul_nonneg (mul_nonneg (by positivity)
    (mul_nonneg hr01.1 (sub_nonneg.2 hr01.2))) (sub_nonneg.2 hr01.2)
  have hβK : ∀ y ∉ K, β y = 0 := by
    intro y hy
    by_cases hu : y 0 ∈ Icc a₀ a₁
    · have ht : 2 * δ < total y := by
        by_contra! ht
        exact hy ⟨⟨⟨by linarith [hu.1], by linarith [hu.2]⟩,
          by linarith [part_nonneg (s := -1) (ε := ε) (y := y),
            show part 1 ε y + part (-1) ε y ≤ 2 * δ from ht],
          by linarith [part_nonneg (s := 1) (ε := ε) (y := y),
            show part 1 ε y + part (-1) ε y ≤ 2 * δ from ht]⟩, hu, ht⟩
      simp only [β, ramp_eq_one (by linarith : δ < 2 * δ) ht.le, sub_self, mul_zero]
    · rcases not_and_or.1 hu with hu | hu <;> rw [not_le] at hu
      · simp [β, ramp_eq_zero ha₀.2 hu.le]
      · simp [β, ramp_eq_one ha₁.1 hu.le]
  have hdrive : ∀ y ∈ pairBox ε v₀ v₁ R, total y ≤ δ → σ (y 0) < β y := by
    intro y hy ht
    by_cases hu : y 0 ∈ Icc (-1) 0
    · simp only [β, ramp_eq_one ha₀.2 hu.1, ramp_eq_zero ha₁.1 hu.2,
        ramp_eq_zero (by linarith : δ < 2 * δ) ht, sub_zero, mul_one]
      linarith [hC _ hy.1, Real.norm_eq_abs (σ (y 0)) ▸ le_abs_self (σ (y 0)), le_max_left C 0]
    · refine (hb.speed_neg _ hy.1 ?_).trans_le (hβ0 y)
      rcases not_and_or.1 hu with hu | hu <;> rw [not_le] at hu
      exacts [.inl hu, .inr hu]
  set w : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) := fun y =>
    -(β y • EuclideanSpace.single 0 1)
  have hw0 : ∀ y ∉ K, w y = 0 := fun y hy => by simp [w, hβK y hy]
  have hKt : K ⊆ e.target := inter_subset_left.trans hb.box_subset
  set Y : M → EuclideanSpace ℝ (Fin (n + 1)) := fun x => X x + chartPush e w x
  have hY : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞
      fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 (n + 1)) M) :=
    h.contMDiff_field.add_section (contMDiff_chartPush h.mem_atlas
      (hβs.smul contDiff_const).neg hKt hKc hw0)
  have hout : ∀ x ∉ e.symm '' K, Y x = X x := fun x hx => by
    simp [Y, chartPush_eq_zero hw0 hx]
  have hfield : ∀ y ∈ e.target, differential (𝓡 (n + 1)) (𝓡 (n + 1)) e.symm y
      (pairVel σ ε y - β y • EuclideanSpace.single 0 1) = Y (e.symm y) := fun y hy => by
    simp only [Y, chartPush, if_pos (e.map_target hy), e.right_inv hy, w]
    rw [← h.field y hy, ← map_add, sub_eq_add_neg]
  have hKO : e.symm '' K ⊆ O := (image_mono inter_subset_left).trans hb.box_mem
  obtain ⟨ψ, hψ⟩ := exists_isFlowOf hY
  have hclear : ∀ {z}, z ∈ K → e.symm z ∉ S ∪ S' := fun {z} hz hzS => by
    linarith [hm' z ⟨⟨hz.1, hzS⟩, hz.2.1⟩, hz.2.2]
  -- upwards
  have hup : ∀ x ∈ O, ∃ t, 0 ≤ t ∧ c < f (ψ t x) := fun x hx =>
    hb.reach_up hψ hY hβs.continuous hβ0 hfield hKc hr
      (fun y hy => ⟨hy.1, by
        linarith [part_nonneg (s := 1) (ε := ε) (y := y),
          show part 1 ε y + part (-1) ε y ≤ 2 * δ from hy.2.2]⟩)
      hout hδ (fun y hy h₁ h₂ => hdrive y hy (by simp only [total]; linarith))
      (fun y hy => by
        obtain ⟨T, hT, hTc, hTS⟩ := hS y hy
        exact ⟨T, hT, hTc, fun t ht ⟨z, hz, hz'⟩ => hclear hz (hz' ▸ Or.inl (hTS t ht))⟩) hx
  -- downwards
  have hflipK : IsCompact (axisFlip '' K) := hKc.image contDiff_axisFlip.continuous
  have himage : (e.transHomeomorph (axisFlipHomeomorph n)).symm '' (axisFlip '' K) =
      e.symm '' K := by
    rw [image_image]
    refine image_congr fun z hz => ?_
    show e.symm (axisFlip (axisFlip z)) = e.symm z
    rw [axisFlip_axisFlip]
  have hback : ∀ z, axisFlip (axisFlip z) = (z : EuclideanSpace ℝ (Fin (n + 1))) := fun z =>
    axisFlip_axisFlip
  have hdown : ∀ x ∈ O, ∃ t, t ≤ 0 ∧ f (ψ t x) < b := fun x hx => by
    obtain ⟨t, ht, hlt⟩ := hb.flip.reach_up (Y := fun x => -Y x) (β := fun y => β (axisFlip y))
      (r := r') (δ := δ) hψ.reverse hY.neg_section
      (hβs.continuous.comp contDiff_axisFlip.continuous) (fun y => hβ0 _)
      (fun y hy => by
        have hy' : axisFlip y ∈ e.target := hy
        show _ = -Y (e.symm (axisFlip y))
        rw [map_sub, hb.flip.field y hy, map_smul, hb.differential_flip_symm_single hy',
          ← hfield _ hy', map_sub, h.field _ hy', map_smul]
        show -X (e.symm (axisFlip y)) - _ = _
        simp only [smul_neg, sub_neg_eq_add, neg_sub]
        abel)
      hflipK hr'
      (by
        rintro _ ⟨z, hz, rfl⟩
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · rw [axisFlip_zero]
          constructor <;> linarith [hz.1.1.1, hz.1.1.2]
        all_goals rw [part_axisFlip]
        · exact hz.1.2.2
        · rw [neg_neg]; exact hz.1.2.1
        · rw [neg_neg]
          linarith [part_nonneg (s := -1) (ε := ε) (y := z),
            show part 1 ε z + part (-1) ε z ≤ 2 * δ from hz.2.2])
      (fun x hx => by rw [hout x (himage ▸ hx)]) hδ
      (fun y hy h₁ h₂ => by
        have e₁ := part_axisFlip (s := -1) (ε := fun l => -ε l) (y := y)
        have e₂ := part_axisFlip (s := 1) (ε := fun l => -ε l) (y := y)
        simp only [neg_neg] at e₁ e₂
        have := hdrive (axisFlip y) ⟨by
          rw [axisFlip_zero]
          exact ⟨by linarith [hy.1.2], by linarith [hy.1.1]⟩, e₂.trans_le hy.2.2,
          e₁.trans_le hy.2.1⟩ (by simp only [total]; linarith)
        rwa [axisFlip_zero] at this)
      (fun y hy => by
        obtain ⟨T, hT, hTc, hTS⟩ := hS' y hy
        refine ⟨T, hT, hTc, fun t ht hmem => ?_⟩
        rw [himage] at hmem
        obtain ⟨z, hz, hz'⟩ := hmem
        exact hclear hz (hz' ▸ Or.inr (hTS t ht))) hx
    exact ⟨-t, by linarith, by linarith⟩
  exact exists_no_critical_of_reach h.contMDiff_height hY hψ h.lt h.isOpen h.mem_Ioo
    h.mem_of_mem_closure (fun x hx => by
      have hxO : x ∉ O := fun hxO => by
        rcases hx with hx | hx <;> linarith [(h.mem_Ioo x hxO).1, (h.mem_Ioo x hxO).2]
      rw [hout x fun h' => hxO (hKO h')]
      exact h.rise_level x hx) hup hdown

end FloerTheory.NegativeDefinite.IsPairBox

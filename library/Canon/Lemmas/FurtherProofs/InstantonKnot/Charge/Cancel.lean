/-
Zeros of opposite signs cancel.
-/
import Canon.Lemmas.Manifold.InteriorChart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.MoveZeros
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.OneSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.ZeroCount
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.PowerZero

/-!
# Zeros of opposite signs cancel

Let a section of a bundle of quaternion algebras over a four-manifold have finitely many zeros in a
connected open set, none of them degenerate.  If their number, counted with the signs of the
Jacobians, is zero, the section can be changed on a compact part of the open set so that it has no
zeros there.  So a gauge transformation which is given outside a compact part of the open set
extends over it if it does not change the charge.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_isSmooth_forall_ne_zero`: the zeros cancel.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_isSmooth_forall_ne_zero_of_abs_lt`: the
  extension of gauge transformations.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MeasureTheory Module Metric
open FurtherProofs.PropertyP (quaternionBasis)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {A B : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}
  {w : M → ℍ[ℝ]} {O L : Set M}

private theorem signType_cast_eq_zero {s : SignType} (h : (s : ℝ) = 0) : s = 0 := by
  cases s <;> simp_all

/-- **Zeros of opposite signs cancel.** -/
theorem exists_isSmooth_forall_ne_zero (hE : finrank ℝ E = 4) (hw : F.IsSmooth w) (hO : IsOpen O)
    (hOc : IsPreconnected O) (hwr : ∀ x ∈ O, F.IsRegularAt w x) (hwf : {x ∈ O | w x = 0}.Finite)
    (hs : ∑ p ∈ hwf.toFinset,
      (SignType.sign (quaternionBasis.det fun l => F.deriv l w p) : ℝ) = 0) :
    ∃ (v : M → ℍ[ℝ]) (L : Set M), F.IsSmooth v ∧ IsCompact L ∧ L ⊆ O ∧ (∀ x ∉ L, v x = w x) ∧
      ∀ x ∈ O, v x ≠ 0 := by
  classical
  rcases O.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨w, ∅, hw, isCompact_empty, empty_subset _, fun _ _ => rfl, fun x hx => hx.elim⟩
  -- coordinates in a gauge
  set k := T.index a
  let a' : T.piece k := ⟨a, T.mem_source_index a⟩
  obtain ⟨j, -, -, hjO, hjt, hj, hj', -⟩ := exists_openPartialHomeomorph_of_isInteriorPoint (I := I)
    (ContinuousLinearEquiv.ofFinrankEq (by rw [hE, Quaternion.finrank_eq_four]) : ℍ[ℝ] ≃L[ℝ] E)
    (x := a') BoundarylessManifold.isInteriorPoint
    ((hO.preimage continuous_subtype_val).mem_nhds (show a' ∈ Subtype.val ⁻¹' O from ha))
  have hjc : PropertyP.IsFreeChart I (TrivialGroup (T.piece k)) j :=
    ⟨hj, hj'.contMDiffOn, fun g _ _ _ => Subsingleton.elim g 1⟩
  have hsrc : ∀ y, j.symm y ∈ j.source := fun y => j.map_target (hjt ▸ mem_univ y)
  have hjs : ∀ y, j (j.symm y) = y := fun y => j.right_inv (hjt ▸ mem_univ y)
  -- the zeros are moved to the ball of radius one
  have hWo : IsOpen (Subtype.val '' (j.source ∩ j ⁻¹' ball 0 1)) :=
    (T.isOpen_source k).isOpenMap_subtype_val _ (j.isOpen_inter_preimage isOpen_ball)
  obtain ⟨w₁, L₁, hw₁, hL₁, hL₁O, hw₁L, hw₁0⟩ := MetricBundle.exists_isSmooth_forall_zero_mem
    (by omega) hO hOc hWo ⟨j.symm 0, hjO (hsrc 0), j.symm 0, ⟨hsrc 0, by simp [hjs]⟩, rfl⟩ hw hwf
  let f : T.piece k → ℍ[ℝ] := fun y => F.read k w₁ y
  have hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f := fun y => contMDiffAt_subtype_iff.2 (hw₁.contMDiffAt y.2)
  have hf0 : ∀ y, f y = 0 ↔ w₁ y = 0 := fun y => map_eq_zero_iff _ (F.turn k y).injective
  have hf1 : ∀ y ∈ j.source, f y = 0 → ‖j y‖ < 1 := fun y hy h0 => by
    obtain ⟨z, hz, hzy⟩ := hw₁0 y (hjO hy) ((hf0 y).1 h0)
    rw [← Subtype.val_injective hzy]
    exact mem_ball_zero_iff.1 hz.2
  -- Hopf's theorem
  obtain ⟨g, hg, hgf, hcase⟩ := exists_contDiff_sign_det_eq (f := f ∘ j.symm) zero_le_one one_lt_two
    fun y hy => ⟨(hf.comp hj' y).contDiffAt, fun h0 => by
      have h1 := hf1 _ (hsrc y) h0
      rw [hjs] at h1
      exact h1.not_gt hy⟩
  let C : Set (T.piece k) := j.symm '' closedBall 0 2
  have hC : IsCompact C := (isCompact_closedBall 0 2).image hj'.continuous
  have hCj : C ⊆ j.source := image_subset_iff.2 fun y _ => hsrc y
  have hjC : ∀ y ∈ j.source, y ∉ C → 2 < ‖j y‖ := fun y hy h => by
    by_contra! h1
    exact h ⟨j y, mem_closedBall_zero_iff.2 h1, j.left_inv hy⟩
  let G : T.piece k → ℍ[ℝ] := fun y => if y ∈ j.source then g (j y) else f y
  have hGC : ∀ y ∉ C, G y = f y := fun y hy => by
    by_cases h : y ∈ j.source
    · rw [show G y = g (j y) from if_pos h, hgf _ (hjC y h hy).le, Function.comp_apply,
        j.left_inv h]
    · exact if_neg h
  have hG : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ G := fun y => by
    by_cases h : y ∈ j.source
    · refine ((hg.contMDiff (j y)).comp y
        (hj.contMDiffAt (j.open_source.mem_nhds h))).congr_of_eventuallyEq ?_
      filter_upwards [j.open_source.mem_nhds h] with z hz using if_pos hz
    · refine (hf y).congr_of_eventuallyEq ?_
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun h1 => h (hCj h1)] with z hz
        using hGC z hz
  let G' : M → ℍ[ℝ] := fun x => if h : x ∈ T.source k then G ⟨x, h⟩ else 0
  have hG' : ∀ y : T.piece k, G' y = G y := fun y => dif_pos y.2
  have hC' : IsCompact (Subtype.val '' C : Set M) := hC.image continuous_subtype_val
  obtain ⟨w₂, hw₂, hw₂C, hw₂k⟩ := MetricBundle.exists_isSmooth_read_eq hw₁ hC'.isClosed
    (k := k) (image_subset_iff.2 fun y _ => y.2) (g := G')
    (fun x hx => (contMDiffAt_subtype_iff (x := (⟨x, hx⟩ : T.piece k))).1 (by
      simpa only [hG'] using hG ⟨x, hx⟩))
    fun x hx hxC => (hG' ⟨x, hx⟩).trans (hGC ⟨x, hx⟩ fun h => hxC ⟨_, h, rfl⟩)
  have hL : IsCompact (L₁ ∪ Subtype.val '' C) := hL₁.union hC'
  have hLO : L₁ ∪ Subtype.val '' C ⊆ O :=
    union_subset hL₁O (image_subset_iff.2 fun y hy => hjO (hCj hy))
  have hw₂L : ∀ x ∉ L₁ ∪ Subtype.val '' C, w₂ x = w x := fun x hx =>
    (hw₂C x fun h => hx (.inr h)).trans (hw₁L x fun h => hx (.inl h))
  -- the new zeros
  have hz : ∀ x ∈ O, w₂ x = 0 → ∃ y ∈ C, (y : M) = x ∧ g (j y) = 0 := fun x hx h0 => by
    by_cases hxC : x ∈ Subtype.val '' C
    · obtain ⟨y, hy, rfl⟩ := hxC
      refine ⟨y, hy, rfl, ?_⟩
      have h1 := (hw₂k y y.2).trans (hG' y)
      rw [show G y = g (j y) from if_pos (hCj hy), MetricBundle.read, h0, map_zero] at h1
      exact h1.symm
    · obtain ⟨y, hy, rfl⟩ := hw₁0 x hx (by rwa [← hw₂C x hxC])
      refine (hxC ⟨y, ⟨j y, ?_, j.left_inv hy.1⟩, rfl⟩).elim
      exact ball_subset_closedBall (ball_subset_ball one_le_two hy.2)
  rcases hcase with hg0 | ⟨⟨y₀, hy₀⟩, s, hs0, hgs⟩
  · exact ⟨w₂, _, hw₂, hL, hLO, hw₂L, fun x hx h0 => by
      obtain ⟨y, -, -, h1⟩ := hz x hx h0
      exact hg0 _ h1⟩
  -- otherwise the number of zeros is not zero
  have he := T.isLocalFrameOn_gaugeFrame k
  let D : T.piece k → ℝ := fun y => quaternionBasis.det fun l => frameDeriv (T.gaugeFrame k) l j y
  have hD : ∀ y ∈ j.source, SignType.sign (D y) = SignType.sign (D (j.symm 0)) := fun y hy => by
    have h1 : IsPreconnected j.source := by
      rw [← j.symm_image_target_eq_source, hjt]
      exact isPreconnected_univ.image _ hj'.continuous.continuousOn
    have h2 : ContinuousOn (fun y => SignType.sign (D y)) j.source := fun z hz => by
      refine ContinuousAt.continuousWithinAt (ContinuousAt.comp ?_ (hjc.continuousAt_det he hz))
      exact continuousAt_sign_of_ne_zero (hjc.det_ne_zero he hz)
    exact h1.constant h2 hy (hsrc 0)
  have hsign : ∀ x ∈ O, w₂ x = 0 → SignType.sign (quaternionBasis.det fun l => F.deriv l w₂ x) =
      s * SignType.sign (D (j.symm 0)) := fun x hx h0 => by
    obtain ⟨y, hyC, rfl, h1⟩ := hz x hx h0
    have hy := hCj hyC
    have h2 : (fun y : T.piece k => F.read k w₂ y) =ᶠ[𝓝 y] fun y => g (j y) := by
      filter_upwards [j.open_source.mem_nhds hy] with z hz
      exact (hw₂k z z.2).trans ((hG' z).trans (if_pos hz))
    have h3 : ∀ l, frameDeriv (T.gaugeFrame k) l (fun y => F.read k w₂ y) y =
        fderiv ℝ g (j y) (frameDeriv (T.gaugeFrame k) l j y) := fun l => by
      rw [← PropertyP.frameDeriv_comp_left (hg.differentiable (by simp) _)
        ((hj.contMDiffAt (j.open_source.mem_nhds hy)).mdifferentiableAt (by simp)), frameDeriv,
        h2.mfderiv_eq]
      rfl
    rw [← det_frameDeriv_gaugeFrame (k := k) (hw₂.isDiffAt y) h0]
    simp only [h3]
    have h4 := quaternionBasis.det_comp (fderiv ℝ g (j y) : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ])
      fun l => frameDeriv (T.gaugeFrame k) l j y
    refine (congrArg SignType.sign h4).trans ?_
    rw [sign_mul]
    exact congrArg₂ _ (hgs _ h1) (hD y hy)
  have hne : s * SignType.sign (D (j.symm 0)) ≠ 0 :=
    mul_ne_zero hs0 (sign_ne_zero.2 (hjc.det_ne_zero he (hsrc 0)))
  have hw₂r : ∀ x ∈ O, F.IsRegularAt w₂ x := fun x hx h0 =>
    (quaternionBasis.is_basis_iff_det.2 (isUnit_iff_ne_zero.2 fun h1 => hne (by
      rw [← hsign x hx h0, h1, sign_zero]))).1
  have hw₂f : {x ∈ O | w₂ x = 0}.Finite := by
    by_contra hinf
    obtain ⟨x, hxC, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hC' fun x hx => by
      obtain ⟨y, hy, hyx, -⟩ := hz x hx.1 hx.2
      exact ⟨y, hy, hyx⟩
    exact accPt_iff_frequently_nhdsNE.1 hx (((hw₂r x (hLO (.inr hxC))).eventually_ne
      (hw₂.isDiffAt x)).mono fun y hy h => hy h.2)
  have h1 := sum_sign_eq_sum_sign hE hw hw₂ hO hwr hw₂r hwf hw₂f hL hLO fun x _ hx => hw₂L x hx
  rw [hs, Finset.sum_congr rfl fun p hp => by
    rw [hsign p (hw₂f.mem_toFinset.1 hp).1 (hw₂f.mem_toFinset.1 hp).2], Finset.sum_const,
    nsmul_eq_mul, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · have h2 : F.read k w₂ (j.symm y₀) = 0 := by
      rw [hw₂k _ (j.symm y₀).2, hG', show G (j.symm y₀) = g (j (j.symm y₀)) from if_pos (hsrc y₀),
        hjs, hy₀]
    rw [Nat.cast_eq_zero, Finset.card_eq_zero] at h1
    exact (Finset.notMem_empty _ (h1 ▸ hw₂f.mem_toFinset.2 ⟨hjO (hsrc y₀),
      (map_eq_zero_iff _ (F.turn k _).injective).1 h2⟩)).elim
  · exact (hne (signType_cast_eq_zero h1)).elim

/-- **A gauge transformation given outside a compact part of an open set extends** over the open
set if it changes the charge by less than one. -/
theorem exists_isSmooth_forall_ne_zero_of_abs_lt [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace M] [BorelSpace M] (hE : finrank ℝ E = 4) (hA : F.IsConnection A)
    (hB : F.IsConnection B) (hw : F.IsSmooth w) (hO : IsOpen O) (hOc : IsPreconnected O)
    (hL : IsCompact L) (hLO : L ⊆ O) (hw0 : ∀ x ∈ O, x ∉ L → w x ≠ 0)
    (h : ∀ x ∈ O, x ∉ L → B x = F.gaugeTransform (fun y => ‖w y‖⁻¹ • w y) A x)
    (hq : |∫ x in O, (F.chargeDensity B x - F.chargeDensity A x) ∂T.volume| < 2 * Real.pi ^ 2) :
    ∃ (v : M → ℍ[ℝ]) (L : Set M), F.IsSmooth v ∧ IsCompact L ∧ L ⊆ O ∧ (∀ x ∉ L, v x = w x) ∧
      ∀ x ∈ O, v x ≠ 0 := by
  obtain ⟨w₁, L₁, hw₁, hL₁, hLL₁, hL₁O, hw₁L, hr, hfin⟩ := MetricBundle.exists_forall_isRegularAt hE
    hw hO hL hLO hw0
  have h1 := setIntegral_chargeDensity_sub_eq_sum hE hA hB hw₁ hO hr hfin hL₁ hL₁O
    fun x hx hx1 => by
      rw [h x hx fun h2 => hx1 (hLL₁ h2)]
      refine gaugeTransform_congr ?_
      filter_upwards [hL₁.isClosed.isOpen_compl.mem_nhds hx1] with y hy
      rw [hw₁L y hy]
  have h2 : ∑ p ∈ hfin.toFinset,
      (SignType.sign (quaternionBasis.det fun l => F.deriv l w₁ p) : ℝ) = 0 := by
    obtain ⟨N, hN⟩ : ∃ N : ℤ, (N : ℝ) = ∑ p ∈ hfin.toFinset,
        (SignType.sign (quaternionBasis.det fun l => F.deriv l w₁ p) : ℝ) :=
      ⟨∑ p ∈ hfin.toFinset, SignType.sign (quaternionBasis.det fun l => F.deriv l w₁ p), by
        push_cast
        rfl⟩
    have h3 : 0 < 2 * Real.pi ^ 2 := by positivity
    rw [h1, abs_mul, abs_of_pos h3, mul_lt_iff_lt_one_right h3, ← hN] at hq
    have h4 : N = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hq)
    rw [← hN, h4, Int.cast_zero]
  obtain ⟨v, L₂, hv, hL₂, hL₂O, hvL, hv0⟩ := exists_isSmooth_forall_ne_zero hE hw₁ hO hOc hr hfin h2
  exact ⟨v, L₁ ∪ L₂, hv, hL₁.union hL₂, union_subset hL₁O hL₂O, fun x hx =>
    (hvL x fun h => hx (.inr h)).trans (hw₁L x fun h => hx (.inl h)), hv0⟩

end FurtherProofs.InstantonKnot.QuaternionBundle

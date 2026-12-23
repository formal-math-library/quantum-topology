/-
A germ at a point of the core of a solid torus continued round the core.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.AxisFrame
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Half tubes from germs

A map that is injective on the circle and a local diffeomorphism along it gives a half tube, and a
germ at one point of the core which keeps the core and the direction of a band beside it is part of
a half tube that does so everywhere.

## Main results

* `FurtherNotions.RelativeHandlebody.exists_tube_of_core`: a half tube from a germ along the core.
* `FurtherNotions.RelativeHandlebody.exists_tube_of_germ`: a half tube from a germ at one point.
-/

open Set Function Metric Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- **A half tube from a germ along its core**: a map that is injective on the core and a local
diffeomorphism along it is, near the core, an embedding of the whole half tube. -/
theorem exists_tube_of_core {H N : Type*} [TopologicalSpace H] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {J : ModelWithCorners ℝ F H} [TopologicalSpace N] [ChartedSpace H N]
    [T2Space N] {C : Circle × EuclideanHalfSpace 3 → N}
    (hC : ∀ u, IsLocalDiffeomorphAt ((𝓡 1).prod (𝓡∂ 3)) J ∞ C (u, ⟨0, le_rfl⟩))
    (hCi : Injective fun u => C (u, ⟨0, le_rfl⟩)) :
    ∃ T : Circle × EuclideanHalfSpace 3 → N, IsLocalDiffeomorph ((𝓡 1).prod (𝓡∂ 3)) J ∞ T ∧
      Injective T ∧ ∃ δ > 0, ∀ u w, ‖w.1‖ < δ → T (u, w) = C (u, w) := by
  obtain ⟨r, hr, hCr, hCrI⟩ : ∃ r > 0, (∀ u w, ‖w.1‖ ^ 2 < r →
      IsLocalDiffeomorphAt ((𝓡 1).prod (𝓡∂ 3)) J ∞ C (u, w)) ∧ InjOn C {q | ‖q.2.1‖ ^ 2 < r} := by
    have hcore : IsCompact ((univ : Set Circle) ×ˢ {(⟨0, le_rfl⟩ : EuclideanHalfSpace 3)}) :=
      isCompact_univ.prod isCompact_singleton
    obtain ⟨t, ht, hti⟩ := InjOn.exists_mem_nhdsSet (f := C) (fun q hq q' hq' h => by
        obtain ⟨u, w⟩ := q
        obtain ⟨u', w'⟩ := q'
        obtain rfl : w = ⟨0, le_rfl⟩ := hq.2
        obtain rfl : w' = ⟨0, le_rfl⟩ := hq'.2
        exact Prod.ext (hCi h) rfl) hcore
      (fun q hq => by
        obtain ⟨u, w⟩ := q
        obtain rfl : w = ⟨0, le_rfl⟩ := hq.2
        exact (hC u).contMDiffAt.continuousAt)
      (fun q hq => by
        obtain ⟨u, w⟩ := q
        obtain rfl : w = ⟨0, le_rfl⟩ := hq.2
        obtain ⟨Φ, hx, h⟩ := hC u
        exact ⟨Φ.source, Φ.open_source.mem_nhds hx, h.injOn_iff.2 Φ.toPartialEquiv.injOn⟩)
    have h1 : {q | IsLocalDiffeomorphAt ((𝓡 1).prod (𝓡∂ 3)) J ∞ C q} ∈
        𝓝ˢ ((univ : Set Circle) ×ˢ {(⟨0, le_rfl⟩ : EuclideanHalfSpace 3)}) := by
      refine mem_nhdsSet_iff_forall.2 fun q hq => ?_
      obtain ⟨u, w⟩ := q
      obtain rfl : w = ⟨0, le_rfl⟩ := hq.2
      obtain ⟨Φ, hx, h⟩ := hC u
      exact Filter.mem_of_superset (Φ.open_source.mem_nhds hx) fun y hy => ⟨Φ, hy, h⟩
    obtain ⟨U, hU, hUc, hUt⟩ := mem_nhdsSet_iff_exists.1 (inter_mem ht h1)
    obtain ⟨V, W, -, hW, hV, hW0, hVW⟩ := generalized_tube_lemma isCompact_univ
      isCompact_singleton hU hUc
    have hind : IsInducing fun x : EuclideanHalfSpace 3 => x.1 := IsInducing.subtypeVal
    have h2 := hW.mem_nhds (hW0 rfl)
    rw [hind.nhds_eq_comap, (nhds_basis_ball.comap _).mem_iff] at h2
    obtain ⟨ε, hε, h2⟩ := h2
    have h3 (u : Circle) (w : EuclideanHalfSpace 3) (hw : ‖w.1‖ ^ 2 < ε ^ 2) : (u, w) ∈ U :=
      hVW ⟨hV trivial, h2 (mem_ball_zero_iff.2 (lt_of_pow_lt_pow_left₀ 2 hε.le hw))⟩
    exact ⟨ε ^ 2, by positivity, fun u w hw => (hUt (h3 u w hw)).2,
      hti.mono fun q hq => (hUt (h3 q.1 q.2 hq)).1⟩
  have hr2 : 0 < r / 2 := by positivity
  have hr2' : r / 2 < r := half_lt_self hr
  let S : EuclideanHalfSpace 3 → EuclideanHalfSpace 3 := fun w => ⟨fibreSqueeze (r / 2) r w.1,
    mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) w.2⟩
  have hS : IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ S :=
    isLocalDiffeomorph_of_ambient (contDiff_fibreSqueeze contDiff_const contDiff_const contDiff_id
      (fun _ => hr2) fun _ => hr2') (fun _ => rfl) (injective_fderiv_fibreSqueeze hr2 hr2')
      fun w hw => by
        change _ * w.1 0 = 0
        rw [hw, mul_zero]
  have hS1 (w : EuclideanHalfSpace 3) : ‖(S w).1‖ ^ 2 < r := norm_fibreSqueeze_sq_lt hr2 hr2' _
  refine ⟨fun q => C (q.1, S q.2), fun q => ?_, fun q q' h => ?_, √(r / 2), Real.sqrt_pos.2 hr2,
    fun u w hw => ?_⟩
  · have h1 : IsLocalDiffeomorphAt ((𝓡 1).prod (𝓡∂ 3)) ((𝓡 1).prod (𝓡∂ 3)) ∞ (Prod.map id S) q :=
      ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph q.1).prodMap (hS q.2)
    exact IsLocalDiffeomorphAt.comp J N h1 (hCr q.1 (S q.2) (hS1 q.2))
  · have h1 := @hCrI (q.1, S q.2) (hS1 q.2) (q'.1, S q'.2) (hS1 q'.2) h
    exact Prod.ext (Prod.mk.inj h1).1 (Subtype.ext (injective_fibreSqueeze hr2 hr2'
      (congrArg Subtype.val (Prod.mk.inj h1).2)))
  · exact congrArg (fun w => C (u, w)) (Subtype.ext (fibreSqueeze_of_le hr2'
      ((Real.lt_sqrt (norm_nonneg _)).1 hw).le))

/-- **A half tube from a germ at one point of its core.**  A germ `E` of a local diffeomorphism
which keeps the core and the direction of the band beside it, and does not stretch the core, is part
of a map `F` of the half tube into itself which does so everywhere. -/
theorem exists_tube_of_germ {E : ℝ × EuclideanHalfSpace 3 → ℝ × EuclideanHalfSpace 3}
    (hE : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) ∞ E (0, ⟨0, le_rfl⟩))
    {σ : ℝ → ℝ} (hσ : ∀ᶠ s in 𝓝 0, E (s, ⟨0, le_rfl⟩) = (σ s, ⟨0, le_rfl⟩) ∧ |σ s| ≤ |s|)
    (hσ' : 0 < deriv σ 0) (hd : ∀ᶠ s in 𝓝 0, ∃ m > 0,
      HasDerivAt (fun t => (E (s, ⟨!₂[0, t, 0], le_rfl⟩)).2.1) !₂[0, m, 0] 0) :
    ∃ F : Circle × EuclideanHalfSpace 3 → Circle × EuclideanHalfSpace 3,
      IsLocalDiffeomorph ((𝓡 1).prod (𝓡∂ 3)) ((𝓡 1).prod (𝓡∂ 3)) ∞ F ∧ Injective F ∧
      (∀ u, (F (u, ⟨0, le_rfl⟩)).2 = ⟨0, le_rfl⟩) ∧
      (∀ u, ∃ m > 0, HasDerivAt (fun t => (F (u, ⟨!₂[0, t, 0], le_rfl⟩)).2.1) !₂[0, m, 0] 0) ∧
      ∃ δ > 0, ∀ s w, |s| < δ → ‖w.1‖ < δ → F (Circle.exp (2 * Real.pi * s), w) =
        (Circle.exp (2 * Real.pi * (E (s, w)).1), (E (s, w)).2) := by
  let D := besideDiffeomorph
  have hD (s : ℝ) (w : EuclideanHalfSpace 3) : D.symm (beside s w) = (s, w) :=
    D.symm_apply_apply (s, w)
  obtain ⟨κ, F, τ, -, hFE, hFK, hF, hτ, hFτ, hFd⟩ := exists_axisMap_of_germ
    (f := D ∘ E ∘ D.symm) (σ := σ) (r := 1 / 4)
    (IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _ (D.symm.isLocalDiffeomorph _)
      ((hD 0 ⟨0, le_rfl⟩).symm ▸ hE)) (D.isLocalDiffeomorph _))
    (hσ.mono fun s hs => ⟨by
      change D (E (D.symm (beside s ⟨0, le_rfl⟩))) = _
      rw [hD, hs.1]
      rfl, hs.2⟩) hσ' (hd.mono fun s ⟨m, hm, h⟩ => by
      have h1 (i : Fin 3) := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
      exact ⟨m, hm, (h1 1).congr_of_eventuallyEq (Eventually.of_forall fun t => by
          change (D (E (D.symm (beside s _)))).1 2 = _
          rw [hD]
          rfl), (h1 2).congr_of_eventuallyEq (Eventually.of_forall fun t => by
          change (D (E (D.symm (beside s _)))).1 3 = _
          rw [hD]
          rfl)⟩) (by norm_num)
  let G : ℝ × EuclideanHalfSpace 3 → ℝ × EuclideanHalfSpace 3 := D.symm ∘ F ∘ D
  let P : ℝ × EuclideanHalfSpace 3 → Circle × EuclideanHalfSpace 3 :=
    fun q => (Circle.exp (2 * Real.pi * q.1), q.2)
  let C : Circle × EuclideanHalfSpace 3 → Circle × EuclideanHalfSpace 3 :=
    fun q => P (G (Complex.arg q.1 / (2 * Real.pi), q.2))
  have hP : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) ((𝓡 1).prod (𝓡∂ 3)) ∞ P :=
    (Manifold.isLocalDiffeomorph_circleExp_mul (by positivity)).prodMap
      (Diffeomorph.refl (𝓡∂ 3) (EuclideanHalfSpace 3) ∞).isLocalDiffeomorph
  have hGK (s : ℝ) (w : EuclideanHalfSpace 3) (hs : 1 / 4 ≤ |s|) :
      G (s, w) = (s, ⟨!₂[w.1 0, w.1 1, κ * w.1 2], w.2⟩) := by
    have h1 := hFK (beside s w) (hs.trans (PiLp.norm_apply_le (beside s w).1 1))
    have h2 : F (beside s w) = beside s ⟨!₂[w.1 0, w.1 1, κ * w.1 2], w.2⟩ := by
      refine Subtype.ext (h1.trans ?_)
      ext i
      rw [otherScale_apply]
      fin_cases i <;> simp [beside]
    change D.symm (F (beside s w)) = _
    rw [h2, hD]
  have hπ := Real.pi_pos
  have harg {s : ℝ} (hs : s ∈ Ioc (-(1 / 2) : ℝ) (1 / 2)) :
      Complex.arg (Circle.exp (2 * Real.pi * s)) / (2 * Real.pi) = s := by
    rw [Circle.arg_exp (by nlinarith [hs.1]) (by nlinarith [hs.2])]
    field_simp
  have hper (s : ℝ) (k : ℤ) :
      Circle.exp (2 * Real.pi * (s + k)) = Circle.exp (2 * Real.pi * s) := by
    rw [mul_add, mul_comm (2 * Real.pi) (k : ℝ), Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  have hCP (s : ℝ) (w : EuclideanHalfSpace 3) (hs : |s| < 3 / 4) : C (P (s, w)) = P (G (s, w)) := by
    have hs' := abs_lt.1 hs
    obtain ⟨k, hk, hk'⟩ : ∃ k : ℤ, s + k ∈ Ioc (-(1 / 2) : ℝ) (1 / 2) ∧
        (k = 0 ∨ 1 / 4 ≤ |s| ∧ 1 / 4 ≤ |s + k|) := by
      rcases le_or_gt s (-(1 / 2)) with h | h
      · refine ⟨1, ⟨?_, ?_⟩, Or.inr ⟨le_abs.2 (Or.inr ?_), le_abs.2 (Or.inl ?_)⟩⟩ <;>
          push_cast <;> linarith
      rcases le_or_gt s (1 / 2) with h2 | h2
      · exact ⟨0, by rw [Int.cast_zero, add_zero]; exact ⟨h, h2⟩, Or.inl rfl⟩
      · refine ⟨-1, ⟨?_, ?_⟩, Or.inr ⟨le_abs.2 (Or.inl ?_), le_abs.2 (Or.inr ?_)⟩⟩ <;>
          push_cast <;> linarith
    have h1 : C (P (s, w)) = P (G (s + k, w)) := by
      change P (G (Complex.arg (Circle.exp (2 * Real.pi * s)) / (2 * Real.pi), w)) = _
      rw [← hper s k, harg hk]
    rw [h1]
    rcases hk' with rfl | ⟨h2, h3⟩
    · simp
    · rw [hGK _ _ h2, hGK _ _ h3]
      exact Prod.ext (hper s k) rfl
  have hex (u : Circle) : ∃ s ∈ Ioc (-(1 / 2) : ℝ) (1 / 2), Circle.exp (2 * Real.pi * s) = u := by
    refine ⟨Complex.arg u / (2 * Real.pi), ⟨?_, ?_⟩, ?_⟩
    · rw [lt_div_iff₀ (by positivity)]
      linarith [Complex.neg_pi_lt_arg u]
    · rw [div_le_iff₀ (by positivity)]
      linarith [Complex.arg_le_pi u]
    · rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]
  have hGF (s : ℝ) : G (s, ⟨0, le_rfl⟩) = (τ s, ⟨0, le_rfl⟩) := by
    change D.symm (F (axisPoint s)) = _
    rw [hFτ s]
    exact hD _ _
  have hC (u : Circle) : IsLocalDiffeomorphAt ((𝓡 1).prod (𝓡∂ 3)) ((𝓡 1).prod (𝓡∂ 3)) ∞ C
      (u, ⟨0, le_rfl⟩) := by
    obtain ⟨s, hs, rfl⟩ := hex u
    refine Manifold.isLocalDiffeomorphAt_of_comp_right (j := P) (w := (s, ⟨0, le_rfl⟩)) (hP _) ?_
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (f := P ∘ G)
      (IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _
        (D.isLocalDiffeomorph _) (hF s)) (D.symm.isLocalDiffeomorph _)) (hP _)) ?_
    have h1 : ∀ᶠ q : ℝ × EuclideanHalfSpace 3 in 𝓝 (s, ⟨0, le_rfl⟩), |q.1| < 3 / 4 :=
      continuous_fst.abs.continuousAt.eventually_lt_const
        ((abs_le.2 ⟨hs.1.le, hs.2⟩).trans_lt (by norm_num))
    exact h1.mono fun q hq => (hCP q.1 q.2 hq).symm
  have hCs (s : ℝ) (hs : s ∈ Ioc (-(1 / 2) : ℝ) (1 / 2)) :
      C (Circle.exp (2 * Real.pi * s), ⟨0, le_rfl⟩) =
        (Circle.exp (2 * Real.pi * τ s), ⟨0, le_rfl⟩) := by
    refine (hCP s ⟨0, le_rfl⟩ ((abs_le.2 ⟨hs.1.le, hs.2⟩).trans_lt (by norm_num))).trans ?_
    rw [hGF]
  have hτK (s : ℝ) (hs : 1 / 4 ≤ |s|) : τ s = s :=
    congrArg Prod.fst ((hGF s).symm.trans (hGK s ⟨0, le_rfl⟩ hs))
  have hτI (s : ℝ) (hs : s ∈ Ioc (-(1 / 2) : ℝ) (1 / 2)) : τ s ∈ Ioc (-(1 / 2) : ℝ) (1 / 2) :=
    ⟨(hτK (-(1 / 2)) (by norm_num)).symm.trans_lt (hτ hs.1),
      (hτ.monotone hs.2).trans_eq (hτK (1 / 2) (by norm_num))⟩
  have hCi : Injective fun u => C (u, ⟨0, le_rfl⟩) := by
    intro u u' h
    obtain ⟨s, hs, rfl⟩ := hex u
    obtain ⟨s', hs', rfl⟩ := hex u'
    simp only [hCs s hs, hCs s' hs'] at h
    have h1 := congrArg (fun u : Circle => Complex.arg u / (2 * Real.pi)) (congrArg Prod.fst h)
    simp only [harg (hτI s hs), harg (hτI s' hs')] at h1
    rw [hτ.injective h1]
  have : T2Space (EuclideanHalfSpace 3) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
  obtain ⟨T, hT, hTi, δ, hδ, hTC⟩ := exists_tube_of_core hC hCi
  refine ⟨T, hT, hTi, fun u => ?_, fun u => ?_, ?_⟩
  · obtain ⟨s, hs, rfl⟩ := hex u
    rw [hTC _ _ (by simpa using hδ), hCs s hs]
  · obtain ⟨s, hs, rfl⟩ := hex u
    obtain ⟨m, hm, h0, h1, h2⟩ := hFd s
    refine ⟨m, hm, ?_⟩
    have h3 : HasDerivAt (fun t => !₂[(F (beside s ⟨!₂[0, t, 0], le_rfl⟩)).1 0,
        (F (beside s ⟨!₂[0, t, 0], le_rfl⟩)).1 2, (F (beside s ⟨!₂[0, t, 0], le_rfl⟩)).1 3])
        !₂[0, m, 0] 0 :=
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (hasDerivAt_pi.2 fun i => by
          fin_cases i
          exacts [h0, h1, h2])
    refine h3.congr_of_eventuallyEq ?_
    have h4 : ∀ᶠ t : ℝ in 𝓝 0, |t| < δ := continuous_abs.continuousAt.eventually_lt_const (by simpa)
    filter_upwards [h4] with t ht
    rw [hTC _ _ (by
      simpa [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_sq_eq_abs] using ht)]
    exact congrArg (fun q => q.2.1)
      (hCP s _ ((abs_le.2 ⟨hs.1.le, hs.2⟩).trans_lt (by norm_num)))
  · have hind : IsInducing fun x : EuclideanHalfSpace 3 => x.1 := IsInducing.subtypeVal
    have h1 : ∀ᶠ q in 𝓝 ((0 : ℝ), (⟨0, le_rfl⟩ : EuclideanHalfSpace 3)), G q = E q := by
      filter_upwards [D.continuous.continuousAt.eventually hFE] with q hq
      change D.symm (F (D q)) = _
      rw [hq]
      simp
    rw [nhds_prod_eq, hind.nhds_eq_comap,
      (nhds_basis_ball.prod (nhds_basis_ball.comap _)).eventually_iff] at h1
    obtain ⟨ε, ⟨h2, h3⟩, h4⟩ := h1
    refine ⟨min (min ε.1 ε.2) (min δ (3 / 4)), by positivity, fun s w hs hw => ?_⟩
    rw [lt_min_iff, lt_min_iff, lt_min_iff] at hs hw
    rw [hTC _ _ hw.2.1]
    refine (hCP s w hs.2.2).trans ?_
    have h5 : G (s, w) = E (s, w) := @h4 (s, w)
      ⟨mem_ball_zero_iff.2 hs.1.1, mem_ball_zero_iff.2 hw.1.2⟩
    rw [h5]

end FurtherNotions.RelativeHandlebody

end

import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Drawing.DrawnFunction

/-!
# Drawn arcs

A regular path in the cut surface that arrives at a circle from its left side is drawn, with the
extension from that side at its end, as a continuously differentiable arc.  Its turns against the
section are four times those of the drawn velocity, less those of the drawn function and the turns
of the complex linear part at the two ends.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.CutDrawing.exists_drawnArc`: the arc and the
  turns.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.CutDrawing.loopAngle_eq_of_eqOn`: the choice
  of the start. -/

noncomputable section

open Set Filter FloerAnalysis FloerAnalysis.IND FloerAnalysis.TransverseField
  FloerAnalysis.Increment HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ModelDisk

open scoped Manifold ContDiff Topology Real

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

variable {S T : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **The velocity of an image of a path** is the derivative applied to the velocity. -/
theorem pathVelocity_comp [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T] {f : S → T}
    {γ : ℝ → S} {t : ℝ} (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 γ) :
    pathVelocity (f ∘ γ) t =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (γ t) : ℂ →L[ℝ] ℂ) (pathVelocity γ t) := by
  set c := chartAt ℂ (γ t)
  have hs := mem_chart_source ℂ (γ t)
  have h₁ := hasFDerivAt_inCharts (φ := f) (p := γ t) (hf.mdifferentiable one_ne_zero _)
  have h₂ : HasDerivAt (c ∘ γ) (pathVelocity γ t) t :=
    ((hasDerivAt_path_chart hγ (IsManifold.chart_mem_maximalAtlas (γ t)) hs).1.differentiableAt
      one_ne_zero).hasDerivAt
  refine ((h₁.comp_hasDerivAt t h₂).congr_of_eventuallyEq ?_).deriv
  filter_upwards [hγ.continuous.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hs)]
    with u hu
  show chartAt ℂ (f (γ t)) (f (γ u)) = chartAt ℂ (f (γ t)) (f (c.symm (c (γ u))))
  rw [c.left_inv hu]

/-- A change of sign keeps the increments. -/
theorem increment_neg_fun {f : ℝ → ℂ} {a b : ℝ} (hf : ContinuousOn f (uIcc a b))
    (h0 : ∀ x ∈ uIcc a b, f x ≠ 0) :
    increment (fun x => -f x) a b = increment f a b := by
  obtain ⟨L, hL, he⟩ := exists_log hf h0
  rw [increment_eq hL he, increment_eq (L := fun x => L x + π * Complex.I)
    (hL.add continuousOn_const) fun x hx => by
      rw [Complex.exp_add, he x hx, Complex.exp_pi_mul_I, mul_neg_one]]
  exact add_sub_add_right_eq_sub _ _ _

namespace CutDrawing

variable {σ : S → ℂ} {n : ℕ} {z : S} {D : Set S} {a : Fin n → Circle → S} {stem : Fin n → ℝ → S}
  {β : Fin n → ℝ} (C : CutDrawing z D a σ stem β) {i : Fin n} {γ : ℝ → S} {u θ : ℝ}

/-- The drawn velocity is not zero. -/
theorem deriv_drawn_ne_zero {O : Set S} {F : S → ℂ} (hO : IsOpen O)
    (hF : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 F O) (hpos : IsOrientationPreservingOn F O) {t : ℝ}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 γ) (ht : γ t ∈ O) (hv : pathVelocity γ t ≠ 0) :
    deriv (F ∘ γ) t ≠ 0 := fun e => by
  have h := (drawnTwist_spec hO hF hpos hγ ht hv).2
  rw [drawnTwist, e, zero_div, Complex.zero_re] at h
  exact lt_irrefl _ h

/-- **The arc and its turns.** -/
theorem exists_drawnArc (ha : ∀ i, Continuous (a i))
    (hσ : ∀ χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ χ) χ.source)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 γ) (hu : u < 1) (hmem : ∀ t ∈ Ico u 1, γ t ∈ cutDomain z a)
    {t₁ : Circle} (h1 : γ 1 = a i t₁)
    (hside : ∀ᶠ t in 𝓝[<] (1 : ℝ), γ t ∈ C.sideSet (sideA i) ∧
      C.radius (sideA i) < ‖C.sideMap (sideA i) (γ t) - C.centre (sideA i)‖)
    (hv : ∀ t ∈ Icc u 1, pathVelocity γ t ≠ 0) (hz : ∀ t ∈ Icc u 1, σ (γ t) ≠ 0) :
    ∃ c : ℝ → ℂ, ContDiff ℝ 1 c ∧ EqOn c (fun t => C.sideDrawn i (γ t)) (Icc u 1) ∧
      deriv c u = deriv (C.draw ∘ γ) u ∧ deriv c 1 = deriv (C.sideMap (sideA i) ∘ γ) 1 ∧
      (∀ t ∈ Icc u 1, deriv c t ≠ 0) ∧
      (increment (pathRatio σ γ) u 1).im = 4 * (increment (deriv c) u 1).im -
        (increment (fun t => C.drawnFun (c t)) u 1).im -
        4 * ((drawnTwist (C.sideMap (sideA i)) γ 1).arg - (drawnTwist C.draw γ u).arg) := by
  set ψ := C.sideMap (sideA i)
  set O := cutDomain z a
  have hO : IsOpen O := isOpen_cutDomain ha
  have hU : IsOpen (C.sideSet (sideA i)) := C.isOpen_sideSet _
  have hψ := C.sideMap_smooth (sideA i)
  have hψpos := C.sideMap_preserves (sideA i)
  have h1U : γ 1 ∈ C.sideSet (sideA i) := h1 ▸ (C.range_subset i (mem_range_self t₁)).1
  obtain ⟨s₀, hs₀, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hside
  obtain ⟨s, hs⟩ := exists_between (max_lt hu hs₀ : max u s₀ < 1)
  have hus : u < s := (le_max_left _ _).trans_lt hs.1
  have hs₀s : s₀ < s := (le_max_right _ _).trans_lt hs.1
  -- the two drawings agree on the last piece
  have hagree : ∀ t ∈ Ioo s₀ 1, (C.draw =ᶠ[𝓝 (γ t)] ψ) ∧
      C.draw ∘ γ =ᶠ[𝓝 t] ψ ∘ γ := fun t ht => by
    obtain ⟨hm, hr⟩ := hsub ht
    have hc : ContinuousAt (fun y => ‖ψ y - C.centre (sideA i)‖) (γ t) :=
      ((hψ.continuousOn.continuousAt (hU.mem_nhds hm)).sub continuousAt_const).norm
    have h : C.draw =ᶠ[𝓝 (γ t)] ψ := by
      filter_upwards [hU.mem_nhds hm, hc.eventually_const_lt hr] with y hy hy'
      exact (C.sideMap_eq _ y hy hy').2
    exact ⟨h, h.comp_tendsto hγ.continuous.continuousAt⟩
  set f : ℝ → ℂ := fun t => C.sideDrawn i (γ t)
  classical
  set f' : ℝ → ℂ := fun t => if t = 1 then deriv (ψ ∘ γ) 1 else deriv (C.draw ∘ γ) t with hf'
  have hf'_side : ∀ t ∈ Ioc s₀ 1, f' t = deriv (ψ ∘ γ) t := fun t ht => by
    rcases ht.2.lt_or_eq with h | rfl
    · simp only [hf', h.ne, if_false]
      exact ((hagree t ⟨ht.1, h⟩).2.deriv_eq)
    · simp [hf']
  have hfd : ∀ t ∈ Icc u 1, HasDerivWithinAt f (f' t) (Icc u 1) t := fun t ht => by
    rcases ht.2.lt_or_eq with h | rfl
    · have hto := hmem t ⟨ht.1, h⟩
      simp only [hf', h.ne, if_false]
      refine (((hasDerivAt_drawn hO C.smooth hγ hto).differentiableAt.hasDerivAt).congr_of_eventuallyEq
        ?_).hasDerivWithinAt
      filter_upwards [hγ.continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds hto)] with y hy
      exact C.sideDrawn_of_mem hy
    · simp only [hf', if_true]
      refine ((hasDerivAt_drawn hU hψ hγ h1U).differentiableAt.hasDerivAt.hasDerivWithinAt
        ).congr_of_eventuallyEq ?_ ?_
      · refine mem_of_superset (Ioc_mem_nhdsLE hs₀ |> nhdsWithin_mono 1 fun y hy => hy.2) ?_
        intro y hy
        rcases hy.2.lt_or_eq with hlt | rfl
        · exact C.sideDrawn_of_side (hsub ⟨hy.1, hlt⟩).1 (hsub ⟨hy.1, hlt⟩).2
        · show C.sideDrawn i (γ 1) = ψ (γ 1)
          rw [h1, C.sideDrawn_circle]
      · show C.sideDrawn i (γ 1) = ψ (γ 1)
        rw [h1, C.sideDrawn_circle]
  have hf'c : ContinuousOn f' (Icc u 1) := fun t ht => by
    rcases ht.2.lt_or_eq with h | rfl
    · refine ((continuousAt_deriv_drawn hO C.smooth hγ (hmem t ⟨ht.1, h⟩)).congr
        ?_).continuousWithinAt
      filter_upwards [Iio_mem_nhds h] with y hy
      simp [hf', (show y < 1 from hy).ne]
    · refine (continuousAt_deriv_drawn hU hψ hγ h1U).continuousWithinAt.congr_of_eventuallyEq ?_
        (hf'_side 1 ⟨hs₀, le_rfl⟩)
      exact mem_of_superset (nhdsWithin_mono 1 (fun y hy => hy.2) (Ioc_mem_nhdsLE hs₀)) hf'_side
  obtain ⟨c, hc, hce, hcd⟩ := exists_contDiff_eqOn hu.le hfd hf'c
  have hd : ∀ t ∈ Ico u 1, deriv c t = deriv (C.draw ∘ γ) t := fun t ht => by
    rw [hcd ⟨ht.1, ht.2.le⟩]
    simp [hf', ht.2.ne]
  have hd1 : deriv c 1 = deriv (ψ ∘ γ) 1 := by
    rw [hcd ⟨hu.le, le_rfl⟩]
    simp [hf']
  have hne : ∀ t ∈ Icc u 1, deriv c t ≠ 0 := fun t ht => by
    rcases ht.2.lt_or_eq with h | rfl
    · rw [hd t ⟨ht.1, h⟩]
      exact deriv_drawn_ne_zero hO C.smooth C.preserves hγ (hmem t ⟨ht.1, h⟩) (hv t ht)
    · rw [hd1]
      exact deriv_drawn_ne_zero hU hψ hψpos hγ h1U (hv 1 ht)
  refine ⟨c, hc, hce, hd u ⟨le_rfl, hu⟩, hd1, hne, ?_⟩
  -- the two pieces
  have hI₁ : uIcc u s = Icc u s := uIcc_of_le hus.le
  have hI₂ : uIcc s 1 = Icc s 1 := uIcc_of_le hs.2.le
  have hmem₂ : ∀ t ∈ Icc s 1, γ t ∈ C.sideSet (sideA i) := fun t ht => by
    rcases ht.2.lt_or_eq with h | rfl
    exacts [(hsub ⟨hs₀s.trans_le ht.1, h⟩).1, h1U]
  have e₁ := increment_pathRatio_drawn (a := u) (b := s) hO C.smooth C.preserves hσ hγ
    (fun t ht => by rw [hI₁] at ht; exact hmem t ⟨ht.1, ht.2.trans_lt hs.2⟩)
    (fun t ht => by rw [hI₁] at ht; exact hv t ⟨ht.1, ht.2.trans hs.2.le⟩)
    (fun t ht => by rw [hI₁] at ht; exact hz t ⟨ht.1, ht.2.trans hs.2.le⟩)
  have e₂ := increment_pathRatio_drawn (a := s) (b := 1) hU hψ hψpos hσ hγ
    (fun t ht => hmem₂ t (hI₂ ▸ ht))
    (fun t ht => by rw [hI₂] at ht; exact hv t ⟨hus.le.trans ht.1, ht.2⟩)
    (fun t ht => by rw [hI₂] at ht; exact hz t ⟨hus.le.trans ht.1, ht.2⟩)
  have hk : drawnTwist C.draw γ s = drawnTwist ψ γ s := by
    obtain ⟨h, h'⟩ := hagree s ⟨hs₀s, hs.2⟩
    simp only [drawnTwist, holFactor, h.mfderiv_eq, h'.deriv_eq]
  rw [increment_congr (f := deriv (C.draw ∘ γ)) (g := deriv c)
      (fun t ht => by rw [hI₁] at ht; exact (hd t ⟨ht.1, ht.2.trans_lt hs.2⟩).symm),
    increment_congr (f := drawnSection C.draw σ ∘ γ) (g := fun t => C.drawnFun (c t))
      (fun t ht => by
        rw [hI₁] at ht
        have hto := hmem t ⟨ht.1, ht.2.trans_lt hs.2⟩
        show drawnSection C.draw σ (γ t) = C.drawnFun (c t)
        rw [hce ⟨ht.1, ht.2.trans hs.2.le⟩]
        show _ = C.drawnFun (C.sideDrawn i (γ t))
        rw [C.sideDrawn_of_mem hto, C.drawnFun_draw hto]), hk] at e₁
  rw [increment_congr (f := deriv (ψ ∘ γ)) (g := deriv c)
      (fun t ht => by
        rw [hI₂] at ht
        rw [hcd ⟨hus.le.trans ht.1, ht.2⟩, hf'_side t ⟨hs₀s.trans_le ht.1, ht.2⟩]),
    increment_congr (f := drawnSection ψ σ ∘ γ) (g := fun t => C.drawnFun (c t))
      (fun t ht => by
        rw [hI₂] at ht
        show drawnSection ψ σ (γ t) = C.drawnFun (c t)
        rw [hce ⟨hus.le.trans ht.1, ht.2⟩]
        show _ = C.drawnFun (C.sideDrawn i (γ t))
        rcases ht.2.lt_or_eq with h | rfl
        · obtain ⟨hm, hr⟩ := hsub ⟨hs₀s.trans_le ht.1, h⟩
          rw [C.sideDrawn_of_side hm hr, C.drawnFun_sideMap hm hr.le]
        · rw [h1, C.sideDrawn_circle,
            C.drawnFun_sideMap (C.range_subset i (mem_range_self t₁)).1 (C.norm_rim i t₁).ge])]
    at e₂
  have hR : ContinuousOn (pathRatio σ γ) (Icc u 1) := fun t ht =>
    (continuousAt_pathRatio hσ hγ (hz t ht)).continuousWithinAt
  have hR0 : ∀ t ∈ Icc u 1, pathRatio σ γ t ≠ 0 := fun t ht =>
    div_ne_zero (pow_ne_zero _ (hv t ht)) (hz t ht)
  have hsI : s ∈ Icc u 1 := ⟨hus.le, hs.2.le⟩
  have hkne : ∀ t ∈ Icc u 1, C.drawnFun (c t) ≠ 0 := fun t ht => by
    rw [hce ht]
    show C.drawnFun (C.sideDrawn i (γ t)) ≠ 0
    rcases ht.2.lt_or_eq with h | rfl
    · rw [C.sideDrawn_of_mem (hmem t ⟨ht.1, h⟩), C.drawnFun_draw (hmem t ⟨ht.1, h⟩)]
      exact drawnSection_ne_zero C.preserves (hmem t ⟨ht.1, h⟩) (hz t ht)
    · rw [h1, C.sideDrawn_circle,
        C.drawnFun_sideMap (C.range_subset i (mem_range_self t₁)).1 (C.norm_rim i t₁).ge]
      exact drawnSection_ne_zero hψpos (C.range_subset i (mem_range_self t₁)).1 (h1 ▸ hz 1 ht)
  have hkc : ContinuousOn (fun t => C.drawnFun (c t)) (Icc u 1) :=
    (C.continuousOn_drawnFun ha hσ).comp hc.continuous.continuousOn fun t ht q => by
      rw [hce ht]
      show C.radius q ≤ ‖C.sideDrawn i (γ t) - C.centre q‖
      rcases ht.2.lt_or_eq with h | rfl
      · rw [C.sideDrawn_of_mem (hmem t ⟨ht.1, h⟩)]
        exact (C.radius_lt_draw (hmem t ⟨ht.1, h⟩) q).le
      · rw [h1, C.sideDrawn_circle]
        rcases eq_or_ne q (sideA i) with rfl | hq
        exacts [(C.norm_rim i t₁).ge, (C.radius_lt_of_rim hq (C.norm_rim i t₁)).le]
  rw [← increment_add hR hR0 (left_mem_Icc.2 hu.le) hsI (right_mem_Icc.2 hu.le),
    ← increment_add (hc.continuous_deriv le_rfl).continuousOn hne (left_mem_Icc.2 hu.le) hsI
      (right_mem_Icc.2 hu.le),
    ← increment_add hkc hkne (left_mem_Icc.2 hu.le) hsI (right_mem_Icc.2 hu.le), e₁, e₂]
  simp [Complex.log_im]
  ring

/-- The angle does not depend on the start, while the path runs along the stem. -/
theorem loopAngle_eq_of_eqOn (ha : ∀ i, Continuous (a i)) (hγ : Continuous γ) {u' : ℝ} (hu : 0 < u)
    (huu : u ≤ u') (hu' : u' < 1) (hmem : ∀ t ∈ Ico u 1, γ t ∈ cutDomain z a) {t₁ : Circle}
    (h1 : γ 1 = a i t₁)
    (hside : ∀ᶠ t in 𝓝[<] (1 : ℝ), γ t ∈ C.sideSet (sideA i) ∧
      C.radius (sideA i) < ‖C.sideMap (sideA i) (γ t) - C.centre (sideA i)‖)
    (he : EqOn γ (C.track i) (Icc u u')) (q : Fin (n * 2)) :
    C.loopAngle i γ u θ (C.centre q) = C.loopAngle i γ u' θ (C.centre q) := by
  have hor : ∀ {X : ℝ → S} {t₁ : Circle}, (∀ t ∈ Ico u 1, X t ∈ cutDomain z a) → X 1 = a i t₁ →
      ∀ t ∈ Icc u 1, C.sideDrawn i (X t) - C.centre q ≠ 0 := fun {X t₁} hX h t ht => by
    refine C.sideDrawn_sub_centre_ne_zero ?_
    rcases ht.2.lt_or_eq with hlt | rfl
    exacts [Or.inl (hX t ⟨ht.1, hlt⟩), Or.inr (h ▸ mem_range_self _)]
  have htr : ∀ t ∈ Ico u 1, C.track i t ∈ cutDomain z a := fun t ht =>
    C.track_mem i t ⟨hu.trans_le ht.1, ht.2⟩
  have hm : u' ∈ Icc u 1 := ⟨huu, hu'.le⟩
  have hI := left_mem_Icc.2 (huu.trans hu'.le)
  have hJ := right_mem_Icc.2 (huu.trans hu'.le)
  rw [loopAngle, loopAngle, ← increment_add (f := fun t => C.sideDrawn i (γ t) - C.centre q)
      ((C.continuousOn_sideDrawn ha hγ hmem h1 hside).sub continuousOn_const) (hor hmem h1) hI hm hJ,
    ← increment_add (f := fun t => C.sideDrawn i (C.track i t) - C.centre q)
      ((C.continuousOn_sideDrawn_track ha i hu).sub continuousOn_const)
      (hor htr (C.track_one i)) hI hm hJ,
    increment_congr (a := u) (b := u') (f := fun t => C.sideDrawn i (γ t) - C.centre q)
      (g := fun t => C.sideDrawn i (C.track i t) - C.centre q) fun t ht => by
        rw [uIcc_of_le huu] at ht
        show C.sideDrawn i (γ t) - _ = C.sideDrawn i (C.track i t) - _
        rw [he ht]]
  simp only [Complex.add_im]
  ring

end CutDrawing

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

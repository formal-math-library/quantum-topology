/-
Solutions with held ends decay exponentially in a gauge of the whole manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Proofs.EndSign
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Proofs.HeldPoints

/-!
# Exponential decay of solutions with held ends

On the product of the line with a closed three-manifold let `A₀` be a connection which is flat far
out and has no parallel functions there.  Then every solution near `A₀` of the equation with held
ends has a transform which is exponentially close to `A₀`.  The rate does not depend on the
solution.

## Main results

* `FurtherProofs.PropertyP.IsHeldEnd.exists_gauge`: at one end.
* `FurtherProofs.PropertyP.IsHeldEnd.exists_norm_sub_le`: at both ends.
* `FurtherProofs.PropertyP.exists_norm_sub_le_exp`: without a perturbation.
* `FurtherProofs.PropertyP.exists_norm_curvature_le_exp`: decay of the curvature, without a
  condition on parallel functions.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Filter Manifold MeasureTheory FarTopology.InstantonClosed
open InstantonFloer.Closed (Form OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [T2Space N] [ConnectedSpace N]
  {G : Type*} [Group G] [Finite G] [MulAction G N] {q : G → ℍ[ℝ]}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  [MulAction G M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {P : Perturbation (I := I) e q} {S : SliceTerm f.isFrame q} {ρ : ℝ → ℝ}
  {A A₀ : Fin 4 → M → ℍ[ℝ]} {γ : Form N} {c d : ℝ}

omit [T2Space N] [ConnectedSpace N] [Finite G] [BoundarylessManifold I M] [T2Space M]
  [SigmaCompactSpace M] in
/-- The energy in the direction of the time is small far out. -/
theorem IsProductPart.exists_integral_timeEnergy_le (h : IsProductPart G f.toFun e univ τ R j)
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (ht' : IsTwist f.toFun q)
    (hA : IsConnection I q A) (hi : Integrable (energyDensity he A) (frameVolume e)) (a : ℝ)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ T ≥ a, ∀ b ≥ T, ∫ t in T..b, timeEnergy f (productForm R j A) t ≤ θ := by
  set F := timeEnergy f (productForm R j A)
  have hF : Continuous F := (h.isConnectionOver he ht ht' hA).continuous_integral_mixed f.isFrame
  set s : Set ℝ := (fun b => ∫ t in a..b, F t) '' Ici a
  have hs : BddAbove s := ⟨_, forall_mem_image.2 fun b hb => h.integral_timeEnergy_le he ht ht' hA
    hi hb⟩
  obtain ⟨-, ⟨T, hT, rfl⟩, h1⟩ := exists_lt_of_lt_csSup (s := s)
    ⟨_, mem_image_of_mem _ self_mem_Ici⟩ (sub_lt_self (sSup s) hθ)
  refine ⟨T, hT, fun b hb => ?_⟩
  have h2 := le_csSup hs (mem_image_of_mem _ (show b ∈ Ici a from (show a ≤ T from hT).trans hb))
  have h3 := intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable a T)
    (hF.intervalIntegrable (μ := volume) T b)
  simp only at h1 h2
  linarith

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- **The slices of a held end** are exponentially close to the connection at the end. -/
theorem IsHeldEnd.exists_forall_isQuietSlice (h : IsProductPart G f.toFun e univ τ R j)
    (hE : IsHeldEnd P R j S ρ A₀ γ c) (ht : IsTwist e q) (ht' : IsTwist f.toFun q) (hd : 0 < d)
    (hl : HasFlatLevels f q d) (hc : HasCommutingHarmonicForms f q) (hA₀ : IsConnection I q A₀) :
    ∃ r > 0, ∃ κ₀ > (0 : ℝ), ∀ κ ∈ Icc 0 κ₀, ∀ A ∈ solutionsNear he (κ • P) A₀,
      ∃ (w : ℝ → N → ℍ[ℝ]) (K T : ℝ), IsSmoothFamily w ∧ (∀ t, w t ∈ gaugeGroup (𝓡 3) q) ∧
        ∀ t ≥ T, IsQuietSlice f.isFrame (productForm R j A) w γ t (K * Real.exp (-r * t)) := by
  obtain ⟨F, π, hS⟩ := hE.isHolonomyGradient.exists_gradient_eq
  obtain ⟨δ', hδ'⟩ := hE.exists_isPeak
  obtain ⟨r, hr, H⟩ := hl.exists_isQuietSlice hd hc ht' hE.isRise hE.isConnection
    (hδ'.isHighest hS hE.isConnection)
  obtain ⟨θ, hθ, κ₀, hκ₀, H⟩ := H 1 one_pos
  refine ⟨r, hr, κ₀, hκ₀, fun κ hκ A hA => ?_⟩
  obtain ⟨a, hca, ha⟩ := h.exists_integral_timeEnergy_le he ht ht' hA.1.isConnection
    hA.1.integrable (-c) hθ
  obtain ⟨w, hw, hwg, hq⟩ := H κ hκ a _ (hE.isHeldSolution h ht ht' hS hA₀ hA hca) ha
  refine ⟨w, Real.exp (r * a), a + 3, hw, hwg, fun t hta => (hq t hta).mono (le_of_eq ?_)⟩
  rw [one_mul, ← Real.exp_add]
  ring_nf

/-- **Exponential decay at a held end**, in a gauge which is one outside of the end. -/
theorem IsHeldEnd.exists_gauge (h : IsProductPart G f.toFun e univ τ R j)
    (hE : IsHeldEnd P R j S ρ A₀ γ c) (ht : IsTwist e q) (ht' : IsTwist f.toFun q) (hd : 0 < d)
    (hl : HasFlatLevels f q d) (hc : HasCommutingHarmonicForms f q) (hA₀ : IsConnection I q A₀)
    (h0 : ∀ g, IsTwistedTest (𝓡 3) q g → (∀ i y, covDeriv f.toFun γ g i y = 0) → g = 0) :
    ∃ r > 0, ∃ κ₀ > (0 : ℝ), ∀ κ ∈ Icc 0 κ₀, ∀ A ∈ solutionsNear he (κ • P) A₀, ∀ b,
      ∃ g ∈ gaugeGroup I q, (∀ x, τ x ≤ b → g x = 1) ∧ ∃ K T, ∀ x, T ≤ τ x →
        ‖toForm (gaugeTransform e g A - A₀) x‖ ≤ K * Real.exp (-r * τ x) := by
  obtain ⟨r, hr, κ₀, hκ₀, H⟩ := hE.exists_forall_isQuietSlice h ht ht' hd hl hc hA₀
  refine ⟨r, hr, κ₀, hκ₀, fun κ hκ A hA b => ?_⟩
  obtain ⟨w, K, a, hw, hwg, hq⟩ := H κ hκ A hA
  obtain ⟨v, hvt, -, hv⟩ := h.exists_isTwisted (q := q) (w := fun p => w p.1 p.2)
    (fun p _ => hw p) fun t _ g y => isTwisted_of_mem_gaugeGroup ht' (hwg t) g y
  have hvg : v ∈ gaugeGroup I q := by
    have h1 : ∀ x, ∃ y, j (τ x, y) = x := fun x => h.exists_eq (mem_univ _)
    refine ⟨fun x => ?_, fun x => ?_, fun g x => ?_⟩
    · obtain ⟨y, hy⟩ := h1 x
      exact hy ▸ (hv (τ x, y) (mem_univ _)).2
    · obtain ⟨y, hy⟩ := h1 x
      rw [← hy, (hv (τ x, y) (mem_univ _)).1]
      exact (hwg _).2.1 y
    · rw [hvt g x, inv_mul_cancel_right₀ (ht.ne_zero g)]
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hE.eventually_isConstantAt.and (eventually_ge_atTop a))
  have hvA : ∀ x, T ≤ τ x → ‖toForm (gaugeTransform e v A - A₀) x‖ ≤
      2 * K * Real.exp (-r * τ x) := fun x hx => by
    obtain ⟨y, hy⟩ := h.exists_eq (mem_univ (τ x))
    have h1 := h.norm_toForm_sub_le hwg hv (mem_univ _) (hq _ (hT _ hx).2) (hT _ hx).1 y
    rw [hy] at h1
    exact h1.trans_eq (mul_assoc _ _ _).symm
  obtain ⟨g, hg, hg1, T', hT'⟩ := h.exists_gauge_eq f.isFrame he ht ht' hA.1.isConnection hA₀ hA.2
    hE.isConnection h0 hE.eventually_isConstantAt hvg hr hvA b
  refine ⟨g, hg, hg1, 2 * K, max T T', fun x hx => ?_⟩
  have h1 : toForm (gaugeTransform e g A - A₀) x = toForm (gaugeTransform e v A - A₀) x := by
    ext i : 1
    simp only [toForm_apply, Pi.sub_apply, hT' x ((le_max_right _ _).trans hx) i]
  rw [h1]
  exact hvA x ((le_max_left _ _).trans hx)

omit [MeasurableSpace N] [BorelSpace N] [T2Space N] [ConnectedSpace N] [Finite G]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- **Exponential bounds at both ends** of a product with the line give one on the product. -/
theorem IsProductPart.exists_le_mul_exp (h : IsProductPart G f.toFun e univ τ R j) {g : M → ℝ}
    (hg : Continuous g) {r r₁ r₂ : ℝ} (hr₁ : r ≤ r₁) (hr₂ : r ≤ r₂)
    (h₁ : ∃ K T, ∀ x, T ≤ τ x → g x ≤ K * Real.exp (-r₁ * τ x))
    (h₂ : ∃ K T, ∀ x, T ≤ -τ x → g x ≤ K * Real.exp (-r₂ * -τ x)) :
    ∃ K, ∀ x, g x ≤ K * Real.exp (-(r * |τ x|)) := by
  obtain ⟨K₁, T₁, h₁⟩ := h₁
  obtain ⟨K₂, T₂, h₂⟩ := h₂
  have hτ := h.contMDiff_time.continuous
  set T := max 0 (max T₁ T₂)
  have hK : IsCompact {x | |τ x| ≤ T} := by
    refine (h.isExhaustion.isCompact_le √(1 + T ^ 2)).of_isClosed_subset
      (isClosed_le hτ.abs continuous_const) fun x hx => Real.sqrt_le_sqrt ?_
    have h1 : |τ x| ≤ T := hx
    have h2 := sq_abs (τ x)
    nlinarith [abs_nonneg (τ x)]
  obtain ⟨D, hD⟩ := hK.bddAbove_image (f := fun x => g x * Real.exp (r * |τ x|)) (by fun_prop)
  refine ⟨max D (max |K₁| |K₂|), fun x => ?_⟩
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  rcases le_or_gt |τ x| T with hx | hx
  · exact (hD (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  have h3 : ∀ {s K}, r ≤ s → g x ≤ K * Real.exp (-s * |τ x|) →
      g x * Real.exp (r * |τ x|) ≤ |K| := fun {s K} hs h3 => by
    refine (mul_le_mul_of_nonneg_right (h3.trans (mul_le_mul_of_nonneg_right (le_abs_self K)
      (Real.exp_pos _).le)) (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_of_le_one_right (abs_nonneg K) (Real.exp_le_one_iff.2 (by
      nlinarith [abs_nonneg (τ x)]))
  rcases lt_abs.1 hx with hx' | hx'
  · refine (h3 hr₁ ?_).trans ((le_max_left _ _).trans (le_max_right _ _))
    rw [abs_of_pos ((le_max_left _ _).trans_lt hx')]
    exact h₁ x (((le_max_left _ _).trans (le_max_right _ _)).trans hx'.le)
  · refine (h3 hr₂ ?_).trans ((le_max_right _ _).trans (le_max_right _ _))
    rw [← abs_neg, abs_of_pos ((le_max_left _ _).trans_lt hx')]
    exact h₂ x (((le_max_right _ _).trans (le_max_right _ _)).trans hx'.le)

variable {o' : Manifold.Orientation (𝓡 3) N} {f' : OrientedFrame o'}
  {R' : N → Matrix (Fin 4) (Fin 4) ℝ} {j' : OpenPartialHomeomorph (ℝ × N) M}
  {S' : SliceTerm f'.isFrame q} {ρ' : ℝ → ℝ} {γ' : Form N}

/-- **Exponential decay of solutions with held ends**, in a gauge of the whole manifold. -/
theorem IsHeldEnd.exists_norm_sub_le (h : IsProductPart G f.toFun e univ τ R j)
    (hE : IsHeldEnd P R j S ρ A₀ γ c) (ht : IsTwist e q) (ht' : IsTwist f.toFun q)
    (h' : IsProductPart G f'.toFun e univ (fun x => -τ x) R' j')
    (hE' : IsHeldEnd P R' j' S' ρ' A₀ γ' c) (ht'' : IsTwist f'.toFun q) (hd : 0 < d)
    (hl : HasFlatLevels f q d) (hc : HasCommutingHarmonicForms f q) (hl' : HasFlatLevels f' q d)
    (hc' : HasCommutingHarmonicForms f' q) (hA₀ : IsConnection I q A₀)
    (h0 : ∀ g, IsTwistedTest (𝓡 3) q g → (∀ i y, covDeriv f.toFun γ g i y = 0) → g = 0)
    (h0' : ∀ g, IsTwistedTest (𝓡 3) q g → (∀ i y, covDeriv f'.toFun γ' g i y = 0) → g = 0) :
    ∃ m > 0, ∃ κ₀ > (0 : ℝ), ∀ κ ∈ Icc 0 κ₀, ∀ A ∈ solutionsNear he (κ • P) A₀,
      ∃ g ∈ gaugeGroup I q, ∃ K : ℝ, ∀ x,
        ‖toForm (gaugeTransform e g A - A₀) x‖ ≤ K * Real.exp (-(m * |τ x|)) := by
  obtain ⟨r₁, hr₁, κ₁, hκ₁, H₁⟩ := hE.exists_gauge (he := he) h ht ht' hd hl hc hA₀ h0
  obtain ⟨r₂, hr₂, κ₂, hκ₂, H₂⟩ := hE'.exists_gauge (he := he) h' ht ht'' hd hl' hc' hA₀ h0'
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, min κ₁ κ₂, lt_min hκ₁ hκ₂, fun κ hκ A hA => ?_⟩
  obtain ⟨g₁, hg₁, hg₁1, K₁, T₁, hK₁⟩ := H₁ κ ⟨hκ.1, hκ.2.trans (min_le_left _ _)⟩ A hA 0
  obtain ⟨g₂, hg₂, hg₂1, K₂, T₂, hK₂⟩ := H₂ κ ⟨hκ.1, hκ.2.trans (min_le_right _ _)⟩ A hA 0
  have hτ := h.contMDiff_time.continuous
  have hg := (gaugeGroup I q).mul_mem hg₁ hg₂
  have hfar : ∀ {x g}, g₁ * g₂ =ᶠ[𝓝 x] g → toForm (gaugeTransform e (g₁ * g₂) A - A₀) x =
      toForm (gaugeTransform e g A - A₀) x := fun hg => by
    ext i : 1
    simp only [toForm_apply, Pi.sub_apply, gaugeTransform_congr hg i]
  refine ⟨_, hg, h.exists_le_mul_exp
    ((hA.1.isConnection.gaugeTransform ht he hg).continuous_toForm_sub hA₀).norm (min_le_left _ _)
    (min_le_right _ _) ⟨K₁, max 1 T₁, fun x hx => ?_⟩ ⟨K₂, max 1 T₂, fun x hx => ?_⟩⟩
  · rw [hfar (g := g₁)]
    · exact hK₁ x ((le_max_right _ _).trans hx)
    · filter_upwards [(isOpen_lt continuous_const hτ).mem_nhds
        (one_pos.trans_le ((le_max_left _ _).trans hx))] with y hy
      rw [Pi.mul_apply, hg₂1 y (neg_nonpos.2 (le_of_lt hy)), mul_one]
  · rw [hfar (g := g₂)]
    · exact hK₂ x ((le_max_right _ _).trans hx)
    · filter_upwards [(isOpen_lt hτ continuous_const).mem_nhds
        (neg_pos.1 (one_pos.trans_le ((le_max_left _ _).trans hx)))] with y hy
      rw [Pi.mul_apply, hg₁1 y (le_of_lt hy), one_mul]

omit [CompactSpace N] [T2Space N] [ConnectedSpace N] [Finite G] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M] in
/-- The equation without a perturbation has held ends. -/
theorem isHeldEnd_zero (hγ : IsConnection (𝓡 3) q γ)
    (hA₀ : ∀ᶠ t in atTop, IsConstantAt R j A₀ γ t) :
    IsHeldEnd (0 : Perturbation (I := I) e q) R j (0 : SliceTerm f.isFrame q) Real.smoothTransition
      A₀ γ 0 where
  nonneg := le_rfl
  toFun_eq {A t} i y _ _ := by
    show ∑ k, selfDualTurn (R y) i k • (0 : ℍ[ℝ]) = Real.smoothTransition t • (0 : ℍ[ℝ])
    simp
  isRise := ⟨Real.smoothTransition.contDiff, Real.smoothTransition.monotone,
    (eventually_le_atBot 0).mono fun _ => Real.smoothTransition.zero_of_nonpos,
    (eventually_ge_atTop 1).mono fun _ => Real.smoothTransition.one_of_one_le⟩
  eq_zero := Real.smoothTransition.zero_of_nonpos
  isHolonomyGradient := ⟨0, Submodule.zero_mem _, fun _ _ => isGradient_zero⟩
  exists_isPeak := by
    have h1 : ∀ A : Form N, (0 : SliceTerm f.isFrame q).toFun A = 0 := fun A => rfl
    refine ⟨0, ⟨fun {A} _ => ?_, fun {A} _ => ?_⟩⟩
    · simp [SliceTerm.function, h1]
    · simp [h1]
  isConnection := hγ
  eventually_isConstantAt := hA₀

omit [Finite G] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem mem_solutionsNear_smul
    (hA : A ∈ solutionsNear he (0 : Perturbation (I := I) e q) A₀) :
    A ∈ solutionsNear he ((0 : ℝ) • (0 : Perturbation (I := I) e q)) A₀ := by
  refine ⟨⟨hA.1.isConnection, fun i x => ?_, hA.1.integrable⟩, hA.2⟩
  rw [← hA.1.selfDualCurvature_add i x]
  exact congrArg _ (zero_smul ℝ _)

/-- **Exponential decay of anti-self-dual connections** near a connection which is flat far out, in
a gauge of the whole manifold.  The rate does not depend on the connection. -/
theorem exists_norm_sub_le_exp (h : IsProductPart G f.toFun e univ τ R j)
    (h' : IsProductPart G f'.toFun e univ (fun x => -τ x) R' j') (ht : IsTwist e q)
    (ht' : IsTwist f.toFun q) (ht'' : IsTwist f'.toFun q) (hd : 0 < d) (hl : HasFlatLevels f q d)
    (hc : HasCommutingHarmonicForms f q) (hl' : HasFlatLevels f' q d)
    (hc' : HasCommutingHarmonicForms f' q) (hA₀ : IsConnection I q A₀)
    (hγ : IsConnection (𝓡 3) q γ) (hγ' : IsConnection (𝓡 3) q γ')
    (hγA : ∀ᶠ t in atTop, IsConstantAt R j A₀ γ t)
    (hγA' : ∀ᶠ t in atTop, IsConstantAt R' j' A₀ γ' t)
    (h0 : ∀ g, IsTwistedTest (𝓡 3) q g → (∀ i y, covDeriv f.toFun γ g i y = 0) → g = 0)
    (h0' : ∀ g, IsTwistedTest (𝓡 3) q g → (∀ i y, covDeriv f'.toFun γ' g i y = 0) → g = 0) :
    ∃ m > 0, ∀ A ∈ solutionsNear he (0 : Perturbation (I := I) e q) A₀, ∃ g ∈ gaugeGroup I q,
      ∃ K : ℝ, ∀ x, ‖toForm (gaugeTransform e g A - A₀) x‖ ≤ K * Real.exp (-(m * |τ x|)) := by
  obtain ⟨m, hm, κ₀, hκ₀, H⟩ := (isHeldEnd_zero (f := f) hγ hγA).exists_norm_sub_le (he := he) h ht
    ht' h' (isHeldEnd_zero (f := f') hγ' hγA') ht'' hd hl hc hl' hc' hA₀ h0 h0'
  exact ⟨m, hm, fun A hA => H 0 ⟨le_rfl, hκ₀.le⟩ A (mem_solutionsNear_smul hA)⟩

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- **Exponential decay of the curvature** of anti-self-dual connections near a connection which is
flat far out.  The rate does not depend on the connection. -/
theorem exists_norm_curvature_le_exp (h : IsProductPart G f.toFun e univ τ R j)
    (h' : IsProductPart G f'.toFun e univ (fun x => -τ x) R' j') (ht : IsTwist e q)
    (ht' : IsTwist f.toFun q) (ht'' : IsTwist f'.toFun q) (hd : 0 < d) (hl : HasFlatLevels f q d)
    (hc : HasCommutingHarmonicForms f q) (hl' : HasFlatLevels f' q d)
    (hc' : HasCommutingHarmonicForms f' q) (hA₀ : IsConnection I q A₀)
    (hγ : IsConnection (𝓡 3) q γ) (hγ' : IsConnection (𝓡 3) q γ')
    (hγA : ∀ᶠ t in atTop, IsConstantAt R j A₀ γ t)
    (hγA' : ∀ᶠ t in atTop, IsConstantAt R' j' A₀ γ' t) :
    ∃ m > 0, ∀ A ∈ solutionsNear he (0 : Perturbation (I := I) e q) A₀, ∃ K : ℝ, ∀ i k x,
      ‖curvature he A i k x‖ ≤ K * Real.exp (-(m * |τ x|)) := by
  obtain ⟨r₁, hr₁, κ₁, hκ₁, H₁⟩ := (isHeldEnd_zero (f := f) hγ hγA).exists_forall_isQuietSlice
    (he := he) h ht ht' hd hl hc hA₀
  obtain ⟨r₂, hr₂, κ₂, hκ₂, H₂⟩ := (isHeldEnd_zero (f := f') hγ' hγA').exists_forall_isQuietSlice
    (he := he) h' ht ht'' hd hl' hc' hA₀
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun A hA => ?_⟩
  obtain ⟨w₁, K₁, T₁, -, -, hq₁⟩ := H₁ 0 ⟨le_rfl, hκ₁.le⟩ A (mem_solutionsNear_smul hA)
  obtain ⟨w₂, K₂, T₂, -, -, hq₂⟩ := H₂ 0 ⟨le_rfl, hκ₂.le⟩ A (mem_solutionsNear_smul hA)
  have hAd : ∀ x k, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (A k) x := fun x k =>
    (hA.1.isConnection k).1.mdifferentiable (by simp) x
  refine (h.exists_le_mul_exp (hA.1.isConnection.continuous_energyDensity (he := he)).sqrt
    (min_le_left r₁ r₂) (min_le_right r₁ r₂) ⟨K₁, T₁, fun x hx => ?_⟩
    ⟨K₂, T₂, fun x hx => ?_⟩).imp fun K hK i k x =>
      (Real.le_sqrt_of_sq_le (sq_norm_curvature_le he A i k x)).trans (hK x)
  · obtain ⟨y, hy⟩ := h.exists_eq (mem_univ (τ x))
    have h1 := (hq₁ _ hx).sqrt_energyDensity_le y
    rwa [h.energyDensity_productForm f.isFrame he (mem_univ _) (hAd _), hy] at h1
  · obtain ⟨y, hy⟩ := h'.exists_eq (mem_univ (-τ x))
    have h1 := (hq₂ _ hx).sqrt_energyDensity_le y
    rwa [h'.energyDensity_productForm f'.isFrame he (mem_univ _) (hAd _), hy] at h1

end FurtherProofs.PropertyP

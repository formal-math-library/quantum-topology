/-
Slices of solutions on a product end which are near a critical point.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.ConstantPath
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Steep
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.OffBubbles
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.QuietSlices

/-!
# Slices near a critical point

A solution of finite energy on a manifold with a product end, where the perturbation is a slice term
with a quiet system of flat connections, is near one of them on all late slices.  If a family of
approximate solutions converges to it off finitely many points, then its members are near the same
flat connection on late slices.

## Main definitions

* `FurtherProofs.PropertyP.IsAsymptotic q hf R j B X`: the connection `B` tends to `X` on the end.

## Main results

* `FurtherProofs.PropertyP.SliceTerm.IsQuietSystem.exists_isNearSlice`: the limit on the end.
* `FurtherProofs.PropertyP.IsBubbleLimit.exists_isNearSlice`: families of approximate solutions.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N]
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {hf : IsLocalFrameOn J E ∞ f univ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ∞ M] [MulAction G M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E' ∞ e univ} {s : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

variable (q hf) in
/-- On late slices of the product end the connection `B` is near the connection `X`. -/
def IsAsymptotic (R : N → Matrix (Fin 4) (Fin 4) ℝ) (j : ℝ × N → M) (B : Fin 4 → M → ℍ[ℝ])
    (X : Fin 3 → N → ℍ[ℝ]) : Prop :=
  ∀ ε > 0, ∃ a > 0, ∀ t ≥ a, IsNearSlice q hf (productForm R j B) X t ε

/-- **Slices of two connections** which are near each other after a gauge transformation are near
the same connection. -/
theorem IsProductEnd.isNearSlice (h : IsProductEnd G f e s R j) (hq : ∀ g, q g ≠ 0)
    {A B : Fin 4 → M → ℍ[ℝ]} {X : Fin 3 → N → ℍ[ℝ]} {t δ δ' ε : ℝ} (ht : 0 < t) {u : M → ℍ[ℝ]}
    (hu : IsTwisted q u) (huA : ∀ x, s x = t → ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ u x ∧ ‖u x‖ = 1 ∧
      ∀ i, ‖gaugeTransform e u A i x - B i x‖ ≤ δ)
    (hE : ∀ x, s x = t → √(energyDensity he A x) ≤ ε)
    (hA : ∀ i x, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (A i) x)
    (hB : IsNearSlice q hf (productForm R j B) X t δ') (hδ : 4 * δ + δ' ≤ ε) :
    IsNearSlice q hf (productForm R j A) X t ε where
  exists_gauge := by
    obtain ⟨w, hw, hwX⟩ := hB.exists_gauge
    have hs : ∀ y, s (j (t, y)) = t := fun y => h.height (t, y) ht
    have hj : ∀ y, ContMDiffAt J I ∞ (fun y => j (t, y)) y := fun y =>
      (h.contMDiffAt (p := (t, y)) ht).comp y (contMDiff_const.prodMk contMDiff_id).contMDiffAt
    set v : N → ℍ[ℝ] := fun y => u (j (t, y)) with hv
    have hvg : v ∈ gaugeGroup J q := by
      refine ⟨fun y => (huA _ (hs y)).1.comp y (hj y), fun y => (huA _ (hs y)).2.1, fun g y => ?_⟩
      show u (j (t, g • y)) * q g = _
      rw [h.smul g t y ht, hu g, mul_assoc, inv_mul_cancel₀ (hq g), mul_one]
    have hvA : ∀ i y, gaugeTransform f v (fun i y => productForm R j A i.succ (t, y)) i y =
        productForm R j (gaugeTransform e u A) i.succ (t, y) := fun i y => by
      have h1 := (huA _ (hs y)).1.mdifferentiableAt (by simp)
      have h2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℍ[ℝ]) (fun p => u (j p)) (t, y) :=
        h1.comp (t, y) ((h.contMDiffAt (p := (t, y)) ht).mdifferentiableAt (by simp))
      rw [← h.isProductPart.gaugeTransform_productForm hf (p := (t, y)) ht h1, gaugeTransform,
        gaugeTransform, frameDeriv_cylinderFrame_succ h2]
    refine ⟨v * w, mul_mem hvg hw, fun i y => ?_⟩
    rw [gaugeTransform_mul (hvg.1.mdifferentiable (by simp)) (hw.1.mdifferentiable (by simp))
      (ne_zero_of_mem_gaugeGroup hvg)]
    have h1 : ‖productForm R j (gaugeTransform e u A) i.succ (t, y) -
        productForm R j B i.succ (t, y)‖ ≤ 4 * δ := by
      have h2 : ∀ k, |R y i.succ k| ≤ 1 := fun k =>
        entry_norm_bound_of_unitary (Matrix.mem_specialOrthogonalGroup_iff.1 (h.turn_mem y)).1 _ _
      rw [productForm, productForm, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans_eq
        (b := ∑ _ : Fin 4, δ) (by simp))
      rw [← smul_sub, norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (h2 k)).trans ((huA _ (hs y)).2.2 k)
    have h2 : ∀ C D : Fin 3 → N → ℍ[ℝ], gaugeTransform f w C i y - gaugeTransform f w D i y =
        (w y)⁻¹ * (C i y - D i y) * w y := fun C D => by
      simp only [gaugeTransform]
      noncomm_ring
    refine (norm_sub_le_norm_sub_add_norm_sub _ (gaugeTransform f w (fun i y => productForm R j B
      i.succ (t, y)) i y) _).trans ((add_le_add ?_ (hwX i y)).trans hδ)
    rwa [h2, hvA, norm_mul, norm_mul, norm_inv, hw.2.1, inv_one, one_mul, mul_one]
  energyDensity_le y := by
    rw [h.energyDensity_productForm hf he ht fun i => hA i _]
    exact hE _ (h.height (t, y) ht)

section Limit

variable {H' : Type*} [TopologicalSpace H'] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H'}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] [MulAction G M] [Fintype G]
  {e : Fin 4 → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 4)) ∞ e univ} {s τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {P : Perturbation (I := I) e q} {𝓑 : Set (Fin 4 → M → ℍ[ℝ])} {X : Fin 3 → N → ℍ[ℝ]}

/-- **Families of approximate solutions** are near the same connection as their limit on late
slices. -/
theorem IsBubbleLimit.exists_isNearSlice {ν : Type*} {l : Filter ν} {A : ν → Fin 4 → M → ℍ[ℝ]}
    {Z : Set M} {B : Fin 4 → M → ℍ[ℝ]} {ε₀ : ℝ} (hB : IsBubbleLimit he P τ 𝓑 ε₀ l A Z B)
    (hε₀ : 0 < ε₀) (hA : IsApproximateSolution he P τ ε₀ l A) (ht : IsTwist e q) {χ : ℕ → M → ℝ}
    (hχ : IsSlowCutoff e G χ) (hτ : IsExhaustion e τ) {N₀ : ℝ}
    (hN₀ : ∀ x i j k, |structureFunction he i j k x| ≤ N₀) {C₁ : ℝ≥0}
    (hC₁ : IsSobolevPiece I e univ C₁) (h : IsProductEnd G f e s R j)
    (hτs : ∀ x, 0 < s x → τ x = s x)
    (hX : IsAsymptotic q hf R j B X) {ε : ℝ} (hε : 0 < ε) :
    ∃ c₀ > 0, ∀ c ≥ c₀, ∀ᶠ n in l, IsNearSlice q hf (productForm R j (A n)) X c ε := by
  obtain ⟨T, hT⟩ := hB.exists_isCutNear
  obtain ⟨a, ha, hXa⟩ := hX (ε / 2) (half_pos hε)
  obtain ⟨c₁, hc₁⟩ := (hB.finite.image τ).bddAbove
  set r : ℝ≥0 := ⟨ε, hε.le⟩ with hr
  refine ⟨max a (max (c₁ + 1) (T r + 1)), lt_max_of_lt_left ha, fun c hc => ?_⟩
  have hc0 : 0 < c := ha.trans_le ((le_max_left _ _).trans hc)
  have hc1 : c₁ + 1 ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hc2 : T r + 1 ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  have hτc : ∀ x, s x = c → τ x = c := fun x hx => (hτs x (hx.symm ▸ hc0)).trans hx
  obtain ⟨K, Z', -, -, -, hZ, hn⟩ := hT r (ENNReal.coe_pos.2 (show 0 < r from hε))
    {x | τ x < c₁ + 1} ((isOpen_lt hτ.contMDiff.continuous continuous_const).mem_nhdsSet.2
      fun x hx => (hc₁ (mem_image_of_mem τ hx)).trans_lt (lt_add_one _)) (c + 1)
  have h1 := hB.convergesOn hε₀ hA ht hχ hτ hN₀ hC₁ {x | τ x = c} (fun x hx hxZ => by
    have h2 : τ x ≤ c₁ := hc₁ (mem_image_of_mem τ hxZ)
    linarith [show τ x = c from hx]) ((hτ.isCompact_le c).of_isClosed_subset
      (isClosed_eq hτ.contMDiff.continuous continuous_const) fun x hx => le_of_eq hx) (ε / 8)
      (by positivity)
  filter_upwards [hn, h1] with n ⟨A', hA', hq⟩ ⟨u, hu, huA⟩
  refine h.isNearSlice (he := he) ht.ne_zero hc0 hu (fun x hx => huA x (hτc x hx)) (fun x hx => ?_)
    (fun i x => (hA.isConnection n i).1.mdifferentiable (by simp) x)
    (hXa c ((le_max_left _ _).trans hc)) (by linarith)
  have h2 : x ∉ Z' := fun hx' => by
    have h3 := hτc x hx
    rcases hZ hx' with h4 | h4
    · linarith [show τ x < c₁ + 1 from h4]
    · linarith [show c + 1 ≤ τ x from h4]
  rw [← hA'.energyDensity_eq (hA.isConnection n) h2]
  exact (hq r le_rfl).energyDensity_le x (by linarith [hτc x hx])

end Limit

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N]
  [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace M] [BorelSpace M]
  {S : SliceTerm hf q} {P : Perturbation (I := I) e q} {A : Fin 4 → M → ℍ[ℝ]}

/-- **Solutions on a product end** as solutions on the cylinder. -/
theorem Perturbation.IsEndTerm.isSlowSolution (hP : P.IsEndTerm S s R j fun _ => 1)
    (h : IsProductEnd G f e s R j) (ht : IsTwist e q) (ht' : IsTwist f q) (hA : IsConnection I q A)
    {T : Set ℝ} (hT : T ⊆ Ioi 0)
    (h0 : ∀ x, s x ∈ T → ∀ i, selfDualCurvature he A i x + P.toFun A i x = 0) {ε : ℝ}
    (hε : ∀ a b, a ≤ b → Icc a b ⊆ T → ∫ t in a..b, ∫ y, ∑ i : Fin 3,
      ‖curvature (isLocalFrameOn_cylinderFrame hf) (productForm R j A) 0 i.succ (t, y)‖ ^ 2
        ∂frameVolume f ≤ ε) : S.IsSlowSolution T (productForm R j A) ε where
  exists_isConnectionOver := ⟨Ioi 0, isOpen_Ioi, hT, h.isProductPart.isConnectionOver he ht ht' hA⟩
  eq_zero t i y htT := by
    have ht0 : 0 < t := hT htT
    have h2 := h.selfDualCurvature_productForm hf he (p := (t, y)) ht0
      (fun k => (hA k).1.mdifferentiable (by simp) _) i
    have h3 := hP.toFun_eq i y hA ht0
    rw [one_smul] at h3
    have h4 : ∀ k, selfDualCurvature he A k (j (t, y)) = -P.toFun A k (j (t, y)) := fun k =>
      eq_neg_of_add_eq_zero_left (h0 _ (by rwa [h.height (t, y) ht0]) k)
    simp only [h4, smul_neg, Finset.sum_neg_distrib, h3] at h2
    exact add_eq_zero_iff_eq_neg.2 h2
  integral_le := hε

variable [BoundarylessManifold J N] [CompactSpace N]

/-- **Solutions of finite energy** have little energy in the direction of time on late slices. -/
theorem Perturbation.IsEndTerm.exists_isSlowSolution (hP : P.IsEndTerm S s R j fun _ => 1)
    (h : IsProductEnd G f e s R j) (ht : IsTwist e q) (ht' : IsTwist f q) (hs : Measurable s)
    (hA : IsConnection I q A) (hi : Integrable (energyDensity he A) (frameVolume e)) {c : ℝ}
    (h0 : ∀ y, c < s y → ∀ i, selfDualCurvature he A i y + P.toFun A i y = 0) {ε : ℝ}
    (hε : 0 < ε) : ∃ a > max 0 c, S.IsSlowSolution (Ici a) (productForm R j A) ε := by
  have := isLocallyFiniteMeasure_frameVolume hf
  set F : ℝ → ℝ := fun t => ∫ y, ∑ i : Fin 3, ‖curvature (isLocalFrameOn_cylinderFrame hf)
    (productForm R j A) 0 i.succ (t, y)‖ ^ 2 ∂frameVolume f with hF
  have hFi : IntegrableOn F (Ioi 0) := (h.integrable_mixed hf ht ht' hs hA hi).integral_prod_left
  have hF0 : ∀ t, 0 ≤ F t := fun t =>
    integral_nonneg fun y => Finset.sum_nonneg fun _ _ => by positivity
  have h1 := intervalIntegral_tendsto_integral_Ioi 0 hFi tendsto_id
  obtain ⟨a, ha0, ha⟩ := ((eventually_gt_atTop (max 0 c)).and
    (h1.eventually (lt_mem_nhds (sub_lt_self _ hε)))).exists
  have ha1 : 0 < a := (le_max_left _ _).trans_lt ha0
  refine ⟨a, ha0, hP.isSlowSolution (he := he) h ht ht' hA (Ici_subset_Ioi.2 ha1) (fun y hy i =>
    h0 y (((le_max_right _ _).trans_lt ha0).trans_le hy) i) fun b d hbd hT => ?_⟩
  have hab : a ≤ b := hT (left_mem_Icc.2 hbd)
  have h2 : IntegrableOn F (Ioi a) := hFi.mono_set (Ioi_subset_Ioi ha1.le)
  have h3 := intervalIntegral.integral_interval_add_Ioi hFi h2
  have h4 : ∫ t in b..d, F t ≤ ∫ t in Ioi a, F t := by
    rw [intervalIntegral.integral_of_le hbd]
    exact setIntegral_mono_set h2 (.of_forall hF0)
      (.of_forall fun t (ht : t ∈ Ioc b d) => hab.trans_lt ht.1)
  have h5 : (∫ t in Ioi 0, F t) - ε < ∫ t in 0..a, F t := ha
  linarith

variable {κ : Type*} {x : κ → Fin 3 → N → ℍ[ℝ]}

/-- **Solutions of finite energy** are near one of the critical points on all late slices. -/
theorem SliceTerm.IsQuietSystem.exists_isNearSlice (hS : S.IsQuietSystem x)
    (h : IsProductEnd G f e s R j) (ht : IsTwist e q) (ht' : IsTwist f q) (hs : Measurable s)
    (hP : P.IsEndTerm S s R j fun _ => 1) (hA : IsConnection I q A)
    (hi : Integrable (energyDensity he A) (frameVolume e)) {c : ℝ}
    (h0 : ∀ y, c < s y → ∀ i, selfDualCurvature he A i y + P.toFun A i y = 0) :
    ∃ k, IsAsymptotic q hf R j A (x k) := by
  obtain ⟨ε₀, hε₀, δ, hδ, K, H⟩ := hS.exists_near_Ici
  obtain ⟨a, ha0, hB⟩ := hP.exists_isSlowSolution h ht ht' hs hA hi h0 hε₀
  have ha1 : 0 < a := (le_max_left _ _).trans_lt ha0
  obtain ⟨k, w, -, hw, hk⟩ := H _ a hB
  refine ⟨k, fun ε hε => ?_⟩
  have h2 : Tendsto (fun t => K * Real.exp (-δ * (t - a))) atTop (𝓝 0) := by
    have h3 : Tendsto (fun t => -δ * (t - a)) atTop atBot :=
      (tendsto_atTop_add_const_right _ _ tendsto_id).const_mul_atTop_of_neg (neg_lt_zero.2 hδ)
    simpa using (Real.tendsto_exp_atBot.comp h3).const_mul K
  obtain ⟨b, hb⟩ := eventually_atTop.1 (h2.eventually (ge_mem_nhds hε))
  refine ⟨max (a + 1) b, by positivity, fun t ht => ?_⟩
  have h3 := hk t ((le_max_left _ _).trans ht)
  have h4 := hb t ((le_max_right _ _).trans ht)
  exact ⟨⟨w t, hw t, fun i y => (h3.norm_sub_le i y).trans h4⟩, fun y =>
    (h3.sqrt_energyDensity_le y).trans h4⟩

end FurtherProofs.PropertyP

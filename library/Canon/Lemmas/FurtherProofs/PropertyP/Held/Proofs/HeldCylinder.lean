/-
Solutions on half cylinders which are held at their limit.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Proofs.HeldLimit
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.Proofs.CylinderQuiet

/-!
# Held solutions on half cylinders

On a half of the cylinder over a closed three-manifold let a connection solve the equation of
anti-self-duality, perturbed by a small multiple `κ ρ π` of a perturbation, where the function `ρ`
of the time rises from zero to one.  If the values of `π` are largest at the limit of the
connection, then the solution is a held gradient line, with the time reversed.  So its energy after
a quiet time is small or at least a unit, and if it is small then the solution is exponentially
close to its limit.

## Main definitions

* `FurtherProofs.PropertyP.IsRise ρ`: the functions of the time.
* `FurtherProofs.PropertyP.timeEnergy f B t`: the energy at a time.
* `FurtherProofs.PropertyP.IsHeldSolution`: the solutions.

## Main results

* `FurtherProofs.PropertyP.IsHeldSolution.exists_isHeldLine`: they are held lines.
* `FurtherProofs.PropertyP.HasFlatLevels.exists_timeEnergy_le_or`: the energy after a quiet time.
* `FurtherProofs.PropertyP.HasFlatLevels.exists_isQuietSlice`: solutions with little energy.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology ENNReal NNReal
open Set Filter Manifold MeasureTheory Module FarTopology.InstantonClosed
open InstantonFloer (isLocalFrameOn_cylinderFrame)
open InstantonFloer.Closed (Form OrientedFrame PerturbationFamily l2Inner vectorField starCurvature
  chernSimons)

noncomputable section

namespace FurtherProofs.PropertyP

/-- The smooth function `ρ` rises from zero to one. -/
structure IsRise (ρ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ ρ
  monotone : Monotone ρ
  eventually_eq_zero : ∀ᶠ t in atBot, ρ t = 0
  eventually_eq_one : ∀ᶠ t in atTop, ρ t = 1

namespace IsRise

variable {ρ : ℝ → ℝ} (h : IsRise ρ)
include h

theorem mem_Icc (t : ℝ) : ρ t ∈ Icc 0 1 := by
  obtain ⟨s, hs, hst⟩ := (h.eventually_eq_zero.and (eventually_le_atBot t)).exists
  obtain ⟨u, hu, htu⟩ := (h.eventually_eq_one.and (eventually_ge_atTop t)).exists
  exact ⟨hs ▸ h.monotone hst, hu ▸ h.monotone htu⟩

/-- The derivatives are bounded. -/
theorem exists_abs_iteratedDeriv_le : ∃ N : ℕ → ℝ, ∀ j t, |iteratedDeriv j ρ t| ≤ N j := by
  obtain ⟨a, ha⟩ := eventually_atBot.1 h.eventually_eq_zero
  obtain ⟨b, hb⟩ := eventually_atTop.1 h.eventually_eq_one
  have hc : ∀ j (c : ℝ) t, |c| ≤ 1 → ρ =ᶠ[𝓝 t] (fun _ => c) → |iteratedDeriv j ρ t| ≤ 1 :=
    fun j c t hc ht => by
      rw [ht.iteratedDeriv_eq, iteratedDeriv_const]
      split_ifs
      · exact hc
      · simp
  choose N hN using fun j : ℕ => (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (h.contDiff.continuous_iteratedDeriv j (by exact_mod_cast le_top)).continuousOn
  refine ⟨fun j => max (N j) 1, fun j t => ?_⟩
  rcases lt_or_ge t a with ht | ht
  · exact (hc j 0 t (by simp) (mem_of_superset (Iio_mem_nhds ht) fun s hs =>
      ha s (le_of_lt hs))).trans (le_max_right _ _)
  rcases lt_or_ge b t with ht' | ht'
  · exact (hc j 1 t (by simp) (mem_of_superset (Ioi_mem_nhds ht') fun s hs =>
      hb s (le_of_lt hs))).trans (le_max_right _ _)
  · exact (hN j t ⟨ht, ht'⟩).trans (le_max_left _ _)

end IsRise

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  [MeasurableSpace N] [BorelSpace N] {G : Type*} [Group G] [MulAction G N]
  {P : PerturbationFamily f} (π : P.Element) (q : G → ℍ[ℝ])

variable (f) in
/-- The energy of the connection `B` on the cylinder in the direction of the time, at the time `t`.
-/
def timeEnergy (B : Fin 4 → ℝ × N → ℍ[ℝ]) (t : ℝ) : ℝ :=
  ∫ y, ∑ i : Fin 3, ‖curvature (isLocalFrameOn_cylinderFrame f.isFrame) B 0 i.succ (t, y)‖ ^ 2
    ∂frameVolume f.toFun

/-- After the time `a` the connection `B` on the cylinder is a solution with finite energy of the
equation perturbed by `κ ρ π`, and comes near `γ` in square mean. -/
structure IsHeldSolution (ρ : ℝ → ℝ) (κ : ℝ) (γ : Form N) (a : ℝ) (B : Fin 4 → ℝ × N → ℍ[ℝ]) :
    Prop where
  exists_isConnectionOver : ∃ O : Set ℝ, IsOpen O ∧ Ici a ⊆ O ∧ IsConnectionOver (𝓡 3) q O B
  eq_zero (t : ℝ) (i : Fin 3) (y : N) : a ≤ t →
    selfDualCurvature (isLocalFrameOn_cylinderFrame f.isFrame) B i (t, y) +
      (κ * ρ t) • P.gradient π (timeSlice B t) i y = 0
  exists_integral_le : ∃ E : ℝ, ∀ b ≥ a, ∫ t in a..b, timeEnergy f B t ≤ E
  frequently_near (η : ℝ≥0) : 0 < η → ∃ᶠ t in atTop, ∀ i,
    eLpNorm (timeSlice B t i - γ i) 2 (frameVolume f.toFun) ≤ η

variable {π q} [CompactSpace N] [T2Space N]

/-- The value of a perturbation is continuous in square mean. -/
theorem exists_abs_eval_sub_le (π : P.Element) {η : ℝ} (hη : 0 < η) : ∃ ε : ℝ≥0, 0 < ε ∧
    ∀ A B, InstantonFloer.Closed.IsConnection A → InstantonFloer.Closed.IsConnection B →
      (∀ i, eLpNorm (A i - B i) 2 (frameVolume f.toFun) ≤ ε) →
        |P.eval π A - P.eval π B| ≤ η := by
  have := isLocallyFiniteMeasure_frameVolume f.isFrame
  set μ := frameVolume f.toFun
  have : IsFiniteMeasure μ := CompactSpace.isFiniteMeasure
  obtain ⟨K, hK⟩ := P.exists_norm_gradient_le
  set V := (μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)).toNNReal
  have hV : μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = V :=
    (ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ _))).symm
  set C := |K| * |P.norm π|
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ≥0, (ε : ℝ) = η / (3 * (C + 1) * (V + 1)) := ⟨⟨_, by positivity⟩, rfl⟩
  refine ⟨ε, by
    rw [← NNReal.coe_pos, hε]
    positivity, fun A B hA hB hAB => ?_⟩
  have hb : InstantonFloer.Closed.IsConnection (A - B) := fun i =>
    ⟨(hA i).1.sub (hB i).1, fun y => by simp [(hA i).2 y, (hB i).2 y]⟩
  have hp : IsSmoothPath fun s : ℝ => B + s • (A - B) := fun a => by
    show ContMDiff _ _ _ fun p : ℝ × N => B a p.2 + p.1 • (A - B) a p.2
    exact ((hB a).1.comp contMDiff_snd).add (contMDiff_fst.smul ((hb a).1.comp contMDiff_snd))
  have hp' : ∀ s : ℝ, InstantonFloer.Closed.IsConnection (B + s • (A - B)) := fun s =>
    hB.add (hb.smul s)
  have hv : ∀ s, formVelocity (fun s : ℝ => B + s • (A - B)) s = A - B := fun s => by
    funext a x
    exact (((hasDerivAt_id s).smul_const ((A - B) a x)).const_add (B a x)).deriv.trans
      (one_smul ℝ _)
  have hi : ∀ i, ∫ y, ‖(A - B) i y‖ ∂μ ≤ ε * V := fun i => by
    have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ) (p := 1) (q := 2) one_le_two
      (hb i).1.continuous.aestronglyMeasurable
    rw [hV] at h1
    have h2 := h1.trans (mul_le_mul_left (hAB i) (V : ℝ≥0∞))
    rw [← ENNReal.coe_mul] at h2
    have h3 := ENNReal.toReal_mono ENNReal.coe_ne_top h2
    rwa [ENNReal.coe_toReal, NNReal.coe_mul, eLpNorm_one_eq_lintegral_enorm,
      ← integral_norm_eq_lintegral_enorm (hb i).1.continuous.aestronglyMeasurable] at h3
  have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hasDerivAt_eval P π hp hp' s).hasDerivWithinAt) (C := η) (fun s hs => ?_)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  · simpa using h
  rw [hv]
  have hint : ∀ i, Integrable (fun y => C * ‖(A - B) i y‖) μ := fun i =>
    ((hb i).1.continuous.norm.const_mul C).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (norm_integral_le_of_norm_le (integrable_finsetSum _ fun i _ => hint i)
    (.of_forall fun y => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ((hK π _ (hp' s) i y).trans
        (mul_le_mul (le_abs_self K) (le_abs_self _) ?_ (abs_nonneg K))) (norm_nonneg _))))).trans ?_
  · exact tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  rw [integral_finsetSum _ fun i _ => hint i]
  simp only [integral_const_mul]
  refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi i) (by positivity)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have hC : 0 ≤ C := by positivity
  rw [hε, show 3 * (C * (η / (3 * (C + 1) * (V + 1)) * V)) =
    η * (C / (C + 1) * (V / (V + 1))) by field_simp]
  refine mul_le_of_le_one_right hη.le (mul_le_one₀ ?_ (by positivity) ?_)
  · exact (div_le_one (by positivity)).2 (by linarith)
  · exact (div_le_one (by positivity)).2 (by linarith [V.coe_nonneg])

variable {ρ : ℝ → ℝ} {κ m a : ℝ} {γ : Form N} {B : Fin 4 → ℝ × N → ℍ[ℝ]}

/-- **Held solutions are held lines**, with the time reversed. -/
theorem IsHeldSolution.exists_isHeldLine (h : IsHeldSolution π q ρ κ γ a B)
    (ht : IsTwist f.toFun q) (hρ : IsRise ρ) {D : ℕ → ℝ} (hD : ∀ j t, |iteratedDeriv j ρ t| ≤ D j)
    (hκ : κ ∈ Icc 0 1) (hγ : IsConnection (𝓡 3) q γ) (hm : P.eval π γ = m) :
    ∃ (u : ℝ → N → ℍ[ℝ]) (C : ℝ → Form N), IsSmoothFamily u ∧ (∀ t, u t ∈ gaugeGroup (𝓡 3) q) ∧
      IsHeldLine π q D κ m (fun s => κ * ρ (-s)) (-a) C ∧ ∀ t ≥ a,
        (∀ y, HasDerivAt (fun s => u s y) (-B 0 (t, y) * u t y) t) ∧
        C (-t) = gaugeTransform f.toFun (u t) (timeSlice B t) ∧
        ∀ i y, ‖formVelocity C (-t) i y‖ =
          ‖curvature (isLocalFrameOn_cylinderFrame f.isFrame) B 0 i.succ (t, y)‖ := by
  obtain ⟨O, hO, haO, hB⟩ := h.exists_isConnectionOver
  have hcon : ∀ t ≥ a, IsConnection (𝓡 3) q (timeSlice B t) := fun t ht =>
    (hB.isConnectionPath (φ := fun _ => t) contDiff_const fun _ => haO ht).isConnection 0
  obtain ⟨u, C, hu, hug, hC, h1⟩ := hB.exists_movingLine (P := P) (π := fun t => (κ * ρ t) • π) ht
    hO isClosed_Ici haO fun t hta i y =>
      (congrArg (selfDualCurvature (isLocalFrameOn_cylinderFrame f.isFrame) B i (t, y) + ·)
        (congrFun₂ (gradient_smul_element P _ _ (hcon t hta).closed) i y)).trans
          (h.eq_zero t i y hta)
  refine ⟨u, C, hu, hug, ⟨hC, ?_, ?_, fun t => ?_, fun j t => ?_, fun t hta => ?_, ?_, ?_⟩,
    fun t hta => ⟨(h1 t hta).1, (h1 t hta).2.1, (h1 t hta).2.2.2⟩⟩
  · exact contDiff_const.mul (hρ.contDiff.comp contDiff_neg)
  · exact fun s t hst => mul_le_mul_of_nonneg_left (hρ.monotone (neg_le_neg hst)) hκ.1
  · have h2 := hρ.mem_Icc (-t)
    exact ⟨mul_nonneg hκ.1 h2.1, mul_le_of_le_one_right hκ.1 h2.2⟩
  · rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_neg, abs_mul, abs_of_nonneg hκ.1,
      smul_eq_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hκ.2).trans (hD j _)
  · have h2 := (h1 (-t) (show a ≤ -t by linarith)).2.2.1
    rwa [neg_neg] at h2
  · obtain ⟨E, hE⟩ := h.exists_integral_le
    refine ⟨max E 0, fun b => ?_⟩
    rcases le_or_gt b (-a) with hb | hb
    · have h2 := integral_l2Inner_velocity_eq (f := f) (a := a) (b := -b) (by linarith)
        fun t ht => (h1 t ht.1).2.2.2
      rw [neg_neg] at h2
      exact (h2.trans_le (hE (-b) (by linarith))).trans (le_max_left _ _)
    · rw [Icc_eq_empty (not_le.2 hb), setIntegral_empty]
      exact le_max_right _ _
  · intro η hη b
    obtain ⟨ε, hε, hev⟩ := exists_abs_eval_sub_le π hη
    obtain ⟨t, hnear, htb⟩ := ((h.frequently_near ε hε).and_eventually
      (eventually_ge_atTop (max a (-b)))).exists
    have hta := (le_max_left _ _).trans htb
    refine ⟨-t, by linarith [(le_max_right a (-b)).trans htb], ?_⟩
    have h2 := hev _ _ (hcon t hta).closed hγ.closed hnear
    have h3 := perturbation_eval_gaugeTransform P π (mem_closed_gaugeGroup (hug t))
      (hcon t hta).closed
    rw [(h1 t hta).2.1, ← hm]
    refine (le_abs_self _).trans ((abs_sub_comm _ _).trans_le ?_)
    exact (congrArg (fun v => |v - P.eval π γ|) h3).trans_le h2

variable [ConnectedSpace N] [Finite G] {d δ : ℝ} (hl : HasFlatLevels f q d) (hd : 0 < d)
  (hc : HasCommutingHarmonicForms f q) (ht : IsTwist f.toFun q) (hρ : IsRise ρ)
  (hγ : IsConnection (𝓡 3) q γ) (hπ : IsHighest π q (P.eval π γ) δ)

include hl hd hc ht hρ hγ hπ

/-- **The energy after a quiet time** is small or at least a unit. -/
theorem HasFlatLevels.exists_timeEnergy_le_or {θ : ℝ} (hθ : 0 < θ) :
    ∃ ε > 0, ∃ κ₀ > 0, ∀ κ ∈ Icc 0 κ₀, ∀ a B, IsHeldSolution π q ρ κ γ a B → ∀ t ≥ a + 1,
      ∫ s in (t - 1)..(t + 1), timeEnergy f B s ≤ ε →
        (∀ b ≥ t, ∫ s in t..b, timeEnergy f B s ≤ θ) ∨
          ∃ b ≥ t, 2 * Real.pi ^ 2 * d - θ ≤ ∫ s in t..b, timeEnergy f B s := by
  obtain ⟨D, hD⟩ := hρ.exists_abs_iteratedDeriv_le
  obtain ⟨ε, hε, κ₀, hκ₀, H⟩ := hl.energy_le_or hd hc ht hπ D hθ
  refine ⟨ε, hε, min κ₀ 1, by positivity, fun κ hκ a B h t hta hE => ?_⟩
  obtain ⟨u, C, -, -, hC, h1⟩ := h.exists_isHeldLine ht hρ hD
    ⟨hκ.1, hκ.2.trans (min_le_right _ _)⟩ hγ rfl
  have h2 : ∀ {b c}, a ≤ b → b ≤ c → ∫ s in Icc (-c) (-b), l2Inner f (formVelocity C s)
      (formVelocity C s) = ∫ s in b..c, timeEnergy f B s := fun hab hbc =>
    integral_l2Inner_velocity_eq hbc fun t ht => (h1 t (hab.trans ht.1)).2.2
  rcases H κ (hκ.2.trans (min_le_left _ _)) _ _ C hC (-t) (by linarith) (by
    rw [show -t - 1 = -(t + 1) by ring, show -t + 1 = -(t - 1) by ring,
      h2 (by linarith) (by linarith)]
    exact hE) with h3 | ⟨b, h3⟩
  · exact .inl fun b hb => (h2 (by linarith) hb).symm.trans_le (h3 (-b))
  · right
    rcases le_or_gt b (-t) with hb | hb
    · refine ⟨-b, by linarith, h3.trans_eq ?_⟩
      rw [← h2 (by linarith) (by linarith), neg_neg]
    · refine ⟨t, le_rfl, h3.trans_eq ?_⟩
      rw [Icc_eq_empty (not_le.2 hb), setIntegral_empty, intervalIntegral.integral_same]

/-- **Solutions with little energy** are exponentially close to their limit. -/
theorem HasFlatLevels.exists_isQuietSlice : ∃ r > 0, ∀ ζ > 0, ∃ ε > 0, ∃ κ₀ > 0, ∀ κ ∈ Icc 0 κ₀,
    ∀ a B, IsHeldSolution π q ρ κ γ a B → (∀ b ≥ a, ∫ s in a..b, timeEnergy f B s ≤ ε) →
      ∃ w : ℝ → N → ℍ[ℝ], IsSmoothFamily w ∧ (∀ t, w t ∈ gaugeGroup (𝓡 3) q) ∧ ∀ t ≥ a + 3,
        IsQuietSlice f.isFrame B w γ t (ζ * Real.exp (-r * (t - a))) := by
  obtain ⟨D, hD⟩ := hρ.exists_abs_iteratedDeriv_le
  obtain ⟨r, hr, H⟩ := hl.exists_near_end hd hc ht hπ D
  obtain ⟨K, hK⟩ := exists_isQuietSlice_of_line (q := q) π ht
  have hγ0 : P.gradient π γ = 0 := by
    refine eq_zero_of_l2Inner_self_eq_zero (e := f) (fun i => ?_)
      (le_antisymm ((hπ.l2Inner_le hγ).trans_eq ?_) (l2Inner_self_nonneg _))
    · exact ((P.isConnection_gradient π hγ.closed) i).1.continuous
    · rw [sub_self, mul_zero]
  refine ⟨r, hr, fun ζ hζ => ?_⟩
  obtain ⟨ε, hε, κ₀, hκ₀, H⟩ := H (ζ / (|K| + 1)) (by positivity)
  refine ⟨ε, hε, min κ₀ 1, by positivity, fun κ hκ a B h hE => ?_⟩
  have hκ1 : κ ≤ 1 := hκ.2.trans (min_le_right _ _)
  obtain ⟨O, hO, haO, hB⟩ := h.exists_isConnectionOver
  have hcon : ∀ t ≥ a, IsConnection (𝓡 3) q (timeSlice B t) := fun t ht =>
    (hB.isConnectionPath (φ := fun _ => t) contDiff_const fun _ => haO ht).isConnection 0
  obtain ⟨u, C, hu, hug, hC, h1⟩ := h.exists_isHeldLine ht hρ hD ⟨hκ.1, hκ1⟩ hγ rfl
  have h3 : ∀ᶠ t in atBot, κ * ρ (-t) = κ := by
    filter_upwards [tendsto_neg_atBot_atTop.eventually hρ.eventually_eq_one] with t ht
    rw [ht, mul_one]
  obtain ⟨w, hw, h2⟩ := H κ (hκ.2.trans (min_le_left _ _)) _ _ C hC ⟨κ, h3⟩ (fun b => by
      rcases le_or_gt b (-a) with hb | hb
      · have h4 := integral_l2Inner_velocity_eq (f := f) (a := a) (b := -b) (by linarith)
          fun t ht => (h1 t ht.1).2.2
        rw [neg_neg] at h4
        exact h4.trans_le (hE (-b) (by linarith))
      · rw [Icc_eq_empty (not_le.2 hb), setIntegral_empty]
        exact hε.le) γ hγ fun η hη => by
    refine (tendsto_neg_atTop_atBot.frequently (p := fun s => ∃ v ∈ gaugeGroup (𝓡 3) q, ∀ i,
      eLpNorm (gaugeTransform f.toFun v (C s) i - γ i) 2 (frameVolume f.toFun) ≤ η)
        (((h.frequently_near η hη).and_eventually (eventually_ge_atTop a)).mono
          fun t ⟨h4, hta⟩ => ⟨fun y => (u t y)⁻¹, inv_mem_gaugeGroup (hug t), ?_⟩))
    have h0 := ne_zero_of_mem_gaugeGroup (hug t)
    have h5 : (u t * fun y => (u t y)⁻¹) = 1 := funext fun y => mul_inv_cancel₀ (h0 y)
    rw [(h1 t hta).2.1, ← gaugeTransform_mul ((hug t).1.mdifferentiable (by simp))
      ((inv_mem_gaugeGroup (hug t)).1.mdifferentiable (by simp)) h0, h5, gaugeTransform_one]
    exact h4
  refine ⟨fun t => u t * w, isSmoothFamily_mul hu (hw.1.comp contMDiff_snd),
    fun t => mul_mem (hug t) hw, fun t hta => ?_⟩
  have hta' : a ≤ t := by linarith
  have h4 := hρ.mem_Icc t
  have h5 := hK B C u w γ t (ζ / (|K| + 1) * Real.exp (-r * (t - a))) (κ * ρ t) (hcon t hta')
    (hug t) hw hγ hγ0 (by positivity) (by
      rw [abs_of_nonneg (mul_nonneg hκ.1 h4.1)]
      exact mul_le_one₀ hκ1 h4.1 h4.2) (fun i y => h.eq_zero t i y hta') (h1 t hta').1
    (h1 t hta').2.1 (h1 t hta').2.2 (fun i y => by
      have h6 := h2 (-t) (by linarith) i y
      rwa [show -a - -t = t - a by ring] at h6)
  have h6 : K * (ζ / (|K| + 1) * Real.exp (-r * (t - a))) ≤ ζ * Real.exp (-r * (t - a)) := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm K]
    exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self K]) hζ.le
  exact ⟨h5.hasDerivAt, fun i y => (h5.norm_sub_le i y).trans h6, fun y =>
    (h5.sqrt_energyDensity_le y).trans h6⟩

end FurtherProofs.PropertyP

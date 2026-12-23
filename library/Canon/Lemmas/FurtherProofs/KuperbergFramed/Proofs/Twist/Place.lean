/-
Framings twisted along the disc of a lower circle.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PhasePinned
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Twist.Turn
import Canon.Lemmas.FurtherProofs.KuperbergFramed.TurnPath

/-!
# Twists along the disc of a lower circle

In a twist chart around the disc of a lower circle a framing is turned once across a parallel disc.
On the surface this is a turn about the normal and back about the first vector. The new framing is
presented by the same diagram: above the surface the axis of the turn can be moved to the opposite
of the first vector, and then nothing is turned. Below the surface it can be moved to the first
vector.

## Main definitions

* `FurtherProofs.KuperbergFramed.IsTwistPlace`: a twist chart off the other circles.
* `FurtherProofs.KuperbergFramed.twistQuat`: the turn.

## Main results

* `FurtherProofs.KuperbergFramed.IsTwistPlace.isLooselyPresented`: the fans of the new framing.
* `FurtherProofs.KuperbergFramed.HasFramingNumber.twist`: its number.
-/

open Set Filter Topology Kuperberg Manifold Manifold3.KKT
open scoped Manifold ContDiff Quaternion Real

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- Solid cylinders are compact. -/
theorem isCompact_solidCylinder (r t : ℝ) :
    IsCompact {x : VecThree | ‖planeCoord x‖ ≤ r ∧ |x 2| ≤ t} := by
  refine Metric.isCompact_of_isClosed_isBounded ((isClosed_le planeCoord.continuous.norm
    continuous_const).inter (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.abs
      continuous_const)) ((Metric.isBounded_closedBall (x := (0 : VecThree)) (r := r + t)).subset
        fun x hx => ?_)
  rw [mem_closedBall_zero_iff]
  refine le_trans (abs_le_of_sq_le_sq' ?_ (by positivity)).2 (add_le_add hx.1 hx.2)
  rw [TranslationFilling.norm_sq_three, ← norm_planeCoord_sq, add_sq, sq_abs]
  nlinarith [norm_nonneg (planeCoord x), abs_nonneg (x 2)]

/-- The points of three-space near which something is turned. -/
def twistCore : Set VecThree := {x | ‖planeCoord x‖ ≤ 3 / 2 ∧ |x 2| ≤ 1}

/-- This set is compact. -/
theorem isCompact_twistCore : IsCompact twistCore := isCompact_solidCylinder _ _

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The map `E` is a twist chart around the disc of the lower circle `α i₀`, off the other lower
circles, the base points of the upper circles and the unit ball of the chart `χ`. -/
structure IsTwistPlace (o : Manifold.Orientation (𝓡 3) M) (h : M → ℝ) {g : ℕ}
    (α β : Fin g → Circle → M) (χ : VecThree → M) (i₀ : Fin g) (E : VecThree → M) : Prop where
  chart : IsTwistChart o h (α i₀) E
  lower : ∀ i ≠ i₀, ∀ z, α i z ∉ range E
  upper : ∀ j, β j 1 ∉ range E
  ball : ∀ v, ‖v‖ ≤ 1 → χ v ∉ range E

/-- **The change of the framing**: the turn across the disc. -/
def twistQuat (E : VecThree → M) (N : VecThree → VecThree) (σ : ℤ) (s : ℝ) : M → ℍ[ℝ] :=
  Function.extend E (twistTurn N σ s) fun _ => 1

variable {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ} {g : ℕ} {α β : Fin g → Circle → M}
  {χ : VecThree → M} {i₀ : Fin g} {E : VecThree → M} {N : VecThree → VecThree} {σ : ℤ} {s : ℝ}
  {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {c : Circle → M} {p : M}

namespace IsTwistChart

variable (hE : IsTwistChart o h c E)

include hE

/-- The change in the coordinates of the chart. -/
theorem twistQuat_apply (N : VecThree → VecThree) (σ : ℤ) (s : ℝ) (x : VecThree) :
    twistQuat E N σ s (E x) = twistTurn N σ s x :=
  hE.injective.extend_apply _ _ x

/-- Away from the disc nothing is turned. -/
theorem twistQuat_eq_one (hs : |s| ≤ 3 / 2) (hp : p ∉ E '' twistCore) :
    twistQuat E N σ s p = 1 := by
  by_cases h1 : ∃ x, E x = p
  · obtain ⟨x, rfl⟩ := h1
    rw [hE.twistQuat_apply]
    refine twistTurn_eq_one hs ?_
    by_contra! h2
    exact hp ⟨x, ⟨h2.1.le, h2.2.le⟩, rfl⟩
  · exact Function.extend_apply' _ _ _ h1

/-- **The change consists of unit quaternions.** -/
theorem normSq_twistQuat (hN : IsRimField N) (hs : |s| ≤ 3 / 2) (p : M) :
    Quaternion.normSq (twistQuat E N σ s p) = 1 := by
  by_cases h1 : ∃ x, E x = p
  · obtain ⟨x, rfl⟩ := h1
    rw [hE.twistQuat_apply, hN.normSq_twistTurn hs]
  · rw [twistQuat, Function.extend_apply' _ _ _ h1, map_one]

/-- **The change depends continuously** on the parameter and the point. -/
theorem continuous_twistQuat [T2Space M] (hN : IsRimField N) {κ : ℝ} (hκ : |κ| ≤ 1) (σ : ℤ) :
    Continuous fun q : unitInterval × M => twistQuat E N σ (κ * q.1) q.2 := by
  have hs : ∀ t : unitInterval, |κ * t| ≤ 1 := fun t => by
    rw [abs_mul, abs_of_nonneg t.2.1]
    exact mul_le_one₀ hκ t.2.1 t.2.2
  refine continuous_extend_const_family (T := unitInterval) hE.isOpenEmbedding
    (f := fun q => twistTurn N σ (κ * q.1) q.2) (continuous_iff_continuousAt.2 fun q => ?_)
    isCompact_twistCore fun t x hx => twistTurn_eq_one ((hs t).trans (by norm_num)) ?_
  · exact ContinuousAt.comp (g := fun q : ℝ × VecThree => twistTurn N σ q.1 q.2)
      (f := fun q : unitInterval × VecThree => (κ * q.1, q.2))
      (hN.continuousAt_twistTurn ((hs q.1).trans_lt (by norm_num)) σ q.2)
      (Continuous.continuousAt (by fun_prop))
  · by_contra! h2
    exact hx ⟨h2.1.le, h2.2.le⟩

/-- The change for one parameter is continuous. -/
theorem continuous_twistQuat_of_abs_le [T2Space M] (hN : IsRimField N) (hs : |s| ≤ 1) (σ : ℤ) :
    Continuous (twistQuat E N σ s) := by
  simpa [Function.comp_def] using
    (hE.continuous_twistQuat hN hs σ).comp (Continuous.prodMk_right (1 : unitInterval))

/-- At the end of one path nothing is turned above the surface. -/
theorem twistQuat_one (hp : 0 ≤ h p) : twistQuat E N σ 1 p = 1 := by
  by_cases h1 : ∃ x, E x = p
  · obtain ⟨x, rfl⟩ := h1
    rw [← sign_nonneg_iff, hE.sign, sign_nonneg_iff, sub_nonneg] at hp
    rw [hE.twistQuat_apply, twistTurn, twistAxis, twistMix_one hp, axisMix_neg_one,
      screw_neg_single]
  · exact Function.extend_apply' _ _ _ h1

/-- At the end of the other path the frame is turned about its first vector below the surface. -/
theorem rotor_twistQuat_neg_one (hp : h p ≤ 0) :
    rotor (twistQuat E N σ (-1) p) (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by
  by_cases h1 : ∃ x, E x = p
  · obtain ⟨x, rfl⟩ := h1
    rw [← sign_nonpos_iff, hE.sign, sign_nonpos_iff, sub_nonpos] at hp
    rw [hE.twistQuat_apply, twistTurn, twistAxis, twistMix_neg_one hp, axisMix_one, screw_eq,
      rotor_mul_apply, rotor_axisTurn_self (by simp), rotor_axisTurn_self (by simp)]
  · rw [twistQuat, Function.extend_apply' _ _ _ h1, rotor_one]
    rfl

end IsTwistChart

namespace IsTwistPlace

variable (hE : IsTwistPlace o h α β χ i₀ E)

include hE

/-- The points of the chart at which a presented framing may be normal to the surface. -/
theorem eq_base {γ : Fin g → Circle → M} {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) (hγ : γ = α ∨ γ = β)
    {x : VecThree} (hp : E x ∈ sideZeros γ χ τ) : x = !₂[1, 0, -2] := by
  rcases hp with ⟨j, hj⟩ | ⟨v, hv, hv'⟩
  · rcases hγ with rfl | rfl
    · by_cases hj0 : j = i₀
      · subst hj0
        exact (hE.chart.injective (hE.chart.base.trans hj)).symm
      · exact (hE.lower j hj0 1 ⟨x, hj.symm⟩).elim
    · exact (hE.upper j ⟨x, hj.symm⟩).elim
  · exact (hE.ball v (norm_le_one_of_mem_startBall hτ hv) ⟨x, hv'.symm⟩).elim

/-- These points are away from the disc. -/
theorem notMem_twistCore {γ : Fin g → Circle → M} {τ : ℝ} (hτ : τ = 1 ∨ τ = -1)
    (hγ : γ = α ∨ γ = β) (hp : p ∈ sideZeros γ χ τ) : p ∉ E '' twistCore := by
  rintro ⟨x, hx, rfl⟩
  have h1 := hx.2
  rw [hE.eq_base hτ hγ hp] at h1
  exact absurd (show |(-2 : ℝ)| ≤ 1 from h1) (by norm_num)

/-- **A presented framing is normal to the surface at the base point only.** -/
theorem eq_base_of_isCombingZero (hF : IsLooselyPresented o F h α β χ)
    (hreg : ∀ p, h p = 0 → gradVec F h p ≠ 0) {x : VecThree} (hx : ‖planeCoord x‖ = 1)
    (hz : IsCombingZero F h (E x)) : x = !₂[1, 0, -2] := by
  obtain ⟨-, -, -, δ, -, hα, hβ⟩ := hF.exists_isSidePinned
  have hx0 := (hE.chart.apply_eq_zero_iff x).2 hx
  have h0 : frameGradient F h (E x) 0 ≠ 0 := fun h0 => hreg _ hx0 (by
    ext i
    fin_cases i
    exacts [h0, hz.1, hz.2])
  rcases h0.lt_or_gt with h1 | h1
  · exact hE.eq_base (.inr rfl) (.inl rfl) (hα.mem _ hx0 hz (by linarith))
  · exact hE.eq_base (.inl rfl) (.inr rfl) (hβ.mem _ hx0 hz (by linarith))

/-- **The normal along the cylinder** is nowhere the first vector of the frame or its opposite. -/
theorem isRimField (hF : IsLooselyPresented o F h α β χ) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ p, h p = 0 → gradVec F h p ≠ 0) : IsRimField fun x => unitNormal F h (E x) := by
  have hg := continuous_gradVec hF.exists_isSidePinned.1 hh
  have h0 : ∀ x, ‖planeCoord x‖ = 1 → gradVec F h (E x) ≠ 0 := fun x hx =>
    hreg _ ((hE.chart.apply_eq_zero_iff x).2 hx)
  refine ⟨fun x hx hx2 => ?_, fun x hx hx2 => norm_unitNormal (h0 x hx), fun x hx hx2 h1 => ?_⟩
  · exact ContinuousAt.comp (g := unitNormal F h) ((hg.norm.continuousAt.inv₀
      (norm_ne_zero_iff.2 (h0 x hx))).smul hg.continuousAt)
        hE.chart.contMDiff.continuous.continuousAt
  · have h2 : IsCombingZero F h (E x) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h1.trans (one_pow 2).symm) with h2 | h2
      exacts [((unitNormal_eq_iff (.inl rfl)).1 h2).1, ((unitNormal_eq_iff (.inr rfl)).1 h2).1]
    rw [hE.eq_base_of_isCombingZero hF hreg hx h2] at hx2
    exact absurd (show |(-2 : ℝ)| ≤ 1 from hx2) (by norm_num)

/-- **The fans of the twisted framing.** -/
theorem isLooselyPresented [T2Space M] (hF : IsLooselyPresented o F h α β χ)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ p, h p = 0 → gradVec F h p ≠ 0)
    (hα : ∀ i, Continuous (α i)) (hβ : ∀ j, Continuous (β j)) (σ : ℤ) :
    IsLooselyPresented o (frameMul F fun p =>
      rotor (twistQuat E (fun x => unitNormal F h (E x)) σ 0 p)) h α β χ := by
  have hN := hE.isRimField hF hh hreg
  obtain ⟨hFr, -, -, δ, hδ, hpα, hpβ⟩ := hF.exists_isSidePinned
  have hK : IsClosed (E '' twistCore) :=
    (isCompact_twistCore.image hE.chart.contMDiff.continuous).isClosed
  have hs : ∀ (κ : ℝ) (t : unitInterval), |κ| ≤ 1 → |κ * t| ≤ 3 / 2 := fun κ t hκ => by
    rw [abs_mul, abs_of_nonneg t.2.1]
    exact (mul_le_one₀ hκ t.2.1 t.2.2).trans (by norm_num)
  have key : ∀ {γ : Fin g → Circle → M} {τ : ℝ}, (τ = 1 ∨ τ = -1) → (γ = α ∨ γ = β) →
      IsSidePinned h τ γ χ δ F → IsSideHomotopic o h τ γ χ
        (frameMul F fun p => rotor (twistQuat E (fun x => unitNormal F h (E x)) σ 0 p))
        (frameMul F fun p => rotor (twistQuat E (fun x => unitNormal F h (E x)) σ τ p)) := by
    intro γ τ hτ hγ hp
    have hτ1 : |τ| ≤ 1 := by rcases hτ with rfl | rfl <;> norm_num
    have h1 := isSideHomotopic_rotor (Q := fun q => twistQuat E (fun x => unitNormal F h (E x)) σ
      (τ * q.1) q.2) hFr hδ hp hτ (by rcases hγ with rfl | rfl <;> assumption)
      (hE.chart.continuous_twistQuat hN hτ1 σ)
      (fun z => hE.chart.normSq_twistQuat hN (hs τ z.1 hτ1) z.2) hK
      (fun t p hp => hE.chart.twistQuat_eq_one (hs τ t hτ1) hp)
      (fun p hp => hE.notMem_twistCore hτ hγ hp) fun t p hp hp0 => ?_
    · simpa using h1
    · obtain ⟨x, hx, rfl⟩ := hp
      have hx1 := (hE.chart.apply_eq_zero_iff x).1 hp0
      have ht : |τ * t| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg t.2.1]
        exact mul_le_one₀ hτ1 t.2.1 t.2.2
      refine rotor_ne_of_phase_ne_zero (hE.chart.normSq_twistQuat hN (hs τ t hτ1) _) ?_ ?_
      · rw [norm_smul, hN.norm_eq x hx1 hx.2, mul_one, Real.norm_eq_abs]
        rcases hτ with rfl | rfl <;> norm_num
      · rw [← neg_smul, hE.chart.twistQuat_apply, twistTurn, twistAxis, twistMix_of_eq ht hx1,
          rimPoint_eq hx1 hx.2]
        refine phase_screw_axisMix_ne_zero (hN.norm_eq x hx1 hx.2) (hN.sq_ne x hx1 hx.2) hτ ?_
        rw [abs_neg, abs_mul, abs_of_nonneg t.2.1]
        rcases hτ with rfl | rfl <;> norm_num
  refine ⟨hF.chart, hF.off, ?_, ?_⟩
  · have h1 := key (.inr rfl) (.inl rfl) hpα
    have h2 : |(-1 : ℝ)| ≤ 1 := by norm_num
    exact (hF.lower.of_axis (.inr rfl) hα (hE.chart.continuous_twistQuat_of_abs_le hN h2 σ)
      (hE.chart.normSq_twistQuat hN (h2.trans (by norm_num)))
      (fun p hp => hE.chart.rotor_twistQuat_neg_one (by linarith)) hK
      (fun p hp => hE.chart.twistQuat_eq_one (h2.trans (by norm_num)) hp)
      fun p hp => hE.notMem_twistCore (.inr rfl) (.inl rfl) hp).of_isSideHomotopic h1.symm
  · have h1 := key (.inl rfl) (.inr rfl) hpβ
    have h2 : |(1 : ℝ)| ≤ 1 := by norm_num
    refine (hF.upper.congr_side one_ne_zero (isFraming_frameMul hFr (continuous_rotor.comp
      (hE.chart.continuous_twistQuat_of_abs_le hN h2 σ)) fun p => ?_) (fun p hp => ?_)
        fun v hv => ?_).of_isSideHomotopic h1.symm
    · rw [Function.comp_apply, det_rotor, hE.chart.normSq_twistQuat hN (h2.trans (by norm_num))]
      norm_num
    · exact frameMul_eq_self (by
        rw [Function.comp_apply, hE.chart.twistQuat_one (by linarith), rotor_one])
    · have h3 := hE.notMem_twistCore (.inl rfl) (.inr rfl) (.inr (mem_image_of_mem _ hv))
      exact frameMul_eq_self (by
        rw [Function.comp_apply, hE.chart.twistQuat_eq_one (h2.trans (by norm_num)) h3, rotor_one])

end IsTwistPlace

/-- **The number of the twisted framing.** -/
theorem HasFramingNumber.twist [T2Space M] [CompactSpace M]
    {p : ℝ} (hp : HasFramingNumber o F p) (hE : IsTwistChart o h c E) (hN : IsRimField N)
    (hσ : σ = 1 ∨ σ = -1) {w : ℤ} (hw : HasWinding (fun z => lastTwo (N (planePoint z))) w) :
    HasFramingNumber o (frameMul F fun x => rotor (twistQuat E N σ 0 x)) (p + 4 * (σ * w)) := by
  have h0 : |(0 : ℝ)| ≤ 3 / 2 := by norm_num
  have hq : Continuous (twistTurn N σ 0) := continuous_iff_continuousAt.2 fun x =>
    ContinuousAt.comp (g := fun q : ℝ × VecThree => twistTurn N σ q.1 q.2) (f := fun x => (0, x))
      (hN.continuousAt_twistTurn (by norm_num) σ x) (Continuous.prodMk_right 0).continuousAt
  have h1 : ∀ x ∉ twistCore, twistTurn N σ 0 x = 1 := fun x hx => twistTurn_eq_one h0 (by
    by_contra! h2
    exact hx ⟨h2.1.le, h2.2.le⟩)
  have h2 := hp.pushChange (e := E) isOpen_univ
    (fun x => hE.preserves.isLocalDiffeomorph hE.contMDiff x) hE.injective.injOn
    (fun x _ => hE.preserves x) isCompact_twistCore (subset_univ _) (continuous_rotor.comp hq)
    (fun x => ?_) (fun x hx => (congrArg rotor (h1 x hx)).trans rotor_one)
    (hN.hasLocalNumber_twistTurn hσ hw)
  · convert h2 using 2
    funext x
    by_cases hx : ∃ y, E y = x
    · obtain ⟨y, rfl⟩ := hx
      rw [hE.twistQuat_apply]
      exact (pushChange_apply (B := rotor ∘ twistTurn N σ 0) hE.injective.injOn (mem_univ y)).symm
    · rw [twistQuat, Function.extend_apply' _ _ _ hx, rotor_one]
      exact (pushChange_eq_one (K := univ) hE.injective.injOn (fun w _ hw => absurd (mem_univ w) hw)
        fun ⟨y, _, hy⟩ => hx ⟨y, hy⟩).symm
  · rw [Function.comp_apply, det_rotor, hN.normSq_twistTurn h0]
    norm_num

end FurtherProofs.KuperbergFramed

end

/-
Spirals at the base points of the upper circles as changes with given jumps.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.NamedReading
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Twist.Basic

/-!
# The jumps of a spiral

A spiral at the base point of an upper circle turns the framing about the normal of the surface and
back about its first vector. Of the two phases of this change only the first one turns, by a full
turn at the base point. So the spiral is a change of the framing whose jumps vanish but the one at
this base point.

## Main results

* `hasPhaseAngles_of_screw`: the phases of a turn about the normal.
* `IsSpiralPlace.hasJumps`: the jumps of a spiral.
* `hasTwists_spiral`: every framing has such a change.
-/

open CategoryTheory Filter Kuperberg Manifold Manifold3.KKT
open scoped ContDiff Topology Quaternion Real

universe v u

namespace FurtherProofs.KuperbergFramed

section Phases

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h : M → ℝ} {f : M → ℍ[ℝ]} {c θ A B : M → ℝ}

/-- **The phases of a turn about the normal** and back about the first vector. The phase at the
normal turns with the framing, the phase at its opposite does not turn. -/
theorem hasPhaseAngles_of_screw (hreg : ∀ p, h p = 0 → gradVec F h p ≠ 0)
    (hf : ∀ p, h p = 0 → f p = screw (π * c p) (unitNormal F h p))
    (hθ : ContinuousOn θ {p | h p = 0 ∧ unitNormal F h p 0 ≠ -1})
    (hc : ∀ p, h p = 0 → c p = θ p + A p) (hB : ∀ p, B p = 0) : HasPhaseAngles F h f θ 0 A B := by
  have hN : ∀ p, h p = 0 → |unitNormal F h p 0| ≤ 1 := fun p hp =>
    (norm_unitNormal (hreg p hp)) ▸ PiLp.norm_apply_le (unitNormal F h p) 0
  refine ⟨hθ, continuousOn_const, fun p hp h0 => isAngle_iff_exists.2
    ⟨1 + unitNormal F h p 0, ?_, ?_⟩, fun p hp h0 => isAngle_iff_exists.2
    ⟨1 - unitNormal F h p 0, ?_, ?_⟩⟩
  · have h1 := (neg_le_of_abs_le (hN p hp)).lt_of_ne' h0
    linarith
  · rw [Complex.eta, hf p hp, phase_screw (norm_unitNormal (hreg p hp)), ← hc p hp]
    push_cast
    ring_nf
  · have h1 := (le_of_abs_le (hN p hp)).lt_of_ne h0
    linarith
  · rw [Complex.eta, hf p hp, phase_screw_neg (norm_unitNormal (hreg p hp)), hB]
    simp

end Phases

section Spiral

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h : M → ℝ} {g : ℕ}
  {α β : Fin g → Circle → M} {χ χ' : VecThree → M} {a b : Fin g → M → ℝ} {j₀ : Fin g} {r : ℝ}
  {σ : ℤ}

omit [T2Space M] in
/-- Near the base point the turn of the spiral is complete on the surface. -/
theorem eventually_spiralAmount_eq (hχ : IsSurfaceChart o h χ) (hr : 0 < r) :
    ∀ᶠ p in 𝓝 (χ 0), spiralAmount χ r p = 1 := by
  have hχo := isOpenEmbedding_of_preserves hχ.1 hχ.2.1 hχ.2.2.1
  rw [← hχo.map_nhds_eq, eventually_map]
  have h1 : ∀ᶠ y in 𝓝 (0 : VecThree), bowlSize y < r :=
    continuous_bowlSize.continuousAt.eventually_lt_const (by simpa [bowlSize] using hr)
  filter_upwards [h1] with y hy
  have h2 : bowlSize y / r < 1 := (div_lt_one hr).2 hy
  rw [spiralAmount_apply hχ, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- **The jumps of a spiral.** -/
theorem IsSpiralPlace.hasJumps (hP : IsSpiralPlace o F h α β χ' j₀ χ r)
    (hβ : Continuous (β j₀)) (hreg : ∀ p, h p = 0 → gradVec F h p ≠ 0) :
    HasJumps F h α β χ' a b (spiralQuat χ (fun y => unitNormal F h (χ y)) r 1 σ) 0 0 0
      (Pi.single j₀ σ) {0} := by
  have hr := hP.field.pos
  refine ⟨fun p => σ * spiralAmount χ r p, 0, hasPhaseAngles_of_screw hreg
    (fun p hp => spiralQuat_eq_screw hP.chart hP.field one_pos hp.le)
    (continuous_const.mul (continuous_spiralAmount hP.chart hr)).continuousOn (fun p _ => by simp)
    fun p => by simp, fun p hp _ => ⟨?_, rfl⟩, fun i => Eventually.of_forall fun τ => ?_,
    fun j => ?_⟩
  · obtain ⟨v, hv, rfl⟩ := hp
    have h1 : ‖v‖ ≤ 1 := hv.elim (norm_le_one_of_mem_startBall (.inl rfl))
      (norm_le_one_of_mem_startBall (.inr rfl))
    simp only [hP.spiralAmount_eq (hP.ball v h1), mul_zero]
  · simp [hP.spiralAmount_eq (hP.lower i _)]
  · by_cases hj : j = j₀
    · subst hj
      have h1 : Tendsto (fun τ => β j (Circle.exp τ)) (𝓝[≠] (0 : ℝ)) (𝓝 (χ 0)) := by
        have h2 := (hβ.comp Circle.exp.continuous).tendsto (0 : ℝ)
        simp only [Function.comp_apply, Circle.exp_zero, ← hP.base] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      filter_upwards [h1.eventually (eventually_spiralAmount_eq hP.chart hr)] with τ hτ
      simp [hτ]
    · exact Eventually.of_forall fun τ => by simp [hP.spiralAmount_eq (hP.upper j hj _), hj]

variable [CompactSpace M] {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H L : C} [HopfObj H] {P : TypedIntegrals H L}

/-- **A spiral at the base point of an upper circle** changes every framing with the jump `σ` at
this base point. -/
theorem hasTwists_spiral (j₀ : Fin g) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    HasTwists P o h α β χ' a b 0 0 0 (Pi.single j₀ σ) := by
  intro F w p hF hp
  obtain ⟨hL, θl, ϑl, ψl, θu, ϑu, ψu, hC, hw⟩ := id hF
  obtain ⟨χ, hP⟩ := eventually_isSpiralPlace hC hL.chart.1.continuous
    (fun v hv j z => (hL.off v hv j z).2) j₀
  obtain ⟨r, hP⟩ := hP.exists
  refine ⟨spiralQuat χ (fun y => unitNormal F h (χ y)) r 1 σ, spiralFrame F h χ r 1 σ, -σ,
    continuous_spiralQuat hP.chart hP.field one_pos le_rfl σ,
    normSq_spiralQuat hP.chart hP.field one_pos, fun p hp => ?_,
    spiralFrame_apply hP.chart hP.field one_pos,
    hP.hasJumps (hC.isHeegaardDiagram.upper_isEmbedding j₀).continuous hF.gradVec_ne_zero,
    ⟨hP.isLooselyPresented hC hL σ, θl, ϑl, ψl, θu, _, _, hP.isCombed one_pos le_rfl hC, ?_⟩, ?_⟩
  · obtain ⟨v, hv, rfl⟩ := hp
    have h1 : ‖v‖ ≤ 1 := hv.elim (norm_le_one_of_mem_startBall (.inl rfl))
      (norm_le_one_of_mem_startBall (.inr rfl))
    exact spiralQuat_eq_one hP.chart hP.field one_pos fun h2 =>
      hP.ball v h1 (spiralShell_subset hP.field.pos le_rfl h2)
  · rw [AdditionalLemmas.Hennings.endUnit_left_comm]
    convert hw.add_upper (e := Pi.single j₀ σ) fun i z j s hs => ?_ using 5
    · rw [Finset.sum_pi_single', if_pos (Finset.mem_univ _)]
    · rw [← hs, hP.spiralAmount_eq (hP.lower i z)]
      simp
  · convert hP.hasFramingNumber one_pos le_rfl hσ hp using 1
    push_cast
    ring

end Spiral

end FurtherProofs.KuperbergFramed

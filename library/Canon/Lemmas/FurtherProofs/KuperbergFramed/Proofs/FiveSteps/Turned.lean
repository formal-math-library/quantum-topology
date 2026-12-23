/-
A presented framing, turned along a homotopy of its first vector field.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.DirectionLift
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FanTurn
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.PresentedUnique

/-!
# Turning a presented framing

A framed Heegaard diagram presents the mean of two framings.  A homotopy of the first vector field
which is constant near the Heegaard surface and in the ball around the singular point is followed by
turns of the two framings.  If the last vector field nowhere points against the fans of the two
handlebodies, the diagram presents the turned framings.

## Main results

* `FurtherProofs.KuperbergFramed.isFramedHeegaardCode_congr`: the numbers of a diagram depend on
  the framing of the surface.
* `FurtherProofs.KuperbergFramed.exists_turned_of_path`: the turned framings.
-/

open Set Filter Kuperberg Manifold Manifold3.KKT IsPresentedFraming
open scoped ContDiff Quaternion Topology

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {g : ℕ} {H₁ H₂ : Set M}
  {α β : Fin g → Circle → M} {χ Θ₁ Θ₂ : VecThree → M}
  {F F' G : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- **The numbers of a framed diagram** depend on the values of the framing on the surface. -/
theorem isFramedHeegaardCode_congr {X : Type*} {lower upper : Fin g → ℝ × List X} {n t : X → ℤ}
    (hF : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t) (hF' : IsFraming o F')
    (hFF' : ∀ p ∈ H₁ ∩ H₂, F' p = F p) :
    IsFramedHeegaardCode o F' H₁ H₂ α β lower upper n t := by
  obtain ⟨-, hD, h, hh, rfl, rfl, hreg, ϑl, ψl, ϑu, ψu, ψl₀, ψu₀, hl, hu,
    ⟨ε, i, j, s, u, hx, hrest⟩, χ', ⟨hχ, hcomb, hind, hpair⟩, hoff, hmem⟩ := hF
  have hs : ∀ p, h p = 0 → F' p = F p := fun p hp => hFF' p ⟨hp.le, hp.ge⟩
  have hα : ∀ i z, F' (α i z) = F (α i z) := fun i z => hFF' _ (hD.lower_subset i ⟨z, rfl⟩)
  have hβ : ∀ j z, F' (β j z) = F (β j z) := fun j z => hFF' _ (hD.upper_subset j ⟨z, rfl⟩)
  have hv : ∀ {c : Circle → M}, (∀ z, F' (c z) = F (c z)) → ∀ τ,
      frameVelocity F' c τ = frameVelocity F c τ := fun hc τ =>
    frameVelocity_congr EventuallyEq.rfl (hc _)
  have hplane : ∀ s : ℝ, F' (χ' !₂[Real.cos s, Real.sin s, 0]) =
      F (χ' !₂[Real.cos s, Real.sin s, 0]) := fun s =>
    hs _ ((apply_eq_zero_iff_of_isSurfaceChart hχ _).2 (by simp))
  refine ⟨hF', hD, h, hh, rfl, rfl, fun p hp => ?_, ϑl, ψl, ϑu, ψu, ψl₀, ψu₀, fun i => ?_,
    fun j => ?_, ⟨ε, i, j, s, u, fun x => ?_, hrest⟩, χ', ⟨hχ, ?_, ?_, ?_⟩, hoff,
    fun p hp hz => hmem p hp ?_⟩
  · simpa only [frameGradient, hs p hp] using hreg p hp
  · obtain ⟨h1, h2, κ, h3, h4⟩ := hl i
    exact ⟨isCircleRotation_congr h1 (hα i), h2, κ, isBaseChart_congr h3 hs, h4⟩
  · obtain ⟨h1, h2, κ, h3, h4⟩ := hu j
    exact ⟨isCircleRotation_congr h1 (hβ j), h2, κ, isBaseChart_congr h3 hs, h4⟩
  · simpa only [hv (hα _), hv (hβ _)] using hx x
  · simpa only [hplane] using hcomb
  · simpa only [HasCombingIndex, hplane] using hind
  · exact isOppositePair_congr hχ hpair hs
  · simpa only [IsCombingZero, frameGradient, hs p hp] using hz

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The ball around the singular point depends on the values of the framing on the surface. -/
theorem isSingularBall_congr (hF : IsSingularBall F H₁ H₂ α β χ)
    (hFF' : ∀ p ∈ H₁ ∩ H₂, F' p = F p) : IsSingularBall F' H₁ H₂ α β χ := by
  obtain ⟨h, hh, rfl, rfl, hreg, hmem⟩ := hF
  have hs : ∀ p, h p = 0 → F' p = F p := fun p hp => hFF' p ⟨hp.le, hp.ge⟩
  refine ⟨h, hh, rfl, rfl, fun p hp => ?_, fun p hp hz => hmem p hp ?_⟩
  · simpa only [frameGradient, hs p hp] using hreg p hp
  · simpa only [IsCombingZero, frameGradient, hs p hp] using hz

/-- Near the point `p` the field `b`, in the coordinates of the frame field `F`, stays away from the
opposite of the fan `Θ`. -/
def StaysOff (F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (ε : ℝ) (Θ : VecThree → M)
    (b : M → VecThree) (p : M) : Prop :=
  ∃ κ < 1, ∀ᶠ x in 𝓝 p, ∀ v, 0 < ε * v 2 → Θ v = x →
    ε * inner ℝ (fanVelocity F Θ v) (b x) ≤ κ * ‖fanVelocity F Θ v‖ * ‖b x‖

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- A fan for a framing is one for the framing which is turned so that its first vector gets the
direction of a field which stays away from the opposite of the fan. -/
theorem isFan_of_staysOff {H S : Set M} {γ : Fin g → Circle → M} {ε : ℝ} {e Θ : VecThree → M}
    {q : M → ℍ[ℝ]} {b : M → VecThree} (hΘ : IsFan F H S γ ε e Θ) (hε : ε ≠ 0)
    (hγ : ∀ j, γ j 1 ∈ S) (hq : Continuous q) (hq1 : ∀ p, Quaternion.normSq (q p) = 1)
    (hG : ∀ p v, G p v = F p (rotor (q p) v))
    (hb : ∀ p, ∃ c : ℝ, 0 < c ∧ rotor (q p) (EuclideanSpace.single 0 1) = c • b p)
    (h : ∀ p ∈ H, (∀ᶠ x in 𝓝 p, q x = 1) ∨ p ∉ S ∧ StaysOff F ε Θ b p) :
    IsFan G H S γ ε e Θ := by
  refine isFan_of_rotor hΘ hε hq hq1 hG fun p hp => (h p hp).imp_right fun ⟨hpS, κ, hκ, h1⟩ =>
    ⟨fun j hj => hpS (hj ▸ hγ j), .inr ⟨κ, hκ, h1.mono fun x hx v hv hvx => ?_⟩⟩
  obtain ⟨c, hc, e1⟩ := hb x
  have h2 : c * ‖b x‖ = 1 := by
    rw [← norm_smul_of_nonneg hc.le, ← e1, norm_rotor (hq1 x), PiLp.norm_single, norm_one]
  rw [e1, inner_smul_right]
  calc ε * (c * inner ℝ (fanVelocity F Θ v) (b x))
      = c * (ε * inner ℝ (fanVelocity F Θ v) (b x)) := by ring
    _ ≤ c * (κ * ‖fanVelocity F Θ v‖ * ‖b x‖) := mul_le_mul_of_nonneg_left (hx v hv hvx) hc.le
    _ = κ * ‖fanVelocity F Θ v‖ * (c * ‖b x‖) := by ring
    _ = κ * ‖fanVelocity F Θ v‖ := by rw [h2, mul_one]

/-- **Turning a presented framing.**  Let a framed diagram present the mean of `F` and `G`, in the
chart `χ` and with the fans `Θ₂` and `Θ₁`.  Let `b` be a homotopy of fields, in the coordinates of
`F`, from the first vector field to one which stays away from the opposites of the fans, and let it
be constant near the surface and in the ball of the chart.  Then the diagram presents, in the same
chart and with the same fans, the mean of two framings `F'` and `G'`, homotopic to `F` and `G`
and equal to them on the surface, and the first vector of `F'` has everywhere the direction of the
last field. -/
theorem exists_turned_of_path [CompactSpace M] {X : Type*} {lower upper : Fin g → ℝ × List X}
    {n t : X → ℤ} (hc : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t)
    (hs : IsSingularBall F H₁ H₂ α β χ) (hF : IsPresentedIn o F H₁ H₂ α β χ)
    (hG : IsPartner o F G χ) (hΘ₂ : IsFan F H₂ H₁ β 1 (fun q => χ (!₂[0, 1 / 2, 0] + q)) Θ₂)
    (hΘ₁ : IsFan F H₁ H₂ α (-1) (fun q => χ (!₂[0, -(1 / 2), 0] + q)) Θ₁)
    {b : unitInterval × M → VecThree} (hb : Continuous b) (hb0 : ∀ z, b z ≠ 0)
    (hb1 : ∀ p, b (0, p) = EuclideanSpace.single 0 1)
    (hbS : ∀ p ∈ H₁ ∩ H₂, ∀ᶠ x in 𝓝 p, ∀ t, b (t, x) = EuclideanSpace.single 0 1)
    (hbχ : ∀ v, ‖v‖ ≤ 1 → ∀ t, b (t, χ v) = EuclideanSpace.single 0 1)
    (h₂ : ∀ p ∉ H₁, (∀ᶠ x in 𝓝 p, ∀ t, b (t, x) = EuclideanSpace.single 0 1) ∨
      StaysOff F 1 Θ₂ (fun x => b (1, x)) p)
    (h₁ : ∀ p ∉ H₂, (∀ᶠ x in 𝓝 p, ∀ t, b (t, x) = EuclideanSpace.single 0 1) ∨
      StaysOff F (-1) Θ₁ (fun x => b (1, x)) p) :
    ∃ F' G' : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p,
      FramingHomotopic o F F' ∧ FramingHomotopic o G G' ∧
      (∀ p ∈ H₁ ∩ H₂, F' p = F p ∧ G' p = G p) ∧
      (∀ p, ∃ c : ℝ, 0 < c ∧ F' p (EuclideanSpace.single 0 1) = c • F p (b (1, p))) ∧
      IsFramedHeegaardCode o F' H₁ H₂ α β lower upper n t ∧ IsSingularBall F' H₁ H₂ α β χ ∧
      IsPresentedIn o F' H₁ H₂ α β χ ∧ IsPartner o F' G' χ ∧
      IsFan F' H₂ H₁ β 1 (fun q => χ (!₂[0, 1 / 2, 0] + q)) Θ₂ ∧
      IsFan F' H₁ H₂ α (-1) (fun q => χ (!₂[0, -(1 / 2), 0] + q)) Θ₁ := by
  obtain ⟨Q, hQ, hQ1, hQ0, hQb, hQc⟩ := exists_quaternion_path hb hb0
  have hconst : ∀ {x}, (∀ t, b (t, x) = EuclideanSpace.single 0 1) → ∀ t, Q (t, x) = 1 :=
    fun h => hQc _ fun t => (h t).trans (h 0).symm
  have hdet : ∀ z, 0 < (rotor (Q z)).det := fun z => by
    rw [det_rotor, hQ1, one_pow]
    exact one_pos
  have happ : ∀ (K : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p) p v,
      frameMul K (fun x => rotor (Q (1, x))) p v = K p (rotor (Q (1, p)) v) := fun K p v =>
    frameMul_apply K _ (bijective_of_det_pos (hdet (1, p))) v
  have hself : ∀ (K : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p) {p}, Q (1, p) = 1 →
      frameMul K (fun x => rotor (Q (1, x))) p = K p := fun K {p} hp =>
    frameMul_eq_self (by rw [hp, rotor_one])
  have hhom : ∀ {K : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}, IsFraming o K →
      FramingHomotopic o K (frameMul K fun x => rotor (Q (1, x))) := fun {K} hK => by
    have h := framingHomotopic_frameMul hK (continuous_rotor.comp hQ) hdet
    simp only [Function.comp_apply, hQ0, frameMul_rotor_one] at h
    exact h
  have hS : ∀ p ∈ H₁ ∩ H₂, Q (1, p) = 1 := fun p hp => hconst (hbS p hp).self_of_nhds 1
  have hb' : ∀ p, ∃ c : ℝ, 0 < c ∧ rotor (Q (1, p)) (EuclideanSpace.single 0 1) = c • b (1, p) :=
    fun p => hb1 p ▸ hQb 1 p
  have hsurf : ∀ p ∈ H₁ ∩ H₂, frameMul F (fun x => rotor (Q (1, x))) p = F p := fun p hp =>
    hself F (hS p hp)
  have hfan₂ := isFan_of_staysOff hΘ₂ one_ne_zero (fun j => (hc.2.1.upper_subset j ⟨1, rfl⟩).1)
    (hQ.comp (Continuous.prodMk_right 1)) (fun p => hQ1 (1, p)) (happ F) hb' fun p hp => by
      by_cases hp1 : p ∈ H₁
      · exact .inl ((hbS p ⟨hp1, hp⟩).mono fun x hx => hconst hx 1)
      · exact (h₂ p hp1).imp (fun h => h.mono fun x hx => hconst hx 1) fun h => ⟨hp1, h⟩
  have hfan₁ := isFan_of_staysOff hΘ₁ (by norm_num) (fun j => (hc.2.1.lower_subset j ⟨1, rfl⟩).2)
    (hQ.comp (Continuous.prodMk_right 1)) (fun p => hQ1 (1, p)) (happ F) hb' fun p hp => by
      by_cases hp2 : p ∈ H₂
      · exact .inl ((hbS p ⟨hp, hp2⟩).mono fun x hx => hconst hx 1)
      · exact (h₁ p hp2).imp (fun h => h.mono fun x hx => hconst hx 1) fun h => ⟨hp2, h⟩
  obtain ⟨hχ1, hχ2, hχ3, hχ4, hχ5, hχ6, -, -⟩ := hF
  refine ⟨_, _, hhom hc.1, hhom hG.1, fun p hp => ⟨hsurf p hp, hself G (hS p hp)⟩, fun p => ?_,
    isFramedHeegaardCode_congr hc (hhom hc.1).isFraming_right hsurf, isSingularBall_congr hs hsurf,
    ⟨hχ1, hχ2, hχ3, hχ4, hχ5, fun v hv => ?_, ⟨Θ₂, hfan₂⟩, Θ₁, hfan₁⟩,
    ⟨(hhom hG.1).isFraming_right, fun p hp => ?_, fun v hv => ?_⟩, hfan₂, hfan₁⟩
  · obtain ⟨c, hc', h⟩ := hb' p
    exact ⟨c, hc', by rw [happ, h, map_smul]⟩
  · rw [hself F (hconst (hbχ v hv) 1)]
    exact hχ6 v hv
  · refine LinearEquiv.ext fun v => ?_
    rw [happ, happ, hG.2.1 p hp]
  · rw [hself G (hconst (hbχ v hv) 1)]
    exact hG.2.2 v hv

end FurtherProofs.KuperbergFramed

/-
Turns about the normal on both sides of a Heegaard surface.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PhaseChart
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PhaseFan
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PresentedZeros

/-!
# Turns about the normal on both sides of the surface

A framed diagram presents a framing. On the Heegaard surface the framing is turned about the normal,
by an angle which is given by a map to the circle. The turn extends to each side of the surface so
that the fan of this side stays a fan. The two extensions differ on the surface by the map to the
circle, so together they turn the framing only if a turn about the first vector is added.

## Main results

* `exists_angle_near_zeros`: near the zeros of the combing the map to the circle has an angle.
* `exists_phase_extension`: the extensions, for a map which is `1` near the zeros.
-/

open Set Filter Kuperberg Manifold Manifold3.KKT TranslationFilling
open IsPresentedFraming (IsFan IsPresentedIn)
open scoped Manifold ContDiff Topology Quaternion Real ComplexConjugate

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h : M → ℝ} {H₁ H₂ : Set M}
  {g : ℕ} {α β : Fin g → Circle → M} {χ : EuclideanSpace ℝ (Fin 3) → M} {θl θu : Fin g → ℝ}
  {ϑl ψl ϑu ψu : Fin g → ℝ → ℝ}

/-- **A map from the surface of a presented diagram to the circle has an angle** near the base
points and near the unit ball of the chart. -/
theorem exists_angle_near_zeros (hC : IsCombed o F H₁ H₂ α β h θl ϑl ψl θu ϑu ψu)
    (hP : IsPresentedIn o F H₁ H₂ α β χ) {b : M → Circle} (hb : ContinuousOn b {p | h p = 0}) :
    ∃ (A : C(M, ℝ)) (V : Set M), IsOpen V ∧ (∀ i, α i 1 ∈ V) ∧ (∀ j, β j 1 ∈ V) ∧
      (∀ p, h p = 0 → p ∈ χ '' Metric.closedBall 0 1 → p ∈ V) ∧
        ∀ p, h p = 0 → p ∈ V → Circle.exp (2 * π * A p) = b p := by
  classical
  have hχ : IsSurfaceChart o h χ := isSurfaceChart_of_isPresentedIn hC.eq_lower hC.eq_upper hP
  obtain ⟨a, ha⟩ := exists_angle_of_isSurfaceChart hχ hb
  have hD : IsClosed (χ '' unitDisc) := by
    have h1 : (unitDisc : Set (EuclideanSpace ℝ (Fin 3))) =
        Metric.closedBall 0 1 ∩ {v | v 2 = 0} := by
      ext v
      simp [unitDisc, and_comm]
    rw [h1]
    exact (((isCompact_closedBall _ _).inter_right (isClosed_eq (EuclideanSpace.proj
      (𝕜 := ℝ) (2 : Fin 3)).continuous continuous_const)).image hχ.1.continuous).isClosed
  let Q : Set M := range (fun i => α i 1) ∪ range fun j => β j 1
  have hQ : Q.Finite := (finite_range _).union (finite_range _)
  have haD : ∀ p ∈ χ '' unitDisc, Circle.exp (2 * π * a p) = b p := by
    rintro _ ⟨v, hv, rfl⟩
    exact ha v hv
  obtain ⟨A, V, hV, hKV, hA⟩ := exists_angle_near (K := χ '' unitDisc ∪ Q) (b := b)
    (a := fun p => if p ∈ χ '' unitDisc then a p else Complex.arg (b p) / (2 * π))
    (isClosed_eq hC.contMDiff.continuous continuous_const) (hD.union hQ.isClosed) hb
    ((a.continuous.continuousOn.congr fun p hp => if_pos hp).union_of_isClosed
      (hQ.continuousOn _) hD hQ.isClosed) fun p _ => by
      by_cases hp : p ∈ χ '' unitDisc
      · rw [if_pos hp, haD p hp]
      · rw [if_neg hp, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]
  refine ⟨A, V, hV, fun i => hKV (.inr (.inl ⟨i, rfl⟩)), fun j => hKV (.inr (.inr ⟨j, rfl⟩)), ?_,
    fun p hp hpV => hA p ⟨hp, hpV⟩⟩
  rintro _ hp ⟨v, hv, rfl⟩
  refine hKV (.inl ⟨v, ⟨?_, mem_closedBall_zero_iff.1 hv⟩, rfl⟩)
  rwa [← sign_eq_zero_iff, hχ.2.2.2, sign_eq_zero_iff] at hp

/-- **Turns about the normal on both sides of the surface.** A map from the surface to the circle
which is `1` near the zeros of the combing gives turns of the framing about the normal. They extend
to both sides so that the fans stay fans; on the surface the two extensions differ by the map. -/
theorem exists_phase_extension (hC : IsCombed o F H₁ H₂ α β h θl ϑl ψl θu ϑu ψu)
    (hZ : HasZeroPair o F h α β) (hP : IsPresentedIn o F H₁ H₂ α β χ) {b : M → Circle}
    (hb : ContinuousOn b {p | h p = 0}) {V : Set M} (hV : IsOpen V) (hVα : ∀ i, α i 1 ∈ V)
    (hVβ : ∀ j, β j 1 ∈ V) (hVχ : ∀ p, h p = 0 → p ∈ χ '' Metric.closedBall 0 1 → p ∈ V)
    (hb1 : ∀ p, h p = 0 → p ∈ V → b p = 1) :
    ∃ q₁ q₂ : M → ℍ[ℝ], Continuous q₁ ∧ Continuous q₂ ∧
      (∀ p, Quaternion.normSq (q₁ p) = 1 ∧ Quaternion.normSq (q₂ p) = 1) ∧
      (∀ p, h p = 0 → q₂ p = phaseUnit (b p) (unitNormal F h p) ∧
        q₂ p = q₁ p * ((b p : ℂ) : ℍ[ℝ])) ∧
      (∀ p ∈ χ '' Metric.closedBall 0 1, q₁ p = 1 ∧ q₂ p = 1) ∧
      (∃ Θ, IsFan (frameMul F fun p => rotor (q₂ p)) H₂ H₁ β 1
        (fun q => χ (!₂[0, 1 / 2, 0] + q)) Θ) ∧
      ∃ Θ, IsFan (frameMul F fun p => rotor (q₁ p)) H₁ H₂ α (-1)
        (fun q => χ (!₂[0, -(1 / 2), 0] + q)) Θ := by
  obtain ⟨hχ, -, -, -, -, -, ⟨Θ, hΘ⟩, Θ', hΘ'⟩ := id hP
  have hreg : ∀ p, h p = 0 → gradVec F h p ≠ 0 := fun p hp h0 => by
    obtain ⟨i, hi⟩ := hC.regular p hp
    exact hi (by rw [← gradVec_apply, h0]; rfl)
  have hball : IsClosed (χ '' Metric.closedBall 0 1) :=
    ((isCompact_closedBall _ _).image hχ.continuous).isClosed
  -- the points near which the framing may be turned
  let O : Set M := turnRegion F h 1 β Θ ∩ turnRegion F h (-1) α Θ' ∩ (χ '' Metric.closedBall 0 1)ᶜ
  have hO : IsOpen O := (isOpen_turnRegion.inter isOpen_turnRegion).inter hball.isOpen_compl
  have hOV : {p | h p = 0} ∩ Oᶜ ⊆ V := fun p ⟨hp, hpO⟩ => by
    by_contra hpV
    have h1 : p ∉ χ '' Metric.closedBall 0 1 := fun h1 => hpV (hVχ p hp h1)
    have h2 : ∀ j, p ≠ β j 1 := fun j hj => hpV (hj ▸ hVβ j)
    have h3 : ∀ i, p ≠ α i 1 := fun i hi => hpV (hi ▸ hVα i)
    have h4 : ¬IsCombingZero F h p := fun h4 => by
      rcases mem_of_isCombingZero hC hZ hP hp h4 with ⟨i, hi⟩ | ⟨j, hj⟩ | h5
      exacts [h3 i hi, h2 j hj, h1 h5]
    have e1 : {p | 0 ≤ (1 : ℝ) * h p} = H₂ := by simp [hC.eq_upper]
    have e2 : {p | (1 : ℝ) * h p ≤ 0} = H₁ := by simp [hC.eq_lower]
    have e3 : {p | 0 ≤ (-1 : ℝ) * h p} = H₁ := by simp [hC.eq_lower]
    have e4 : {p | (-1 : ℝ) * h p ≤ 0} = H₂ := by simp [hC.eq_upper]
    exact hpO ⟨⟨mem_turnRegion hC.isFraming hC.contMDiff (.inl rfl) hχ.continuous
      (by rwa [e1, e2]) hp (hreg p hp) h4 h2 h1, mem_turnRegion hC.isFraming hC.contMDiff (.inr rfl)
        hχ.continuous (by rwa [e3, e4, neg_div]) hp (hreg p hp) h4 h3 h1⟩, h1⟩
  obtain ⟨c, hc1, hcb, hc⟩ := exists_extension_eq_one (isClosed_eq hC.contMDiff.continuous
    continuous_const) hO.isClosed_compl hV hOV hb fun p hp => hb1 p hp.1 hp.2
  have hturn : ∀ p, (∀ᶠ x in 𝓝 p, c x = 1) ∨ p ∈ O := fun p => by
    by_cases hp : p ∈ O
    exacts [.inr hp, .inl (hc p hp)]
  obtain ⟨h1, h2, h3⟩ := isFan_phaseUnit hC.isFraming hC.contMDiff (.inl rfl) hΘ c.continuous hc1
    fun p => (hturn p).imp_right fun hp => hp.1.1
  obtain ⟨h4, h5, h6⟩ := isFan_phaseUnit hC.isFraming hC.contMDiff (.inr rfl) hΘ'
    (c := fun p => conj (c p)) (Complex.continuous_conj.comp c.continuous)
    (fun p => (RCLike.norm_conj _).trans_le (hc1 p)) fun p => (hturn p).imp
      (fun hp => hp.mono fun x hx => by rw [hx, map_one]) fun hp => hp.1.2
  refine ⟨_, _, h4, h1, fun p => ⟨h5 p, h2 p⟩, fun p hp => ⟨?_, ?_⟩, fun p hp => ?_, ⟨Θ, h3⟩, Θ',
    h6⟩
  · rw [hcb p hp, one_smul]
  · beta_reduce
    rw [hcb p hp, one_smul, neg_one_smul, phaseUnit_conj_neg (Circle.norm_coe _)]
  · have h7 : c p = 1 := (hc p fun hpO => hpO.2 hp).self_of_nhds
    beta_reduce
    rw [h7, map_one, phaseUnit_one, phaseUnit_one]
    exact ⟨rfl, rfl⟩

end FurtherProofs.KuperbergFramed

/-
The zeros of all spinors of a bundle on a closed surface of genus two.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Twisted.Parallel

/-!
# The zeros of all spinors

On a surface of genus two the zeros of all spinors of a flat unitary bundle of rank two are zeros of
one differential.  So no spinor vanishes at a point in general position.

## Main definitions and results

* `FurtherTheory.Faithful.VanishesAtZeros`
* `FurtherTheory.Faithful.exists_vanishesAtZeros`
-/

open Complex Set Filter Topology Module Matrix
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open scoped MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ}
  {s t : ℂ → Fin 2 → ℂ} {a z : ℂ}

/-- The determinant of two spinors without poles is a differential. -/
theorem IsTwistedForm.exists_differentials_wedge (hs : IsTwistedForm ι ρ s)
    (ht : IsTwistedForm ι ρ t) (hs0 : ∀ z ∈ upperHalfPlaneSet, 0 ≤ meromorphicOrderAt s z)
    (ht0 : ∀ z ∈ upperHalfPlaneSet, 0 ≤ meromorphicOrderAt t z) :
    ∃ ω : differentials ι, ∀ z ∈ upperHalfPlaneSet, ∀ᶠ w in 𝓝[≠] z, ω.1 w = wedge (s w) (t w) :=
  exists_differentials_eventuallyEq
    (fun z hz => meromorphicAt_wedge (hs.meromorphicOn z hz) (ht.meromorphicOn z hz))
    (fun γ _ hz => hs.wedge_moebius ht γ hz)
    fun z hz => le_meromorphicOrderAt_wedge (m := 0) (n := 0) (hs.meromorphicOn z hz)
      (ht.meromorphicOn z hz) (hs0 z hz) (ht0 z hz)

/-- The determinant with a spinor that has a zero vanishes there. -/
theorem differentials_eq_zero_of_wedge {ω : differentials ι} (ha : a ∈ upperHalfPlaneSet)
    (hs : MeromorphicAt s a) (ht : MeromorphicAt t a) (hs1 : 1 ≤ meromorphicOrderAt s a)
    (ht0 : 0 ≤ meromorphicOrderAt t a) (hω : ∀ᶠ w in 𝓝[≠] a, ω.1 w = wedge (s w) (t w)) :
    ω.1 a = 0 :=
  differentials_eq_zero_of_one_le ha (by
    rw [meromorphicOrderAt_congr hω]
    exact le_meromorphicOrderAt_wedge (m := 1) (n := 0) hs ht hs1 ht0)

/-- The form `ω` vanishes at the zeros of all spinors without poles, other than zero, of the flat
bundle of `ρ`. -/
def VanishesAtZeros (ι : Γ →* SL(2, ℝ)) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (ω : ℂ → ℂ) :
    Prop :=
  ∀ s, IsTwistedForm ι ρ s → (∀ z ∈ upperHalfPlaneSet, 0 ≤ meromorphicOrderAt s z) →
    ∀ a ∈ upperHalfPlaneSet, 1 ≤ meromorphicOrderAt s a → meromorphicOrderAt s a ≠ ⊤ → ω a = 0

/-- **The zeros of all spinors** of a bundle on a surface of genus two are zeros of one
differential. -/
theorem exists_vanishesAtZeros (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (h2 : finrank ℂ (differentials ι) = 2) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    ∃ ω : differentials ι, ω ≠ 0 ∧ VanishesAtZeros ι ρ ω.1 := by
  by_cases hA : ∀ s t, IsTwistedForm ι ρ s → IsTwistedForm ι ρ t →
      (∀ z ∈ upperHalfPlaneSet, 0 ≤ meromorphicOrderAt s z) →
      (∀ z ∈ upperHalfPlaneSet, 0 ≤ meromorphicOrderAt t z) →
        ∀ z ∈ upperHalfPlaneSet, ∀ᶠ w in 𝓝[≠] z, wedge (s w) (t w) = 0
  · by_cases hB : ∃ s, IsTwistedForm ι ρ s ∧
        (∀ z ∈ upperHalfPlaneSet, 0 ≤ meromorphicOrderAt s z) ∧ ∃ a ∈ upperHalfPlaneSet,
          1 ≤ meromorphicOrderAt s a ∧ meromorphicOrderAt s a ≠ ⊤
    · obtain ⟨s, hs, hs0, a, ha, hsa, htop⟩ := hB
      obtain ⟨ω, hω, hω0, hωa⟩ := exists_differential_eq_zero (ι := ι) (by omega) a
      refine ⟨⟨ω, hω⟩, fun h0 => hω0 (congrArg Subtype.val h0), fun t ht ht0 b hb htb htop' => ?_⟩
      obtain ⟨c, hc⟩ := hs.exists_eq_const_smul ht h hfree h2 hs0 ht0 ha htop (hA s t hs ht hs0 ht0)
      have hc0 : c ≠ 0 := by
        rintro rfl
        exact htop' (meromorphicOrderAt_eq_top_iff.2 ((hc b hb).mono fun w hw => by
          rw [hw, zero_smul]))
      have h3 : 1 ≤ meromorphicOrderAt s b := by
        have h4 : s =ᶠ[𝓝[≠] b] c⁻¹ • t := (hc b hb).mono fun w hw => by
          rw [Pi.smul_apply, hw, smul_smul, inv_mul_cancel₀ hc0, one_smul]
        rw [meromorphicOrderAt_congr h4]
        exact le_order_const_smul (ht.meromorphicOn b hb) htb _
      rw [hs.order_eq_orbitDivisor h hfree h2 hs0 ha hsa htop hb] at h3
      by_cases hn : ∃ γ, moebius (ι γ) a = b
      · obtain ⟨γ, rfl⟩ := hn
        exact differentials_moebius_eq_zero ⟨ω, hω⟩ γ ha hωa
      · rw [orbitDivisor_of_notMem hn] at h3
        exact absurd h3 (by decide)
    · obtain ⟨ω, hω, hω0, -⟩ := exists_differential_eq_zero (ι := ι) (by omega) 0
      exact ⟨⟨ω, hω⟩, fun h0 => hω0 (congrArg Subtype.val h0), fun t ht ht0 b hb htb htop' =>
        (hB ⟨t, ht, ht0, b, hb, htb, htop'⟩).elim⟩
  push Not at hA
  obtain ⟨s, t, hs, ht, hs0, ht0, z₀, hz₀, hne⟩ := hA
  obtain ⟨ω, hω⟩ := hs.exists_differentials_wedge ht hs0 ht0
  refine ⟨ω, ?_, fun u hu hu0 a ha hua htop => by_contra fun hωa => ?_⟩
  · rintro rfl
    obtain ⟨w, hw, hw'⟩ := (hne.and_eventually (hω z₀ hz₀)).exists
    exact hw hw'.symm
  obtain ⟨ω₁, hω₁⟩ := hu.exists_differentials_wedge hs hu0 hs0
  obtain ⟨ω₂, hω₂⟩ := hu.exists_differentials_wedge ht hu0 ht0
  have hu' := hu.meromorphicOn a ha
  have hs' := hs.meromorphicOn a ha
  have ht' := ht.meromorphicOn a ha
  have h3 := differentials_eq_zero_of_wedge ha hu' hs' hua (hs0 a ha) (hω₁ a ha)
  have h4 := differentials_eq_zero_of_wedge ha hu' ht' hua (ht0 a ha) (hω₂ a ha)
  obtain ⟨b, c, hbc, h5⟩ : ∃ b c : ℂ, (b ≠ 0 ∨ c ≠ 0) ∧ b • ω₁ + c • ω₂ = 0 := by
    by_cases h6 : ω₁ = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by rw [h6, smul_zero, zero_smul, add_zero]⟩
    · obtain ⟨b, c, h7⟩ := exists_eq_smul_add_smul h2 h6 h3 hωa ω₂
      have h8 : b * ω₁.1 a + c * ω.1 a = ω₂.1 a := by rw [h7]; rfl
      rw [h3, h4, mul_zero, zero_add, mul_eq_zero, or_iff_left hωa] at h8
      exact ⟨b, -1, Or.inr (by simp), by rw [h7, h8, zero_smul, add_zero]; module⟩
  set v := b • s + c • t with hv
  have hvt : IsTwistedForm ι ρ v := hs.smul_add_smul ht b c
  have hv0 : ∀ z ∈ upperHalfPlaneSet, 0 ≤ meromorphicOrderAt v z := fun z hz =>
    le_trans (le_min (le_order_const_smul (hs.meromorphicOn z hz) (hs0 z hz) b)
      (le_order_const_smul (ht.meromorphicOn z hz) (ht0 z hz) c)) (meromorphicOrderAt_add
        ((hs.meromorphicOn z hz).const_smul b) ((ht.meromorphicOn z hz).const_smul c))
  obtain ⟨d, hd⟩ := hu.exists_eq_const_smul hvt h hfree h2 hu0 hv0 ha htop fun z hz => by
    filter_upwards [hω₁ z hz, hω₂ z hz] with w h6 h7
    have h8 : b * ω₁.1 w + c * ω₂.1 w = 0 := congrFun (congrArg Subtype.val h5) w
    rw [h6, h7] at h8
    rw [← h8]
    simp only [hv, wedge, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hva : 1 ≤ meromorphicOrderAt v a := by
    rw [meromorphicOrderAt_congr (f₂ := d • u) (hd a ha)]
    exact le_order_const_smul hu' hua d
  have hva' := hvt.meromorphicOn a ha
  have h6 : (b • ω).1 a = 0 := differentials_eq_zero_of_wedge ha hva' ht' hva (ht0 a ha)
    ((hω a ha).mono fun w hw => by
      change b * ω.1 w = _
      rw [hw]
      simp only [hv, wedge, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring)
  have h7 : (-c • ω).1 a = 0 := differentials_eq_zero_of_wedge ha hva' hs' hva (hs0 a ha)
    ((hω a ha).mono fun w hw => by
      change -c * ω.1 w = _
      rw [hw]
      simp only [hv, wedge, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring)
  rcases hbc with hb | hc
  · exact mul_ne_zero hb hωa h6
  · exact mul_ne_zero (neg_ne_zero.2 hc) hωa h7

end FurtherTheory.Faithful

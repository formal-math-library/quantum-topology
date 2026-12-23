/-
The framing which a diagram presents is determined by its values on the Heegaard surface.
-/
import Canon.Lemmas.Kuperberg.MeanMembers
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.FramingDegree
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.OtherChart
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.SameElement
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.StageStart
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.SurfaceLift

/-!
# The extension of a combing of a diagram

A Heegaard diagram is framed on its surface, and the framing extends over the two handlebodies in a
prescribed way. The extension is unique up to homotopy: two framings which a diagram presents, and
which are the same on the surface, are homotopic.

In one chart around the singular point they differ by rotations which are one on the surface. These
come from unit quaternions, so the framings are homotopic if they have the same number, and this is
so for framings which are presented by one diagram. In two charts one of the framings is first led
to a framing which the diagram presents in the other chart.

## Main results

* `FurtherProofs.KuperbergFramed.IsLooselyPresented.framingHomotopic_of_eqOn`: framings which are
  loosely presented.
* `FurtherProofs.KuperbergFramed.framingHomotopic_of_isPresentedIn`: presented framings.
* `Kuperberg.IsPresentedFraming.framingHomotopic_of_eqOn`: presented means of two framings.
-/

open Set Kuperberg Manifold Manifold3.KKT IsPresentedFraming
open scoped ContDiff Quaternion

namespace FurtherProofs.KuperbergFramed

/-- **Rotations that are one on a Heegaard surface** come from unit quaternions. -/
theorem exists_lift_of_isHeegaardDiagram {M : Type} [TopologicalSpace M] [T2Space M] {g : ℕ}
    {H₁ H₂ : Set M} {α β : Fin g → Circle → M} {R : M → EndThree}
    (hD : Manifold3.IsHeegaardDiagram g H₁ H₂ α β)
    (hR : Continuous R) (hR1 : ∀ p, ∃ q : ℍ[ℝ], Quaternion.normSq q = 1 ∧ R p = rotor q)
    (hRS : ∀ p ∈ H₁ ∩ H₂, R p = 1) :
    ∃ q : M → ℍ[ℝ], Continuous q ∧ ∀ p, Quaternion.normSq (q p) = 1 ∧ R p = rotor (q p) := by
  classical
  obtain ⟨Φ₁, hΦ₁⟩ := hD.isHeegaardSplitting.exists_homeomorph_fst
  obtain ⟨Φ₂, hΦ₂⟩ := hD.isHeegaardSplitting.exists_homeomorph_snd
  obtain ⟨E₁, d₁, hcut₁⟩ := exists_isBallCut_of_bounds Φ₁ hΦ₁ hD.lower_disjoint hD.lower_bounds
    hD.lower_connected
  obtain ⟨E₂, d₂, hcut₂⟩ := exists_isBallCut_of_bounds Φ₂ hΦ₂ hD.upper_disjoint hD.upper_bounds
    (by rw [inter_comm]; exact hD.upper_connected)
  obtain ⟨q₁, hq₁, h₁, hS₁⟩ := exists_lift_of_isBallCut hcut₁ hR.continuousOn (fun p _ => hR1 p) hRS
  obtain ⟨q₂, hq₂, h₂, hS₂⟩ := exists_lift_of_isBallCut hcut₂ hR.continuousOn (fun p _ => hR1 p)
    fun p hp => hRS p hp.symm
  let q : M → ℍ[ℝ] := fun p => if p ∈ H₁ then q₁ p else q₂ p
  have hqH₁ {p} (hp : p ∈ H₁) : q p = q₁ p := if_pos hp
  have hqH₂ {p} (hp : p ∈ H₂) : q p = q₂ p := by
    by_cases hp₁ : p ∈ H₁
    · rw [hqH₁ hp₁, hS₁ p ⟨hp₁, hp⟩, hS₂ p ⟨hp, hp₁⟩]
    · exact if_neg hp₁
  have hcover : H₁ ∪ H₂ = univ := hD.isHeegaardSplitting.union_eq_univ
  refine ⟨q, ?_, fun p => ?_⟩
  · rw [← continuousOn_univ, ← hcover]
    exact (hq₁.congr fun p hp => hqH₁ hp).union_of_isClosed (hq₂.congr fun p hp => hqH₂ hp)
      hD.isHeegaardSplitting.isCompact_fst.isClosed hD.isHeegaardSplitting.isCompact_snd.isClosed
  · rcases hcover.ge (mem_univ p) with hp | hp
    · rw [hqH₁ hp]
      exact h₁ p hp
    · rw [hqH₂ hp]
      exact h₂ p hp

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ} {g : ℕ} {H₁ H₂ : Set M} {α β : Fin g → Circle → M}
  {χ χ' : VecThree → M} {F F' G G' : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- **Framings which one diagram presents and which are the same on the surface** are homotopic. -/
theorem IsLooselyPresented.framingHomotopic_of_eqOn (hF : IsLooselyPresented o F h α β χ)
    (hF' : IsLooselyPresented o F' h α β χ)
    (hD : Manifold3.IsHeegaardDiagram g {p | h p ≤ 0} {p | 0 ≤ h p} α β)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0)
    (hFF' : ∀ p, h p = 0 → F' p = F p) : FramingHomotopic o F F' := by
  obtain ⟨G, hG, hGF⟩ := exists_isPinnedHomotopic_of_eqOn hF hF' hh
    (fun i => (hD.lower_isEmbedding i).continuous) (fun j => (hD.upper_isEmbedding j).continuous)
    hFF'
  have hF₀ := hG.framingHomotopic.isFraming_left
  have hFf : IsFraming o F := by
    obtain ⟨-, -, hFf, -⟩ := hF.exists_isFraming_isSidePinned
    exact hFf
  have hGf := hG.framingHomotopic.isFraming_right
  -- the framings have one number
  obtain ⟨p, hp⟩ := exists_hasFramingNumber hFf
  obtain ⟨p', hp'⟩ := exists_hasFramingNumber hGf
  obtain rfl : p = p' := hF.framingNumber_eq (hG.isLooselyPresented hF') hh hreg hGF hp hp'
  -- and differ by unit quaternions
  obtain ⟨R, hR, hR1, -, hRS, hseg⟩ := exists_rotation_segment
    (continuous_frameRatio_of_isFraming hFf hGf) fun x => det_frameRatio_pos (hFf.2 x) (hGf.2 x)
  have hGR := framingHomotopic_frameMul_segment hFf (continuous_frameRatio_of_isFraming hFf hGf) hR
    hseg
  rw [frameMul_frameRatio] at hGR
  obtain ⟨q, hq, hq1⟩ := exists_lift_of_isHeegaardDiagram hD hR hR1 fun x hx => hRS x <| by
    ext1 v
    rw [frameRatio_apply, hGF x (.inl (le_antisymm hx.1 hx.2)), LinearEquiv.symm_apply_apply]
    rfl
  obtain rfl : R = fun x => rotor (q x) := funext fun x => (hq1 x).2
  obtain ⟨n, hn, hn0⟩ := hp.exists_int hq (fun x => (hq1 x).1) (hp'.congr hGR)
  refine (hn0 ?_).trans (hGR.symm.trans hG.framingHomotopic.symm)
  have : (n : ℝ) = 0 := by linarith
  exact_mod_cast this

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- A chart of a zero of the combing depends on the values of the framing on the surface. -/
theorem isZeroChart_congr {w : ℤ} (hχ : IsZeroChart o F h χ w) (hFF' : ∀ p, h p = 0 → F' p = F p) :
    IsZeroChart o F' h χ w := by
  obtain ⟨h1, h2, a, h3, h4, h5⟩ := hχ
  refine ⟨h1, fun v hv hz => h2 v hv ?_, a, h3, h4, fun s => ?_⟩
  · simpa only [IsCombingZero, frameGradient,
      hFF' _ ((apply_eq_zero_iff_of_isSurfaceChart h1 v).2 hv.1)] using hz
  · rw [hFF' _ ((apply_eq_zero_iff_of_isSurfaceChart h1 _).2 (by simp))]
    exact h5 s

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- So does the pair of zeros in the disc of the singular point. -/
theorem isOppositePair_congr (hS : IsSurfaceChart o h χ) (hχ : IsOppositePair o F h χ)
    (hFF' : ∀ p, h p = 0 → F' p = F p) : IsOppositePair o F' h χ := by
  obtain ⟨χu, χl, hu, hl, h1, h2, h3⟩ := hχ
  have h0 {χ : VecThree → M} {w : ℤ} (hχ : IsZeroChart o F h χ w) : F' (χ 0) = F (χ 0) :=
    hFF' _ ((apply_eq_zero_iff_of_isSurfaceChart hχ.1 0).2 rfl)
  refine ⟨χu, χl, isZeroChart_congr hu hFF', isZeroChart_congr hl hFF', ?_, ?_, ?_⟩
  · rwa [frameGradient, h0 hu]
  · rwa [frameGradient, h0 hl]
  · rw [← h3]
    ext p
    refine and_congr_right ?_
    rintro ⟨v, hv, rfl⟩
    simp only [mem_ofPred_eq, IsCombingZero, frameGradient,
      hFF' _ ((apply_eq_zero_iff_of_isSurfaceChart hS v).2 hv.1)]

/-- **The framing which a diagram presents is determined by its values on the Heegaard surface.**
Two framings which a Heegaard diagram presents, in any charts around the singular point, are
homotopic if they are the same on the surface. -/
theorem framingHomotopic_of_isPresentedIn {X : Type*} {lower upper : Fin g → ℝ × List X}
    {n t : X → ℤ} (hc : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t)
    (hF : IsPresentedIn o F H₁ H₂ α β χ) (hF'₀ : IsFraming o F')
    (hF' : IsPresentedIn o F' H₁ H₂ α β χ') (hFF' : ∀ p ∈ H₁ ∩ H₂, F' p = F p) :
    FramingHomotopic o F F' := by
  obtain ⟨hF₀, hD, h, hh, rfl, rfl, hreg, ϑl, ψl, ϑu, ψu, ψl₀, ψu₀, hl, hu, -, κ, hκ, -, hmem⟩ := hc
  replace hFF' (p) (hp : h p = 0) : F' p = F p := hFF' p ⟨hp.le, hp.ge⟩
  have hcF := isCombed_of_circles hF₀ hD hh rfl rfl hreg hl hu
  have h1 := isLooselyPresented_of_isPresentedIn hcF hκ.2.2.2 hmem hF
  have h2 := isLooselyPresented_of_isPresentedIn (hcF.congr_surface hF'₀ hFF')
    (isOppositePair_congr hκ.1 hκ.2.2.2 hFF') (fun p hp hz => hmem p hp (by
      simpa only [IsCombingZero, frameGradient, hFF' p hp] using hz)) hF'
  replace hreg (p) (hp : h p = 0) : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0 := fun h0 => by
    obtain ⟨i, hi⟩ := hreg p hp
    exact hi (by rw [frameGradient, h0]; rfl)
  obtain ⟨N, hN, hNF', hNF⟩ := h1.exists_chart h2 (fun i => (hD.lower_isEmbedding i).continuous)
    (fun j => (hD.upper_isEmbedding j).continuous) hh hreg hFF'
  exact (h1.framingHomotopic_of_eqOn hN hD hh hreg hNF).trans hNF'

omit [CompactSpace M] [ConnectedSpace M] in
/-- **A framed Heegaard diagram determines the framings which it presents**, up to homotopy. Let it
present two means of framings whose first members are the same on the Heegaard surface. Then the
first members are homotopic, and so are the second members. -/
theorem _root_.Kuperberg.IsPresentedFraming.framingHomotopic_of_eqOn
    (hF : IsPresentedFraming o F G H₁ H₂ α β) (hF' : IsPresentedFraming o F' G' H₁ H₂ α β)
    (hFF' : ∀ p ∈ H₁ ∩ H₂, F' p = F p) : FramingHomotopic o F F' ∧ FramingHomotopic o G G' := by
  have h1 : FramingHomotopic o F F' := by
    obtain ⟨-, -, ⟨_, _, _, _, _, hc⟩, χ, -, hp, -⟩ := hF
    obtain ⟨hF₀', -, -, χ', -, hp', -⟩ := hF'
    have hS := hc.2.1.isHeegaardSplitting
    have := hS.connectedSpace
    have : CompactSpace M := ⟨hS.union_eq_univ ▸ hS.isCompact_fst.union hS.isCompact_snd⟩
    exact framingHomotopic_of_isPresentedIn hc hp hF₀' hp' hFF'
  exact ⟨h1, (hF.framingHomotopic_iff hF').1 h1⟩

end FurtherProofs.KuperbergFramed

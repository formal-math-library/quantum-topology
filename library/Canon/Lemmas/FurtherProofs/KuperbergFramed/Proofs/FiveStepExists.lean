/-
Presented framings are homotopic to extensions in five steps.
-/
import Canon.Lemmas.Kuperberg.FiveSteps
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PresentedZeros
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.FiveSteps.Turned
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.SteppedFan

/-!
# Presented framings and extensions in five steps

A framed Heegaard diagram presents the mean of two framings. It is turned, while it stays as it is
on the surface and in the ball around the singularity of index `2`, until its first vector is the
extension of the combing of the diagram which Kuperberg constructs in five steps.

## Main results

* `FurtherProofs.KuperbergFramed.IsSteppedField.isSteppedFan`: the turned framing on one side of
  the surface.
* `FurtherProofs.KuperbergFramed.exists_isFiveStepExtension`: the extension for given fans.
* `Kuperberg.IsPresentedFraming.exists_isFiveStepExtension`: every presented framing is homotopic to
  an extension in five steps.
-/

open Set Metric Filter Kuperberg Manifold Manifold3.KKT
open IsPresentedFraming (IsFan IsSingularBall IsPresentedIn IsPartner)
open scoped Manifold ContDiff Topology

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ} {σ : ℝ} {g : ℕ}
  {γ : Fin g → Circle → M} {χ Θ : EuclideanSpace ℝ (Fin 3) → M} {N V : Set M}
  {b : unitInterval × M → VecThree}
  {F G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

omit [IsManifold (𝓡 3) ∞ M] in
/-- **The turned framing is made of fans** on one side of the surface. -/
theorem IsSteppedField.isSteppedFan (hb : IsSteppedField F h σ γ χ Θ N V b)
    (hΘ : IsFan G {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ (fun q => χ (!₂[0, σ / 2, 0] + q)) Θ)
    (hG : ∀ p, ∃ c : ℝ, 0 < c ∧ G p (EuclideanSpace.single 0 1) = c • F p (b (1, p))) :
    IsSteppedFan G {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ χ Θ N V where
  isFan := hΘ
  disc := by
    obtain ⟨d, hd, hdU⟩ := hb.disc
    refine ⟨d, fun j => ?_, hdU⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hd j
    refine ⟨h1, h2, h3, h4, fun z hz hzN => ?_⟩
    obtain ⟨c, hc, h6⟩ := hG (d j z)
    exact ⟨c, hc, by rw [h6, (h5 z hz hzN).2]⟩
  ball := fun v hv hvV => by
    obtain ⟨c, hc, h1⟩ := hb.ball v hv hvV
    obtain ⟨c', hc', h2⟩ := hG (Θ v)
    refine ⟨c' * c, mul_pos hc' hc, ?_⟩
    rw [h2, h1, smul_smul]
    congr 1
    ring

variable [T2Space M] [CompactSpace M] {H₁ H₂ : Set M} {α β : Fin g → Circle → M}
  {Θ₁ Θ₂ : VecThree → M}

/-- **Presented framings are homotopic to extensions in five steps**, and nothing changes on the
surface. The fans of the two handlebodies are given, and the neighbourhoods `N` and `V` in which
there are interpolations are as small as one likes. -/
theorem exists_isFiveStepExtension
    (hc : ∃ (c : ℕ) (lower upper : Fin g → ℝ × List (Fin c)) (n t : Fin c → ℤ),
      IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t)
    (hB : IsSingularBall F H₁ H₂ α β χ) (hP : IsPresentedIn o F H₁ H₂ α β χ)
    (hFG : IsPartner o F G χ) (hΘ₁ : IsFan F H₁ H₂ α (-1) (fun q => χ (!₂[0, -1 / 2, 0] + q)) Θ₁)
    (hΘ₂ : IsFan F H₂ H₁ β 1 (fun q => χ (!₂[0, 1 / 2, 0] + q)) Θ₂) (hN : IsOpen N)
    (hSN : H₁ ∩ H₂ ⊆ N) (hχN : χ '' closedBall 0 1 ⊆ N) (hV : IsOpen V) (hNV : N ⊆ V)
    (hdV : ∀ p ∉ V, p ∈ Θ₁ '' {v | 0 < -1 * v 2} ∨ p ∈ Θ₂ '' {v | 0 < 1 * v 2}) :
    ∃ F' G', IsFiveStepExtension o F' G' H₁ H₂ α β χ Θ₁ Θ₂ N V ∧
      (∀ p ∈ H₁ ∩ H₂, F' p = F p ∧ G' p = G p) ∧ FramingHomotopic o F F' ∧
      FramingHomotopic o G G' := by
  obtain ⟨c, lower, upper, n, t, hcode⟩ := hc
  obtain ⟨h, hh, rfl, rfl, hreg, -⟩ := id hB
  have e₁ : {p | 0 ≤ -1 * h p} = {p | h p ≤ 0} := by simp
  have e₂ : {p | -1 * h p ≤ 0} = {p | 0 ≤ h p} := by simp
  have e₃ : {p | 0 ≤ 1 * h p} = {p | 0 ≤ h p} := by simp
  have e₄ : {p | 1 * h p ≤ 0} = {p | h p ≤ 0} := by simp
  obtain ⟨b, hb₁, hb₂⟩ := exists_isSteppedField_both hcode.1 hh (fun p hp h0 => by
      obtain ⟨i, hi⟩ := hreg p hp
      exact hi (by rw [frameGradient, h0]; rfl)) (isSurfaceChart_of_isPresentedIn rfl rfl hP)
    hP.2.2.2.2.1 (by rwa [e₁, e₂]) (by rwa [e₃, e₄]) hN (fun p hp => hSN ⟨hp.le, hp.ge⟩) hχN hV hNV
    hdV
  obtain ⟨F', G', hF, hG, hS, hFb, hcode', hB', hP', hFG', h₂, h₁⟩ := exists_turned_of_path hcode hB
    hP hFG hΘ₂ (by rwa [← neg_div]) hb₁.continuous hb₁.ne_zero hb₁.zero
    (fun p hp => hb₁.rest p (.inl (le_antisymm hp.1 hp.2)))
    (fun v hv => (hb₁.rest _ (.inr ⟨v, mem_closedBall_zero_iff.2 hv, rfl⟩)).self_of_nhds)
    (fun p hp => or_iff_not_imp_left.2 fun h0 => hb₂.angle p (by simpa using hp)
      fun h1 => h0 (hb₂.rest p (.inr h1)))
    (fun p hp => or_iff_not_imp_left.2 fun h0 => hb₁.angle p (by simpa using hp)
      fun h1 => h0 (hb₁.rest p (.inr h1)))
  rw [← neg_div] at h₁
  have hs₁ := hb₁.isSteppedFan (by rwa [e₁, e₂]) hFb
  have hs₂ := hb₂.isSteppedFan (by rwa [e₃, e₄]) hFb
  rw [e₁, e₂] at hs₁
  rw [e₃, e₄] at hs₂
  obtain ⟨hχ, hχi, hχo, hχH, hχc, hχF, -⟩ := hP'
  exact ⟨F', G', ⟨hF.isFraming_right, hG.isFraming_right, ⟨c, lower, upper, n, t, hcode'⟩, hB', hχ,
    hχi, hχo, hχH, hχc, hs₁, hs₂, hχF, hFG'⟩, hS, hF, hG⟩

/-- **A framed diagram presents extensions in five steps** and framings homotopic to them: a
presented framing is homotopic to an extension in five steps of its values on the surface. The
interpolations take place as near to the surface, the ball around the singularity of index `2` and
the discs as one likes. -/
theorem _root_.Kuperberg.IsPresentedFraming.exists_isFiveStepExtension
    (h : IsPresentedFraming o F G H₁ H₂ α β) :
    ∃ χ Θ₁ Θ₂ : VecThree → M, ∀ N V : Set M, IsOpen N → IsOpen V → H₁ ∩ H₂ ⊆ N →
      χ '' closedBall 0 1 ⊆ N → N ⊆ V → (Θ₁ '' {v | v 2 < 0} ∪ Θ₂ '' {v | 0 < v 2})ᶜ ⊆ V →
      ∃ F' G', IsFiveStepExtension o F' G' H₁ H₂ α β χ Θ₁ Θ₂ N V ∧
        (∀ p ∈ H₁ ∩ H₂, F' p = F p ∧ G' p = G p) ∧ FramingHomotopic o F F' ∧
        FramingHomotopic o G G' := by
  obtain ⟨-, -, hc, χ, hB, hP, hFG⟩ := h
  obtain ⟨-, -, -, -, -, -, ⟨Θ₂, hΘ₂⟩, Θ₁, hΘ₁⟩ := id hP
  refine ⟨χ, Θ₁, Θ₂, fun N V hN hV hSN hχN hNV hdV => ?_⟩
  refine FurtherProofs.KuperbergFramed.exists_isFiveStepExtension hc hB hP hFG
    (by rwa [neg_div]) hΘ₂ hN hSN hχN hV hNV fun p hp => ?_
  simpa using not_not.1 fun h0 => hp (hdV h0)

end FurtherProofs.KuperbergFramed

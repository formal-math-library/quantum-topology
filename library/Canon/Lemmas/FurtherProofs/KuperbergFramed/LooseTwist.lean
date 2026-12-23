/-
Loosely presented framings turned about their first vector.
-/
import Canon.Lemmas.Kuperberg.FrameTwist
import Canon.Lemmas.Kuperberg.TwistInvariance
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LooseScalar

/-!
# Loosely presented framings, turned about their first vector

A Heegaard diagram which loosely presents a framing also presents the framing turned about its
first vector, by any continuous function on the manifold, and the scalar stays the same as long as
no twist at a base point passes an integer.

## Main results

* `HasLooseFan.twist`, `IsLooselyPresented.twist`: the turned framing.
* `IsCombed.twist`, `IsReadingElement.twist`: the diagram framed by the turned framing, and its
  scalar.
-/

open CategoryTheory MonoidalCategory Set Filter Kuperberg Topology
open scoped Manifold ContDiff Real

universe v u

namespace FurtherProofs.KuperbergFramed

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
  {h r : M → ℝ} {σ δ : ℝ} {g : ℕ} {γ α β : Fin g → Circle → M} {χ : EuclideanSpace ℝ (Fin 3) → M}

omit [IsManifold I ∞ M] in
/-- The first vector of the turned frame is that of the frame. -/
theorem twistFrame_single_zero (r : M → ℝ) (p : M) :
    twistFrame F r p (EuclideanSpace.single 0 1) = F p (EuclideanSpace.single 0 1) := by
  refine congrArg (F p) ((planeTurn_apply _ _).trans ?_)
  ext i
  fin_cases i <;> simp

omit [IsManifold I ∞ M] in
/-- The form of the first vector of a framing on one side of the surface, for the turned framing. -/
theorem IsSidePinned.twist (hF : IsSidePinned h σ γ χ δ F) (r : M → ℝ) :
    IsSidePinned h σ γ χ δ (twistFrame F r) := by
  have h0 : ∀ p, frameGradient (twistFrame F r) h p 0 = frameGradient F h p 0 := fun p =>
    (frameGradient_twistFrame F r h p).1
  have hv : ∀ (c : Circle → M) τ, frameVelocity (twistFrame F r) c τ 0 = frameVelocity F c τ 0 :=
    fun c τ => by
      rw [frameVelocity_twistFrame, planeTurn_symm_apply]
      rfl
  refine ⟨fun j => ?_, fun j τ hτ => ?_, fun v hv => ?_, fun v hv hv2 i hi => ?_,
    fun p hp hz hpos => ?_⟩
  · rw [isCombingZero_twistFrame_iff, h0]
    exact hF.zero j
  · rw [hv, hv]
    exact hF.leaves j τ hτ
  · rw [twistFrame_single_zero]
    exact hF.model v hv
  · exact (inner_planeTurn_symm _ _ _).trans (hF.vertical v hv hv2 i hi)
  · rw [isCombingZero_twistFrame_iff] at hz
    rw [h0] at hpos
    exact hF.mem p hp hz hpos

/-- Turning a framing about its first vector is a homotopy which keeps this vector. -/
theorem isSideHomotopic_twistFrame (hF : Manifold.IsFraming o F) (hδ : 0 < δ)
    (hp : IsSidePinned h σ γ χ δ F) (hr : Continuous r) :
    IsSideHomotopic o h σ γ χ (twistFrame F r) F := by
  have e : ∀ p, (1 - ((1 : unitInterval) : ℝ)) * r p = 0 := fun p => by simp
  refine ⟨δ, hδ, fun s => twistFrame F fun p => (1 - (s : ℝ)) * r p, ?_, ?_, ?_, fun s =>
    ⟨isFraming_twistFrame hF (continuous_const.mul hr), hp.twist _⟩⟩
  · exact hF.1.comp ((continuous_snd.comp continuous_fst).prodMk (continuous_planeTurn
      ((continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).mul
        (hr.comp (continuous_snd.comp continuous_fst))) continuous_snd))
  · simp
  · simp only [e]
    exact funext fun p => LinearEquiv.ext fun v => congrArg (F p) (by rw [planeTurn_zero]; rfl)

/-- A fan up to homotopy, for the turned framing. -/
theorem HasLooseFan.twist (hF : HasLooseFan o h σ γ χ F) (hr : Continuous r) :
    HasLooseFan o h σ γ χ (twistFrame F r) := by
  obtain ⟨G, Θ, hFG, hΘ⟩ := hF
  refine ⟨G, Θ, .trans ?_ hFG, hΘ⟩
  obtain ⟨δ, hδ, K, -, rfl, -, hK⟩ := hFG
  exact isSideHomotopic_twistFrame (hK 0).1 hδ (hK 0).2 hr

/-- **A loosely presented framing, turned about its first vector.** -/
theorem IsLooselyPresented.twist (hF : IsLooselyPresented o F h α β χ) (hr : Continuous r) :
    IsLooselyPresented o (twistFrame F r) h α β χ :=
  ⟨hF.chart, hF.off, hF.lower.twist hr, hF.upper.twist hr⟩

/-- An upper circle, for the turned framing. -/
theorem isUpperCircle_twistFrame {c : Circle → M} {θ ψ₀ : ℝ} {ϑ ψ : ℝ → ℝ}
    (hc : IsUpperCircle o F h c θ ϑ ψ ψ₀) (hr : Continuous r) (h0 : ∀ z : ℤ, ψ₀ - r (c 1) ≠ z) :
    IsUpperCircle o (twistFrame F r) h c θ ϑ (fun τ => ψ τ - r (c (Circle.exp τ)))
      (ψ₀ - r (c 1)) := by
  obtain ⟨h1, h2, χ, hχ, hχ0⟩ := hc
  exact ⟨h1.twist hr h0, h2, χ, hχ.twist r, hχ0⟩

/-- A lower circle, for the turned framing. -/
theorem isLowerCircle_twistFrame {c : Circle → M} {θ ψ₀ : ℝ} {ϑ ψ : ℝ → ℝ}
    (hc : IsLowerCircle o F h c θ ϑ ψ ψ₀) (hr : Continuous r) (h0 : ∀ z : ℤ, ψ₀ - r (c 1) ≠ z) :
    IsLowerCircle o (twistFrame F r) h c θ ϑ (fun τ => ψ τ - r (c (Circle.exp τ)))
      (ψ₀ - r (c 1)) := by
  obtain ⟨h1, h2, χ, hχ, hχ0⟩ := hc
  exact ⟨h1.twist hr h0, h2, χ, hχ.twist r, hχ0⟩

/-- **A diagram framed by the turned framing**, when other twists at the base points are given. -/
theorem IsCombed.twist [T2Space M] {H₁ H₂ : Set M} {θl θu : Fin g → ℝ}
    {ϑl ψl ϑu ψu ψl' ψu' : Fin g → ℝ → ℝ} (hc : IsCombed o F H₁ H₂ α β h θl ϑl ψl θu ϑu ψu)
    (hr : Continuous r)
    (hl : ∀ i, ∃ ψ₀ ∈ Ioo (-1 : ℝ) 0,
      IsLowerCircle o (twistFrame F r) h (α i) (θl i) (ϑl i) (ψl' i) ψ₀)
    (hu : ∀ j, ∃ ψ₀ ∈ Ioo (-1 : ℝ) 0,
      IsUpperCircle o (twistFrame F r) h (β j) (θu j) (ϑu j) (ψu' j) ψ₀) :
    IsCombed o (twistFrame F r) H₁ H₂ α β h θl ϑl ψl' θu ϑu ψu' where
  isFraming := isFraming_twistFrame hc.isFraming hr
  isHeegaardDiagram := hc.isHeegaardDiagram
  contMDiff := hc.contMDiff
  eq_lower := hc.eq_lower
  eq_upper := hc.eq_upper
  regular p hp := by
    by_contra! h0
    have hs := sum_frameGradient_twistFrame_sq F r h p
    simp only [h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
      at hs
    obtain ⟨i, hi⟩ := hc.regular p hp
    exact hi (pow_eq_zero_iff two_ne_zero |>.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 hs.symm i (Finset.mem_univ i)))
  lower := hl
  upper := hu

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H L : C} [HopfObj H] {P : TypedIntegrals H L}

/-- **The scalar for the turned framing.** -/
theorem IsReadingElement.twist {S : Type*} {a b : Fin g → Circle → S} {θl θu : Fin g → ℝ}
    {ϑl ψl ϑu ψu : Fin g → ℝ → ℝ} {z : End (𝟙_ C)} (hz : IsReadingElement P a b θl ϑl ψl θu ϑu ψu z)
    (r : S → ℝ) :
    IsReadingElement P a b θl ϑl (fun i τ => ψl i τ - r (a i (Circle.exp τ))) θu ϑu
      (fun j τ => ψu j τ - r (b j (Circle.exp τ))) z := by
  obtain ⟨c, lower, upper, n, t, ⟨i, j, s, u, hx, h1⟩, hval⟩ := hz
  refine ⟨c, lower, upper, n, t, ⟨i, j, s, u, fun x => ?_, h1⟩, hval⟩
  obtain ⟨h2, h3, h4, h5, h6, h7⟩ := hx x
  refine ⟨h2, h3, h4, h5, h6, ?_⟩
  simp only [h7, h4]
  ring

end FurtherProofs.KuperbergFramed

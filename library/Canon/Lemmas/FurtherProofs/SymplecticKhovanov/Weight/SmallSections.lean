/-
The discs over the bigon with one pole whose residues tend to zero.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.SectionLimits
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.SectionValues
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.SmallResidue

/-!
# Discs over the bigon whose residues tend to zero

Discs over the bigon with one pole on a segment, whose residues tend to zero, converge off a point
of the segment to a disc over the bigon without poles.

## Main results

* `SymplecticKhovanov.HasPoleCoordinates.exists_isPoleLimit_sections`: the limit.
-/

open Set Metric Filter HeegaardFloer FloerAnalysis SeidelSmith
open FloerAnalysis.Orientation (IsTamedPath)
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {F F' F₁ : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup F'] [NormedSpace ℂ F']
  [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair)} {Φ : X × PlanePair → F}
  {ℓ : F →L[ℂ] ℂ} {U : Set (X × PlanePair)} {f : X × PlanePair → ℂ} {Ψ : X × PlanePair → F'}
  {L : F →L[ℂ] F₁} {ϱ : X × PlanePair → F₁} {Tα Tβ : Set (X × PlanePair)} {W W' : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']
  {e : X × PlanePair → W}

/-- **Compactness over the bigon as the residue tends to zero.** -/
theorem HasPoleCoordinates.exists_isPoleLimit_sections [FiniteDimensional ℂ F] [CompleteSpace F₁]
    [FiniteDimensional ℝ W] [FiniteDimensional ℝ W']
    (h : HasPoleCoordinates (d := d + (1 + 1)) Φ ℓ U f Ψ) (hϱ : IsPoleRow Φ U f L ϱ)
    (hT : IsStraightPair (d := d + (1 + 1)) Tα Tβ)
    (T : IsStripTarget (E := Fin (d + (1 + 1)) → ℂ) Tβ Tα e) (hA : IsTamedPath Tα Tβ A)
    (htame : ∀ K, IsCompact K → K ⊆ {x | x ∈ U → f x ≠ 0} →
      ∃ (e' : X × PlanePair → W') (θ : W' → W' →L[ℝ] ℝ) (g₀ g₁ : W' → ℝ),
        IsExactTaming Tβ Tα A e' θ g₀ g₁ K)
    (R : ℝ) {ρ : ℝ} (hρ : 0 < ρ) {s₀ s₁ τ : ℝ} (hs₀ : 0 < s₀) (hs₁ : s₁ < 1)
    {deg : X × PlanePair → ℤ}
    (hdeg : ∀ y y' v, IsDiscBetween Tα Tβ A y y' v → (∀ z, v z ∈ U → f (v z) ≠ 0) →
      (∃ z z', v z ≠ v z') → deg y' < deg y) {x y : X × PlanePair}
    {s : ℕ → ℝ} {r : ℕ → ℂ} {u : ℕ → C(closedBall (0 : ℂ) 1, X × PlanePair)}
    (hs : ∀ n, s n ∈ Icc s₀ s₁)
    (hr : Tendsto r atTop (𝓝 0)) (hu : ∀ n, IsDiscBetween Tα Tβ A x y (u n))
    (hu0 : ∀ n, IsOverBigon 0 (u n)) (hp : ∀ n, IsPoleDisc A Φ U f R ρ ⟨s n, τ⟩ (r n) (u n))
    (θ : ℕ → ℝ) :
    ∃ (φ : ℕ → ℕ) (p q : X × PlanePair) (v : C(closedBall (0 : ℂ) 1, X × PlanePair)) (t : I),
      StrictMono φ ∧ (t : ℝ) ∈ Icc s₀ s₁ ∧ IsOverBigon 0 v ∧
      IsPoleLimit Tα Tβ A {x | x ∈ U → f x ≠ 0} ϱ e deg x y (u ∘ φ) (θ ∘ φ) p q v (τ, t) := by
  set Q := (fun s : ℝ => (⟨s, τ⟩ : ℂ)) '' Icc s₀ s₁ with hQ
  have hQc : IsCompact Q := isCompact_Icc.image
    (Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop : Continuous fun s : ℝ => (s, τ)))
  obtain ⟨φ, p, q, v, ⟨t₁, t₂⟩, hφ, ⟨s', hs', hst⟩, hv⟩ := h.exists_isPoleLimit hϱ hQc
    (by rintro _ ⟨s, hs, rfl⟩; exact ⟨hs₀.trans_le hs.1, hs.2.trans_lt hs₁⟩) hT T hA htame R hρ
    hdeg (fun n => mem_image_of_mem _ (hs n)) hr hu hp θ
  have h1 := congrArg Complex.re hst
  have h2 := congrArg Complex.im hst
  rw [StripPath.re_stripPair] at h1
  rw [StripPath.im_stripPair] at h2
  obtain rfl : s' = t₂ := h1
  obtain rfl : τ = t₁ := h2
  refine ⟨φ, p, q, v, t₂, hφ, hs', fun z hz => ?_, hv⟩
  simpa using (hv.forall_mem isClosed_overBigon (fun n z hz => ⟨hz, by simpa using hu0 _ z hz⟩) z
    hz).2

end SymplecticKhovanov

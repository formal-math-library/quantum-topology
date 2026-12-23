/-
Thin bands about the circles of the upper side which read the sides of coordinates.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.TriangleClassOfCoordinates

/-!
# Thin bands for the upper side

About the circles of the upper side of a gradient-like field, each the middle of band coordinates on
the surface, there are bands off a given compact set whose edges turn as the sides of the
coordinates at every small height, for the opposite frame and field.

## Main results

* `FurtherProofs.ContactClass.exists_bands_turnsAsSides`
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function PoleDegree FloerAnalysis.SpinClass FloerAnalysis.Isotopy HeegaardFloer
  FloerAnalysis.SpinClass.LowerFlow

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {g : ℕ}
  {w : ∀ q : M, TangentSpace (𝓡 3) q} {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ}
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → M}

/-- **The bands of the upper side** for the opposite frame and field. -/
theorem exists_bands_turnsAsSides (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (hemb : Topology.IsEmbedding ι)
    (hdι : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x))
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) (hLi : ∀ q, Injective (L q))
    (G : LowerFlow (fun q => -w q) g) (hrange : range ι = G.level)
    (hwc : Continuous fun q => L q (w q)) {τ : ℤ} (hτ : τ = 1 ∨ τ = -1)
    (hsign : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple ι L w (chartAt ℂ p₀) u)
    {c : Fin g → Circle → S} (hc : CurveFamily.IsCurveFamily c)
    (hGc : ∀ j, range (fun s => ι (c j s)) = G.circle j) {Γ : Fin g → ℝ × ℝ → S}
    (hΓ : ∀ j, IsBand (Γ j)) (hcΓ : ∀ j t, c j (Circle.exp t) = Γ j (t, 0)) {ξ : Fin g → ℤ}
    (hξ1 : ∀ j, ξ j = 1 ∨ ξ j = -1)
    (hξ : ∀ j, ∀ p : ℝ × ℝ, |p.2| < 1 → 0 < (ξ j : ℝ) *
      triple (L (ι (Γ j p)) (w (ι (Γ j p)))) (bandVel ι L (Γ j) p (1, 0))
        (bandVel ι L (Γ j) p (0, 1)))
    {D : Set M} (hD : IsCompact D) (hGD : ∀ j, Disjoint (G.circle j) D) :
    ∃ B : G.Bands fun q => -L q, (∀ j, Disjoint D (B.band j)) ∧
      ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ j, B.TurnsAsSides j ι (Γ j) (fun _ => 0) (ξ j) d := by
  have htn : ∀ N A B : ℝ × ℂ, triple N (-A) (-B) = triple N A B := fun N A B => by
    simp [triple]
    ring
  have hL₂ : ∀ q (v : TangentSpace (𝓡 3) q), (-L q) (-v) = L q v := fun q v => by simp
  have hsign' : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple ι (fun q => -L q) (fun q => -w q) (chartAt ℂ p₀) u := by
    intro p₀ u hu
    refine (hsign p₀ u hu).trans_eq ?_
    have hneg : ∀ z : ℂ, chartVel ι (fun q => -L q) (chartAt ℂ p₀) u z =
        -chartVel ι L (chartAt ℂ p₀) u z := fun z => rfl
    simp only [surfaceTriple, hneg, hL₂]
    exact congrArg _ (htn _ _ _).symm
  have hξ' : ∀ j, ∀ p : ℝ × ℝ, |p.2| < 1 → 0 < (ξ j : ℝ) *
      triple ((-L (ι (Γ j p))) (-w (ι (Γ j p))))
        (bandVel ι (fun q => -L q) (Γ j) p (1, 0))
        (bandVel ι (fun q => -L q) (Γ j) p (0, 1)) := fun j p hp => by
    have e : ∀ v, bandVel ι (fun q => -L q) (Γ j) p v = -bandVel ι L (Γ j) p v := fun v => rfl
    rw [e, e, hL₂, htn]
    exact hξ j p hp
  obtain ⟨B₀, hBD, ε, hε, hB⟩ := Bands.exists_thinBands (L := fun q => -L q) hι hemb hdι hrange
    hLc.neg (fun q => neg_injective.comp (hLi q))
    ((hwc.comp hι.continuous).congr fun p => (hL₂ _ _).symm) hτ hsign' hc hGc hΓ
    (f := fun _ _ => 0) (fun _ => differentiable_const 0) (fun _ _ => rfl)
    (fun _ _ => by norm_num) hcΓ hξ1 hξ' hD hGD
  obtain ⟨B, hR, ho, hsub, hle⟩ := B₀.exists_shrink hε
  exact ⟨B, fun j => (hBD j).mono_right (hsub j), hB B hR ho hle⟩

end FurtherProofs.ContactClass

end

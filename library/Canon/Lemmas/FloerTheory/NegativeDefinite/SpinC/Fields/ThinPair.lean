/-
Thin bands about the circles of both handlebodies which read the sides of coordinates.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.TriangleClassOfCoordinates

/-!
# Thin bands for both handlebodies

About the circles of both sides of a gradient-like field, each the middle of band coordinates on
the surface, there are bands off given compact sets whose edges, when the bands of the lower side
are thin enough, turn as the sides of the coordinates at every small height, those of the upper
side for the opposite frame and field.

## Main results

* `FloerTheory.NegativeDefinite.exists_thinPair`
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function PoleDegree EulerVect FloerAnalysis.SpinClass FloerAnalysis.Isotopy
  HeegaardFloer FloerAnalysis.SpinClass.LowerFlow

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {g : ℕ}
  {w : ∀ q : M, TangentSpace (𝓡 3) q} {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ}
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → M}

/-- **The bands.** -/
theorem exists_thinPair (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (hemb : Topology.IsEmbedding ι)
    (hdι : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x))
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) (hLi : ∀ q, Injective (L q))
    (F : LowerFlow w g) (G : LowerFlow (fun q => -w q) g) (hrange : range ι = F.level)
    (hrange' : range ι = G.level) (hwc : Continuous fun q => L q (w q)) {τ : ℤ}
    (hτ : τ = 1 ∨ τ = -1)
    (hsign : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple ι L w (chartAt ℂ p₀) u)
    {a c : Fin g → Circle → S} (ha : CurveFamily.IsCurveFamily a)
    (hc : CurveFamily.IsCurveFamily c) (hFc : ∀ i, range (fun s => ι (a i s)) = F.circle i)
    (hGc : ∀ j, range (fun s => ι (c j s)) = G.circle j) {Γa Γc : Fin g → ℝ × ℝ → S}
    (hΓa : ∀ i, IsBand (Γa i)) (haΓ : ∀ i t, a i (Circle.exp t) = Γa i (t, 0))
    (hΓc : ∀ j, IsBand (Γc j)) (hcΓ : ∀ j t, c j (Circle.exp t) = Γc j (t, 0))
    {ξa ξc : Fin g → ℤ} (hξa1 : ∀ i, ξa i = 1 ∨ ξa i = -1) (hξc1 : ∀ j, ξc j = 1 ∨ ξc j = -1)
    (hξa : ∀ i, ∀ p : ℝ × ℝ, |p.2| < 1 → 0 < (ξa i : ℝ) *
      triple (L (ι (Γa i p)) (w (ι (Γa i p)))) (bandVel ι L (Γa i) p (1, 0))
        (bandVel ι L (Γa i) p (0, 1)))
    (hξc : ∀ j, ∀ p : ℝ × ℝ, |p.2| < 1 → 0 < (ξc j : ℝ) *
      triple (L (ι (Γc j p)) (w (ι (Γc j p)))) (bandVel ι L (Γc j) p (1, 0))
        (bandVel ι L (Γc j) p (0, 1)))
    {D D' : Set M} (hD : IsCompact D) (hFD : ∀ i, Disjoint (F.circle i) D) (hD' : IsCompact D')
    (hGD : ∀ j, Disjoint (G.circle j) D') :
    ∃ (B₀ : F.Bands L) (B' : G.Bands fun q => -L q) (ε₁ : ℝ),
      (∀ i, Disjoint D (B₀.band i)) ∧ (∀ j, Disjoint D' (B'.band j)) ∧ 0 < ε₁ ∧
      ∀ B : F.Bands L, B.R = B₀.R → B.o = B₀.o → (∀ i, B.ε i ≤ ε₁) →
        ∀ᶠ d in 𝓝[>] (0 : ℝ), (∀ i, B.TurnsAsSides i ι (Γa i) (fun _ => 0) (ξa i) d) ∧
          ∀ j, B'.TurnsAsSides j ι (Γc j) (fun _ => 0) (ξc j) d := by
  have htn : ∀ N A B : ℝ × ℂ, triple N (-A) (-B) = triple N A B := fun N A B => by
    simp [triple]
    ring
  have hL₂ : ∀ q (v : TangentSpace (𝓡 3) q), (-L q) (-v) = L q v := fun q v => by simp
  have hwι : Continuous fun p => L (ι p) (w (ι p)) := hwc.comp hι.continuous
  have hsign' : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple ι (fun q => -L q) (fun q => -w q) (chartAt ℂ p₀) u := by
    intro p₀ u hu
    refine (hsign p₀ u hu).trans_eq ?_
    have hneg : ∀ z : ℂ, chartVel ι (fun q => -L q) (chartAt ℂ p₀) u z =
        -chartVel ι L (chartAt ℂ p₀) u z := fun z => rfl
    simp only [surfaceTriple, hneg, hL₂]
    exact congrArg _ (htn _ _ _).symm
  have hξc' : ∀ j, ∀ p : ℝ × ℝ, |p.2| < 1 → 0 < (ξc j : ℝ) *
      triple ((-L (ι (Γc j p))) (-w (ι (Γc j p))))
        (bandVel ι (fun q => -L q) (Γc j) p (1, 0))
        (bandVel ι (fun q => -L q) (Γc j) p (0, 1)) := fun j p hp => by
    have e : ∀ v, bandVel ι (fun q => -L q) (Γc j) p v = -bandVel ι L (Γc j) p v := fun v => rfl
    rw [e, e, hL₂, htn]
    exact hξc j p hp
  obtain ⟨B₀, hBD, ε₁, hε₁, hB⟩ := Bands.exists_thinBands hι hemb hdι hrange hLc hLi hwι hτ hsign ha
    hFc hΓa (f := fun _ _ => 0) (fun _ => differentiable_const 0) (fun _ _ => rfl)
    (fun _ _ => by norm_num) haΓ hξa1 hξa hD hFD
  obtain ⟨B'₀, hB'D, ε₂, hε₂, hB'⟩ := Bands.exists_thinBands (L := fun q => -L q) hι hemb hdι
      hrange'
    hLc.neg (fun q => neg_injective.comp (hLi q)) (hwι.congr fun p => (hL₂ _ _).symm) hτ hsign'
    hc hGc hΓc (f := fun _ _ => 0) (fun _ => differentiable_const 0) (fun _ _ => rfl)
    (fun _ _ => by norm_num) hcΓ hξc1 hξc' hD' hGD
  obtain ⟨B', hR, ho, hsub, hle⟩ := B'₀.exists_shrink hε₂
  exact ⟨B₀, B', ε₁, hBD, fun j => (hB'D j).mono_right (hsub j), hε₁,
    fun B h1 h2 h3 => (hB B h1 h2 h3).and (hB' B' hR ho hle)⟩

end FloerTheory.NegativeDefinite

end

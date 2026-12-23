/-
Generic families with products zero from the factors at the meridian.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Proofs.TopCounts
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedNextWindow
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedProductGeneric

/-!
# The products of the corners from the factors at the meridian

A factor at the meridian gives, near the complex structure, oddly many triangles in the classes
that vanish where its reference class does.  There is such a factor at each residue from the window
of its own and from the next one, if the angle of the band increases with positive derivative
across the levels, so every generic set near the complex structure holds families with the
products of the corners zero.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.IsMeridianFactor.eventually_odd`: the odd count.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_nhds_meetsGeneric_product_zero`: the families.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Weighted HeegaardFloer
  HeegaardFloer.CurveFamily
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K₀ : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K₀} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {ι : S → Y} {F : WindingFrame S (t + 1)}
  {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}
  {e : ℕ} {cs : Fin e → Circle → S} {Qs K' C : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {qf : S → ZMod 4 → S} {z : Finset S} {p : S}
  {Rf : Set ℝ}

namespace IsTwistedSystem

variable {D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ}
  (Pf : IsFarPicture F cs Qs K' C circ lo hi ch qf z p Rf)
  (G : IsFarGap T φT ι F σ (K' ∪ C) Rf η)
  (Δ : MultiAnalyticData (D.quadruple p (D.base_notMem Pf G)))

/-- A factor at the meridian gives a reference triangle with eventually oddly many triangles in
the classes that vanish where it does. -/
theorem IsMeridianFactor.eventually_odd {k : Fin q} {w v : ℤ} {Ψ : ℂ → S}
    (h : D.IsMeridianFactor p k w v Ψ) :
    ∃ ψ₀ f₀, D.IsCornerReference p k w v ψ₀ f₀ ∧
      ∀ J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin (D.quadruple p (D.base_notMem Pf G)).d → ℂ)
          (SymmetricProductSpace (D.quadruple p (D.base_notMem Pf G)).Surface
          (D.quadruple p (D.base_notMem Pf G)).d),
        (∀ i j, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
          (J i j)) →
        (∀ j, Tendsto (fun i => J i j) atTop
          (𝓝 (complexStructurePath (SymmetricProductSpace
          (D.quadruple p (D.base_notMem Pf G)).Surface (D.quadruple p (D.base_notMem Pf G)).d)))) →
        ∀ L : ℕ → EndomorphismFamily 𝓘(ℝ, Fin (D.quadruple p (D.base_notMem Pf G)).d → ℂ)
          (SymmetricProductSpace (D.quadruple p (D.base_notMem Pf G)).Surface
          (D.quadruple p (D.base_notMem Pf G)).d),
          (∀ i, IsTriangleFamily (range ∘ (D.quadruple p (D.base_notMem Pf G)).curve 1)
            (range ∘ (D.quadruple p (D.base_notMem Pf G)).curve 2)
            (range ∘ (D.quadruple p (D.base_notMem Pf G)).curve 3)
            Δ.marked Δ.nearDiagonal Δ.metric (J i 0) (J i 1) (J i 2) 1 (L i)) →
          Tendsto L atTop (𝓝 fun _ => complexStructure (SymmetricProductSpace
            (D.quadruple p (D.base_notMem Pf G)).Surface (D.quadruple p (D.base_notMem Pf G)).d)) →
          ∀ᶠ i in atTop, Odd (Nat.card {s : Triangle (shiftedFamily F φ γ) (fractionalFamily F δ)
              F.core
              (show ℂ → ∀ x : SymmetricProductSpace S (t + 1),
                TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x
                from L i)
              (D.firstCorner (n * w)) (D.secondCorner k) (D.thirdCorner k) //
            ∀ u ∉ circleSet (shiftedFamily F φ γ) ∪ circleSet (fractionalFamily F δ) ∪
              circleSet F.core, f₀ u = 0 → IsTriangleMultiplicity u s.1.1 0}) := by
  obtain ⟨ψ₀, f₀, href, hodd⟩ := h.exists_oddCount Pf G Δ
  refine ⟨ψ₀, f₀, href, fun J hJ hlim L hfam hL => ?_⟩
  filter_upwards [hodd J hJ hlim L hfam hL] with i hi
  refine Eq.subst ?_ hi
  exact (natCard_triangles_vanishing (M := D.quadruple p (D.base_notMem Pf G)) (i := 1) (j := 2)
    (l := 3) (by decide) (by decide) (by decide) (L i) (D.firstCorner (n * w)) (D.secondCorner k)
    (D.thirdCorner k) _).symm.trans (Nat.card_congr (Equiv.subtypeEquivRight fun s =>
      ⟨fun hs u h₁ h₂ => hs u ⟨h₁, h₂⟩, fun hs u hu => hs u hu.1 hu.2⟩))

/-- **The products of the corners are zero for generic families**, if the angle of the band
increases with positive derivative across the levels. -/
theorem exists_nhds_meetsGeneric_product_zero (hη : b + ε * q ≤ F.s₀ + η / 2)
    (hι : Topology.IsEmbedding ι) (hσ : ∀ r : ℝ × ℝ, |r.2| < 1 → 0 < fderiv ℝ σ r (1, 0))
    (θ' : Fin q → Gen (fractionalFamily F δ) F.core)
    (hθ' : ∀ k, (θ' k).1 = SymmetricProductSpace.mk fun j =>
      fractionalFamily F δ j (spiralCorner F.μ a₀ δ₀ q (n + q * m) k j)) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace
        (D.quadruple p (D.base_notMem Pf G)).Surface (D.quadruple p (D.base_notMem Pf G)).d)),
      ∀ N : ℕ, 0 < N → N ≤ a → N + a + 1 ≤ m →
        Plus.MeetsGeneric Δ O 1 2 3 (by decide) (by decide) (by decide) fun _ _ _
          (L' : ℂ → ∀ x : SymmetricProductSpace S (t + 1),
          TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x) =>
          ∀ k v, ∑ i : Fin q, triangleSum (twistedValue N m) (shiftedFamily F φ γ)
            (fractionalFamily F δ) F.core (twistedPoints F p) L'
            (D.firstCorner ((i : ℕ) : ℤ)) (θ' k) v = 0 := by
  refine D.exists_nhds_meetsGeneric_product Pf G hη hι Δ θ' hθ' fun k w v hv hk hk' => ?_
  rcases hv with rfl | hv
  · obtain ⟨Ψ, hΨ⟩ := D.exists_meridianFactor_self Pf k v hk
    exact hΨ.eventually_odd Pf G Δ
  · obtain rfl : w = v + 1 := by omega
    obtain ⟨Ψ, hΨ⟩ := D.exists_meridianFactor_next Pf G hσ k v hk
    exact hΨ.eventually_odd Pf G Δ

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end

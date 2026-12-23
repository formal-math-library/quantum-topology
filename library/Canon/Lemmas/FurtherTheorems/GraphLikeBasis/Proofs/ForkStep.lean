/-
The induction on the number of the coloured points of a surface.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.ForkBasis
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.ForkChoice
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.ForkDisc

/-!
# Graph-like bases of surfaces with more than one coloured point

A lollipop tree with at least two ends has a fork, and without it one end less.  So graph-like
vectors are bases if they are for fewer points.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsPlanarHandlebody.hasGraphLikeBasis_of_lt`.
-/

open scoped Manifold ContDiff
open BordismB WRT Set Function Skein FurtherNotions.PointAction
open WRT.PointStateSpace (connectedLattice)

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {nV nE g : ℕ} {S E : ExtendedSurface}
  [IsEmpty E.surface.carrier] {P : BandedPoints S} {H : ExtendedBordismB E S}
  {G : StripGraph F nV nE} {loop : Fin g → Fin nE} {κ : H.toBordismB.carrier → F × ℝ}
  {o : Manifold.Orientation (𝓡 2) F} {point : Fin nV → ℕ} {p : ℕ} {A : ℂˣ}

/-- **The induction on the number of points.**  If the lattices of the surface with fewer coloured
points have bases of graph-like vectors, for all lollipop trees, so have those with at least two
points, and at least four in genus zero. -/
theorem IsPlanarHandlebody.hasGraphLikeBasis_of_lt (hpp : p.Prime) (hp₅ : 5 ≤ p)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (hG : IsGraphLikeTree G loop)
    (hκ : IsFlatPresentation G o point P H κ) (hP : ∀ i, P.colour i + 2 ≤ p)
    (hs : Even (∑ i, P.colour i)) {d : ℝ} (hd : 0 < d)
    (hlev : ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, Manifold.halfLineCoord q.1 < d →
      ((κ (H.toBordismB.outCollar q)).2 = 0 ↔ q.2 ∈ levelZero H κ)) (h2 : 2 ≤ P.count)
    (h3 : ¬(g = 0 ∧ P.count ≤ 3))
    (ih : ∀ (nV nE : ℕ) (G : StripGraph F nV nE) (loop : Fin g → Fin nE) (Q : BandedPoints S)
      (point : Fin nV → ℕ), IsGraphLikeTree G loop → IsFlatPresentation G o point Q H κ →
        Q.count < P.count → (∀ i, Q.colour i + 2 ≤ p) → Even (∑ i, Q.colour i) →
          ∃ b : Module.Basis (lollipopColourings G loop p point) (integralRing p A)
              (connectedLattice p A Q),
            ∀ (σ : lollipopColourings G loop p point) (v : PointStateSpace p A Q),
              IsFlatGraphVector G loop H κ σ v ↔ v = b σ) :
    ∃ b : Module.Basis (lollipopColourings G loop p point) (integralRing p A)
        (connectedLattice p A P),
      ∀ (σ : lollipopColourings G loop p point) (v : PointStateSpace p A P),
        IsFlatGraphVector G loop H κ σ v ↔ v = b σ := by
  obtain ⟨h₁, h₂, h₃, hf, hw⟩ := hκ.exists_isFork hG h2 h3
  obtain ⟨ρ, hρ, hr, hc, h0⟩ := hκ.range_eq
  obtain ⟨c, B, hB⟩ := hκ.exists_isForkDisc hG hf hw hρ hr (hc 0) h0
  have hend : ∀ h : Fin nE × Bool, (G.halfEdges (G.ends h.1 !h.2)).card = 1 →
      ∃ i, point (G.ends h.1 !h.2) = P.colour i ∧
        κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i 0)) =
          (G.strip h.1 (if !h.2 then 1 else 0, 0), 0) := fun h hh => by
    obtain ⟨i, hi, ε, -, hε⟩ := hκ.exists_interval_eq (h := (h.1, !h.2))
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hh⟩)
    exact ⟨i, hi, by simpa using hε 0 (by simp)⟩
  obtain ⟨i₁, hc₁, hi₁⟩ := hend h₁ hf.left
  obtain ⟨i₂, hc₂, hi₂⟩ := hend h₂ hf.right
  -- the first edge may be either of the two
  obtain ⟨γ, β, hβ, hβ', hβ₁, hβ₂, ⟨hγ, hγc⟩ | ⟨hγ, hγc⟩⟩ :=
    hB.exists_isWideInterval hf hκ hρ hr h0 hd hlev hi₁ hi₂
  · exact exists_basis_of_wideInterval hκ hρ hr h0 hd hlev hB hf hw hi₁ hi₂ hc₁ hc₂ hpp hp₅ hA hG
      hP hs hβ hβ' hβ₁ hβ₂ hγ hγc fun G' loop' P' point' hG' hn hP' hs' hκ' =>
        ih _ _ G' loop' P' point' hG' hκ' (by omega) hP' hs'
  · exact exists_basis_of_wideInterval hκ hρ hr h0 hd hlev hB.symm hf.symm hw hi₂ hi₁ hc₂ hc₁ hpp
      hp₅ hA hG hP hs hβ hβ' hβ₁ hβ₂ hγ hγc fun G' loop' P' point' hG' hn hP' hs' hκ' =>
        ih _ _ G' loop' P' point' hG' hκ' (by omega) hP' hs'

end FurtherTheorems.GraphLikeBasis

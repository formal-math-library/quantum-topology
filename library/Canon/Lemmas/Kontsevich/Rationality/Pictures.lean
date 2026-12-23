/-
Rationality of the Kontsevich integral: from families of link pictures with a limit.
-/
import Canon.Lemmas.Kontsevich.Rationality.Chain
import Canon.Lemmas.Kontsevich.Link.Final
import Canon.Lemmas.Kontsevich.Link.BridgeMorse
import Canon.Lemmas.Kontsevich.Link.PresentsMorseLike

/-!
# Rationality of the Kontsevich integral: families of link pictures

The chain of `Canon.Lemmas.Kontsevich.Rationality.Chain` is stated here for families of link
pictures. The final Kontsevich integral is an isotopy invariant of links
(`Kontsevich.LinkInvariance.finalIntegral_eq_of_isotopic`), and the part of each degree of the
Kontsevich integral of a Morse link is the term of that degree of every link picture that
presents it (`Kontsevich.LinkInvariance.LinkPicture.Presents.integral_term_eq`). Hence:

* `Kontsevich.integral_hump_eq_of_pictures`: the integral of the hump is the limit of the terms
  of pictures of unknots with four critical points;
* `Kontsevich.isRational_of_pictures`: if the unknot, with four critical points, and every
  Morse link with at least one component have such families of pictures with rational limits,
  the Kontsevich integral, the final integral, the normalised integral and the final framed
  integrals of every Morse link are rational.

The limits are taken degree by degree and tested against linear functionals.
-/

open scoped Manifold Topology

noncomputable section

namespace Kontsevich

open ChordDiagram Filter Set LinkInvariance

variable {k : ℕ}

/-- **The integral of the hump is the limit** of the terms of a family of link pictures that
present Morse knots with four critical points isotopic to the unknot. -/
theorem integral_hump_eq_of_pictures {ε₀ : ℝ} (hε₀ : 0 < ε₀) (M : ℝ → LinkPicture 1)
    (c : Completed ℂ 1)
    (hex : ∀ ε ∈ Ioo 0 ε₀, ∃ U : Link3 1, Knot.unknot.IsotopicB U ∧ U.IsMorse ∧
      numCritical U 0 = 4 ∧ (M ε).Presents U)
    (hlim : ∀ (m : ℕ) (ℓ : ReducedSpace ℂ 1 →ₗ[ℂ] ℂ),
      Tendsto (fun ε => ℓ ((M ε).term m)) (𝓝[>] 0) (𝓝 (ℓ (c m)))) :
    integral hump = c :=
  integral_hump_eq_of_tendsto hε₀ (fun ε m => (M ε).term m) c
    (fun ε hε => by
      obtain ⟨U, hiso, hU, h4, hP⟩ := hex ε hε
      exact ⟨U, hiso, hU, h4, fun m => hP.integral_term_eq (hP.isMorseLike hU) m⟩) hlim

/-- **Rationality from families of pictures with rational limits.** Suppose that there is a
family of link pictures presenting Morse knots with four critical points isotopic to the unknot
whose terms tend degree by degree to a rational series, and that every Morse link with at least
one component has a family of link pictures presenting Morse links isotopic to it, with numbers
of critical points that do not depend on the member, whose terms tend degree by degree to a
rational series. Then for every Morse link the Kontsevich integral, the final integral, the
normalised integral and, for every framing, the final framed integral are rational. -/
theorem isRational_of_pictures
    (hunknot : ∃ (ε₀ : ℝ) (M : ℝ → LinkPicture 1) (c : Completed ℂ 1), 0 < ε₀ ∧
      c.IsRational ∧
      (∀ ε ∈ Ioo 0 ε₀, ∃ U : Link3 1, Knot.unknot.IsotopicB U ∧ U.IsMorse ∧
        numCritical U 0 = 4 ∧ (M ε).Presents U) ∧
      ∀ (m : ℕ) (ℓ : ReducedSpace ℂ 1 →ₗ[ℂ] ℂ),
        Tendsto (fun ε => ℓ ((M ε).term m)) (𝓝[>] 0) (𝓝 (ℓ (c m))))
    (hplat : ∀ (k : ℕ), 0 < k → ∀ L : Link3 k, L.IsMorse →
      ∃ (ε₀ : ℝ) (M : ℝ → LinkPicture k) (N : Fin k → ℕ) (c : Completed ℂ k), 0 < ε₀ ∧
        c.IsRational ∧
        (∀ ε ∈ Ioo 0 ε₀, ∃ L' : Link3 k, L.IsotopicB L' ∧ L'.IsMorse ∧
          (∀ i, numCritical L' i = N i) ∧ (M ε).Presents L') ∧
        ∀ (m : ℕ) (ℓ : ReducedSpace ℂ k →ₗ[ℂ] ℂ),
          Tendsto (fun ε => ℓ ((M ε).term m)) (𝓝[>] 0) (𝓝 (ℓ (c m))))
    (L : Link3 k) (hL : L.IsMorse) :
    (integral L).IsRational ∧ (finalIntegral L).IsRational ∧ (normalizedIntegral L).IsRational ∧
      ∀ w : Fin k → ℤ, (finalFramedIntegral L w).IsRational := by
  refine isRational_of_tendsto (fun _ _ _ _ _ h => finalIntegral_eq_of_isotopic h) ?_ ?_ L hL
  · obtain ⟨ε₀, M, c, hε₀, hc, hex, hlim⟩ := hunknot
    refine ⟨ε₀, fun ε m => (M ε).term m, c, hε₀, hc, fun ε hε => ?_, hlim⟩
    obtain ⟨U, hiso, hU, h4, hP⟩ := hex ε hε
    exact ⟨U, hiso, hU, h4, fun m => hP.integral_term_eq (hP.isMorseLike hU) m⟩
  · intro k hk L hL
    obtain ⟨ε₀, M, N, c, hε₀, hc, hex, hlim⟩ := hplat k hk L hL
    refine ⟨ε₀, fun ε m => (M ε).term m, N, c, hε₀, hc, fun ε hε => ?_, hlim⟩
    obtain ⟨L', hiso, hL', hN, hP⟩ := hex ε hε
    exact ⟨L', hiso, hL', hN, fun m => hP.integral_term_eq (hP.isMorseLike hL') m⟩

end Kontsevich

end

/-
Hamiltonians that are smooth on the whole Hermitian space.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.LeftInverse
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Hamiltonians of the ambient space

The Hamiltonian of an isotopy of a submanifold is smooth on the submanifold, and may be changed
elsewhere.  If it is smooth on the whole space, then its derivative is the usual one.  A Hamiltonian
of compact support is the restriction of a function that is smooth on the whole space.

## Main results

* `EmbeddedKahler.fderivWithin_eq_of_mem_tangent`: derivatives within a subset are determined on its
  tangent spaces.
* `EmbeddedKahler.IsExactHamiltonianIsotopy.congr`: the Hamiltonian may be changed.
* `EmbeddedKahler.IsExactHamiltonianIsotopy.of_contDiff`,
  `EmbeddedKahler.IsExactHamiltonianIsotopy.exists_velocity_of_contDiff`: Hamiltonians that are
  smooth on the whole space.
* `EmbeddedKahler.IsHamiltonianFlow.exists_contDiff`: the extension.
-/

open Function Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedKahler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {Y : Set E} {H H' : ℝ → E → ℝ}
  {Φ : ℝ → E → E}

/-- A derivative within a subset is determined on the tangent spaces of the subset. -/
theorem fderivWithin_eq_of_mem_tangent {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {k : E → V} {k' : E →L[ℝ] V} {y v : E} (hk : HasFDerivWithinAt k k' Y y)
    (hv : v ∈ tangent Y y) : fderivWithin ℝ k Y y v = k' v := by
  have h : tangent Y y ≤
      LinearMap.eqLocus (fderivWithin ℝ k Y y).toLinearMap k'.toLinearMap :=
    Submodule.span_le.2 (hk.differentiableWithinAt.hasFDerivWithinAt.unique_on hk)
  exact h hv

namespace IsExactHamiltonianIsotopy

/-- The Hamiltonian has a derivative within the submanifold. -/
theorem hasFDerivWithinAt (hΦ : IsExactHamiltonianIsotopy Y H Φ) (s : ℝ) {y : E} (hy : y ∈ Y) :
    HasFDerivWithinAt (H s) (fderivWithin ℝ (H s) Y y) Y y :=
  ((hΦ.contDiffOn.comp (contDiff_prodMk_right s).contDiffOn fun _ hz => ⟨trivial, hz⟩)
    |>.differentiableOn (by simp) y hy).hasFDerivWithinAt

/-- The Hamiltonian may be changed away from the submanifold. -/
theorem congr (hΦ : IsExactHamiltonianIsotopy Y H Φ)
    (hH' : ContDiffOn ℝ ∞ (uncurry H') (univ ×ˢ Y))
    (h : ∀ s ∈ Icc (0 : ℝ) 1, EqOn (H' s) (H s) Y) : IsExactHamiltonianIsotopy Y H' Φ := by
  refine ⟨hΦ.isSymplecticSubmanifold, hH', hΦ.map_zero, hΦ.bijOn, fun y hy s hs => ?_⟩
  rw [fderivWithin_congr (h s hs) (h s hs ((hΦ.bijOn s hs).mapsTo hy))]
  exact hΦ.exists_velocity y hy s hs

/-- Isotopies along functions that are smooth on the whole space. -/
theorem of_contDiff (hY : IsSymplecticSubmanifold Y) (hH : ContDiff ℝ ∞ (uncurry H))
    (h0 : ∀ y ∈ Y, Φ 0 y = y) (hb : ∀ s ∈ Icc (0 : ℝ) 1, BijOn (Φ s) Y Y)
    (hv : ∀ y ∈ Y, ∀ s ∈ Icc (0 : ℝ) 1, ∃ V ∈ tangent Y (Φ s y),
      HasDerivWithinAt (fun r => Φ r y) V (Icc 0 1) s ∧
        ∀ w ∈ tangent Y (Φ s y), symplecticForm V w = fderiv ℝ (H s) (Φ s y) w) :
    IsExactHamiltonianIsotopy Y H Φ := by
  refine ⟨hY, hH.contDiffOn, h0, hb, fun y hy s hs => ?_⟩
  obtain ⟨V, hV, hd, hw⟩ := hv y hy s hs
  exact ⟨V, hV, hd, fun w hw' => (hw w hw').trans (fderivWithin_eq_of_mem_tangent
    ((hH.comp (contDiff_prodMk_right s)).differentiable (by simp) _).hasFDerivAt.hasFDerivWithinAt
      hw').symm⟩

/-- The velocity of an isotopy along a function that is smooth on the whole space. -/
theorem exists_velocity_of_contDiff (hΦ : IsExactHamiltonianIsotopy Y H Φ)
    (hH : ContDiff ℝ ∞ (uncurry H)) {y : E} (hy : y ∈ Y) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ V ∈ tangent Y (Φ s y), HasDerivWithinAt (fun r => Φ r y) V (Icc 0 1) s ∧
      ∀ w ∈ tangent Y (Φ s y), symplecticForm V w = fderiv ℝ (H s) (Φ s y) w := by
  obtain ⟨V, hV, hd, hw⟩ := hΦ.exists_velocity y hy s hs
  exact ⟨V, hV, hd, fun w hw' => (hw w hw').trans (fderivWithin_eq_of_mem_tangent
    ((hH.comp (contDiff_prodMk_right s)).differentiable (by simp) _).hasFDerivAt.hasFDerivWithinAt
      hw')⟩

end IsExactHamiltonianIsotopy

/-- **Extension of Hamiltonians.**  The Hamiltonian of an isotopy of compact support may be taken
smooth on the whole space. -/
theorem IsHamiltonianFlow.exists_contDiff (hΦ : IsHamiltonianFlow Y H Φ) :
    ∃ H', ContDiff ℝ ∞ (uncurry H') ∧ IsHamiltonianFlow Y H' Φ := by
  obtain ⟨K, hKY, hK, h0⟩ := hΦ.hasCompactlySupportedPath
  obtain ⟨-, ⟨d, hY⟩, -⟩ := id hΦ.isSymplecticSubmanifold
  have := hΦ.isSymplecticSubmanifold.finiteDimensional
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have hc : ∀ q : ℝ × E, Convex ℝ {v : ℝ | q.1 ∈ Icc (0 : ℝ) 1 → q.2 ∈ Y → v = uncurry H q} :=
    fun q v hv v' hv' a b _ _ hab h1 h2 => by
      rw [hv h1 h2, hv' h1 h2, ← add_smul, hab, one_smul]
  obtain ⟨F, hF⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, ℝ × E) (n := ⊤) hc
    fun q => by
      by_cases hq : q.2 ∈ K
      · obtain ⟨U, r, hU, hqU, hr, hrY, hr1⟩ :=
          SeidelSmith.exists_retraction_of_isSubmanifold hY (hKY hq)
        refine ⟨Prod.snd ⁻¹' U, (hU.preimage continuous_snd).mem_nhds hqU,
          fun p => H p.1 (r p.2), ?_, fun p hp _ hpY => congrArg (H p.1) (hr1 p.2 hp hpY)⟩
        exact (hΦ.contDiffOn.comp (contDiff_fst.contDiffOn.prodMk
          (hr.comp contDiff_snd.contDiffOn fun p hp => hp))
            fun p hp => ⟨trivial, hrY hp⟩).contMDiffOn
      · exact ⟨Prod.snd ⁻¹' Kᶜ, (hK.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds hq, 0,
          contMDiffOn_const, fun p hp hp1 hpY => (h0 p.1 hp1 p.2 hpY hp).symm⟩
  have hFH : ∀ s ∈ Icc (0 : ℝ) 1, EqOn (curry F s) (H s) Y := fun s hs y hy => hF (s, y) hs hy
  exact ⟨curry F, F.contMDiff.contDiff, hΦ.toIsExactHamiltonianIsotopy.congr
    F.contMDiff.contDiff.contDiffOn hFH, K, hKY, hK, fun s hs y hy hyK =>
      (hFH s hs hy).trans (h0 s hs y hy hyK)⟩

end EmbeddedKahler

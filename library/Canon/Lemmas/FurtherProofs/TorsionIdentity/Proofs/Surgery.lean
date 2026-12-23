/-
The torsion identity of a lens space surgery on a knot, with the class of the dual knot.
-/
import Canon.Knot.DoublyPrimitive.Proofs.MarkedDiffeomorph
import Canon.Lemmas.FurtherProofs.TorsionIdentity.Class
import Canon.Lemmas.FurtherProofs.TorsionIdentity.Evaluation
import Canon.Lemmas.FurtherProofs.TorsionIdentity.Proofs.MarkedCore

/-!
# The torsion of a lens space surgery

When the `n`-surgery on a knot is the oriented lens space `L(n, q)` and the dual knot has
exponent `a`, then `q a ^ 2 ≡ -1` modulo `n` and the Alexander polynomial satisfies
`Δ(t) (t ^ a - 1) (t ^ (q a) - 1) = ± t ^ j (t - 1) ^ 2` at the `n`-th roots of unity.

Route: the dual knot is what a surgery map to the lens space leaves out, and the torsion identity
of separated surgeries holds at its class.  No cell structure is needed.

## Main results

* `FurtherProofs.TorsionIdentity.exists_torsion_identity`
-/

open Metric Set Topology
open scoped Manifold ContDiff LaurentPolynomial Real

noncomputable section

-- the statements were elaborated without these instances of `Geometry.Manifold.VectorField`
attribute [local instance 50] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 instIsManifoldMinSmoothnessOfNatWithTopENat
  instIsManifoldMinSmoothnessOfNatWithTopENat_1

namespace FurtherProofs.TorsionIdentity

open Manifold3 LaurentPolynomial FloerLinks.Greene
open _root_.Knot (Link Tube)
open UnknotSurgery (S3)

/-- **The torsion identity of a lens space surgery.** -/
theorem exists_torsion_identity (K : Link (𝓡 3) S3 1) (T : Tube K) (hT : T.IsZeroFramed) (n : ℕ)
    (q : ℤ) (hn : 2 ≤ n) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (oM : Manifold.Orientation (𝓡 3) M)
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![(n : ℤ)] ![1] oM)
    {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
    [IsManifold (𝓡 3) ∞ L] (oL : Manifold.Orientation (𝓡 3) L) (π₀ : S3 → L)
    (hπ : IsLensSpaceProjection (𝓡 3) n q (π₀ ∘ complexCoordinates))
    (ho : (Manifold.sphereOrientation 3).Preserves oL π₀) (h : M ≃ₜ L)
    (hh : oM.HomeomorphPreserves oL h) (C : Link (𝓡 3) M 1) (hC : IsSurgeryCore T n oM C) (a : ℤ)
    (ha : HasExponent (π₀ ∘ complexCoordinates) n q (fun t => h (C 0 t)) a) (Δ : ℤ[T;T⁻¹])
    (hΔ : Alexander.IsAlexanderPolynomial K.complement Δ) :
    (n : ℤ) ∣ q * a ^ 2 + 1 ∧ ∃ (ε : ℤˣ) (j : ℤ), ∀ t : ℂˣ, t ^ n = 1 →
      eval₂ (Int.castRingHom ℂ) t Δ * ((t : ℂ) ^ a - 1) * ((t : ℂ) ^ (q * a) - 1) =
        ((ε : ℤ) : ℂ) * (t : ℂ) ^ j * ((t : ℂ) - 1) ^ 2 := by
  have hn0 : 0 < n := by omega
  have : T2Space L := hπ.t2Space hn0
  have := hπ.compactSpace
  have := hπ.connectedSpace
  have : CompactSpace M := h.symm.compactSpace
  have : ConnectedSpace M := h.symm.surjective.connectedSpace h.symm.continuous
  obtain ⟨D, hD, hDexp⟩ := exists_diffeomorph_hasExponent hn0 hπ hh
  obtain ⟨g, hg, hgC, -⟩ := exists_isSurgeryMap_of_isSurgeryCore hM hC
  obtain ⟨Δ₀, hΔ₀, ε, i, hΔ'⟩ := exists_normalized K hΔ
  obtain ⟨hd, η, m, hid⟩ := exists_torsion_identity_of_hasExponent (C := C.mapDiffeo D) hn0 hπ ho
    (hDexp _ (C.contMDiff 0).continuous (by simpa using C.periodic 0 0) a ha) hT
    (hg.comp_diffeomorph D hD) (by
      have hr : range (C.mapDiffeo D 0) = D '' range (C 0) := range_comp D (C 0)
      rw [hr, ← hgC, ← image_image D g]
      exact (image_compl_eq (f := D) D.toEquiv.bijective).symm) hΔ₀
  exact ⟨hd, exists_eval_eq hΔ' hid⟩

end FurtherProofs.TorsionIdentity

end

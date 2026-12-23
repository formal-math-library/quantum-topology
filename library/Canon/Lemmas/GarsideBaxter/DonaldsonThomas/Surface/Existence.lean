/-
Admissible decorated surfaces have ideal triangulations without self-folded faces.
-/
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.Bordered
import Canon.Lemmas.Surface.BordismModel
import Canon.Lemmas.Surface.CurveGraph.Uniformization
import Canon.Lemmas.Surface.IdealTriangulationCount
import Canon.Lemmas.Surface.PuncturedComplement
import Canon.TopManifold.Boundary

/-!
# Existence of ideal triangulations without self-folded faces

Let `K` be a compact oriented surface of genus `g` with `b` boundary circles and `M` a non-empty
finite set of its points with one on every circle.  If `g` and the number of points have sum at
least three, or `K` is an annulus and `M` consists of two points of its boundary, and there are
two points at least when there is no boundary, then `K ∖ M` has an ideal triangulation without
self-folded faces.

Without boundary there is a triangulation with all sides glued, so the loops of its self-folded
faces can be exchanged.  With boundary the surface is carried to a smooth one.

## Main results

* `exists_idealTriangulation_injective_side`: the triangulation.
-/

open Set Topology TopologicalSpace Surface
open scoped Manifold ContDiff

namespace GarsideBaxter.DonaldsonThomas

/-- **Admissible decorated surfaces have ideal triangulations without self-folded faces.** -/
theorem exists_idealTriangulation_injective_side {K : Type*} [TopologicalSpace K] {g b : ℕ}
    (hK : IsOfType K g b 0) (M : Finset K) (hM : M.Nonempty)
    (hboundary : ∀ x ∈ TopManifold.boundary 2 K,
      ∃ p ∈ M, p ∈ connectedComponentIn (TopManifold.boundary 2 K) x)
    (hadm : 3 ≤ g + M.card ∨
      (g = 0 ∧ b = 2 ∧ M.card = 2 ∧ (M : Set K) ⊆ TopManifold.boundary 2 K))
    (hpunctures : b = 0 → 2 ≤ M.card) :
    ∃ (F E : Type) (T : IdealTriangulation ↥((M : Set K)ᶜ) F E),
      ∀ f, Function.Injective (T.side f) := by
  classical
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · -- no boundary: all sides are glued
    have hS := hK.compl_of_closed M.finite_toSet
    rw [ncard_coe_finset] at hS
    have hcard : 3 ≤ g + M.card := hadm.resolve_right fun h => by omega
    have h2 := hpunctures rfl
    obtain ⟨E, T, -⟩ := hS.exists_idealTriangulation_glued hM.card_pos (by omega)
    obtain ⟨T', hT'⟩ := exists_injective_side T fun T' f k _ => fun ⟨p, hp, huniq⟩ =>
      T'.not_isBoundarySide_of_isOfType hS f (k + 2) fun q hq =>
        (huniq q hq).trans (huniq (f, k + 2) rfl).symm
    exact ⟨_, E, T', hT'⟩
  -- with boundary: the smooth model
  obtain ⟨W, hWc, -, ⟨e⟩⟩ := hK.exists_bordism_tensorPow
  have hW := hK.of_homeomorph e.symm
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hbd : e '' (𝓡∂ 2).boundary W.carrier = TopManifold.boundary 2 K := by
    rw [← TopManifold.boundary_eq_modelBoundary, TopManifold.image_boundary]
  have hcard : (e ⁻¹' (M : Set K)).ncard = M.card := by
    rw [← e.image_symm, ncard_image_of_injective _ e.symm.injective, ncard_coe_finset]
  have hP : ∀ y ∈ (𝓡∂ 2).boundary W.carrier,
      (connectedComponentIn ((𝓡∂ 2).boundary W.carrier) y ∩ e ⁻¹' (M : Set K)).Nonempty := by
    intro y hy
    have hey : e y ∈ TopManifold.boundary 2 K := hbd ▸ mem_image_of_mem e hy
    obtain ⟨p, hpM, hp⟩ := hboundary _ hey
    rw [← hbd, ← e.image_connectedComponentIn hy] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact ⟨q, hq, hpM⟩
  have hadm' : 3 ≤ g + (e ⁻¹' (M : Set K)).ncard ∨ (g = 0 ∧ b = 2 ∧
      (e ⁻¹' (M : Set K)).ncard = 2 ∧ e ⁻¹' (M : Set K) ⊆ (𝓡∂ 2).boundary W.carrier) := by
    rw [hcard]
    refine hadm.imp_right fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, fun x hx => ?_⟩
    exact e.injective.mem_set_image.1 (hbd.symm ▸ h4 hx)
  obtain ⟨F, E, T, hT⟩ := exists_injective_side_of_boundary_nonempty W.orientation hW hb
    (M.finite_toSet.preimage e.injective.injOn) hP hadm'
    ⟨_, (M.finite_toSet.preimage e.injective.injOn).isClosed.isOpen_compl⟩ rfl
  exact ⟨F, E, T.congr (e.subtype fun _ => Iff.rfl), hT⟩

end GarsideBaxter.DonaldsonThomas

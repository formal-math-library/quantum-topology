import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.DehnSurgery.PairPresentation
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.GukovManolescu.TorusPlumbing.SurgerySplit

/-!
# The knot that a component becomes after a surgery on the others

Let `φ` be a surgery map along the sublink of all components but `b` of a framed link with tube
`T`.  Then `φ ∘ T b` is a tube of a knot of the result.  In the 3-sphere, for coefficients `0 / 1`,
the linking number `k` of that knot with its pushed parallel satisfies `B β = k e_b` for some
integral `β` with `β b = 1`, where `B` is the linking matrix of the whole framed link.

* `FurtherProofs.DInvariant.Manifold3.IsSurgeryMap.exists_pushedTube`

Lemma-level file: no notion of the library is defined here.
-/

open scoped Manifold ContDiff

open Metric FundamentalGroup

noncomputable section

namespace FurtherProofs.DInvariant.Manifold3

open _root_.Manifold3

open FurtherProofs.DInvariant

/-- Off the sublink of the others, the points of the tube of a component. -/
theorem mem_complement_sublink {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {k m : ℕ} {L : Knot.Link (𝓡 3) Y m}
    (T : Knot.Tube L) {e : Fin k ↪ Fin m} {b : Fin m} (hb : ∀ i, e i ≠ b) (x : ℝ × ℂ) :
    T b x ∈ (L.sublink e).complement := by
  rw [Knot.Link.mem_complement]
  intro i t h
  change L (e i) t = _ at h
  rw [← T.core] at h
  exact hb i (T.injective h).1

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

/-- A component left out of a surgery is carried to a knot, and its tube to a tube. -/
theorem IsSurgeryMap.exists_pushedTube {k m : ℕ} {L : Knot.Link (𝓡 3) Y m} {T : Knot.Tube L}
    {e : Fin k ↪ Fin m} {p q : Fin k → ℤ} {g : Y → M}
    (hg : IsSurgeryMap oY (T.sublink e) p q oM g) (hT : T.PreservesOrientation oY) {b : Fin m}
    (hb : ∀ i, e i ≠ b) :
    ∃ (K : Knot.Link (𝓡 3) M 1) (U : Knot.Tube K), U.PreservesOrientation oM ∧
      ∀ i x, U i x = g (T b x) := by
  let e₀ : Fin 1 ↪ Fin m := ⟨fun _ => b, fun _ _ _ => Subsingleton.elim _ _⟩
  have hmem : ∀ x, T b x ∈ (L.sublink e).complement := mem_complement_sublink T hb
  obtain ⟨K, U, hU⟩ := hg.exists_tube (T.sublink e₀) fun _ => hmem
  refine ⟨K, U, fun i x => ?_, hU⟩
  rw [show U i = g ∘ T b from funext (hU i)]
  exact (hg.contMDiffAt_preservesAt (hmem x)).2.comp (g := g) (f := T b) (hT b x)
    ((hg.contMDiffAt_preservesAt (hmem x)).1.mdifferentiableAt (by simp))
    ((T.contMDiff_self b).mdifferentiableAt (by simp))

end FurtherProofs.DInvariant.Manifold3

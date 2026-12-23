/-
The surgeries on a knot that give a simply connected lens space.
-/
import Canon.Lemmas.Manifold3.LensSpace.SmoothModel
import Canon.Lemmas.Manifold3.SurgeryHomology
import Canon.Lemmas.Manifold3.SurgeryMap

/-!
# Surgeries that give a simply connected lens space

The first homology of a surgery on a knot of the 3-sphere has the absolute value of the framing as
order.  So only the framings `± 1` give a space `L(p, q)` with `p ≤ 1`, the 3-sphere.
-/

open Manifold3 Metric
open scoped Manifold ContDiff

namespace Published2.Links.DualKnot

/-- If a surgery on a knot of the 3-sphere gives `L(p, q)` with `p ≤ 1`, its framing is `± 1`. -/
theorem natAbs_eq_one_of_homeomorph
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K} {m : ℤ}
    (hT : T.HasFraming 0 m) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {oM : Manifold.Orientation (𝓡 3) M} {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hg : IsSurgeryMap (Manifold.sphereOrientation 3) T ![0] ![1] oM g) {p : ℕ} {q : ℤ}
    (hp : p ≤ 1) (h : M ≃ₜ LensSpace p q) : m.natAbs = 1 := by
  have := ComplexSphere.simplyConnectedSpace
  have he : Circle.exp (2 * Real.pi / p) = 1 := by
    interval_cases p <;> simp [Circle.exp_two_pi]
  let φ : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ≃ₜ LensSpace p q :=
    (isHomeomorph_iff_isQuotientMap_injective.2 ⟨isQuotientMap_quotient_mk',
      LensSpace.mk_injective_of_exp_eq_one he q⟩).homeomorph
  have : SimplyConnectedSpace M := (h.trans φ.symm).toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨x⟩ : Nonempty M := PathConnectedSpace.nonempty
  have : Subsingleton (Abelianization (FundamentalGroup M x)) :=
    (QuotientGroup.mk'_surjective _).subsingleton
  have h1 := hg.isOrientedDehnSurgery.card_abelianization hT x
  rw [Nat.card_unique] at h1
  simpa using h1.symm

end Published2.Links.DualKnot

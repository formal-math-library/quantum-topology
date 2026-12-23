/-
A framed link has at most one value of the invariant in the normalisation of the Killing form.
-/
import Canon.Lemmas.Kontsevich.ClosedBraid.KillingValue
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.LinearAlgebra.OrthonormalBasisForm
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The invariant `τ_{g,ρ}` is well defined

The weight of the framed Kontsevich integral of a link in space is every value of
`QuantumInvariant.IsKillingWordValue` on its image in the sphere, and every link in the sphere that
is a framed closure of a braid is isotopic to such an image.  So there is one value.

* `QuantumInvariant.IsKillingWordValue.unique`: uniqueness.
-/

open scoped Manifold

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QuantumInvariant

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [LieAlgebra.IsSimple ℂ g]
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- **The value is unique**: it does not depend on the braid, on the Chevalley generators or on
the identification with `U(g)⟦h⟧`. -/
theorem IsKillingWordValue.unique {ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V} {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {x y : PowerSeries ℂ} (hx : IsKillingWordValue ρ L x) (hy : IsKillingWordValue ρ L y) :
    x = y := by
  obtain ⟨r, 𝔥, b, C, hb, hC, hC', w₀, hw₀, i, ψ, hψ, n, w, e, hw, hxw⟩ := hx
  have : LieAlgebra.IsKilling ℂ g := b.isKilling C hb hC
  obtain ⟨r', 𝔥', b', C', hb', hC₁, hC₂, w₁, hw₁, i', ψ', hψ', n', w', e', hw', hyw⟩ := hy
  obtain ⟨f, L₀, h1, h2, h3, h4⟩ := hw
  obtain ⟨f', L₁, k1, k2, k3, k4⟩ := hw'
  let L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m := ⟨L₀, L.framing⟩
  obtain ⟨o, ho⟩ := LinearMap.BilinForm.exists_orthonormal_basis
    (LieAlgebra.IsKilling.killingForm_nondegenerate ℂ g) (LieModule.traceForm_isSymm ℂ g g)
  have hL : IsKillingWordValue ρ L'.toSphere x :=
    ⟨r, 𝔥, b, C, hb, hC, hC', w₀, hw₀, i, ψ, hψ, n, w, e,
      ⟨f, L₀, h1, Knot.Link.IsotopicB.refl _, h3, h4⟩, hxw⟩
  have hL' : IsKillingWordValue ρ L'.toSphere y :=
    ⟨r', 𝔥', b', C', hb', hC₁, hC₂, w₁, hw₁, i', ψ', hψ', n', w', e',
      ⟨f', L₁, k1, h2.symm.trans k2, k3, k4⟩, hyw⟩
  rw [← Kontsevich.lieWeightSeries_framedLinkIntegral_eq_of_isKillingWordValue o ho ρ L' hL,
    Kontsevich.lieWeightSeries_framedLinkIntegral_eq_of_isKillingWordValue o ho ρ L' hL']

end QuantumInvariant

end

/-
Automorphisms dual to surfaces, over orbifolds which lie in another one.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentityLifts
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.CarriedInner
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.DualSurfaces

/-!
# Dual automorphisms over parts

A closed three-orbifold `X` lies in `Y`, with isomorphic bundles.  If at the regular points an
automorphism of the bundle over `X` is a full turn across a surface in `Y`, then it is the
automorphism which is dual to this surface.

## Main result

* `FurtherProofs.Orbifold.Join.mem_innerOver_of_collarRotor`
-/

open scoped Manifold Quaternion
open Set

namespace FurtherProofs.Orbifold.Join

open OrbifoldSpace

variable {S X Y : Type} [TopologicalSpace S] [CompactSpace S] [TopologicalSpace X] [CompactSpace X]
  [TopologicalSpace Y] [T2Space Y] [OrbifoldSpace (𝓡 3) X] [OrbifoldSpace (𝓡 3) Y] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [J.Boundaryless] [OrbifoldSpace J S] {T : MetricFrame (𝓡 3) X 3}
  {T' : MetricFrame (𝓡 3) Y 3} {TS : MetricFrame J S 2} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {G : QuaternionBundle TS} {w : OpenPartialHomeomorph (ℝ × S) Y}
  {ξ : S → ℍ[ℝ]} {y : X → Y} {m U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **Full turns across a surface** are conjugation with a section off the surface.  It suffices to
know them at the regular points. -/
theorem mem_innerOver_of_collarRotor (hs : w.source = univ)
    (hw : G.cylinder.AgreesAlong F'.toMetricBundle w) (hξ : G.IsSmooth ξ)
    (h1 : ∀ s, ‖ξ s‖ = 1 ∧ (ξ s).re = 0) (hy : ∀ x, F.IsCoveredAt F'.toMetricBundle y m x)
    (hm : ∀ x p q, m x (p * q) = m x p * m x q) (hU : U ∈ F.automorphisms)
    (h : ∀ z ∈ (regular : Set (Cover (𝓡 3) X)), ∀ q, m (proj z) (U (proj z) q) =
      collarRotor w ξ (y (proj z)) * m (proj z) q * (collarRotor w ξ (y (proj z)))⁻¹) :
    U ∈ F.innerOver {x | ∀ s, w (0, s) ≠ y x} ∧
      ∀ x q, m x (U x q) = collarRotor w ξ (y x) * m x q * (collarRotor w ξ (y x))⁻¹ := by
  obtain ⟨A, b, hA, hAr⟩ := exists_isTurn_dual hs hw hξ h1 hy hm
  obtain rfl : U = A := hU.choose_spec.ext_of_regular hA.isBundleMap fun z hz =>
    LinearIsometryEquiv.ext fun q => (m (proj z)).injective ((h z hz q).trans (hAr _ q).symm)
  choose D hD using fun z => exists_forall_eq_mul_mul_inv (norm_collarRotor (w := w) h1 z)
  obtain ⟨v, hv, hv', -⟩ := isDualTo_of_eq_collarRotor hs hw hξ h1 hD
  refine ⟨⟨hU, fun x => (m x).symm (v (y x)), fun x hx => ⟨(hy x).isSmoothAt (hv' _ hx),
    ((m x).symm.norm_map _).trans (hv _).1, fun q => ?_⟩⟩, hAr⟩
  rw [← QuaternionBundle.symm_conj (hm x) (hv _).1, ← (hv _).2, hD, ← hAr,
    LinearIsometryEquiv.symm_apply_apply]

end FurtherProofs.Orbifold.Join

/-
Maps of degree one onto a hyperbolic manifold of finite volume.
-/
import Canon.Lemmas.Checks.ChernSimonsMetric.FiniteVolume
import Canon.Lemmas.FurtherNotions.IdealDegree.DegreeOneOfCount

/-!
# Maps of degree one and the count of ideal simplices

A map from an oriented gluing to the cusp compactification of an oriented hyperbolic manifold of
finite volume has degree one if and only if the ideal simplices cover almost every point once,
counted with signs.
-/

open Hyperbolic MeasureTheory

namespace FurtherNotions.IdealDegree

/-- **Maps of degree one.** A map from an oriented gluing to the cusp compactification of an
oriented hyperbolic manifold of finite volume has degree one if and only if the ideal simplices of
an idealization cover almost every point once, counted with signs. -/
theorem hasDegreeOne_iff_ae_coveringDegree_eq_one {X : Type*} [TopologicalSpace X]
    {S : CompleteStructure X} (hΓ : S.IsOriented) (hvol : S.volume < ⊤) {K : OrderedGluing}
    {ε : Fin K.numTet → ℤ} (hε : K.IsOrientation ε) {φ : C(K.Space, CuspCompactification S.Γ)}
    (I : IdealizationData S.Γ K φ) :
    HasDegreeOne K ε φ ↔ ∀ᵐ p : UpperHalfSpace, I.coveringDegree ε p = 1 :=
  let ⟨_, _, _, _, _, _, h⟩ := Checks.ChernSimonsMetric.exists_isCuspCoordinates hΓ hvol.ne
  ⟨fun hφ => ae_coveringDegree_eq_one hΓ h hvol hφ I,
    hasDegreeOne_of_ae_coveringDegree_eq_one hΓ h hvol hε I⟩

end FurtherNotions.IdealDegree

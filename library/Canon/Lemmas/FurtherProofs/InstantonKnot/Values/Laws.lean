/-
What determines the eigenvalues of surfaces in instanton homology.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Law
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Algebra
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Products

/-!
# Laws that determine the eigenvalues

The eigenvalues of the operators of surfaces on the instanton homology of all closed 3-manifolds
follow from those of the 3-torus and of the product of the surface of genus two with the circle, by
the surgery triangle, by excision and by the action of products.

## Main definitions

* `InstantonKnot.ValueLaws`: these laws.
-/

open Set Module InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The laws that determine the eigenvalues of surfaces. -/
structure ValueLaws : Prop extends BasicLaws where
  /-- The surgery triangle. -/
  triangle : TriangleLaw
  /-- Excision, if the top summand of the product of the surface with the circle is at most a
  line. -/
  multiplies : ∀ {A P B : Marked} (E : Excision A P B),
    (∀ {K : Marked} {θ : K.Y → ℂ}, IsOddSurface K.curve θ E.genus → IsProduct E.S θ →
      ∀ {a : FloerData K.orientation K.curve} (d : OrientationData a),
        finrank ℂ ↥(topEigenspace (d.muOfMap θ) d.muPoint E.genus) ≤ 1) → E.Multiplies
  /-- The homology of the product of a surface and the circle acts on that of a manifold which
  contains the surface: the surface and the point may be moved from one factor to the other. -/
  exists_action : ∀ {A : Marked} {g : ℕ}, 0 < g → IsOddSurface A.curve A.surface g →
    ∀ {a : FloerData A.orientation A.curve} (d : OrientationData a),
    ∃ (P : Marked) (b : FloerData P.orientation P.curve) (d' : OrientationData b)
      (m : d'.homology →ₗ[ℂ] d.homology →ₗ[ℂ] d.homology) (y₀ : d'.homology), P.IsProductOf g ∧
      (∀ x, m y₀ x = x) ∧ (∀ y x, m (d'.muOfMap P.surface y) x = m y (d.muOfMap A.surface x)) ∧
        ∀ y x, m (d'.muPoint y) x = m y (d.muPoint x)
  /-- The generators have degrees modulo eight. -/
  exists_degree : ∀ {A : Marked} {a : FloerData A.orientation A.curve} (d : OrientationData a),
    ∃ δ : a.CriticalClass → ZMod 8, ∀ x y k, (d.trajectories x y k).Nonempty → δ y = δ x - k
  /-- If the bundle is odd on a sphere, there is no homology. -/
  exists_subsingleton_homology : ∀ {A : Marked}, IsOddSurface A.curve A.surface 0 →
    ∃ (a : FloerData A.orientation A.curve) (d : OrientationData a), Subsingleton d.homology
  /-- The values for the 3-torus and for a surface of genus two. -/
  exists_hasValues : ∀ g : ℕ, 0 < g → g ≤ 2 →
    ∃ (A : Marked) (a : FloerData A.orientation A.curve) (d : OrientationData a),
      A.IsTwistedProduct g ∧ HasValues (d.muOfMap A.surface) d.muPoint g ∧
        finrank ℂ ↥(topEigenspace (d.muOfMap A.surface) d.muPoint g) = 1

end FurtherProofs.InstantonKnot

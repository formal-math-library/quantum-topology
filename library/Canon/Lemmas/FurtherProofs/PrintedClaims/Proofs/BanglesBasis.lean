/-
The bangles basis of the cluster algebra of an unpunctured surface, as printed.
-/
import Canon.MarkedSurface.BandGraph.Proofs

/-!
# The bangles basis as printed

The library proves that the products over compatible collections of arcs and essential loops form a
basis of the cluster algebra of an unpunctured surface, and that their span is also the upper
cluster algebra.  The printed claim is the first half.  Here it stands on its own.

## Main results

* `FurtherProofs.bangles_basis`: the printed claim.
-/

open scoped Manifold ContDiff
open ClusterAlgebra Cluster MarkedSurface

noncomputable section

namespace FurtherProofs

universe u v

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]

/-- **The bangles basis.**  Let `(S, M)` be a bordered surface without punctures with at least two
marked points, `T` an ideal triangulation with triangles `R`, and `A` the cluster algebra of
geometric type with `m` frozen variables whose extended exchange matrix, the signed adjacency
matrix of `T` over the exponents of the coefficients, has rank `n`, over the Laurent polynomials
in the frozen variables.

The cluster variables correspond bijectively to the arcs.  Every arc and essential loop `c` has
exactly one element `x_c`, that of an arc being its cluster variable, with `x i` for the arc `T i`.
The products over compatible collections lie in `A`, different collections give different products,
and the products form a basis of `A`. -/
theorem bangles_basis {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} (hS : IsBordered o M)
    (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hM : 2 ≤ M.card) {n : ℕ}
    (T : Fin n → Arc (𝓡∂ 2) M) (hT : Function.Injective T)
    (hTri : IsIdealTriangulation (Set.range T)) :
    Nonempty (Realisation o T) ∧
    ∀ (R : Realisation o T) {m : ℕ} {P : Type u} [CoefficientSemifield P] (gen : Fin m → P),
      IsTropicalSemifield gen →
      ∀ {F : Type v} [Field F] [Algebra (MonoidAlgebra ℤ P) F] (S₀ : SemifieldSeed P F (Fin n))
        (C : Matrix (Fin m) (Fin n) ℤ),
      ∀ (hB₀ : S₀.B = R.matrix), (∀ j, S₀.y j = ∏ i, gen i ^ C i j) →
      ((Matrix.fromRows S₀.B C).map (fun z : ℤ => (z : ℚ))).rank = n →
      (∃ φ, IsClusterArcCorrespondence T S₀ φ ∧ Function.Bijective fun z => (φ z).arc) ∧
      (∀ c, ∃! z, IsCurveElement R S₀ c z) ∧
        (∀ φ, IsClusterArcCorrespondence T S₀ φ →
          ∀ z, curveElement hS hbd hT hTri R hB₀ (Sum.inl (φ z).arc) = z.1) ∧
        (∀ i, curveElement hS hbd hT hTri R hB₀ (Sum.inl (T i)) = S₀.x i) ∧
        (∀ μ, bangleElement hS hbd hT hTri R hB₀ μ ∈ S₀.clusterAlgebra) ∧
        Function.Injective (bangleElement hS hbd hT hTri R hB₀) ∧
        LinearIndependent (MonoidAlgebra ℤ P) (bangleElement hS hbd hT hTri R hB₀) ∧
        Submodule.span (MonoidAlgebra ℤ P)
            (Set.range (bangleElement hS hbd hT hTri R hB₀)) = S₀.clusterAlgebra.toSubmodule :=
  have h := bangles_basis_proved.{u, v} hS hbd hM T hT hTri
  ⟨h.1, fun R _ _ _ gen hgen _ _ _ S₀ C hB₀ hy hrank =>
    have ⟨hφ, hc, hx, hT, hmem, hinj, hind, hspan, _⟩ := h.2 R gen hgen S₀ C hB₀ hy hrank
    ⟨hφ, hc, hx, hT, hmem, hinj, hind, hspan⟩⟩

end FurtherProofs

end
